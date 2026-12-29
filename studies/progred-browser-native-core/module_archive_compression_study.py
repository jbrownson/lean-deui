#!/usr/bin/env python3
"""Measure gzip recompression of an already accepted AOT module archive.

This is an isolated packaging study, not a runtime or release builder. It
requires no Lean SDK, Wasm linker, browser, network or repository mutation.
Only a small JSON report is emitted. All candidate bytes are temporary.
"""
import argparse
import gzip
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import platform
import shutil
import tarfile
import tempfile
import time
import zlib

BLOCK = 1024 * 1024
LEVELS = (1, 6, 9)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha_size(stream, output=None):
    digest = hashlib.sha256()
    total = 0
    while data := stream.read(BLOCK):
        digest.update(data)
        total += len(data)
        if output is not None:
            output.write(data)
    return {'bytes': total, 'sha256': digest.hexdigest()}


def file_info(path):
    with path.open('rb') as source:
        return sha_size(source)


def timed(operation):
    wall, cpu = time.perf_counter(), time.process_time()
    result = operation()
    return result, {'wallSeconds': time.perf_counter() - wall,
                    'cpuSeconds': time.process_time() - cpu}


def unpack(archive, raw=None):
    # Read to EOF, including gzip's CRC/ISIZE verification and tar padding.
    with gzip.open(archive, 'rb') as source:
        if raw is None:
            return sha_size(source)
        with raw.open('xb') as target:
            return sha_size(source, target)


def inventory(raw, names):
    check(isinstance(names, list) and names, 'Expected a nonempty ordered manifest')
    check(all(isinstance(n, str) and n and not PurePosixPath(n).is_absolute()
              and '..' not in PurePosixPath(n).parts and n == str(PurePosixPath(n))
              for n in names), 'Unsafe manifest path')
    check(len(names) == len(set(names)), 'Duplicate manifest entry')
    records = []
    with tarfile.open(raw, mode='r:') as archive:
        for member in archive:
            check(member.isfile(), 'Unexpected nonregular tar entry: ' + member.name)
            check(member.name in names, 'Unexpected tar member: ' + member.name)
            with archive.extractfile(member) as source:
                record = sha_size(source)
            check(record['bytes'] == member.size, 'Truncated tar member: ' + member.name)
            records.append({'path': member.name, **record})
    check([r['path'] for r in records] == names, 'Tar/manifest ordered inventory differs')
    canonical = json.dumps(records, sort_keys=True, ensure_ascii=True,
                           separators=(',', ':')).encode('ascii')
    return {'files': len(records), 'payloadBytes': sum(r['bytes'] for r in records),
            'orderedFileInventorySha256': hashlib.sha256(canonical).hexdigest()}


def recompress(raw, candidate, level):
    # The old producer also uses mtime=0, an empty filename, and USTAR.
    # Compress the *same raw tar bytes*, not a newly reconstructed tar.
    with raw.open('rb') as source, candidate.open('xb') as output:
        with gzip.GzipFile(filename='', mode='wb', fileobj=output,
                           compresslevel=level, mtime=0) as gz:
            shutil.copyfileobj(source, gz, length=BLOCK)


def run(archive, manifest, scratch):
    baseline = file_info(archive)
    names = json.loads(manifest.read_text(encoding='utf-8'))
    report = {'format': 'progred-module-gzip-study-v1',
              'python': platform.python_version(), 'zlib': zlib.ZLIB_RUNTIME_VERSION,
              'baseline': baseline, 'manifest': file_info(manifest),
              'chunkBytes': BLOCK, 'trials': []}
    with tempfile.TemporaryDirectory(prefix='module-gzip-', dir=scratch) as tmp:
        root = Path(tmp)
        raw = root / 'baseline.tar'
        raw_info, inflate_time = timed(lambda: unpack(archive, raw))
        files, inventory_time = timed(lambda: inventory(raw, names))
        report.update({'rawTar': raw_info, 'inventory': files,
                       'baselineInflate': inflate_time, 'inventoryVerify': inventory_time})
        for level in LEVELS:
            candidate = root / 'candidate.tar.gz'
            _, pack_time = timed(lambda: recompress(raw, candidate, level))
            compressed = file_info(candidate)
            verified, verify_time = timed(lambda: unpack(candidate))
            check(verified == raw_info, f'Level {level} changed exact inflated tar bytes')
            # Re-read the original archive at the end; no producer files changed.
            with candidate.open('rb') as stream:
                header = stream.read(10)
            check(header[:4] == b'\x1f\x8b\x08\x00' and header[4:8] == b'\0'*4,
                  f'Level {level} carries unexpected gzip metadata')
            report['trials'].append({'level': level, **compressed,
                                     'parts16MiB': math.ceil(compressed['bytes'] / (16 * BLOCK)),
                                     'savedBytesVsBaseline': baseline['bytes'] - compressed['bytes'],
                                     'sameCompressedBytesAsBaseline': compressed == baseline,
                                     'pack': pack_time, 'verifyInflate': verify_time,
                                     'exactRawTar': verified == raw_info})
            candidate.unlink()
        check(file_info(raw) == raw_info, 'Inflated baseline changed during the study')
    check(file_info(archive) == baseline, 'Original archive was modified')
    check(file_info(manifest) == report['manifest'], 'Original ordered manifest was modified')
    return report


def self_test(scratch):
    # A tiny synthetic tar tests the study itself; never evidence about Progred.
    with tempfile.TemporaryDirectory(prefix='module-gzip-self-test-', dir=scratch) as tmp:
        root = Path(tmp)
        raw = root / 'tiny.tar'
        archive, manifest = root / 'tiny.tar.gz', root / 'names.json'
        names = ['Init.olean', 'Pkg/Sub.ir']
        with tarfile.open(raw, 'w', format=tarfile.USTAR_FORMAT) as out:
            for name, data in zip(names, (b'first'*500, bytes(range(256))*3)):
                info = tarfile.TarInfo(name)
                info.mode, info.size = 0o644, len(data)
                out.addfile(info, io.BytesIO(data))
        recompress(raw, archive, 1)
        manifest.write_text(json.dumps(names), encoding='utf-8')
        report = run(archive, manifest, root)
        check(report['inventory']['files'] == 2 and
              all(trial['exactRawTar'] for trial in report['trials']),
              'Self-test did not verify all levels')
        for level in LEVELS:
            first, second = root / 'one.gz', root / 'two.gz'
            recompress(raw, first, level)
            recompress(raw, second, level)
            check(file_info(first) == file_info(second), 'Nondeterministic gzip output')
            first.unlink()
            second.unlink()
        try:
            inventory(raw, names[::-1])
        except ValueError:
            pass
        else:
            raise ValueError('Reordered manifest accepted')
        truncated = root / 'truncated.tar.gz'
        truncated.write_bytes(archive.read_bytes()[:-5])
        try:
            unpack(truncated)
        except (EOFError, gzip.BadGzipFile):
            pass
        else:
            raise ValueError('Truncated gzip accepted')
    print('PASS synthetic study determinism, ordered inventory and gzip truncation checks')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--archive', type=Path)
    p.add_argument('--manifest', type=Path)
    p.add_argument('--self-test', action='store_true')
    p.add_argument('--scratch', required=True, type=Path,
                   help='Existing disposable build directory (about 600 MB free for current archive)')
    a = p.parse_args()
    check(a.scratch.is_dir(), 'Scratch must be an existing build directory')
    if a.self_test:
        check(a.archive is None and a.manifest is None, 'Self-test needs no AOT input')
        self_test(a.scratch)
        return
    check(a.archive is not None and a.manifest is not None and a.archive.is_file() and a.manifest.is_file(),
          'Missing existing AOT input')
    print(json.dumps(run(a.archive, a.manifest, a.scratch), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
