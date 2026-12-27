#!/usr/bin/env python3
"""Measure the actual GidText structure. Categories are disjoint byte spans;
indentation, aliases and positional keys overlap those categories. Optional
left-trim transport keeps every non-indentation byte and every newline.
Use the native CompactProbe to verify graph/complete Syntax equality."""
from collections import Counter
import gzip
import json
from pathlib import Path
import re
import sys


def measure(path, source, compact=None):
    raw = path.read_bytes()
    groups, indentation, counts = Counter(), Counter(), Counter()
    section = cell = None
    ast_indent = None
    for line in raw.splitlines(keepends=True):
        indent = len(line)-len(line.lstrip(b" "))
        counts["indentationBytes"] += indent
        counts["newlineBytes"] += int(line.endswith(b"\n"))
        if line.startswith(b'  "binders": {'):
            section = "binders"
        elif line.startswith(b'  "cells": {'):
            section = "cells"
            cell = None
        elif line.startswith(b'  "root": {'):
            section = "root"
            cell = None
        if section == "cells":
            if re.match(rb"^    [^ ].*: \{\s*$", line):
                cell = "anchorGuards" if line.lstrip().startswith(b"Source_anchor_") else "otherCells"
                counts["anchorDefinitions" if cell == "anchorGuards" else "otherCellDefinitions"] += 1
            if line.strip() == b"compiler_syntax: {":
                ast_indent = indent
                counts["compilerSections"] += 1
            if ast_indent is not None:
                cat = "compilerAST"
            elif cell == "anchorGuards":
                cat = "anchorGuards"
            elif b"compiler_structure_guard:" in line:
                cat = "commandSeals"
            else:
                cat = "sourceProjectionAndOtherCells"
            if line.lstrip().startswith(b"exact_spelling:"):
                counts["sourceSpellingLines"] += 1
                counts["sourceSpellingLineBytes"] += len(line)
            if ast_indent is not None and indent == ast_indent and line.strip() == b"},":
                ast_indent = None
        else:
            cat = section or "envelope"
        groups[cat] += len(line)
        indentation[cat] += indent
    assert sum(groups.values()) == len(raw)
    alias = re.findall(rb"Source_anchor_[0-9a-f]{16,32}",raw)
    positions = re.findall(rb"0x[0-9a-f]+:",raw)
    packed = gzip.compress(raw, compresslevel=6, mtime=0)
    assert gzip.decompress(packed) == raw
    trimmed = b"".join(line.lstrip(b" ") for line in raw.splitlines(keepends=True))
    assert len(trimmed) == len(raw)-counts["indentationBytes"]
    compact_packed = gzip.compress(trimmed,compresslevel=6,mtime=0)
    assert gzip.decompress(compact_packed) == trimmed
    if compact:
        with compact.open("xb") as f:
            f.write(trimmed)
    return {"module":path.name, "sourceBytes":source.stat().st_size, "gidBytes":len(raw),
        "groups":groups,"indentationByGroup":indentation,"counts":counts,
        "anchorAliasOccurrences":len(alias),"anchorAliasBytes":sum(map(len,alias)),
        "positionOccurrences":len(positions),"positionBytes":sum(map(len,positions)),
        "gzip6Bytes":len(packed),"leftTrimBytes":len(trimmed),"leftTrimGzip6Bytes":len(compact_packed)}


if __name__ == "__main__":
    if len(sys.argv) not in (3,4):
        raise SystemExit("Usage: Measure.py MODULE.lean.gid ORIGINAL.lean [COMPACT.gid]")
    print(json.dumps(measure(Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]) if len(sys.argv)==4 else None),indent=2))
