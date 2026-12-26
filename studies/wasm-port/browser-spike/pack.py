from pathlib import Path
import sys,json,tarfile,gzip,hashlib,time
p=Path(__file__).resolve().parent;root=p.parent/'toolchain-wasm/lib/lean'
kind=sys.argv[1] if len(sys.argv)>1 else 'editor';names=json.loads((p/f'manifest-{kind}.json').read_text());out=p/f'library-{kind}.tar.gz';size=0;start=time.monotonic()
with out.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,compresslevel=1,mtime=0) as g,tarfile.open(fileobj=g,mode='w|',format=tarfile.USTAR_FORMAT) as t:
 for n in names:
  src=root/n;info=tarfile.TarInfo(n);info.size=src.stat().st_size;info.mode=0o644;size+=info.size
  with src.open('rb') as i:t.addfile(info,i)
with out.open('rb') as f:sha=hashlib.file_digest(f,'sha256').hexdigest()
print(dict(files=len(names),uncompressed=size,compressed=out.stat().st_size,seconds=time.monotonic()-start,sha256=sha))
