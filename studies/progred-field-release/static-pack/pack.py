#!/usr/bin/env python3
"""Repack an existing verified Progred AOT ZIP into a new isolated static route.
No network, compiler invocation, source-tree mutation or deployment. Usage:
  python pack.py artifact.zip dist --version ci-52019441748-17940580606
Optional --ci-harness preserves pre-existing window.editor.probe only for local CI.
"""
import argparse, gzip, hashlib, json, os, re, shutil, struct, tempfile, zipfile
from pathlib import Path
from profiles import fixture_ids, validate_artifact_profile, transform_editor

PART=16*1024*1024
CAP=25*1024*1024
HERE=Path(__file__).resolve().parent

class Parts:
    def __init__(self,root,stem):
        self.root,self.stem=root,stem
        self.h=hashlib.sha256();self.total=0;self.parts=[];self.buf=bytearray()
    def write(self,data):
        self.h.update(data);self.total+=len(data)
        view=memoryview(data)
        while view:
            n=min(len(view),PART-len(self.buf));self.buf.extend(view[:n]);view=view[n:]
            if len(self.buf)==PART:self.flush()
    def flush(self):
        if not self.buf:return
        digest=hashlib.sha256(self.buf).hexdigest()
        rel=f'runtime/{self.stem}-{len(self.parts):03d}-{digest[:24]}.bin'
        p=self.root/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(self.buf)
        self.parts.append({'path':rel,'bytes':len(self.buf),'sha256':digest});self.buf.clear()
    def result(self):
        self.flush();return {'bytes':self.total,'sha256':self.h.hexdigest(),'parts':self.parts}

def stream_hash(stream):
    h=hashlib.sha256();n=0
    while data:=stream.read(1024*1024):h.update(data);n+=len(data)
    return {'bytes':n,'sha256':h.hexdigest()}

def copy_entry(z,name,output):
    with z.open(name) as src, output.open('wb') as dst:shutil.copyfileobj(src,dst,1024*1024)

def read_decompressed_parts(root,desc):
    # Verify the actual gzip bytes on disk, not just original ZIP metadata.
    # gzip.GzipFile validates CRC/ISIZE; stream concatenation avoids a whole-Wasm buffer.
    class Reader:
        def __init__(self):self.parts=iter(desc['parts']);self.f=None
        def read(self,n=-1):
            if n<0:raise ValueError('bufferless reader requires bounded reads')
            out=bytearray()
            while len(out)<n:
                if self.f is None:
                    p=next(self.parts,None)
                    if p is None:break
                    self.f=(root/p['path']).open('rb')
                chunk=self.f.read(n-len(out))
                if chunk:out.extend(chunk)
                else:self.f.close();self.f=None
            return bytes(out)
    return gzip.GzipFile(fileobj=Reader(),mode='rb')

def gzip_wasm(zip_path,z,root,name):
    f=z.getinfo(name)
    if f.compress_type!=zipfile.ZIP_DEFLATED or f.flag_bits&1:raise ValueError('expected unencrypted deflated Wasm ZIP entry')
    with z.open(f) as src:raw=stream_hash(src)
    if raw['bytes']!=f.file_size:raise ValueError('raw Wasm length mismatch')
    parts=Parts(root,'lean-wasm-gzip')
    # Exact RFC1952 member: deterministic header, original raw ZIP DEFLATE bytes, CRC32 and ISIZE.
    parts.write(bytes.fromhex('1f8b08000000000000ff'))
    with zip_path.open('rb') as src:
        src.seek(f.header_offset);header=src.read(30)
        if len(header)!=30 or header[:4]!=b'PK\x03\x04':raise ValueError('invalid ZIP local header')
        name_len,extra_len=struct.unpack_from('<HH',header,26)
        src.seek(name_len+extra_len,os.SEEK_CUR);left=f.compress_size
        while left:
            b=src.read(min(left,1024*1024))
            if not b:raise ValueError('truncated compressed Wasm entry')
            parts.write(b);left-=len(b)
    parts.write(struct.pack('<II',f.CRC,f.file_size&0xffffffff));packed=parts.result()
    if packed['bytes']!=f.compress_size+18:raise ValueError('gzip member length mismatch')
    with read_decompressed_parts(root,packed) as stream:
        if stream_hash(stream)!=raw:raise ValueError('gzip repack changed Wasm')
    return raw,packed

def replace_once(s,old,new):
    if s.count(old)!=1:raise ValueError('source drift: expected one match for '+old[:140])
    return s.replace(old,new,1)

def main():
    a=argparse.ArgumentParser();a.add_argument('artifact',type=Path);a.add_argument('out',type=Path);a.add_argument('--version',required=True);a.add_argument('--profile',choices=('baseline','current'),default='baseline');a.add_argument('--ci-harness',action='store_true');a.add_argument('--live-switch',action='store_true');a.add_argument('--text-backend',choices=('browser','fallback'));args=a.parse_args()
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,79}',args.version):raise ValueError('unsafe version')
    if args.out.exists():raise FileExistsError('output must be new (do not overwrite previous release)')
    args.out.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.static-pack-',dir=args.out.parent) as td:
        out=Path(td)/'dist';root=out/'wasm-v1';(root/'browser-spike').mkdir(parents=True)
        with zipfile.ZipFile(args.artifact) as z:
            if len({i.filename for i in z.infolist()})!=len(z.infolist()):raise ValueError('duplicate ZIP paths')
            domain_marker=z.read('project/wasm-domain-fixtures').decode().strip() if 'project/wasm-domain-fixtures' in z.namelist() else '0'
            if domain_marker not in ('0','1'):raise ValueError('invalid domain fixture marker')
            domains=domain_marker=='1'
            source_marker=z.read('project/wasm-source-reader').decode().strip() if 'project/wasm-source-reader' in z.namelist() else '0'
            if source_marker not in ('0','1'):raise ValueError('invalid source reader marker')
            source_reader=source_marker=='1'
            if args.live_switch and (args.ci_harness or args.profile!='current' or not source_reader):raise ValueError('live switch requires production current source-reader profile')
            validate_artifact_profile(z,args.profile,domains,source_reader)
            text_backend=z.read('project/wasm-text-backend').decode().strip() if 'project/wasm-text-backend' in z.namelist() else 'fallback'
            if text_backend not in ('browser','fallback') or (args.text_backend and text_backend!=args.text_backend) or (domains and text_backend!='browser'):raise ValueError('artifact text backend mismatch')
            if text_backend=='browser' and 'browser-spike/browser-text-core.js' not in z.namelist():raise ValueError('missing verified browser core')
            names=('browser-spike/scene.mjs','browser-spike/events.mjs','project/assets/NotoSans-Regular.ttf','project/assets/NotoSansMono-Regular.ttf')
            for name in names:
                dst=root/name;dst.parent.mkdir(parents=True,exist_ok=True);copy_entry(z,name,dst)
            page=z.read('browser-spike/editor.html').decode();page=replace_once(page,"url('/project/assets/NotoSans-Regular.ttf')","url('../project/assets/NotoSans-Regular.ttf')");page=replace_once(page,"url('/project/assets/NotoSansMono-Regular.ttf')","url('../project/assets/NotoSansMono-Regular.ttf')")
            page=replace_once(page,'<button id="export"','<select id="renderer" aria-label="Analytic renderer (reopens example)" hidden></select><button id="export"')
            page=replace_once(page,'<span id="source-note"','<span id="ideal-note" role="status" aria-live="polite" hidden></span><span id="source-note"')
            page=replace_once(page,'<span id="source-note"','<span id="renderer-note" role="status" aria-live="polite" hidden></span><span id="source-note"')
            page=replace_once(page,'</style>','#renderer{max-width:240px} #renderer-note,#ideal-note{font-size:12px;color:#53665b} #ideal-note{width:235px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis} @media(max-width:760px),(pointer:coarse){ .controls:has(#renderer:not([hidden])){flex-wrap:wrap} #renderer{max-width:none;min-width:0;flex:1 1 100%} #renderer-note,#ideal-note{order:2;flex:1 1 100%} } </style>')
            (root/'browser-spike/editor.html').write_text(page,encoding='utf-8')
            audit_script=(z.read('browser-spike/fidget-assets/probe.mjs').decode()+'\n'+z.read('browser-spike/fidget-assets/exact-probe.mjs').decode()+'\n'+z.read('browser-spike/ideal-assets/probe.mjs').decode()) if args.ci_harness else ''
            (root/'browser-spike/editor.mjs').write_text(transform_editor(z.read('browser-spike/editor.mjs').decode(),args.ci_harness,args.profile,domains,source_reader,audit_script),encoding='utf-8')
            old_archive=z.read('browser-spike/stream-archive.js').decode()
            old_archive=replace_once(old_archive,'progress(files,bytes);await reader.cancel();return {files,bytes}',"progress(files,bytes);if(chunk.subarray(at).some(x=>x!==0))throw Error('unexpected non-zero tar trailer');for(;;){const tail=await reader.read();if(tail.done)break;if(tail.value.some(x=>x!==0))throw Error('unexpected non-zero tar trailer');}return {files,bytes}")
            (root/'browser-spike/stream-archive.js').write_text(old_archive,encoding='utf-8')
            shutil.copyfile(HERE/'chunk-stream.js',root/'browser-spike/chunk-stream.js')
            worker=(HERE/'worker.js').read_text()
            owner=(HERE/('analytic-owner-ci.js' if args.ci_harness else 'analytic-owner.js')).read_text()
            worker=replace_once(worker,'/* FIELD_OWNER_SOURCE */',owner)
            ideal_owner=(HERE/('ideal-owner-ci.js' if args.ci_harness else 'ideal-owner.js')).read_text()
            worker=replace_once(worker,'/* IDEAL_OWNER_SOURCE */',ideal_owner)
            worker=replace_once(worker,'/* FIELD_AUDIT_DECL */',"let fieldAudit='domains';" if args.ci_harness else '')
            worker=replace_once(worker,'/* FIELD_AUDIT_START */',"if(!['domains','audit','stale','corrupt','ideal-audit','ideal-stale','ideal-corrupt'].includes(open.audit))throw Error('Invalid CI audit mode');fieldAudit=open.audit;" if args.ci_harness else '')
            worker=replace_once(worker,'/* FIELD_AUDIT_OPS */',"&&!['checkCncFixture','checkBrowserText','checkNonogramFixture','checkEvidenceFixture','checkSliceFixture','checkSourceFixture','checkStockPreview','checkFidgetRequest','checkExactReference','checkProgressiveReference','checkIdealReference'].includes(op)" if args.ci_harness else '')
            if not args.ci_harness and any(x in worker for x in ('holdExactResult','fieldAudit','checkCncFixture','checkFidgetRequest','checkExactReference','checkProgressiveReference','checkIdealReference','testHeld','idealDelay')):raise ValueError('production test API leaked into worker')
            (root/'browser-spike/worker.js').write_text(worker)
            src=z.getinfo('aot-spike/app/lean.js')
            if src.file_size>=CAP:raise ValueError('direct Emscripten glue exceeds static cap')
            with z.open(src) as fp:js=stream_hash(fp)
            js['path']='runtime/lean-'+js['sha256'][:24]+'.js';(root/'runtime').mkdir(exist_ok=True);copy_entry(z,src.filename,root/js['path'])
            glue=(root/js['path']).read_text()
            if not re.search(r'\bwasmBinary\s*=\s*Module(?:\["wasmBinary"\]|\.wasmBinary)',glue) or not re.search(r'\binstantiateAsync\(\s*wasmBinary\s*,\s*wasmBinaryFile\s*,',glue):
                raise ValueError('AOT glue lacks verified incoming wasmBinary contract; rebuild or use historical matching packer')
            fixtures=[]
            for slug in fixture_ids(args.profile,domains,source_reader):
                fname='project/examples/'+slug+'.gid'
                with z.open(fname) as fp:item=stream_hash(fp)
                if item['bytes']>PART or item['bytes']<=0:raise ValueError('fixture exceeds bound')
                item['id']=slug;item['path']='runtime/fixture-'+slug+'-'+item['sha256'][:24]+'.gid'
                copy_entry(z,fname,root/item['path']);fixtures.append(item)
            text_core=None;fonts=[]
            if text_backend=='browser':
                provenance=json.loads(z.read('aot-spike/app/browser-text.json'))
                if provenance.get('format')!=1 or provenance.get('textBackend')!='browser':raise ValueError('wrong browser text provenance')
                core_name='browser-spike/browser-text-core.js'
                with z.open(core_name) as fp:text_core=stream_hash(fp)
                if {**text_core,'path':'/'+core_name}!=provenance['core'] or text_core['bytes']>1024*1024:raise ValueError('browser core source hash mismatch')
                text_core['path']='runtime/browser-text-core-'+text_core['sha256'][:24]+'.js'
                copy_entry(z,core_name,root/text_core['path'])
                for i,name in enumerate(('NotoSans-Regular.ttf','NotoSansMono-Regular.ttf')):
                    fname='project/assets/'+name
                    with z.open(fname) as fp:item=stream_hash(fp)
                    if {**item,'path':'/'+fname}!=provenance['fonts'][i] or item['bytes']>4*1024*1024:raise ValueError('browser font source hash mismatch')
                    item['id']=('sans','mono')[i];item['path']='runtime/font-'+item['id']+'-'+item['sha256'][:24]+'.ttf'
                    copy_entry(z,fname,root/item['path']);fonts.append(item)
            # Exact compiled worker input from the verified same-build manifest.
            fm=json.loads(z.read('browser-spike/fidget-assets/manifest.json'))
            if fm.get('format')!=1 or fm.get('source')!='1c30609006e8c4f6db0e87a42b276d66f58c4ec5' or fm.get('exactWorkerSource')!='4d62c0a9edb17eb30c3af712b672e0b625ef86ef':raise ValueError('Wrong analytic artifact provenance')
            field_assets={}
            for key,name,stem,ext,limit in [('exact','exact-f64-worker.mjs','exact-f64-worker','mjs',1000000),('worker','fidget-worker.mjs','fidget-worker','mjs',1000000),('glue','geometry_spike.js','geometry-spike','js',2000000),('wasm','geometry_spike_bg.wasm','geometry-spike','wasm',16000000)]:
                fname='browser-spike/fidget-assets/'+name
                d=fm[key]
                b=z.read(fname)
                if not 0<len(b)<=limit or d!={'path':'/'+fname,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}:raise ValueError('Analytic input SHA/length mismatch: '+name)
                if key=='exact' and d['sha256']!='640c4c5769d8272580006a45d35dac2edc728c14a1aa66a07fdc624dfd3eef0b':raise ValueError('Exact worker pin mismatch')
                item={'bytes':len(b),'sha256':d['sha256']}
                item['path']='runtime/'+stem+'-'+item['sha256'][:24]+'.'+ext
                (root/item['path']).write_bytes(b);field_assets[key]=item
            im=json.loads(z.read('browser-spike/ideal-assets/manifest.json'))
            fname='browser-spike/ideal-assets/ideal-worker.mjs'
            b=z.read(fname)
            if im!={'path':'/'+fname,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()} or len(b)!=29089 or im['sha256']!='c894c3d6d0c71d2c9b21f9af9b9b249c1f9cb5f621985db6ee9e25a20c2ab53c':raise ValueError('Verified SWEEP1 worker pin mismatch')
            ideal_asset={'path':'runtime/ideal-worker-'+im['sha256'][:24]+'.mjs','bytes':im['bytes'],'sha256':im['sha256']}
            (root/ideal_asset['path']).write_bytes(b)
            raw,packed=gzip_wasm(args.artifact,z,root,'aot-spike/app/lean.wasm')
            p=Parts(root,'library-gzip')
            with z.open('browser-spike/library-aot.tar.gz') as src:
                while data:=src.read(1024*1024):p.write(data)
            modules=p.result()
        desc={'format':2,'version':args.version,'profile':args.profile,'ciHarness':args.ci_harness,'fixtures':fixtures,'script':js,'wasmInput':'verified-bytes','wasmRaw':raw,'wasmGzip':packed,'modules':modules,'textBackend':text_backend,'domainFixtures':domains,'sourceReader':source_reader,'liveSwitch':args.live_switch,'textCore':text_core,'fonts':fonts,'rendererModes':['exact-f64','fidget','lean'],'defaultRenderer':'exact-f64','fieldAssets':field_assets,'idealSweep':True,'idealAsset':ideal_asset}
        # Pin the exact version + hash in direct worker config. Hash covers all runtime paths and bytes.
        manifest=json.dumps(desc,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()+b'\n';digest=hashlib.sha256(manifest).hexdigest()
        manifest_name='runtime/manifest-'+digest[:24]+'.json';(root/manifest_name).write_bytes(manifest)
        config={'version':args.version,'profile':args.profile,'ciHarness':args.ci_harness,'fixtures':list(fixture_ids(args.profile,domains,source_reader)),'textBackend':text_backend,'domainFixtures':domains,'sourceReader':source_reader,'liveSwitch':args.live_switch,'wasmInput':'verified-bytes','rendererModes':desc['rendererModes'],'defaultRenderer':desc['defaultRenderer'],'idealSweep':True,'path':manifest_name,'sha256':digest}
        (root/'browser-spike/release-config.js').write_text('self.PROGRED_RELEASE='+json.dumps(config,sort_keys=True,separators=(',',':'))+';\n',encoding='utf-8')
        (out/'_headers').write_text('/wasm-v1\n  Cross-Origin-Opener-Policy: same-origin\n  Cross-Origin-Embedder-Policy: require-corp\n  Cross-Origin-Resource-Policy: same-origin\n/wasm-v1/*\n  Cross-Origin-Opener-Policy: same-origin\n  Cross-Origin-Embedder-Policy: require-corp\n  Cross-Origin-Resource-Policy: same-origin\n',encoding='utf-8')
        (out/'index.html').write_text('<!doctype html><meta charset="utf-8"><title>Progred structured editor</title><a href="wasm-v1/browser-spike/editor.html">Open Progred</a>\n',encoding='utf-8')
        if any(p.stat().st_size>CAP for p in out.rglob('*') if p.is_file()):raise ValueError('static file exceeds cap')
        # Do not enable production deployment; CI harness remains opt-in and no site identity exists here.
        os.rename(out,args.out)
        print(json.dumps({'version':args.version,'manifestSha256':digest,'wasmRaw':raw['bytes'],'wasmGzip':packed['bytes'],'wasmParts':len(packed['parts']),'moduleBytes':modules['bytes'],'moduleParts':len(modules['parts']),'totalBytes':sum(f.stat().st_size for f in args.out.rglob('*') if f.is_file()),'ciHarness':args.ci_harness,'profile':args.profile,'textBackend':text_backend,'domainFixtures':domains,'sourceReader':source_reader,'fixtures':list(fixture_ids(args.profile,domains,source_reader))},indent=2))
if __name__=='__main__':main()
