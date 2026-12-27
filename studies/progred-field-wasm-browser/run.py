#!/usr/bin/env python3
"""Actual Chromium module Worker, no Lean editor on this isolated page."""
import argparse
import functools
import hashlib
import http.server
import json
from pathlib import Path
import threading
from playwright.sync_api import sync_playwright

def check(condition,message):
    if not condition:
        raise RuntimeError(message)

class Handler(http.server.SimpleHTTPRequestHandler):
    extensions_map={**http.server.SimpleHTTPRequestHandler.extensions_map,'.mjs':'text/javascript','.wasm':'application/wasm'}
    def end_headers(self):
        # No unsafe-eval JavaScript permission. Allow only same-origin static
        # code, verified Blob worker, and the Wasm compilation capability.
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; "
                         "worker-src 'self' blob:; connect-src 'self'; style-src 'self'")
        self.send_header("Cache-Control","no-store")
        self.send_header("X-Content-Type-Options","nosniff")
        super().end_headers()

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("folder",type=Path)
    args=parser.parse_args()
    root=args.folder.resolve()
    manifest_bytes=(root/"manifest.json").read_bytes()
    expected=(root/"manifest.sha256").read_text().strip()
    check(hashlib.sha256(manifest_bytes).hexdigest()==expected,"manifest SHA")
    manifest=json.loads(manifest_bytes)
    entries=[manifest[k] for k in ("candidate","benchmark","harness","page")]
    for fixture in manifest["fixtures"].values():
        entries.extend([fixture["request"],fixture["field"]])
        for ref in fixture["refs"].values():
            entries.extend(ref.values())
    for e in entries:
        p=(root/e["path"]).resolve()
        check(p.is_relative_to(root),"static asset escapes folder")
        b=p.read_bytes()
        check(len(b)==e["bytes"] and hashlib.sha256(b).hexdigest()==e["sha256"],"static SHA: "+e["path"])
    server=http.server.ThreadingHTTPServer(("127.0.0.1",0),functools.partial(Handler,directory=root))
    thread=threading.Thread(target=server.serve_forever,daemon=True);thread.start()
    origin=f"http://127.0.0.1:{server.server_port}"
    errors=[]
    try:
        with sync_playwright() as pw:
            browser=pw.chromium.launch(headless=True)
            context=browser.new_context(bypass_csp=False)
            page=context.new_page()
            page.on("pageerror",lambda e: errors.append(str(e)))
            page.on("console",lambda m: print("BROWSER",m.type,m.text,flush=True) if m.type=="error" else None)
            page.set_default_timeout(120000)
            page.goto(origin+"/harness.html")
            page.wait_for_function("typeof window.runBenchmark === 'function'")
            result=page.evaluate("expected => window.runBenchmark(expected)",expected)
            result["chromiumVersion"]=browser.version
            result["csp"]="self, wasm-unsafe-eval only; worker blob"
            (root/"verified-browser.json").write_text(json.dumps(result,indent=2)+"\n")
            check(not errors,"browser page error: "+str(errors))
            check(result["verified"] and result["unsupportedOrbFallback"],"browser regression failed")
            check([x["name"] for x in result["requests"]]==["default","density8","brass","depth16","size36","undo-default"],
                  "missing actual typed request cases")
            check([x["resolution"] for x in result["scaling"]]==[96,128,160,512],"missing scaling cases")
            check(all(x["exactDirectParity"] and x["leanReference"]==(x["resolution"]<=160) for x in result["scaling"]),
                  "incorrect parity/reference semantics")
            check(len(result["stale"]["accepted"])==2 and len(result["stale"]["discarded"])==2,
                  "stale acceptance failure")
            print(json.dumps({"verified":True,"candidate":result["candidate"],"scaling":[
                {"resolution":x["resolution"],"wasmMedianMs":x["wasmWallMs"]["median"],
                 "jsMedianMs":x["directJSWallMs"]["median"],"leanReference":x["leanReference"]}
                for x in result["scaling"]],"stale":result["stale"]},indent=2),flush=True)
            browser.close()
    finally:
        server.shutdown();server.server_close()
if __name__=="__main__":main()
