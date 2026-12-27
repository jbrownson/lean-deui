#!/usr/bin/env python3
import functools,http.server,json,pathlib,sys,threading,time
from playwright.sync_api import sync_playwright
out=pathlib.Path(sys.argv[1]).resolve()
res=int(sys.argv[2]);repeats=int(sys.argv[3])
class Server(http.server.ThreadingHTTPServer):
    daemon_threads=True
server=Server(("127.0.0.1",0),functools.partial(http.server.SimpleHTTPRequestHandler,directory=str(out/"web")))
threading.Thread(target=server.serve_forever,daemon=True).start()
try:
  with sync_playwright() as p:
    browser=p.chromium.launch()
    try:
      meta={"browser":browser.version,"resolution":res,"repeats":repeats}
      page=browser.new_page()
      page.on("console",lambda msg:print("browser:",msg.type,msg.text,flush=True))
      page.on("pageerror",lambda exc:print("page error:",exc,flush=True))
      t=time.monotonic()
      page.goto(f"http://127.0.0.1:{server.server_port}/browser.html")
      page.wait_for_function("typeof window.runStudy === 'function'")
      result=page.evaluate("([r,n]) => window.runStudy(r,n)",[res,repeats])
      meta["wallMs"]=(time.monotonic()-t)*1000
      if result.get("ok"):(out/"browser.tsv").write_text(result.pop("report"))
      meta.update(result)
      (out/"browser-meta.json").write_text(json.dumps(meta,indent=2))
      if not result.get("ok"):raise RuntimeError(result)
      print(json.dumps(meta,indent=2))
    finally:browser.close()
finally:server.shutdown();server.server_close()
