from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from pathlib import Path
import os
os.chdir(Path(__file__).resolve().parent.parent)
class Handler(SimpleHTTPRequestHandler):
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        super().end_headers()
server=ThreadingHTTPServer(('127.0.0.1',8000),Handler)
profile=Path('project/wasm-profile')
forward=profile.is_file() and profile.read_text().strip()=='current'
text=Path('project/wasm-text-backend')
browser=text.is_file() and text.read_text().strip()=='browser'
domains=Path('project/wasm-domain-fixtures')
domain=domains.is_file() and domains.read_text().strip()=='1'
source=Path('project/wasm-source-reader')
reader=source.is_file() and source.read_text().strip()=='1'
print('Open http://127.0.0.1:8000/browser-spike/editor.html?aot=1'+('&forward=1' if forward else '')+('&text=browser' if browser else '')+('&domains=1' if domain else '')+('&sourceReader=1' if reader else ''))
server.serve_forever()
