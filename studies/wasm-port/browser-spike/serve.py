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
print('Open http://127.0.0.1:8000/browser-spike/editor.html?aot=1'+('&forward=1' if forward else '')+('&text=browser' if browser else ''))
server.serve_forever()
