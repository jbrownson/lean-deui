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
print('Open http://127.0.0.1:8000/browser-spike/editor.html?aot=1'+('&forward=1' if forward else ''))
server.serve_forever()
