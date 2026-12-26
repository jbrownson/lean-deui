import re,sys
from pathlib import Path
allowed={'lean_uv_tcp_cancel_recv','lean_uv_tcp_try_accept','lean_uv_tcp_wait_readable','lean_uv_udp_cancel_recv','lean_uv_udp_wait_readable'}
found=set(re.findall(r'undefined symbol:\s*(\S+)',Path(sys.argv[1]).read_text()))
print('reported undefined:',sorted(found))
unexpected=found-allowed
if unexpected:
    print('UNEXPECTED unresolved symbols:',sorted(unexpected),file=sys.stderr);raise SystemExit(1)
print('PASS: no unexpected unresolved symbols; excluded libuv networking is unsupported.')
