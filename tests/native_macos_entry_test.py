"""Check the actual ARM64 Mach-O LC_MAIN address, not compiler flags."""
import struct
import sys
from pathlib import Path

binary = Path(sys.argv[1])
symbol_name = sys.argv[2] if len(sys.argv) > 2 else "_deui_macos_main"
data = binary.read_bytes()
magic, cpu, _, _, commands, _, _, _ = struct.unpack_from("<8I", data)
assert magic == 0xFEEDFACF and cpu == 0x0100000C, "Expected thin ARM64 Mach-O"
offset = 32
entry = text_vmaddr = text_fileoff = symtab = None
for _ in range(commands):
    command, size = struct.unpack_from("<II", data, offset)
    if command == 0x80000028:  # LC_MAIN
        entry, _ = struct.unpack_from("<QQ", data, offset + 8)
    elif command == 0x19:  # LC_SEGMENT_64
        name, vmaddr, _, fileoff = struct.unpack_from("<16sQQQ", data, offset + 8)
        if name.rstrip(b"\0") == b"__TEXT":
            text_vmaddr, text_fileoff = vmaddr, fileoff
    elif command == 0x2:  # LC_SYMTAB
        symtab = struct.unpack_from("<4I", data, offset + 8)
    offset += size
assert None not in (entry, text_vmaddr, text_fileoff, symtab), (
    "Missing LC_MAIN, __TEXT, or symbol table")
symoff, nsyms, stroff, _ = symtab
shim = []
for i in range(nsyms):
    strx, _, _, _, address = struct.unpack_from("<IBBHQ", data, symoff + i * 16)
    start = stroff + strx
    if data[start:data.index(b"\0", start)] == symbol_name.encode():
        shim.append(address)
assert shim == [text_vmaddr + entry - text_fileoff], (
    f"LC_MAIN does not select native shim: entry={entry}, symbols={shim}")
print(f"ARM64 LC_MAIN selects {symbol_name} at {shim[0]:#x}")
