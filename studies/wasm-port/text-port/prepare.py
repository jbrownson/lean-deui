from pathlib import Path
import re
root=Path(__file__).resolve().parent
s=(root/'text.c').read_text()
a=s.index('#ifdef __APPLE__');b=s.index('// HarfBuzz, by dlopen',a)
fonts=[]
font_files=[('sans','NotoSans-Regular.ttf'),('mono','NotoSansMono-Regular.ttf')]
if 'DEUI_FONT_STRONG' in s: font_files.append(('strong','NotoSans-SemiBold.ttf'))
for label,file in font_files:
 source=(root.parent/'project'/'assets'/file).read_bytes()
 data=',\n'.join(','.join(str(x) for x in source[i:i+32]) for i in range(0,len(source),32))
 fonts.append(f'const unsigned char deui_font_{label}[] = {{\n{data}\n}};\n')
(root/'embedded-fonts.h').write_text('\n'.join(fonts))
s=s[:a]+'#include "embedded-fonts.h"\n\n'+s[b:]
# Replace the complete dynamic loader, including the platform branches.
# Starting at the Linux dlopen line leaves Darwin's #ifdef/#else unclosed.
start=s.index('static void dt_ready(void)')
linux=s.index('  void* lib = dlopen("libharfbuzz.so.0"',start)
platform=s.rfind('#ifdef __APPLE__',start,linux)
a=platform if platform!=-1 else linux
b=s.index('  const char* data[',linux)
syms=re.findall(r'static __typeof__\((hb_[A-Za-z0-9_]+)\)\* dt_\w+;',s)
assert len(syms)==20,len(syms)
s=s[:a]+''.join(f'  dt_{x} = {x};\n' for x in syms)+s[b:]
n=len(font_files)
old=', '.join('deui_font_'+label for label,_ in font_files)
new=', '.join('(const char*)deui_font_'+label for label,_ in font_files)
s=s.replace(f'const char* data[{n}] = {{ {old} }};',f'const char* data[{n}] = {{ {new} }};')
for label,_ in font_files:
 s=s.replace(f'(size_t)(deui_font_{label}_end - deui_font_{label})', f'sizeof(deui_font_{label})')
a=s.index('#ifdef __APPLE__',s.index('static void dt_icu_ready(void)'));b=s.index('  dt_icu = true;',a)
syms=re.findall(r'static __typeof__\(((?:utext|ubrk)_[A-Za-z0-9_]+)\)\* dt_\w+;',s);assert len(syms)==7,len(syms)
s=s[:a]+''.join(f'  dt_{x} = {x};\n' for x in syms)+s[b:]
s=s.replace('#include <dlfcn.h>\n','')
assert not re.search(r'\b(?:dlopen|dlsym)\s*\(',s), 'dynamic loader remained in static adapter'
(root/'text-static.c').write_text(s)
