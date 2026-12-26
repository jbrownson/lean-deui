from pathlib import Path
import re
root=Path(__file__).resolve().parent
s=(root/'text.c').read_text()
a=s.index('#ifdef __APPLE__');b=s.index('// HarfBuzz, by dlopen',a)
fonts=[]
for label,file in [('sans','NotoSans-Regular.ttf'),('mono','NotoSansMono-Regular.ttf')]:
 source=(root.parent/'project'/'assets'/file).read_bytes()
 data=',\n'.join(','.join(str(x) for x in source[i:i+32]) for i in range(0,len(source),32))
 fonts.append(f'const unsigned char deui_font_{label}[] = {{\n{data}\n}};\n')
(root/'embedded-fonts.h').write_text('\n'.join(fonts))
s=s[:a]+'#include "embedded-fonts.h"\n\n'+s[b:]
a=s.index('  void* lib = dlopen("libharfbuzz.so.0"');b=s.index('  const char* data[2]',a)
syms=re.findall(r'static __typeof__\((hb_[A-Za-z0-9_]+)\)\* dt_\w+;',s)
assert len(syms)==20,len(syms)
s=s[:a]+''.join(f'  dt_{x} = {x};\n' for x in syms)+s[b:]
s=s.replace('const char* data[2] = { deui_font_sans, deui_font_mono };','const char* data[2] = { (const char*)deui_font_sans, (const char*)deui_font_mono };').replace('(size_t)(deui_font_sans_end - deui_font_sans)','sizeof(deui_font_sans)').replace('(size_t)(deui_font_mono_end - deui_font_mono)','sizeof(deui_font_mono)')
a=s.index('#ifdef __APPLE__',s.index('static void dt_icu_ready(void)'));b=s.index('  dt_icu = true;',a)
syms=re.findall(r'static __typeof__\(((?:utext|ubrk)_[A-Za-z0-9_]+)\)\* dt_\w+;',s);assert len(syms)==7,len(syms)
s=s[:a]+''.join(f'  dt_{x} = {x};\n' for x in syms)+s[b:]
s=s.replace('#include <dlfcn.h>\n','')
(root/'text-static.c').write_text(s)
