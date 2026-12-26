#!/usr/bin/env python3
from pathlib import Path
from fontTools.ttLib import TTFont
p=Path(__file__).resolve().parent.parent/'project';fonts=[TTFont(p/'assets'/f'NotoSans{suffix}-Regular.ttf') for suffix in ('','Mono')]
def adv(fidx,code):
 for i in [fidx,1-fidx]:
  f=fonts[i]; glyph=f.getBestCmap().get(code)
  if glyph is not None:return f['hmtx'].metrics[glyph][0]
 return fonts[fidx]['hmtx'].metrics['.notdef'][0]
ascii=[', '.join(str(adv(i,c)) for c in range(32,256)) for i in range(2)]
syms=sorted(set(map(ord,'←→↑↓↔↦⇒⇐⇔∀∃λπσ·×÷±≈≠≤≥∞∈∉∪∩⊂⊆∅⊤⊥⟨⟩⌊⌋⌈⌉∘√⋆✓…—–•◦□■▸▾⊞⊟≔⟶⟵⟷')))
assert all(f['head'].unitsPerEm==1000 and f['hhea'].ascent==1069 and f['hhea'].descent==-293 for f in fonts)
t=f'''/-! Experimental WASM-only text backend: unshaped pinned Noto glyph metrics.
No kerning, ligatures, bidi or ICU parity. Never substitute into desktop. -/
namespace Deui
namespace WasmText
private def advancesSans : Array Nat := #[{ascii[0]}]
private def advancesMono : Array Nat := #[{ascii[1]}]
private def symbols (font : UInt8) (code : Nat) : Nat :=
  match code with
'''+''.join(f'  | {c} => if font == 1 then {adv(1,c)} else {adv(0,c)}\n' for c in syms)+f'''  | _ => if font == 1 then {adv(1,0x10FFFF)} else {adv(0,0x10FFFF)}
private def advance (font : UInt8) (c : Char) : Nat :=
  let n := c.toNat
  if 32 ≤ n && n < 256 then
    (if font == 1 then advancesMono else advancesSans).getD (n-32) 600
  else if (768 ≤ n && n < 880) || n == 8205 || (65024 ≤ n && n < 65040) then 0
  else if n < 32 then 0 else symbols font n

def width (font : UInt8) (size : UInt32) (text : @& String) : UInt32 :=
  ((text.toList.foldl (fun sum c => sum + advance font c) 0 * size.toNat + 500) / 1000).toUInt32
def height (_font : UInt8) (size : UInt32) : UInt32 := ((1362*size.toNat + 999)/1000).toUInt32
def rise (_font : UInt8) (size : UInt32) : UInt32 := ((1069*size.toNat + 999)/1000).toUInt32
def carets (font : UInt8) (size : UInt32) (text : @& String) : Array Nat := Id.run do
  let mut out := #[0]
  let mut units := 0
  for c in text.toList do
    units := units + advance font c
    out := out.push ((units * size.toNat + 500) / 1000)
  return out
private def wordChar (c : Char) : Bool := c.isAlphanum || c == '_' || (c.toNat ≥ 128 && !c.isWhitespace)
def breaks (kind : UInt8) (text : @& String) : Array Nat := Id.run do
  if kind == 0 then return (List.range (text.length+1)).toArray
  let mut out : Array Nat := if kind == 2 then #[0] else #[]
  let mut wasWord := false
  let mut i := 0
  for c in text.toList do
    let word := wordChar c
    if kind == 1 && wasWord != word then out := out.push i
    if kind == 2 && c.isWhitespace then out := out.push (i+1)
    wasWord := word
    i := i + 1
  if kind == 1 && wasWord then out := out.push i
  if kind == 2 && out.back? != some i then out := out.push i
  return out
end WasmText
end Deui
'''
(p/'Deui/WasmText.lean').write_text(t)
for file,reps in [('Font',[('deui_text_width','width'),('deui_text_height','height'),('deui_text_carets','carets')]),('Pixels',[('deui_text_rise','rise')]),('Breaks',[('deui_text_breaks','breaks')])]:
 s='import Deui.WasmText\n'+(p.parent/'legacy-text-original'/f'{file}.lean').read_text()
 for extern,name in reps:s=s.replace(f'@[extern "{extern}"]',f'@[implemented_by Deui.WasmText.{name}]')
 (p/'Deui'/f'{file}.lean').write_text(s)
