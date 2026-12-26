import Deui.Screen

open Deui

def fixture : Raster :=
  (Raster.make? 2 2 (ByteArray.mk #[255,0,0,255, 0,255,0,255, 0,0,255,255, 255,0,0,0])).getD default

def pixel (x y : Int) : Point := ⟨.ofDevice x, .ofDevice y⟩

def testShape : Shape := .raster (pixel 20 30) (.ofDevice 240) (.ofDevice 160) fixture

#guard (Raster.make? 1 1 (ByteArray.mk #[1,2,3])).isNone
#guard (Raster.make? 4097 0 ByteArray.empty).isNone
#guard fixture.rgba.size == 16
#guard Shape.moved (pixel 10 5) testShape == .raster (pixel 30 35) (.ofDevice 240) (.ofDevice 160) fixture

unsafe def main : IO Unit := do
  let screen ← Screen.Window.open "Raster spike" 340 260
  screen.setScene (.group (pixel 0 0) [.shape testShape])
  screen.draw 0xffffff
  IO.println "READY"
  (← IO.getStdout).flush
  IO.sleep 1000
  screen.edit [.update 0 (.translate (pixel 40 20))]
  screen.draw 0xffffff
  IO.println "MOVED"
  (← IO.getStdout).flush
  IO.sleep 2500
  screen.close
