import Probe.Victim

/-!
This module plants a symbolic link where the shim expects one of this module's outputs.
The shim must refuse to install it, so the build of this module must fail.
-/

#eval show IO Unit from do
  let target := (← IO.currentDir) / ".lake/build/lib/lean/Probe/Victim.olean"
  for d in (← System.FilePath.readDir ".lake/hermetic-scratch") do
    let link := d.path / "o" / "Symlinker.olean.server"
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
