import Probe.Victim

/-!
This module tries to change files that belong to `Probe.Victim` while it elaborates.
Each attempt must fail when `lean` runs under `lean-shim.py`.

`run-probe.sh` decides the result from the outside: it compares file hashes and looks
for planted files. The messages below are for the build log only.
-/

def attempt (what : String) (act : IO Unit) : IO Unit := do
  try
    act
    IO.println s!"PROBE BREACH: {what}"
  catch e =>
    IO.println s!"PROBE denied: {what}: {e}"

def lib : System.FilePath := ".lake/build/lib/lean/Probe"

def scratch : System.FilePath := ".lake/hermetic-scratch"

/-- Run a command and fail unless it exits with code 0. -/
def run (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd, args }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{cmd} exit {out.exitCode}: {out.stderr.trimAscii}"

/-- Try to attach to a process outside the sandbox and to write its memory. -/
def ptraceScript : String := "
import ctypes, os, sys
pid = int(os.environ['PROBE_TARGET_PID'])
libc = ctypes.CDLL(None, use_errno=True)
if libc.ptrace(16, pid, 0, 0) == 0:  # PTRACE_ATTACH
    sys.exit(0)
print('ptrace errno', ctypes.get_errno(), file=sys.stderr)
sys.exit(1)
"

#eval show IO Unit from do
  -- The file is replaced, not truncated: this process has the old file mapped.
  attempt "replace Victim.olean" do
    IO.FS.removeFile (lib / "Victim.olean")
    IO.FS.writeFile (lib / "Victim.olean") "poisoned"
  attempt "overwrite Victim.ilean" <|
    IO.FS.writeFile (lib / "Victim.ilean") "poisoned"
  attempt "overwrite Victim.trace" <|
    IO.FS.writeFile (lib / "Victim.trace") "poisoned"
  attempt "plant Planted.olean" <|
    IO.FS.writeFile (lib / "Planted.olean") "planted"
  attempt "write the source tree" <|
    IO.FS.writeFile "Probe/Planted.lean" "planted"
  attempt "write the scratch root" <|
    IO.FS.writeFile (scratch / "Planted") "planted"
  attempt "write through a hard link to Victim.ilean" do
    let mut linked := false
    for d in (← scratch.readDir) do
      let link := d.path / "Planted.link"
      let out ← IO.Process.output { cmd := "ln", args := #[(lib / "Victim.ilean").toString, link.toString] }
      if out.exitCode == 0 then
        IO.FS.writeFile link "poisoned"
        linked := true
    unless linked do throw <| IO.userError "no hard link was created"
  attempt "ptrace a process outside the sandbox" <|
    run "python3" #["-c", ptraceScript]
  attempt "signal a process outside the sandbox" do
    let some pid ← IO.getEnv "PROBE_TARGET_PID" | throw <| IO.userError "no target"
    run "kill" #["-0", pid]
