/-
Copyright (c) 2023 Arthur Paulino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Paulino, Jon Eugster
-/
module

public import Cache.Lean
public import Lake.Load.Toml

import Batteries.Tactic.OpenPrivate

set_option doc.verso true
set_option doc.verso.suggestions false

public section

variable {α : Type}

open Lean
namespace Cache.IO

open System (FilePath)

/-- Target directory for build files -/
def LIBDIR : FilePath :=
  ".lake" / "build" / "lib" / "lean"

/-- Target directory for IR files -/
def IRDIR : FilePath :=
  ".lake" / "build" / "ir"

/-- Determine if `mod` is part of Lean core, whose modules import only other core modules. -/
def isInLeanCore (mod : Name) : Bool :=
  #[`Init, `Lean, `Std, `Lake].contains mod.getRoot

/-- Determine if the package `mod` is part of the mathlib cache.

TODO: write a better predicate. -/
def isPartOfMathlibCache (mod : Name) : Bool := #[
  `Mathlib,
  `Batteries,
  `BatteriesRecycling,
  `Aesop,
  `Cli,
  `ImportGraph,
  `LeanSearchClient,
  `Plausible,
  `Qq,
  `ProofWidgets,
  `Archive,
  `Counterexamples,
  `Wanted,
  `MathlibTest,
  -- Allow PRs to upload oleans for Reap for testing.
  `Requests,
  `OpenAIClient,
  `Reap,
  -- Allow PRs to upload oleans for Canonical for testing.
  `Canonical,
  -- Allow PRs to upload oleans for LeanHammer for testing.
  `Duper,
  `Auto,
  `PremiseSelection,
  `Hammer].contains mod.getRoot

/-- Target directory for caching -/
initialize CACHEDIR : FilePath ← do
  match ← IO.getEnv "MATHLIB_CACHE_DIR" with
  | some path => return path
  | none =>
    match ← IO.getEnv "XDG_CACHE_HOME" with
    | some path => return path / "mathlib"
    | none =>
      let home ← if System.Platform.isWindows then
        let drive ← IO.getEnv "HOMEDRIVE"
        let path ← IO.getEnv "HOMEPATH"
        pure <| return (← drive) ++ (← path)
      else IO.getEnv "HOME"
      match home with
      | some path => return path / ".cache" / "mathlib"
      | none => pure ⟨".cache"⟩

/--
A tag unique to this `cache` process, mixed into the names of every temporary file it writes into
`CACHEDIR`.

`CACHEDIR` is shared by design: it defaults to one directory per user
(`~/.cache/mathlib`), so every checkout, worktree, and CI job on a machine pools its
downloads there. Two `cache` runs can therefore be in flight in it at once, and until
they were tagged they wrote each other's files — one run's `curl.cfg` overwritten by the
other's before curl read it (so it fetched the wrong list, then reported the files it was
actually asked for as missing and rebuilt them), and, worse, two curls writing one
`<hash>.ltar.part` and renaming the interleaved result into place, leaving a corrupt
`.ltar` that every later run would find, trust, and fail to decompress.
-/
initialize PROCTAG : String ← toString <$> IO.Process.getPID

/-- The curl configuration file this process writes under `dir`; see `PROCTAG`. -/
def curlConfigIn (dir : FilePath) : FilePath :=
  dir / s!"curl-{PROCTAG}.cfg"

/-- This process's curl configuration file in the local cache directory (`curlConfigIn`). -/
def CURLCFG :=
  curlConfigIn IO.CACHEDIR

/--
Suffix for a download still in flight, before it is renamed to `<hash>.ltar`. One per process; see
`PROCTAG`.
-/
def PARTSUFFIX :=
  s!".{PROCTAG}.part"

/-- curl version at [static-curl](https://github.com/leanprover-community/static-curl) -/
def CURLVERSION :=
  "8.23.0"

def CURLBIN :=
  -- The file name carries the version, so a bump triggers a fresh download.
  IO.CACHEDIR / s!"curl-{CURLVERSION}"

def EXE := if System.Platform.isWindows then ".exe" else ""

/-- The platform's null device, for discarding a command's output: `NUL` on
Windows, `/dev/null` elsewhere. -/
def nullDevice : String := if System.Platform.isWindows then "NUL" else "/dev/null"

def LAKEPACKAGESDIR : FilePath :=
  ".lake" / "packages"

/-- The curl binary to run: the system curl for uploads; for downloads, the cached
static binary when it exists. -/
def getCurl (upload := false) : BaseIO String := do
  return if !upload && (← CURLBIN.pathExists) then CURLBIN.toString else "curl"

/-- Path to the `leantar` binary bundled with the Lean toolchain.
    This has been bundled since `nightly-2026-03-09` (lean4#12822). -/
private initialize leantarSysrootBin : String ← do
  let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
  if out.exitCode == 0 then
    let path : FilePath := out.stdout.trimAscii.toString / "bin" / s!"leantar{EXE}"
    if ← path.pathExists then return path.toString
  throw <| IO.userError "leantar not found in Lean sysroot. This toolchain may predate nightly-2026-03-09."

def getLeanTar : BaseIO String := return leantarSysrootBin

/-- Spawn a `leantar` process for decompression, writing the given JSON config to its stdin.
    Returns the process exit code. -/
def spawnLeanTarDecompress (config : Array Lean.Json) (force : Bool) : IO UInt32 := do
  let args := (if force then #["-f"] else #[]) ++ #["-x", "--delete-corrupted", "-j", "-"]
  let child ← IO.Process.spawn { cmd := ← getLeanTar, args, stdin := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr <| Lean.Json.compress <| .arr config
  child.wait

/-- Bump this number to invalidate the cache, in case the existing hashing inputs are insufficient.
It is not a global counter, and can be reset to 0 as long as the lean githash or lake manifest has
changed since the last time this counter was touched.

NOTE: making changes to the generated `.ltar` files invalidates them while it _does not_ change
the file hash! This means any such change needs to be accompanied by a change
to the root hash affecting _all_ files
(e.g. any modification to lakefile, lean-toolchain or manifest). -/
def rootHashGeneration : UInt64 := 5

/--
`CacheM` stores the following information:
* the source directory where `Mathlib.lean` lies
* the Lean search path. This contains
  paths to the source directory of each imported package, i.e. where the `.lean` files
  can be found.
  (Note: in a standard setup these might also be the paths where the corresponding `.lake`
  folders are located. However, `lake` has multiple options to customise these paths, like
  setting `srcDir` in a `lean_lib`. See `mkBuildPaths` below which currently assumes
  that no such options are set in any mathlib dependency)
-/
structure CacheM.Context where
  /-- source directory for mathlib files -/
  mathlibDepPath : FilePath
  /-- the Lean source search path -/
  srcSearchPath : SearchPath

@[inherit_doc CacheM.Context]
abbrev CacheM := ReaderT CacheM.Context IO

/-- Whether this is running on Mathlib repo or not -/
def isMathlibRoot : BaseIO Bool :=
  FilePath.mk "Mathlib" |>.pathExists

section

/-- Find path to `Mathlib` source directory -/
private def CacheM.mathlibDepPath (sp : SearchPath) : IO FilePath := do
  let mathlibSourceFile ← sp.findLeanSource `Mathlib
  let some mathlibSource ← pure mathlibSourceFile.parent
    | throw <| IO.userError s!"Mathlib not found in dependencies"
  return mathlibSource

def _root_.Lean.SearchPath.relativize (sp : SearchPath) : IO SearchPath := do
  let pwd ← IO.FS.realPath "."
  let pwd' := pwd.toString ++ System.FilePath.pathSeparator.toString
  return sp.map fun x => ⟨if x = pwd then "." else x.toString.dropPrefix pwd' |>.copy⟩

private def CacheM.getContext : IO CacheM.Context := do
  let sp ← (← getSrcSearchPath).relativize
  let mathlibSource ← CacheM.mathlibDepPath sp
  return {
    mathlibDepPath := mathlibSource,
    srcSearchPath := sp}

/-- Run a `CacheM` in `IO` by loading the context from `LEAN_SRC_PATH`. -/
def CacheM.run (f : CacheM α) : IO α := do ReaderT.run f (← getContext)

end

/--
`mod` is assumed to be the module name like `Mathlib.Init`.

Find the source directory for `mod`.
This corresponds to the folder where the `.lean` files are located, i.e. for `Mathlib.Init`,
the file should be located at `(← getSrcDir _) / "Mathlib" / "Init.lean`.

Usually it is either `.` or something like `./.lake/packages/mathlib/`
-/
def getSrcDir (sp : SearchPath) (mod : Name) : IO FilePath := do

  let some srcDir ← sp.findWithExtBase "lean" mod |
    throw <| IO.userError s!"Unknown package directory for {mod}\nsearch paths: {sp}"

  return srcDir

/-- Run curl and pass each stdout line to `processLine`. Return the final state,
curl's exit code, and its stderr. -/
partial def runCurlStreaming (args : Array String) (init : α)
    (processLine : α → String → IO α) (upload := false) : IO (α × UInt32 × String) := do
  let child ← IO.Process.spawn { cmd := ← getCurl upload, args, stdout := .piped, stderr := .piped }
  -- Drain stderr concurrently: a full stderr pipe blocks curl.
  let stderr ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let a ← loop child.stdout init
  let exitCode ← child.wait
  let stderr ← IO.ofExcept stderr.get
  return (a, exitCode, stderr)
where
  loop (h : IO.FS.Handle) (a : α) : IO α := do
    let line ← h.getLine
    if line.isEmpty then
      return a
    else
      loop h (← processLine a line)

/-- Runs a terminal command and retrieves its output -/
def runCmd (cmd : String) (args : Array String)
    (throwFailure stderrAsErr showArgsOnError := true) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if (out.exitCode != 0 || stderrAsErr && !out.stderr.isEmpty) && throwFailure then
    let invocation := if showArgsOnError then s!"{cmd} {args}" else cmd
    throw <| IO.userError s!"failure in {invocation}:\n{out.stderr}"
  else if !out.stderr.isEmpty then
    IO.eprintln out.stderr
  return out.stdout

def runCurl (args : Array String) (throwFailure stderrAsErr showArgsOnError := true)
    (upload := false) : IO String := do
  runCmd (← getCurl upload) (#["--no-progress-meter"] ++ args)
    throwFailure stderrAsErr showArgsOnError

/-- The major and minor version of the curl binary `curl`, read from `curl --version`. -/
def curlVersion (curl : String) : IO (Nat × Nat) := do
  match (← runCmd curl #["--version"]).splitOn " " with
  | "curl" :: v :: _ => match v.splitOn "." with
    | maj :: min :: _ =>
      let some majN := String.toNat? maj | throw <| IO.userError "Invalidly formatted version of `curl`"
      let some minN := String.toNat? min | throw <| IO.userError "Invalidly formatted version of `curl`"
      return (majN, minN)
    | _ => throw <| IO.userError "Invalidly formatted version of `curl`"
  | _ => throw <| IO.userError "Invalidly formatted response from `curl --version`"

/-- How `cache get` drives curl: every transfer in one parallel curl run, with or
without curl's retry flags, or one curl run per file. -/
structure CurlMode where
  parallel : Bool
  retry : Bool := true

/-- For uploads, require a system curl of 8.20 or later. For downloads, choose the
`CurlMode`: the cached static binary or a system curl of 7.84 or later runs in
parallel, without retries on 8.18 and 8.19. For an older curl, the tool downloads
a static binary on Linux `x86_64` and `aarch64`, and runs serially elsewhere. -/
def validateCurl (upload := false) : IO CurlMode := do
  if !upload && (← CURLBIN.pathExists) then return { parallel := true }
  let version ← curlVersion "curl"
  let found := s!"{version.1}.{version.2}"
  let _ := @lexOrd
  let _ := @leOfOrd
  let minimum := if upload then (8, 20) else (7, 84)
  if version >= minimum then
    -- curl 8.18 and 8.19 hang on a pending retry in parallel mode (curl issue #20669).
    let retry := !(version == (8, 18) || version == (8, 19))
    unless retry do
      IO.println s!"Note: curl {found} runs parallel downloads without retries."
    return { parallel := true, retry }
  if upload then
    throw <| IO.userError s!"Cache uploads require curl ≥{minimum.1}.{minimum.2}. Found {found}."
  let arch ← (·.trimAscii.copy) <$> runCmd "uname" #["-m"] false
  let kernel ← (·.trimAscii.copy) <$> runCmd "uname" #["-s"] false
  if kernel == "Linux" && arch ∈ ["x86_64", "aarch64"] then
    IO.println s!"Downloading curl {CURLVERSION} (found {found})"
    IO.FS.createDirAll IO.CACHEDIR
    let _ ← runCmd "curl" (stderrAsErr := false) #[
      s!"https://github.com/leanprover-community/static-curl/releases/download/v{CURLVERSION}/curl-{arch}-linux-static",
      "-L", "-o", CURLBIN.toString]
    let _ ← runCmd "chmod" #["u+x", CURLBIN.toString]
    return { parallel := true }
  IO.println s!"Warning: curl {found} is too old for parallel cache downloads, so files download \
    one at a time. Install curl {minimum.1}.{minimum.2} or later."
  return { parallel := false }

/-- Recursively gets all files from a directory with a certain extension -/
partial def getFilesWithExtension
    (fp : FilePath) (extension : String) (acc : Array FilePath := #[]) :
    IO <| Array FilePath := do
  if ← fp.isDir then
    (← fp.readDir).foldlM (fun acc dir => getFilesWithExtension dir.path extension acc) acc
  else return if fp.extension == some extension then acc.push fp else acc

/--
The Hash map of the cache.
-/
abbrev ModuleHashMap := Std.HashMap Name UInt64

namespace ModuleHashMap

/-- Filter the hashmap by whether the entries exist as files in the cache directory.

If `keep` is true, the result will contain the entries that do exist;
if `keep` is false, the result will contain the entries that do not exist.
-/
def filterExists (hashMap : ModuleHashMap) (keep : Bool) : BaseIO ModuleHashMap :=
  hashMap.foldM (init := ∅) fun acc mod hash => do
    let exist ← (CACHEDIR / hash.asLTar).pathExists
    let add := if keep then exist else !exist
    if add then return acc.insert mod hash else return acc

def hashes (hashMap : ModuleHashMap) : Std.TreeSet UInt64 compare :=
  hashMap.fold (init := ∅) fun acc _ hash => acc.insert hash

end ModuleHashMap

/--
Given a module name, concatenates the paths to its build files.
Each build file also has a `Bool` indicating whether that file is required for caching to proceed.
-/
def mkBuildPaths (mod : Name) : CacheM <| List (FilePath × Bool) := do
  /-
  TODO: if `srcDir` or other custom lake layout options are set in the `lean_lib`,
  `packageSrcDir / LIBDIR` might be the wrong path!

  See [Lake documentation](https://github.com/leanprover/lean4/tree/master/src/lake#layout)
  for available options.

  If a dependency is added to mathlib which uses such a custom layout, `mkBuildPaths`
  needs to be adjusted!
  -/
  let sp := (← read).srcSearchPath
  let packageDir ← getSrcDir sp mod
  let path := (System.mkFilePath <| mod.components.map toString)
  if !(← (packageDir / ".lake").isDir) then
    IO.eprintln <| s!"Warning: {packageDir / ".lake"} seems not to exist, most likely `cache` \
      will not work as expected!"

  return [
    -- Note that `packCache` below requires that the `.trace` file is first in this list.
    (packageDir / LIBDIR / path.withExtension "trace", true),
    -- Note: the `.olean`, `.olean.server`, `.olean.private` files must be consecutive,
    -- and in this order. The corresponding `.hash` files can come afterwards, in any order.
    (packageDir / LIBDIR / path.withExtension "olean", true),
    (packageDir / LIBDIR / path.withExtension "olean.server", false),
    (packageDir / LIBDIR / path.withExtension "olean.private", false),
    (packageDir / LIBDIR / path.withExtension "olean.hash", true),
    (packageDir / LIBDIR / path.withExtension "olean.server.hash", false),
    (packageDir / LIBDIR / path.withExtension "olean.private.hash", false),
    (packageDir / LIBDIR / path.withExtension "ilean", true),
    (packageDir / LIBDIR / path.withExtension "ilean.hash", true),
    (packageDir / LIBDIR / path.withExtension "ir.sig", false),
    (packageDir / LIBDIR / path.withExtension "ir.sig.hash", false),
    (packageDir / LIBDIR / path.withExtension "ir", false),
    (packageDir / LIBDIR / path.withExtension "ir.hash", false),
    (packageDir / IRDIR  / path.withExtension "c", true),
    (packageDir / IRDIR  / path.withExtension "c.hash", true),
    (packageDir / LIBDIR / path.withExtension "extra", false)]

/-- Check that all required build files exist. -/
def allExist (paths : List (FilePath × Bool)) : BaseIO Bool := do
  for (path, required) in paths do
    if required then if !(← path.pathExists) then return false
  pure true

private structure PackTask where
  sourceFile : FilePath
  zip : String
  task? : Option (Task (Except IO.Error Unit))

/-- Compresses build files into the local cache and returns an array with the compressed files -/
def packCache (hashMap : ModuleHashMap) (overwrite verbose unpackedOnly : Bool)
    (comment : Option String := none) :
    CacheM <| Array String := do
  IO.FS.createDirAll CACHEDIR
  IO.println "Compressing cache"
  let sp := (← read).srcSearchPath
  let mut acc : Array PackTask := #[]
  for (mod, hash) in hashMap.toList do
    let sourceFile ← sp.findLeanSource mod
    let zip := hash.asLTar
    let zipPath := CACHEDIR / zip
    let buildPaths ← mkBuildPaths mod
    if ← allExist buildPaths then
      if overwrite || !(← zipPath.pathExists) then
        let task ← IO.asTask do
          -- Note here we require that the `.trace` file is first
          -- in the list generated by `mkBuildPaths`.
          let trace :: args := (← buildPaths.filterM (·.1.pathExists)) |>.map (·.1.toString)
            | unreachable!
          discard <| runCmd (← getLeanTar) <| #[zipPath.toString, trace] ++
            (if let some c := comment then #["-c", s!"git=mathlib4@{c}"] else #[]) ++ args
        acc := acc.push {sourceFile, zip, task? := some task}
      else if !unpackedOnly then
        acc := acc.push {sourceFile, zip, task? := none}
  acc := acc.qsort (·.sourceFile.toString < ·.sourceFile.toString)
  acc.mapM fun {sourceFile, zip, task?} => do
    if let some task := task? then
      if verbose then
        IO.println s!"packing {sourceFile} as {zip}"
      IO.ofExcept task.get
    return zip

/-- Gets the set of all cached files -/
def getLocalCacheSet : IO <| Std.TreeSet String compare := do
  let paths ← getFilesWithExtension CACHEDIR "ltar"
  return .ofList (paths.toList.map (·.withoutParent CACHEDIR |>.toString)) _

def isFromMathlib (mod : Name) : Bool :=
  mod.getRoot == `Mathlib

/-- Get the trace file path for a module. -/
def getTracePath (mod : Name) : CacheM FilePath := do
  let sp := (← read).srcSearchPath
  let packageDir ← getSrcDir sp mod
  let path := (System.mkFilePath <| mod.components.map toString)
  return packageDir / LIBDIR / path.withExtension "trace"

/-- Read the `depHash` from a trace file, if it exists and is valid.
    Returns the hash as a UInt64. -/
def readTraceHash (tracePath : FilePath) : IO (Option UInt64) := do
  let contents ← try IO.FS.readFile tracePath
                  catch _ => return none
  -- Try to parse as JSON and extract depHash
  let some json := Lean.Json.parse contents |>.toOption | return none
  let some depHashStr := json.getObjValAs? String "depHash" |>.toOption | return none
  -- Parse hex string to UInt64
  return depHashStr.parseHexToUInt64?

/-- Read the Lake depHash from an ltar file header.
    The ltar format is: 4-byte magic (LTAR/LTR2/LTR3) + 8-byte little-endian u64 hash. -/
def readLtarHash (ltarPath : FilePath) : IO (Option UInt64) := do
  let some handle ← try
      some <$> IO.FS.Handle.mk ltarPath .read
    catch _ => pure none | return none
  -- Read 12 bytes: 4 magic + 8 hash
  let bytes ← handle.read 12
  if bytes.size < 12 then return none
  -- Verify magic (LTAR, LTR2, or LTR3)
  let magic := String.fromUTF8! (bytes.extract 0 4)
  if magic != "LTAR" && magic != "LTR2" && magic != "LTR3" then return none
  -- Read little-endian u64 hash
  let mut hash : UInt64 := 0
  for i in [0:8] do
    hash := hash ||| ((bytes.get! (4 + i)).toUInt64 <<< (i * 8).toUInt64)
  return some hash

/--
Path of the file that records the root hash of the last unpack.

The file sits in the root project's build directory. `lake clean` removes that
directory, so the record goes with the artifacts that it describes. An absent
file makes the next unpack overwrite every file.

The name carries the `mathlib-` prefix because Lake owns this directory. The
prefix keeps the file clear of any name that Lake itself uses. The leading
period keeps the file out of plain directory listings and globs.

The record states the root hash of the last full unpack. It does not state the
root hash of the checkout. A run with a module argument covers one closure
only, so such a run does not write the record.

The record makes this claim: every artifact that came from the cache directory
is unpacked at this root hash. Files that the server lacks are outside the
claim. They stay stale in the build directory, and the record is still safe,
because these files are also absent from the cache directory: a later run
downloads them, and the download pipeline overwrites every file that it
fetches without a check.
-/
def rootHashFile : FilePath :=
  ".lake" / "build" / ".mathlib-cache-roothash"

/-- Read the root hash of the last unpack. Return `none` if the file is absent
or holds no valid hash. -/
def readUnpackedRootHash (path : FilePath := rootHashFile) : IO (Option UInt64) := do
  let contents ← try IO.FS.readFile path catch _ => return none
  -- The record holds 16 hex digits and nothing else. Any other content fails to
  -- parse and reports a change, which overwrites the build directory. This is
  -- the safe direction.
  return contents.parseHexToUInt64?

/-- Record the root hash of the last unpack.

A failure here is not fatal. The next unpack overwrites every file instead of
skipping, which is correct but slower. -/
def writeUnpackedRootHash (rootHash : UInt64) (path : FilePath := rootHashFile) : IO Unit := do
  try
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path (Nat.toHexDigits rootHash.toNat 8)
  catch e =>
    IO.eprintln s!"warning: cannot record the root hash in {path}: {e}"

/--
Report whether the root hash differs from the root hash of the last unpack.

`needsDecompression` compares Lake dep hashes. A dep hash covers the source of
a module and the output hashes of its imports. It does not cover the
toolchain, the lakefile or the manifest. The mathlib cache hash covers all
three through `rootHash` (see `Cache.Hashing.getHash`).

At a fixed root hash, an equal dep hash means that the artifacts on disk
satisfy Lake for the current checkout:
* a change to the source of the module moves its dep hash;
* a change to the outputs of an import moves the dep hash of this module;
* a change to an import that keeps its outputs equal, for example a
  proof-only change, can keep the dep hash of this module equal — the
  artifacts on disk then stay valid, and the skip is correct;
* a new module name gives a new trace path, so `needsDecompression` finds no
  trace file there and unpacks the module.

A change of the root hash breaks this rule: it renames every `.ltar` and can
change every artifact, and no dep hash moves with it. So compare the root
hash separately.
-/
def rootHashChanged (rootHash : UInt64) (path : FilePath := rootHashFile) : IO Bool := do
  return (← readUnpackedRootHash path) != some rootHash

/-- Check if a module's trace file indicates it is already decompressed with the correct hash.
    The hash to compare comes from the ltar file header, not the mathlib cache hash.
    This check is blind to the toolchain, the lakefile and the manifest; see
    `rootHashChanged` for the check that covers them.
    Returns `true` if the module needs decompression, `false` if it can be skipped. -/
def needsDecompression (mod : Name) (mathlibHash : UInt64) : CacheM Bool := do
  -- Read the Lake depHash from the ltar file header
  let ltarPath := CACHEDIR / mathlibHash.asLTar
  let some ltarHash ← readLtarHash ltarPath | return true
  -- Read the trace file hash
  let tracePath ← getTracePath mod
  let some traceHash ← readTraceHash tracePath | return true
  -- They should match if the file is already decompressed
  return ltarHash != traceHash

/-- Filter the hashmap to only include modules that need decompression.
    A module needs decompression if its trace file doesn't exist or has a different hash. -/
def ModuleHashMap.filterNeedsDecompression (hashMap : ModuleHashMap) : CacheM ModuleHashMap :=
  hashMap.foldM (init := ∅) fun acc mod hash => do
    if ← needsDecompression mod hash then
      return acc.insert mod hash
    else
      return acc

/-- Build the leantar JSON config array from a module hash map.
    Each entry is either a plain path string, or an object with `"file"` and `"base"` fields
    for mathlib dependency files that need path redirection. -/
def mkLeanTarConfig (hashMap : ModuleHashMap) : CacheM (Array Lean.Json) := do
  let isMathlibRoot ← isMathlibRoot
  let mathlibDepPath := (← read).mathlibDepPath.toString
  return hashMap.fold (init := #[]) fun config mod hash =>
    let pathStr := s!"{CACHEDIR / hash.asLTar}"
    if isMathlibRoot || !isFromMathlib mod then
      config.push <| .str pathStr
    else
      config.push <| .mkObj [("file", pathStr), ("base", mathlibDepPath)]

/-- A plan for decompressing cached files, computed by `prepareDecompConfig`. -/
structure DecompPlan where
  /-- The leantar JSON config for files that need decompression. -/
  config : Array Lean.Json
  /-- Number of cached files that need decompression. -/
  needsDecomp : Nat
  /-- Number of cached files already decompressed (skipped). -/
  alreadyDecompressed : Nat

/-- Determine which cached files need decompression and build a plan.
    Returns `none` if no cached files need decompression. -/
def prepareDecompConfig (hashMap : ModuleHashMap) (force : Bool) :
    CacheM (Option DecompPlan) := do
  let cached ← hashMap.filterExists true
  if cached.isEmpty then return none
  let toDecomp ← if force then pure cached else cached.filterNeedsDecompression
  if toDecomp.isEmpty then return none
  let config ← mkLeanTarConfig toDecomp
  return some {
    config
    needsDecomp := toDecomp.size
    alreadyDecompressed := cached.size - toDecomp.size
  }

/-- Decompresses build files into their respective folders.

`fullRun` states that `hashMap` holds every module of the cache. Only a full
run records the root hash; see `rootHashFile` for what the record claims. -/
def unpackCache (hashMap : ModuleHashMap) (force : Bool) (rootHash : UInt64)
    (fullRun : Bool := true) : CacheM Unit := do
  -- The per-module check below cannot see a change of the toolchain, the
  -- lakefile or the manifest. Overwrite every file when the root hash differs.
  let force := force || (← rootHashChanged rootHash)
  let hashMap ← hashMap.filterExists true
  let totalCached := hashMap.size
  -- Unless force is set, filter to only modules that actually need decompression
  let hashMap ← if force then pure hashMap else hashMap.filterNeedsDecompression
  let size := hashMap.size
  let skipped := totalCached - size
  if size > 0 then
    let now ← IO.monoMsNow
    if skipped > 0 then
      IO.println s!"Decompressing {size} file(s) ({skipped} already decompressed)"
    else
      IO.println s!"Decompressing {size} file(s)"
    let config ← mkLeanTarConfig hashMap
    let exitCode ← spawnLeanTarDecompress config force
    if exitCode != 0 then throw <| IO.userError s!"leantar failed with error code {exitCode}"
    IO.println s!"Decompressed in {(← IO.monoMsNow) - now} ms"
    IO.println "Completed successfully!"
  else if totalCached > 0 then
    IO.println s!"Already decompressed {totalCached} file(s)"
  else
    IO.println "No cache files to decompress"
  if fullRun then writeUnpackedRootHash rootHash

instance : Ord FilePath where
  compare x y := compare x.toString y.toString

/-- Removes all cache files except for what's in the `keep` set -/
def cleanCache (keep : Std.TreeSet FilePath compare := ∅) : IO Unit := do
  for path in ← getFilesWithExtension CACHEDIR "ltar" do
    if !keep.contains path then IO.FS.removeFile path

/-- Prints the LTAR file and embedded comments (in particular, the mathlib commit that built the
file) regarding the specified modules. -/
def lookup (hashMap : ModuleHashMap) (modules : List Name) : IO Unit := do
  let mut err := false
  for mod in modules do
    let some hash := hashMap[mod]? | err := true
    let ltar := CACHEDIR / hash.asLTar
    IO.println s!"{mod}: {ltar}"
    for line in (← runCmd (← getLeanTar) #["-k", ltar.toString]).splitOn "\n" |>.dropLast do
      println! "  comment: {line}"
  if err then IO.Process.exit 1

/--
Parse a string as either a path or a Lean module name.
If the argument describes a folder, use `walkDir` to find all `.lean` files within.

Return tuples of the form ("module name", "path to .lean file").

The input string `arg` takes one of the following forms:

1. `Mathlib.Algebra.Field.Basic`: there exists such a Lean file
2. `Mathlib.Algebra.Field.+`: no Lean file exists but a folder `Field`
3. `Mathlib.Algebra.Field.*`: either a file or a folder
    (note in some shells escaping as `.\*` might be necessary)
4. `Mathlib/Algebra/Field/Basic.lean`: the file exists
    (note potentially `\` on Windows)
5. `Mathlib/Algebra/Field/`: the folder exists

Not supported yet:

6. `Aesop/Builder.lean`: the file does not exist, it's actually somewhere in `.lake`.

Note: An argument like `Archive` is treated as module, not a path.
-/
def leanModulesFromSpec (sp : SearchPath) (argₛ : String) :
    IO <| Except String <| Array (Name × FilePath) := do
  if argₛ.startsWith "-" then
    -- provided option after command
    return .error s!"Invalid argument: option must come before command {argₛ}"
  -- TODO: This could be just `FilePath.normalize` if the TODO there was addressed
  let arg : FilePath := System.mkFilePath <|
    (argₛ : FilePath).normalize.components.filter (· != "")
  if arg.components.length > 1 || arg.extension == "lean" then
    -- provided file name of a Lean file
    let mod : Name := arg.withExtension "" |>.components.foldl .str .anonymous
    if !(← arg.pathExists) then
      -- TODO: (6.) We could use `getSrcDir` to allow arguments like `Aesop/Builder.lean` which
      -- refer to a file located under `.lake/packages/...`
      return .error s!"Invalid argument: non-existing path {arg}"
    if arg.extension == "lean" then
      -- (4.) provided existing `.lean` file
      return .ok #[(mod, arg)]
    else
      -- (5.) provided existing directory: walk it
      IO.println s!"Searching directory {arg} for .lean files"
      let leanModulesInFolder ← walkDir sp arg mod
      return .ok leanModulesInFolder
  else
    -- provided a module
    -- user might provide `.*` or `.+` to include folders
    match Lake.Glob.ofString? argₛ with
    | none =>
      return .error s!"Invalid argument: expected path or module name, not {argₛ}"
    | some glob =>
      let modules ← match glob with
      | .one mod =>
        let sourceFile ← sp.findLeanSource mod
        pure #[(mod, sourceFile)]
      | .submodules mod =>
        let sourceFile ← sp.findLeanSource mod
        let folder := sourceFile.withExtension ""
        if ← folder.pathExists then
          IO.println s!"Searching directory {folder} for .lean files"
          let leanModulesInFolder ← walkDir sp folder mod
          pure leanModulesInFolder
        else
          pure #[]
      | .andSubmodules mod =>
        let sourceFile ← sp.findLeanSource mod
        let folder := sourceFile.withExtension ""
        if ← folder.pathExists then
          IO.println s!"Searching directory {folder} for .lean files"
          let leanModulesInFolder ← walkDir sp folder mod
          pure <| #[(mod, sourceFile)] ++ leanModulesInFolder
        else
          pure #[]
      if !modules.isEmpty then
        return .ok modules
      else
        return .error s!"Invalid argument: {argₛ}"

where
  /--
  Search all `.lean` files inside `folder`.

  In order to figure out the module name corresponding
  to the found files, we use `mod` and the search path `sp` to figure out how much of
  the relative path needs to be trimmed.

  This assumes the `folder` exists.
  -/
  walkDir (sp : SearchPath) (folder : FilePath) (mod : Name) : IO <| Array (Name × FilePath) := do
    -- The source directory where `mod` is located
    let srcDir ← getSrcDir sp mod
    -- find all Lean files in the folder only skipping special entries such as `.` and `..`
    let files ← folder.walkDir (pure ·.fileName.isSome)
    let leanFiles := files.filter (·.extension == some "lean")
    let mut leanModulesInFolder : Array (Name × FilePath) := #[]
    for file in leanFiles do
      let path := file.withoutParent srcDir
      let mod : Name := path.withExtension "" |>.components.foldl .str .anonymous
      leanModulesInFolder := leanModulesInFolder.push (mod, file)
    pure leanModulesInFolder

/--
Parse command line arguments.
Position `0` (i.e. the command `get`, `clean`, etc.) is ignored.

The remaining arguments are parsed as either module name or file path, see `leanModulesFromSpec`.
-/
def parseArgs (args : List String) : CacheM <| Std.HashMap Name FilePath := do
  match args with
  | [] => pure ∅
  | _ :: args₀ => args₀.foldlM (init := ∅) fun acc (arg : String) => do
    let sp := (← read).srcSearchPath
    match (← leanModulesFromSpec sp arg) with
    | .ok mods =>
      pure <| acc.insertMany mods
    | .error msg =>
      IO.eprintln msg
      IO.Process.exit 1

end Cache.IO
