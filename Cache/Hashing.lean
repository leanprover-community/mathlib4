/-
Copyright (c) 2023 Arthur Paulino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Paulino, Jon Eugster
-/
module

public import Cache.IO
import Lean.Elab.ParseImportsFast

namespace Cache.Hashing

open Lean Cache.IO
open System hiding SearchPath

/--
The `HashMemo` contains all information `Cache` needs about the modules:
* the name
* its imports
* the file's hash (in `hashMap` and `cache`)

additionally, it contains the `rootHash` which reflects changes to Mathlib's
Lake project settings.
-/
public structure HashMemo where
  /-- Hash of mathlib's lake project settings. -/
  rootHash : UInt64
  /-- Maps the `.lean` file of a module to the `.lean` files of its imports. -/
  depsMap  : Std.HashMap Name (Array Name) := ∅
  /--
  For files with a valid hash (usually Mathlib and upstream),
  this contains the same information as `hashMap`.
  Other files have `none` here and do not appear in `hashMap`
  (e.g. `.lean` source could not be found, imports a file without valid hash).
  -/
  cache    : Std.HashMap Name (Option UInt64) := ∅
  /-- Stores the hash of the module's content for modules in Mathlib or upstream. -/
  hashMap  : ModuleHashMap := ∅
  /-- Maps each module in `embeddedFilesFile` to the hashes of the paths that it reads. -/
  embeddedFileHashes : Std.HashMap Name (Array UInt64) := ∅
  deriving Inhabited

partial def insertDeps (hashMap : ModuleHashMap) (mod : Name) (hashMemo : HashMemo) :
    ModuleHashMap :=
  if hashMap.contains mod then hashMap else
  match (hashMemo.depsMap[mod]?, hashMemo.hashMap[mod]?) with
  | (some deps, some hash) => deps.foldl (insertDeps · · hashMemo) (hashMap.insert mod hash)
  | _ => hashMap

/--
Filters the `hashMap` of a `HashMemo` so that it only contains key/value pairs such that every key:
* Belongs to the given list of module names or
* Corresponds to a module that's imported (transitively or not) by
  some module in the list module names
-/
public def HashMemo.filterByRootModules (hashMemo : HashMemo) (modules : List Name) :
    IO ModuleHashMap := do
  let mut hashMap := ∅
  for mod in modules do
    if hashMemo.hashMap.contains mod then
      hashMap := insertDeps hashMap mod hashMemo
    else IO.println s!"{mod} is not covered by the olean cache."
  return hashMap

/-- We cache the hash of each file and their dependencies for later lookup -/
abbrev HashM := StateT HashMemo CacheM

/--
Read the imports from the raw file `content` and return an array of tuples
`(module name, source file)`, one per import.

Note: `fileName` is a string which is purely used for displaying an error message if
parsing imports from `content` should fail. It is intended to be the file's name.
-/
def getFileImports (content : String) (fileName : String := "") :
    CacheM <| Array (Name × FilePath) := do
  let sp := (← read).srcSearchPath
  let res ← Lean.parseImports' content fileName
  res.imports
    |>.filter (isPartOfMathlibCache ·.module)
    |>.mapM fun imp => do
      let impSourceFile ← Lean.findLean sp imp.module
      pure (imp.module, impSourceFile)

/-- Computes a canonical hash of a file's contents. -/
def hashFileContents (contents : String) : UInt64 :=
  -- revert potential file transformation by git's `autocrlf`
  hash contents.crlfToLf

/--
The file that maps each file whose content goes into build outputs (for example through
`include_str`) to the modules that read it, relative to the Mathlib source directory.
`Cache/README.md` describes its format.
-/
public def embeddedFilesFile : FilePath := "Cache" / "embedded-files.json"

/-- The entries of the content of `embeddedFilesFile`, in the order of their paths. -/
def parseEmbeddedFiles (contents : String) : Except String (List (String × Array Name)) := do
  let entries ← (← Json.parse contents).getObj?
  entries.toList.mapM fun (path, modules) => do
    let modules ← fromJson? (α := Array String) modules
    if modules.isEmpty then throw s!"`{path}` has no modules."
    return (path, modules.map String.toName)

/--
Hashes the path `path` of `embeddedFilesFile` and the relative path and content of each file
below it. The files must be UTF-8 text.
-/
def hashEmbeddedPath (mathlibDepPath : FilePath) (path : String) : IO UInt64 := do
  let root := mathlibDepPath / path
  let files ←
    if ← root.isDir then
      (← root.walkDir).filterM fun file => return !(← file.isDir)
    else if ← root.pathExists then pure #[root]
    else throw <| IO.userError s!"{mathlibDepPath / embeddedFilesFile}: `{path}` does not exist."
  -- The relative path uses `/` on every platform, and the order does not depend on the
  -- order in which the file system lists a directory.
  let rootDepth := root.components.length
  let relative := files.map fun file => ("/".intercalate (file.components.drop rootDepth), file)
  let fileHashes ← (relative.qsort (·.1 < ·.1)).toList.mapM fun (rel, file) =>
    return hash (rel, hashFileContents (← IO.FS.readFile file))
  return hash (path, fileHashes)

/--
Maps each module in `embeddedFilesFile` of the Mathlib source directory `mathlibDepPath` to the
hashes of the paths that it reads.
-/
def getEmbeddedFileHashes (mathlibDepPath : FilePath) :
    IO (Std.HashMap Name (Array UInt64)) := do
  let listFile := mathlibDepPath / embeddedFilesFile
  unless ← listFile.pathExists do return ∅
  let entries ← match parseEmbeddedFiles (← IO.FS.readFile listFile) with
    | .ok entries => pure entries
    | .error e => throw <| IO.userError s!"{listFile}: {e}"
  let mut hashes := ∅
  for (path, modules) in entries do
    let pathHash ← hashEmbeddedPath mathlibDepPath path
    for mod in modules do
      hashes := hashes.alter mod fun old? => some ((old?.getD #[]).push pathHash)
  return hashes

/--
Computes the root hash, which mixes the hashes of the content of:
* `lakefile.lean`
* `lean-toolchain`
* `lake-manifest.json`

and the hash of `Lean.githash`.
-/
def getRootHash : CacheM UInt64 := do
  let mathlibDepPath := (← read).mathlibDepPath
  let rootFiles : List FilePath := [
    mathlibDepPath / "lakefile.lean",
    mathlibDepPath / "lean-toolchain",
    mathlibDepPath / "lake-manifest.json"]
  let hashes ← rootFiles.mapM fun path =>
    hashFileContents <$> IO.FS.readFile path
  return hash (rootHashGeneration :: hashes)

/--
Computes the hash of a file, which mixes:
* The root hash
* The hash of its relative path (inside its package directory)
* The hash of its content
* The hashes of the imported files that are part of `Mathlib`
* For a module in `embeddedFilesFile`, the hashes of the paths that it reads

Note: we pass `sourceFile` along to avoid searching for it twice
-/
partial def getHash (mod : Name) (sourceFile : FilePath) (visited : Std.HashSet Name := ∅) :
    HashM <| Option UInt64 := do
  if visited.contains mod then
    throw <| IO.userError s!"dependency loop found involving {mod}!"
  let visitedₙ := visited.insert mod
  match (← get).cache[mod]? with
  | some hash? => return hash?
  | none =>
    if !(← sourceFile.pathExists) then
      IO.println s!"Warning: {sourceFile} not found. Skipping all files that depend on it."
      modify fun stt => { stt with cache := stt.cache.insert mod none }
      return none
    let content ← IO.FS.readFile sourceFile
    let fileImports ← getFileImports content mod.toString
    let mut importHashes := #[]
    for importHash? in
        ← fileImports.mapM (fun (modₙ, sourceFileₙ) => getHash modₙ sourceFileₙ visitedₙ) do
      match importHash? with
      | some importHash => importHashes := importHashes.push importHash
      | none =>
        -- one import did not have a hash: invalidate hash of this module
        modify fun stt => { stt with cache := stt.cache.insert mod none }
        return none
    /-
    TODO: Currently, the cache uses the hash of the unresolved file name
    (e.g. `Mathlib/Init.lean`) which is reconstructed from the module name
    (e.g. `Mathlib.Init`) in `path`. It could, however, directly use `hash mod` instead.

    We can change this at any time causing a one-time cache invalidation, just as
    a toolchain-bump would.
    -/
    let filePath := mkFilePath (mod.components.map toString) |>.withExtension "lean"

    let rootHash := (← get).rootHash
    let pathHash := hash filePath.components -- TODO: change to `hash mod`
    -- A module that `embeddedFilesFile` does not list gets no extra hashes, so its hash does not
    -- depend on that file.
    let embeddedHashes := (← get).embeddedFileHashes.getD mod #[]
    let fileHash := hash <| rootHash :: pathHash :: hashFileContents content ::
      importHashes.toList ++ embeddedHashes.toList
    modifyGet fun stt =>
      (some fileHash, { stt with
        hashMap := stt.hashMap.insert mod fileHash
        cache   := stt.cache.insert   mod (some fileHash)
        depsMap := stt.depsMap.insert mod (fileImports.map (·.1)) })

/-- Files to start hashing from. -/
def roots : CacheM <| Array <| Name × FilePath := do
  let mathlibDepPath := (← read).mathlibDepPath
  return #[(`Mathlib, (mathlibDepPath / "Mathlib.lean"))]

/-- Main API to retrieve the hashes of the Lean files -/
public def getHashMemo (extraRoots : Std.HashMap Name FilePath) : CacheM HashMemo := do
  let mathlibDepPath := (← read).mathlibDepPath
  let embeddedFileHashes ← getEmbeddedFileHashes mathlibDepPath
  -- TODO: `Std.HashMap.mapM` seems not to exist yet, so we go via `.toArray`.
  let memo := (← StateT.run ((extraRoots.insertMany (← roots)).toArray.mapM fun
    ⟨key, val⟩ => getHash key val) { rootHash := ← getRootHash, embeddedFileHashes }).2
  for mod in embeddedFileHashes.keys do
    unless memo.cache.contains mod do
      throw <| IO.userError
        s!"{mathlibDepPath / embeddedFilesFile}: `{mod}` is not a module of Mathlib."
  return memo

end Cache.Hashing
