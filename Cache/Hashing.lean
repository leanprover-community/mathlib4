/-
Copyright (c) 2023 Arthur Paulino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Paulino, Jon Eugster
-/
module

public import Cache.IO
import Cache.Sha256
import Lean.Elab.ParseImportsFast

namespace Cache.Hashing

open Lean Cache.IO
open System hiding SearchPath

/--
The import graph of the modules that `cache` visits, and the hashes of the modules in the
Mathlib cache. From a module in the Mathlib cache, `cache` visits the imports in the cache.
From a module outside the cache, such as a downstream module given as an argument, it visits
all imports outside Lean core.
-/
public structure HashMemo where
  /-- Maps each visited module to the modules it imports and that `cache` visits. -/
  depsMap  : Std.HashMap Name (Array Name) := ∅
  /-- The hash of each visited module that has a hash (see `getHash`). -/
  hashMap  : ModuleHashMap := ∅
  deriving Inhabited

/-- The modules in `mods` and the visited modules that they import, transitively. -/
def HashMemo.closure (hashMemo : HashMemo) (mods : Array Name) : Std.HashSet Name := Id.run do
  let mut visited : Std.HashSet Name := ∅
  let mut toVisit := mods
  while let some mod := toVisit.back? do
    toVisit := toVisit.pop
    if visited.contains mod then continue
    visited := visited.insert mod
    toVisit := toVisit ++ hashMemo.depsMap.getD mod #[]
  return visited

/--
The entries of `hashMap` that `get` selects for the roots `modules`: the closure of each root in
the Mathlib cache, and the modules that the other roots import and that `Mathlib` also imports.
CI uploads the cache only for the closure of `Mathlib`.
-/
public def HashMemo.filterByRootModules (hashMemo : HashMemo) (modules : List Name) :
    ModuleHashMap :=
  let (cacheRoots, otherRoots) := modules.toArray.partition isPartOfMathlibCache
  -- A root without a hash, such as a downstream module, contributes only its imports.
  let cacheClosure := hashMemo.closure cacheRoots
  let otherClosure := hashMemo.closure otherRoots
  let mathlibClosure := if otherRoots.isEmpty then ∅ else hashMemo.closure #[`Mathlib]
  hashMemo.hashMap.filter fun mod _ =>
    cacheClosure.contains mod || (otherClosure.contains mod && mathlibClosure.contains mod)

/--
The hash scheme of a Mathlib checkout (see `ROOTHASHGENERATIONFILE`). A hash value is a byte
array: 8 bytes in `legacy`, 32 bytes in `sha256`.
-/
inductive HashScheme where
  /-- 64-bit hashes (`Hashable`), for a checkout without `ROOTHASHGENERATIONFILE`. A different
  input with the same hash is easy to construct, so only the trust in the writers of a cache
  location ties a file there to the sources of its hash. -/
  | legacy
  /-- SHA-256 hashes. -/
  | sha256
  deriving BEq, Inhabited, Repr

/-- The 8 bytes of `n`, in little-endian order. -/
private def bytesOfUInt64 (n : UInt64) : ByteArray :=
  (List.range 8).foldl (init := .emptyWithCapacity 8) fun bytes i =>
    bytes.push (n >>> (8 * i).toUInt64).toUInt8

namespace HashScheme

/-- The hash value of a file's contents. -/
def ofContents (scheme : HashScheme) (contents : String) : ByteArray :=
  -- revert potential file transformation by git's `autocrlf`
  let contents := contents.crlfToLf
  match scheme with
  | .legacy => bytesOfUInt64 (hash contents)
  | .sha256 => Sha256.hash contents.toUTF8

/-- The root hash value, from the hash values of the root files. -/
def rootHash (scheme : HashScheme) (rootFiles : List ByteArray) : ByteArray :=
  match scheme with
  | .legacy => bytesOfUInt64 <| hash (legacyRootHashGeneration :: rootFiles.map (·.toUInt64LE!))
  | .sha256 => Sha256.hash <| rootFiles.foldl (· ++ ·) "mathlib cache root\n".toUTF8

/--
The hash value of a module, from the root hash value, the path of the module inside its package
directory, and the hash values of its content and of its imports.

In `sha256`, the path follows its size and every other part has 32 bytes, so two different
lists of parts never give the same bytes to hash.
-/
def moduleHash (scheme : HashScheme) (root : ByteArray) (path : FilePath)
    (content : ByteArray) (imports : List ByteArray) : ByteArray :=
  match scheme with
  | .legacy => bytesOfUInt64 <| hash <|
      root.toUInt64LE! :: hash path.components :: (content :: imports).map (·.toUInt64LE!)
  | .sha256 =>
    let path := ("/".intercalate path.components).toUTF8
    Sha256.hash <| (content :: imports).foldl (· ++ ·) <|
      root ++ bytesOfUInt64 path.size.toUInt64 ++ path

/-- The file name form of a hash value. -/
def toModuleHash (scheme : HashScheme) (value : ByteArray) : ModuleHash :=
  match scheme with
  | .legacy => .ofUInt64 value.toUInt64LE!
  | .sha256 => ⟨Sha256.toHex value⟩

end HashScheme

/-- The state of `getHash`. -/
structure HashState where
  /-- The hash scheme of the Mathlib checkout. -/
  scheme : HashScheme
  /-- The hash value of mathlib's lake project settings. -/
  rootHash : ByteArray
  /-- See `HashMemo.depsMap`. -/
  depsMap : Std.HashMap Name (Array Name) := ∅
  /-- The hash value of each visited module that has a hash (see `getHash`). A value is a
  task, so that the files are hashed in parallel. -/
  hashes : Std.HashMap Name (Task ByteArray) := ∅

/-- We cache the hash of each file and their dependencies for later lookup -/
abbrev HashM := StateT HashState CacheM

/--
Computes the hash scheme of the Mathlib checkout and the root hash value, which mixes the hash
values of the content of:

* `lakefile.lean`
* `lean-toolchain`
* `lake-manifest.json`
* `ROOTHASHGENERATIONFILE`, in the `sha256` scheme

In the `legacy` scheme, it also mixes `legacyRootHashGeneration`.
-/
def getRootHash : CacheM (HashScheme × ByteArray) := do
  let mathlibDepPath := (← read).mathlibDepPath
  let generationFile := mathlibDepPath / ROOTHASHGENERATIONFILE
  let scheme := if ← generationFile.pathExists then .sha256 else .legacy
  let rootFiles : List FilePath := [
    mathlibDepPath / "lakefile.lean",
    mathlibDepPath / "lean-toolchain",
    mathlibDepPath / "lake-manifest.json"] ++
    (if scheme == .sha256 then [generationFile] else [])
  let hashes ← rootFiles.mapM fun path =>
    scheme.ofContents <$> IO.FS.readFile path
  return (scheme, scheme.rootHash hashes)

/--
Visits `mod` and its imports (see `HashMemo`), and returns the hash value of `mod`.
The hash of a module in the Mathlib cache mixes:

* The root hash
* The hash of its relative path (inside its package directory)
* The hash of its content
* The hashes of the imported files that are part of the Mathlib cache

Only a module in the Mathlib cache whose imports all have a hash gets a hash.
-/
partial def getHash (mod : Name) (sourceFile? : Option FilePath)
    (visiting : Std.HashSet Name := ∅) : HashM <| Option (Task ByteArray) := do
  if visiting.contains mod then
    throw <| IO.userError s!"dependency loop found involving {mod}!"
  let stt ← get
  if stt.depsMap.contains mod then return stt.hashes[mod]?
  let inCache := isPartOfMathlibCache mod
  let some sourceFile ← sourceFile?.filterM (·.pathExists) | do
    let sourceFile :=
      sourceFile?.getD (mkFilePath (mod.components.map toString) |>.addExtension "lean")
    IO.println s!"Warning: {sourceFile} not found. Skipping all files that depend on it."
    modify fun stt => { stt with depsMap := stt.depsMap.insert mod #[] }
    return none
  let content ← IO.FS.readFile sourceFile
  let imports := (← Lean.parseImports' content mod.toString).imports.map (·.module)
    |>.filter fun imp => if inCache then isPartOfMathlibCache imp else !isInLeanCore imp
  let sp := (← read).srcSearchPath
  let importHashes ← imports.mapM fun imp => do
    getHash imp (← sp.findLeanSource? imp) (visiting.insert mod)
  modify fun stt => { stt with depsMap := stt.depsMap.insert mod imports }
  unless inCache do return none
  let some importHashes := importHashes.mapM id | return none
  -- The path is reconstructed from the module name (e.g. `Mathlib/Init.lean`).
  let filePath := mkFilePath (mod.components.map toString) |>.withExtension "lean"
  let { scheme, rootHash, .. } ← get
  let contentHash := Task.spawn fun _ => scheme.ofContents content
  let fileHash := Task.mapList (tasks := contentHash :: importHashes.toList) fun
    | content :: imports => scheme.moduleHash rootHash filePath content imports
    | [] => .empty -- not reached: the list starts with `contentHash`
  modify fun stt => { stt with hashes := stt.hashes.insert mod fileHash }
  return some fileHash

/-- Files to start hashing from. -/
def roots : CacheM <| Array <| Name × FilePath := do
  let mathlibDepPath := (← read).mathlibDepPath
  return #[(`Mathlib, (mathlibDepPath / "Mathlib.lean"))]

/-- Main API to retrieve the hashes of the Lean files -/
public def getHashMemo (extraRoots : Std.HashMap Name FilePath) : CacheM HashMemo := do
  let (scheme, rootHash) ← getRootHash
  -- TODO: `Std.HashMap.mapM` seems not to exist yet, so we go via `.toArray`.
  let (_, stt) ← StateT.run ((extraRoots.insertMany (← roots)).toArray.mapM fun
    ⟨key, val⟩ => getHash key (some val)) { scheme, rootHash }
  return {
    depsMap := stt.depsMap
    hashMap := stt.hashes.fold (init := ∅) fun hashMap mod hash =>
      hashMap.insert mod (scheme.toModuleHash hash.get) }

end Cache.Hashing
