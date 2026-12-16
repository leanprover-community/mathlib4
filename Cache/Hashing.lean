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
The hash scheme of a Mathlib checkout (the field `hash` of `CONFIGFILE`). A hash value is a
byte array: 8 bytes in `legacy`, 32 bytes in `sha256`.
-/
inductive HashScheme where
  /-- 64-bit hashes (`Hashable`), for a checkout without the field `hash`. A different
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
  | .sha256 => Sha256.sha256 contents.toUTF8

/-- The root hash value, from the generation number and the hash values of the root files. -/
def rootHash (scheme : HashScheme) (generation : UInt64) (rootFiles : List ByteArray) :
    ByteArray :=
  match scheme with
  | .legacy => bytesOfUInt64 <| hash (generation :: rootFiles.map (·.toUInt64LE!))
  | .sha256 => Sha256.sha256 <| rootFiles.foldl (· ++ ·) <|
      "mathlib cache root\n".toUTF8 ++ bytesOfUInt64 generation

/--
The hash value of the module `mod`, from the root hash value, the name of the module, and the
hash values of its content and of its imports.

In `sha256`, the name is the number of its components and then each component after its size,
and every other part has 32 bytes, so two different lists of parts never give the same bytes
to hash.

In `legacy`, the name is the path of the module inside its package directory, from the printed
components of the name. Two modules whose names have a dot in a component, such as
`Mathlib.«A.B»` and `Mathlib.«A.C»`, have the same path there.
-/
def moduleHash (scheme : HashScheme) (root : ByteArray) (mod : Name)
    (content : ByteArray) (imports : List ByteArray) : ByteArray :=
  match scheme with
  | .legacy =>
    let path := mkFilePath (mod.components.map toString) |>.withExtension "lean"
    bytesOfUInt64 <| hash <|
      root.toUInt64LE! :: hash path.components :: (content :: imports).map (·.toUInt64LE!)
  | .sha256 =>
    let components := mod.components.map (·.toString (escape := false) |>.toUTF8)
    let name := components.foldl (init := bytesOfUInt64 components.length.toUInt64)
      fun name component => name ++ bytesOfUInt64 component.size.toUInt64 ++ component
    Sha256.sha256 <| (content :: imports).foldl (· ++ ·) (root ++ name)

/-- The file name form of a hash value. -/
def toModuleHash (scheme : HashScheme) (value : ByteArray) : ModuleHash :=
  match scheme with
  | .legacy => .ofUInt64 value.toUInt64LE!
  | .sha256 => ⟨value.toHex⟩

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

/-- Reads the cache configuration of the Mathlib checkout (see `CONFIGFILE`): the hash scheme
and the generation number of the root hash.

Only a checkout without the file has the default values. A file that `cache` cannot read is an
error, so that two readers of one checkout never get different hashes. -/
def readConfig : CacheM (HashScheme × UInt64) := do
  let file := (← read).mathlibDepPath / CONFIGFILE
  let contents? ← try some <$> IO.FS.readFile file catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  let some contents := contents? | return (.legacy, defaultRootHashGeneration)
  let config? : Except String (HashScheme × Nat) := do
    let obj ← (← Json.parse contents).getObj?
    if let some key := obj.keys.find? (!["rootHashGeneration", "hash"].contains ·) then
      throw s!"unknown field `{key}`"
    let generation ← match obj.get? "rootHashGeneration" with
      | some value => value.getNat?
      | none => pure defaultRootHashGeneration.toNat
    let scheme ← match obj.get? "hash" with
      | none => pure HashScheme.legacy
      | some value => match ← value.getStr? with
        | "sha256" => pure .sha256
        | hash => throw s!"unknown hash function `{hash}`"
    return (scheme, generation)
  match config? with
  | .ok (scheme, generation) =>
    unless generation < UInt64.size do
      throw <| IO.userError s!"The generation number in {file} is too large."
    return (scheme, generation.toUInt64)
  | .error e =>
    throw <| IO.userError s!"{file} is not a cache configuration: {e}.\n\
      Note: the file is a JSON object of the form \
      \{\"rootHashGeneration\": 5, \"hash\": \"sha256\"}, and each field is optional."

/--
Computes the root hash value in the hash scheme `scheme`, which mixes the generation number and
the hash values of the content of:

* `lakefile.lean`
* `lean-toolchain`
* `lake-manifest.json`
-/
def getRootHash (scheme : HashScheme) (generation : UInt64) : CacheM ByteArray := do
  let mathlibDepPath := (← read).mathlibDepPath
  let rootFiles : List FilePath := [
    mathlibDepPath / "lakefile.lean",
    mathlibDepPath / "lean-toolchain",
    mathlibDepPath / "lake-manifest.json"]
  let hashes ← rootFiles.mapM fun path =>
    scheme.ofContents <$> IO.FS.readFile path
  return scheme.rootHash generation hashes

/--
Visits `mod` and its imports (see `HashMemo`), and returns the hash value of `mod`.
The hash of a module in the Mathlib cache mixes:

* The root hash
* Its name (see `HashScheme.moduleHash`)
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
  let { scheme, rootHash, .. } ← get
  let contentHash := Task.spawn fun _ => scheme.ofContents content
  let fileHash := contentHash.bind fun content =>
    Task.mapList (tasks := importHashes.toList) (scheme.moduleHash rootHash mod content)
  modify fun stt => { stt with hashes := stt.hashes.insert mod fileHash }
  return some fileHash

/-- Files to start hashing from. -/
def roots : CacheM <| Array <| Name × FilePath := do
  let mathlibDepPath := (← read).mathlibDepPath
  return #[(`Mathlib, (mathlibDepPath / "Mathlib.lean"))]

/-- Main API to retrieve the hashes of the Lean files -/
public def getHashMemo (extraRoots : Std.HashMap Name FilePath) : CacheM HashMemo := do
  let (scheme, generation) ← readConfig
  let rootHash ← getRootHash scheme generation
  -- TODO: `Std.HashMap.mapM` seems not to exist yet, so we go via `.toArray`.
  let (_, stt) ← StateT.run ((extraRoots.insertMany (← roots)).toArray.mapM fun
    ⟨key, val⟩ => getHash key (some val)) { scheme, rootHash }
  return {
    depsMap := stt.depsMap
    hashMap := stt.hashes.fold (init := ∅) fun hashMap mod hash =>
      hashMap.insert mod (scheme.toModuleHash hash.get) }

end Cache.Hashing
