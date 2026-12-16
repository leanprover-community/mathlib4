/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

public import Cache.Lean

/-!
# The cache configuration of a Mathlib checkout

`Cache/config.json` in a Mathlib checkout holds the values that give each `.ltar` file its name
and its content: the generation number, the module roots of the cache, the root hash files, and
the build files of a module. It also holds the compatibility version of the checkout.
`Config.load` reads the file.

`cache` reads these values from the checkout, so the hashes of a checkout do not depend on the
version of `cache` that computes them, and a branch gets a new value only when it merges the
change.

A checkout can set any value, so the name of an `.ltar` file covers every value that changes its
content. The root hash mixes the generation number, the content of the root hash files, and the
lists `rootHashFiles` and `buildFiles` (`Config.listsHash?`). The module roots select the imports
that the hash of a module mixes. A checkout therefore cannot keep the hashes of another checkout
and change what they cover.

The file is a JSON object. Every field is optional:

* `compatibilityVersion`: a natural number. See `minCompatibilityVersion`.
* `rootHashGeneration`: a natural number. See `Config.rootHashGeneration`.
* `moduleRoots`: an array of module names without a dot. See `Config.moduleRoots`.
* `rootHashFiles`: an array of paths relative to the checkout, with `/` between the
  components. See `Config.rootHashFiles`.
* `buildFiles`: an array of objects with the fields `dir` (`"lib"` or `"ir"`), `ext` and
  `required`. See `Config.buildFiles`.

`cache` rejects a file with any other field, because it cannot compute the hashes that a newer
`cache` gives to that checkout. A new field therefore needs two PRs: the first teaches `cache`
the field, and the second adds the field to the file.
-/

public section

namespace Cache.IO

open Lean
open System (FilePath)

/-- The path of the cache configuration in the Mathlib checkout. -/
def CONFIGFILE : FilePath := "Cache" / "config.json"

/--
The lowest compatibility version (`Config.compatibilityVersion`) of a Mathlib checkout that
this `cache` accepts. `cache` fails on an older checkout and tells the user to merge `master`.

A change that `cache` needs in every checkout that it runs on adds 1 to this number and sets
`compatibilityVersion` in `CONFIGFILE` to the new number, in the same PR.
-/
def minCompatibilityVersion : Nat := 0

/-- The first generation number (`Config.rootHashGeneration`) with SHA-256 hashes. A checkout
with a smaller number has 64-bit hashes. -/
def sha256RootHashGeneration : UInt64 := 6

/-- A build directory of a package. -/
inductive BuildDir where
  /-- `.lake/build/lib/lean` -/
  | lib
  /-- `.lake/build/ir` -/
  | ir
  deriving BEq, Repr, Inhabited

/-- A build file of a module: the file `<module path>.<ext>` in `dir`. `cache` packs a module
only when every `required` file exists. -/
structure BuildFile where
  dir : BuildDir
  ext : String
  required : Bool
  deriving BEq, Repr, Inhabited

/--
The cache configuration of a Mathlib checkout (`CONFIGFILE`).

The default of a field is the value for a checkout without the file or without the field.
Do not change a default: the change gives new hashes to every such checkout.
-/
structure Config where
  /-- The compatibility version of the checkout. See `minCompatibilityVersion`. -/
  compatibilityVersion : Nat := 0
  /--
  A number in the root hash. A new number gives a new name to every `.ltar` file. Increase it
  when the `.ltar` files in the cache are wrong and no other input of the root hash changes.

  The number also selects the hash scheme: see `sha256RootHashGeneration`.
  -/
  rootHashGeneration : UInt64 := 5
  /--
  The roots of the modules in the Mathlib cache. A module is in the cache when the first
  component of its name is in this array. The hash of a module mixes the hashes of the modules
  in the cache that it imports, so a new root changes the hashes of exactly the modules that
  import a module of the root, transitively.
  -/
  moduleRoots : Array Name := #[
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
    `Requests,
    `OpenAIClient,
    `Reap,
    `Canonical,
    `Duper,
    `Auto,
    `PremiseSelection,
    `Hammer]
  /-- The files of the checkout whose content the root hash mixes, in this order: paths
  relative to the checkout, with `/` between the components. -/
  rootHashFiles : Array String := #["lakefile.lean", "lean-toolchain", "lake-manifest.json"]
  /--
  The build files of a module, in the order that `leantar` gets them. The first is the `.trace`
  file. The `.olean`, `.olean.server` and `.olean.private` files are consecutive and in this
  order, which `leantar` needs.
  -/
  buildFiles : Array BuildFile := #[
    ⟨.lib, "trace", true⟩,
    ⟨.lib, "olean", true⟩,
    ⟨.lib, "olean.server", false⟩,
    ⟨.lib, "olean.private", false⟩,
    ⟨.lib, "olean.hash", true⟩,
    ⟨.lib, "olean.server.hash", false⟩,
    ⟨.lib, "olean.private.hash", false⟩,
    ⟨.lib, "ilean", true⟩,
    ⟨.lib, "ilean.hash", true⟩,
    ⟨.lib, "ir.sig", false⟩,
    ⟨.lib, "ir.sig.hash", false⟩,
    ⟨.lib, "ir", false⟩,
    ⟨.lib, "ir.hash", false⟩,
    ⟨.ir, "c", true⟩,
    ⟨.ir, "c.hash", true⟩,
    ⟨.lib, "extra", false⟩]
  deriving Inhabited

namespace Config

/-- Whether `mod` is in the Mathlib cache (see `moduleRoots`). -/
def inCache (config : Config) (mod : Name) : Bool :=
  config.moduleRoots.contains mod.getRoot

/--
The hash of the lists `rootHashFiles` and `buildFiles`, which the root hash of 64-bit hashes
mixes. A checkout that lists copies of the root hash files of another checkout, or packs other
build files, therefore gets other hashes than that checkout.

`none` for the default lists, so the default configuration has the root hash of a checkout
without `CONFIGFILE`.
-/
def listsHash? (config : Config) : Option UInt64 :=
  let default : Config := {}
  if config.rootHashFiles == default.rootHashFiles && config.buildFiles == default.buildFiles then
    none
  else
    let buildFile (file : BuildFile) : String :=
      s!"{if file.dir == .lib then "lib" else "ir"}/{file.ext}/{file.required}"
    some <| hash (config.rootHashFiles.toList, config.buildFiles.toList.map buildFile)

/--
The lists `rootHashFiles` and `buildFiles` as text, one line for each entry, which the root hash
of SHA-256 hashes mixes (see `listsHash?`). A path and an extension have no space and no line
break (see `ofJson`), so two different pairs of lists have different texts.
-/
def listsText (config : Config) : String :=
  let rootHashFile (path : String) : String := s!"root {path}\n"
  let buildFile (file : BuildFile) : String :=
    s!"build {if file.dir == .lib then "lib" else "ir"} {file.ext} \
      {if file.required then "required" else "optional"}\n"
  String.join (config.rootHashFiles.toList.map rootHashFile) ++
    String.join (config.buildFiles.toList.map buildFile)

/-- Whether `s` has only letters, digits and the characters in `others`, and has no empty
part between the separators `sep`. -/
private def isPlain (s : String) (sep : Char) (others : List Char := []) : Bool :=
  s.all (fun c => c.isAlphanum || c == sep || others.contains c) &&
    (s.splitOn sep.toString).all (!·.isEmpty)

/-- The object `json` with only the fields `known`. -/
private def getFields (json : Json) (known : List String) :
    Except String (Std.TreeMap.Raw String Json compare) := do
  let obj ← json.getObj?
  if let some key := obj.keys.find? (!known.contains ·) then
    throw s!"unknown field `{key}`"
  return obj

private def parseGeneration (json : Json) : Except String UInt64 := do
  let n ← json.getNat?
  unless n < UInt64.size do throw "the number is too large"
  return n.toUInt64

private def parseModuleRoot (json : Json) : Except String Name := do
  let root ← json.getStr?
  unless !root.isEmpty && root.all (fun c => c.isAlphanum || c == '_') do
    throw s!"`{root}` is not a module name without a dot"
  return .mkSimple root

/-- A path stays in the checkout: it is relative and has no `.` or `..` component. -/
private def parseRootHashFile (json : Json) : Except String String := do
  let path ← json.getStr?
  let components := path.splitOn "/"
  unless isPlain path '/' ['.', '_', '-'] && !components.contains "." &&
      !components.contains ".." do
    throw s!"`{path}` is not a path in the checkout"
  return path

private def parseBuildFile (json : Json) : Except String BuildFile := do
  discard <| getFields json ["dir", "ext", "required"]
  let dir ← match ← json.getObjValAs? String "dir" with
    | "lib" => pure BuildDir.lib
    | "ir" => pure BuildDir.ir
    | dir => throw s!"`{dir}` is not a build directory (`lib` or `ir`)"
  let ext ← json.getObjValAs? String "ext"
  unless isPlain ext '.' do throw s!"`{ext}` is not a file extension"
  return { dir, ext, required := ← json.getObjValAs? Bool "required" }

/-- The configuration in the JSON value `json` (see the module documentation). -/
def ofJson (json : Json) : Except String Config := do
  let obj ← getFields json
    ["compatibilityVersion", "rootHashGeneration", "moduleRoots", "rootHashFiles", "buildFiles"]
  let field {α} (key : String) (default : α) (parse : Json → Except String α) :
      Except String α :=
    match obj.get? key with
    | none => pure default
    | some value => (parse value).mapError (s!"field `{key}`: " ++ ·)
  let array {α} (parse : Json → Except String α) (json : Json) : Except String (Array α) := do
    (← json.getArr?).mapM parse
  let default : Config := {}
  let buildFiles ← field "buildFiles" default.buildFiles (array parseBuildFile)
  unless buildFiles[0]? == some ⟨.lib, "trace", true⟩ do
    throw "field `buildFiles`: the first build file is not the required `trace` file in `lib`"
  return {
    compatibilityVersion := ←
      field "compatibilityVersion" default.compatibilityVersion (·.getNat?)
    rootHashGeneration := ←
      field "rootHashGeneration" default.rootHashGeneration parseGeneration
    moduleRoots := ← field "moduleRoots" default.moduleRoots (array parseModuleRoot)
    rootHashFiles := ← field "rootHashFiles" default.rootHashFiles (array parseRootHashFile)
    buildFiles }

/--
Reads the configuration of the Mathlib checkout `checkout`. A checkout without `CONFIGFILE`
has the default configuration. Throws when the compatibility version of the checkout is lower
than `minCompat`.
-/
def load (checkout : FilePath) (minCompat := minCompatibilityVersion) : IO Config := do
  let file := checkout / CONFIGFILE
  let config ← if ← file.pathExists then
      match Json.parse (← IO.FS.readFile file) >>= ofJson with
      | .ok config => pure config
      | .error e => throw <| IO.userError s!"{file} is not a cache configuration: {e}"
    else pure {}
  if config.compatibilityVersion < minCompat then
    throw <| IO.userError "This branch is behind `master` by a change that the Mathlib cache \
      needs.\n\
      Hint: merge `master` into the branch, and push:\n  \
      git fetch upstream\n  \
      git merge upstream/master\n  \
      git push"
  return config

end Config

end Cache.IO
