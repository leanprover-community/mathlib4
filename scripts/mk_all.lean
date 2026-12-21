/-
Copyright (c) 2024 Yaël Dillies, Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Damiano Testa, Thomas R. Murrills
-/
module

import Cli.Basic
import Lake.CLI.Main
import Lake.Load.Workspace
import Lean.Elab.ParseImportsFast
import Mathlib.Util.GetAllModules

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-!
# Script to create a file importing all files from a folder

This file provides the `mk_all` `lean_exe`, which can generate "aggregator files" which
import all Lean files from an adjacent directory of the same name. E.g., it can generate
`Mathlib.Tactic` from the `Mathlib/Tactic/` directory.

By default, aggregator files are generated for each `lean_lib`'s root which has an adjacent
folder of the same name, but extra aggregator files may be requested via the `--lib` flag.

If you modify this file, please also ensure the logic of the `post_splice_run` script in
`.github/workflows/splice_bot_wf_run.yaml` remains correct.
-/

open Lean System.FilePath

namespace Mathlib.Scripts.MkAll

open MkAll

/-- The (persistent) config for a given package. (Not to be confused with the flag values provided
to `mk_all`, which are handled elsewhere.) We may read this from JSON in the future. -/
structure Config where
  /-- Associates `aggregator : Name`s to any extra imports which are not in the
  corresponding directory but which should nonetheless be imported in that directory's aggregator.

  For example, `Mathlib.lean` should also import `Std` and `Batteries`, so we have
  ``{ `Mathlib ↦ #[`Std, `Batteries] }``.

  Note that this may refer to aggregators in `extraAggregatorModules` in addition to roots of
  `lean_libs` (which gain an aggregator by default, unless mentioned in `excludedLibs`). -/
  extraAggregatorImports : NameMap (Array Name) := {}
  /-- Which libraries of the current package should always be excluded from `mk_all`. -/
  excludedLibs : Array Name := #[]
  /-- Modules (like `Mathlib.Tactic`) which are not roots of any `lean_lib`, but should have a
  corresponding aggregator file. Assumes that (as with `lean_lib` roots) the folder from which the
  given module should import is adjacent to the module, e.g. `mathlib4/Mathlib/Tactic.lean` imports
  the modules in `mathlib4/Mathlib/Tactic/`. -/
  extraAggregatorModules : Array Name := #[]

/-- The config used when in mathlib. -/
def mathlibConfig : Config where
  extraAggregatorImports := .ofArray #[(`Mathlib, #[`Std, `Batteries])] Name.quickCmp
  excludedLibs := #[`Cache, `MathlibTest]
  extraAggregatorModules := #[`Mathlib.Tactic]

open Lake in
/-- Small wrapper for getting the lake workspace. -/
def getWorkspace : IO Lake.Workspace := do
  let (elanInstall?, leanInstall?, lakeInstall?) ← findInstall?
  let config ← MonadError.runEIO <| mkLoadConfig { elanInstall?, leanInstall?, lakeInstall? }
  let some ws ← loadWorkspace config |>.toBaseIO
    | throw <| IO.userError "failed to load Lake workspace"
  return ws

/-- Given a `Config`, find the lake `lean_lib`s to process, erroring if the config excludes
libraries that don't exist. -/
def Config.mkAllLibs (cfg : Config) (pkg : Lake.Package) : IO (Array Lake.LeanLib) := do
  let excludedButNonexistent := cfg.excludedLibs.filter fun excludedLib =>
    !pkg.leanLibs.any (·.name == excludedLib)
  unless excludedButNonexistent.isEmpty do
    throw <| IO.userError s!"The `mk_all` config excludes the following libraries:\n\
      {String.join <| excludedButNonexistent.toList.map (s!"\n  {·.toString (escape := false)}")}\
      \nbut these libraries could not be found among the libraries of the package \
      {pkg.prettyName}. Note: this package contains the libraries:\
      {String.join <| pkg.leanLibs.toList.map (s!"\n  {·.name.toString (escape := false)}")}"
  return pkg.leanLibs.filter (!cfg.excludedLibs.contains ·.name)

/-- The data necessary for updating or creating an aggregator module. -/
structure Aggregator where mkRaw ::
  /-- The name of the (putative) aggregator module, e.g. `Mathlib` or `Mathlib.Tactic`. -/
  name : Name
  /-- The `lean_lib` this appears in. We assume `lib.isLocalModule name`. -/
  lib : Lake.LeanLib
  /-- `← IO.FS.realPath lib.srcDir`. We cache this to avoid `IO` and allow comparing the source
  directory of different aggregators to check for overlaps, after reducing `"."` filename
  components. -/
  realLibSrcDir : System.FilePath

namespace Aggregator

variable (a : Aggregator)

/-- The directory of modules associated with an aggregator, e.g. `{path}/mathlib4/Mathlib`. -/
def dir : System.FilePath := modToFilePath a.lib.srcDir a.name ""

/-- The module filename associated with an aggregator, e.g. `{path}/mathlib4/Mathlib.lean`. -/
def fileName : System.FilePath := modToFilePath a.lib.srcDir a.name "lean"

/-- We have `a₁.lt a₂` if the aggregator module designated by `a₁` might be included in `a₂`. -/
def lt (a₁ a₂ : Aggregator) : Bool :=
  a₁.realLibSrcDir == a₂.realLibSrcDir && a₁.name != a₂.name && a₂.name.isPrefixOf a₁.name

/-- Construct an `Aggregator`. Also checks that the aggregator is a directory. `aggOrigin : String`
is used in the parenthetical `(from {aggOrigin})` to provide better error messages. -/
protected def mkM (name : Name) (lib : Lake.LeanLib) (aggOrigin : String) :
    IO Aggregator := do
  let agg := { name, lib, realLibSrcDir := ← IO.FS.realPath lib.srcDir : Aggregator }
  unless ← agg.dir.isDir do
    throw <| IO.userError s!"Expected the aggregator `{agg.name}` (from {aggOrigin}) to be a \
      directory at path:\n  {agg.dir}"
  return agg

/-- Whether the `Aggregator` must be a `module`. -/
def needsModule : Bool := a.lib.requiresModuleSystem && !a.lib.allowNonModules

/-- Given a putative aggregator `name`, finds the `Aggregator` associated with it. Errors if it does
not already have a corresponding directory (but allows the aggregator module itself to not exist).
`aggOrigin : String` is used in the parenthetical `(from {aggOrigin})` to provide better error
messages. -/
def ofModuleName (pkg : Lake.Package) (name : Name) (aggOrigin : String) : IO Aggregator := do
  -- Note that `isLocalModule` doesn't actually check that a module exists, just that the name
  -- *could* be a module built by this library. This includes modules not imported in the
  -- aggregator.
  let some lib := pkg.leanLibs.findRev? (·.isLocalModule name)
    | throw <| IO.userError s!"Could not find a `lean_lib` in the package {pkg.prettyName} \
      in which the aggregator `{name}` (from {aggOrigin}) could live.\n\
      This package contains the libraries:\
      {String.join <| pkg.leanLibs.toList.map (s!"\n  {·.name.toString (escape := false)}")}"
  Aggregator.mkM name lib (aggOrigin := aggOrigin)

end Aggregator

/-- Makes an array of `Aggregator`s for the roots of the given `LeanLib` which have directories.
Skips those for which no directory exists. -/
def Lake.LeanLib.toAggregators (lib : Lake.LeanLib) : IO (Array Aggregator) :=
  lib.roots.filterMapM fun name => do
    let agg := { name, lib, realLibSrcDir := ← IO.FS.realPath lib.srcDir : Aggregator }
    if ← agg.dir.isDir then return agg else return none

/-- Make the array of aggregators from the `--lib` flag. -/
def mkOnlyAggregators (pkg : Lake.Package) (only : Array String) : IO (Array Aggregator) := do
  let mut aggs := #[]
  for agg in only do
    if let some lib := pkg.leanLibs.findRev? (agg == ·.name.toString (escape := false)) then
      let libRoots ← lib.toAggregators
      unless libRoots.isEmpty do
        aggs := aggs ++ (← lib.toAggregators)
        continue
    -- Fall through to see if this is a module-style aggregator, not a `lean_lib`
    let name := agg.toName
    if name.isAnonymous then
      throw <| IO.userError s!"`{agg}` (from `--lib`) is neither a valid `lean_lib` nor a \
        valid module name."
    -- Add `only`s that are in libs but are not libs
    aggs := aggs.push <|← Aggregator.ofModuleName pkg agg.toName (aggOrigin := "`--lib`")
  return aggs

/-- Returns the `Aggregator`s to process, with the aggregators that may be included as imports in
future aggregators first (e.g. `Mathlib.Tactic` precedes `Mathlib`). -/
def Config.getAggregators (cfg : Config) (pkg : Lake.Package)
    (only? : Option (Array String) := none) :
    IO (Array Aggregator) := do
  let aggs ←
    if let some only := only? then
      mkOnlyAggregators pkg only
    else
      let libs ← cfg.mkAllLibs pkg
      let mut aggs ← libs.flatMapM (·.toAggregators)
      for name in cfg.extraAggregatorModules do
        aggs := aggs.push <|← Aggregator.ofModuleName pkg name
          (aggOrigin := "the `mk_all` config's `extraAggregatorModules")
      pure aggs
  return aggs.qsort (·.lt ·)

/-- Generates and writes an `Aggregator` file to disk, printing logs to stdout. Returns `true` if
it performed an update and `false` if the resulting file was unchanged. -/
def Aggregator.write (cfg : Config)
    (git : Bool) (check : Bool) (forceModule : Bool) (clobber : Bool)
    (agg : Aggregator) : IO Bool := do
  let fileName := agg.fileName
  -- The existing state of parsing the header. This is `none` if the file does not exist.
  let existing? ← if !(← pathExists fileName) then pure none else do
    let existingContent ← IO.FS.readFile fileName
    let s := ParseImports.main existingContent (ParseImports.whitespace existingContent {})
    if let some err := s.error? then
      let fileMap := existingContent.toFileMap
      let pos := fileMap.toPosition s.pos
      let err := s!"{fileName}:{pos.line}:{pos.column}: {err}"
      throw <| IO.userError s!"\
        Could not parse the header of `{agg.name}`:\n  {err}\n\
        Fix or delete the file, then re-run `mk_all`\
        {if agg.needsModule then "" else
          " (with `--module` if you want the aggregator file to use the module system)"}."
    else
      pure <| some (existingContent, s)
  -- If `--module` was passed explicitly, honor it. If the library requires the module system,
  -- use `module`. Otherwise, if the aggregator file already exists, infer whether it uses the
  -- module system; if not, default to plain.
  let useModule := forceModule || agg.needsModule || existing?.any (·.2.isModule)
  let mut allMods ← getAllModulesSorted git agg.dir (srcDir := agg.realLibSrcDir)
  -- Prepend extra mods for this aggregator
  if let some extraMods := cfg.extraAggregatorImports.get? agg.name then
    allMods := extraMods ++ allMods
  -- Preserve the runtime/elaboration boundary when regenerating an aggregator.
  let metaImports := existing?.map (·.2.imports.filter (·.isMeta) |>.map (·.module)) |>.getD #[]
  let newFileContent := s!"\
    {if useModule then "module -- shake: keep-all -- deprecated_module: ignore\n\n" else ""}\
    {"\n".intercalate <| Array.toList <| allMods.map fun mod => s!"\
      {if useModule then "public " else ""}\
      {if metaImports.contains mod then "meta " else ""}\
      import {mod}"}\
    \n"
  if let some (existingContent, s) := existing? then
    if existingContent != newFileContent then
      let wouldBeClobbered := existingContent.rawEndPos != s.pos
      if !clobber && wouldBeClobbered then
        IO.eprintln s!"The aggregator file `{agg.name}` at '{fileName}' contains more than \
          just imports. Are you sure you want to replace it with a generated file? If so, run \
          `lake exe mk_all{if git then " --git" else ""} --clobber` to update it."
      else if check then
        IO.println s!"The aggregator file `{agg.name}` at '{fileName}' \
          {if wouldBeClobbered then "would be successfully clobbered" else "is out of date"}: \
          run `lake exe mk_all\
            {if git then " --git" else ""}\
            {if wouldBeClobbered then " --clobber" else ""}` to update it"
      -- If clobbering or if (as expected) the generated file is entirely header, proceed.
      -- TODO: should we also have an `extend` option which only overwrites the header?
      else
        IO.println s!"{if wouldBeClobbered then "Clobbering" else "Updating"} \
          `{agg.name}` at '{fileName}'"
        IO.FS.writeFile fileName newFileContent
    else
      return false -- This is the one case in which we do not need to update
  else
    if check then
      IO.println s!"Aggregator file `{agg.name}` does not exist at '{fileName}'"
    else
      IO.println s!"Creating aggregator file `{agg.name}` at '{fileName}'"
      IO.FS.writeFile fileName newFileContent
  return true -- All paths here involve updating the file

end MkAll

open IO.FS IO.Process Name Cli MkAll in
/-- Implementation of the `mk_all` command line program.
The exit code is the number of files that the command updates/creates. -/
def mkAllCLI (args : Parsed) : IO UInt32 := do
  -- Check whether the `--git` flag was set
  let git := (args.flag? "git").isSome
  -- Check whether we only verify the files, or update them in-place.
  let check := (args.flag? "check").isSome
  -- If `--module` is passed, force module style; otherwise infer from the existing
  -- aggregator file (when present), or default to plain.
  let forceModule := (args.flag? "module").isSome
  -- Whether to overwrite files that are not just headers.
  let clobber := (args.flag? "clobber").isSome
  -- Check whether the `--lib` flag was set. If so, process the aggregator files specified.
  -- Else process all the libraries of the current (`root`) package.
  let onlyLibs? := args.flag? "lib" |>.map fun lib => lib.as! (Array String)
  let pkg := (← getWorkspace).root
  -- TODO: read config from json
  let cfg := if pkg.origName == `mathlib then mathlibConfig else {}
  let aggs ← cfg.getAggregators pkg (only? := onlyLibs?)
  let mut numUpdates : UInt32 := 0
  for agg in aggs do
    if ← agg.write cfg git check forceModule clobber then
      numUpdates := numUpdates + 1
  if numUpdates == 0 then
    IO.println "No update necessary"
  -- Make sure to return an exit code of at most 125, so this return value can be used further
  -- in shell scripts.
  return min numUpdates 125

open Cli in
/-- Setting up command line options and help text for `lake exe mk_all`. -/
def mkAll : Cmd := `[Cli|
  mk_all VIA mkAllCLI; ["0.0.1"]
  "Generate a Lean file importing all the Lean files of an adjacent folder (e.g. `Mathlib.lean`
   from `Mathlib/`, including nested subdirectories). \
   By default, `mk_all` generates the root files of the current package's Lean libraries \
   (as long as a folder is adjacent). \
   Arbitrary aggregator files that are not the root of a Lean library may also be generated via
   `--lib`, e.g. `lake exe mk_all --lib Mathlib.Tactic,Mathlib.Foo.Bar,Mathlib.Baz`."

  FLAGS:
    lib : Array String;
             "Create or update a module importing all Lean files from the specified \
              library or subfolder(s). Multiple libraries may be provided and separated by commas. \
              Module-style names of directories that are not actual `lean_libs` may also be used \
              (e.g. `Mathlib.Tactic`)."
    git;     "Use the folder content information from git."
    check;   "Only check if the files are up-to-date; print an error if not"
    module;  "Force the aggregator file to be generated as a `module` with `public` imports. \
              When this flag is omitted, a `module` is used if the library of the associated file \
              requires the module system or the existing file is already a module. Otherwise, this \
              defaults to a non-module import."
    clobber; "Overwrite not only an out-of-date file, but a file with content besides just the
              header."
]

end Mathlib.Scripts

/-- The entrypoint to the `lake exe mk_all` command. -/
public def main (args : List String) : IO UInt32 := Mathlib.Scripts.mkAll.validate args
