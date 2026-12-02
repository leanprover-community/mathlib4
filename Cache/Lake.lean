/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

public import Cache.Upload
public import Lake.Config.Cache
public import Lake.Load.Manifest
import Cache.Cli
import Cache.Env

/-!
# Lake's cache, keyed by the mathlib commit

`cache put --lake` and `cache get --lake` transfer the outputs of mathlib and of the packages in
its manifest in the format of Lake's cache (`lake cache`). Every package has its own scope:

    artifacts/mathlib4/<name>/<toolchain-slug>/<content-hash>.art
    revisions/mathlib4/<name>/<toolchain-slug>/<mathlib-commit>.jsonl

The revision file of every package has the name of the mathlib commit. `put` uploads with the S3
credentials of `cache put` (`getS3Auth`), which can include a session token. `get` calls the Lake
functions that `lake cache get` calls, with these scopes. `Cache/README.md` explains the layout,
the keying of the dependencies, and the Lake changes that would replace this module.
-/

public section

namespace Cache.LakeCache

open Lake System Cache.IO Cache.Requests

/-- The package name of mathlib in the cache layout and in Lake's local cache. -/
def mathlibName : String := "mathlib"

/-- The file that `lake cache stage` writes in a staging directory. -/
def stagedOutputsFile : FilePath := "outputs.jsonl"

/-- The directory name of a toolchain: every character outside `A-Za-z0-9._-` becomes `-`. -/
def toolchainSlug (toolchain : String) : String :=
  toolchain.trimAscii.copy.map fun c =>
    if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '-'

/-- The first component of every scope. -/
def scopePrefix : String := "mathlib4"

/-- The scope of one package: its artifacts and its revision files. -/
def packageScope (name slug : String) : String :=
  s!"{scopePrefix}/{name}/{slug}"

/-- The default download root of `get`. Mathlib CI publishes to it. -/
def defaultGetURL : String := "https://lakecache.mathlib.org"

/-- The URL of an artifact under `root`. Lake names every remote artifact `<hash>.art`, whatever
the extension of the local file. -/
def artifactURL (root scope : String) (descr : ArtifactDescr) : String :=
  s!"{root}/artifacts/{scope}/{descr.hash.hex}.art"

/-- The URL of a revision file under `root`. -/
def revisionURL (root scope rev : String) : String :=
  s!"{root}/revisions/{scope}/{rev}.jsonl"

/-- The commit and the toolchain slug that select the revision files. -/
structure Target where
  rev : String
  slug : String

/-- The revision of mathlib that the manifest `manifestFile` pins: the `rev` of its Git entry named
`mathlib`. `none` when the manifest is missing, or has no such entry, as in mathlib's own manifest. -/
def manifestRev? (manifestFile : FilePath := "lake-manifest.json") : IO (Option String) := do
  let some manifest ← Lake.Manifest.load? manifestFile
    | return none
  for entry in manifest.packages do
    if entry.prettyName == mathlibName then
      if let .git (rev := rev) .. := entry.src then
        return some rev
  return none

/--
Resolves the target. The mathlib commit is:

* `scope?` when it is a full commit SHA;
* `scope?` resolved by git in the mathlib checkout of `CacheM`, for any other ref;
* without `scope?`, the revision that the manifest of the workspace in the current directory pins
  (`manifestRev?`), so a project that requires mathlib needs no Git repository;
* otherwise, the `HEAD` commit of the mathlib checkout.

The toolchain slug comes from the `lean-toolchain` of the workspace in the current directory, which
names the toolchain that builds with the outputs.
-/
def resolveTarget (scope? : Option String) : CacheM Target := do
  let rev ← match scope? with
    | some ref => if GitRev.isFullSha1 ref then pure ref else resolveGitRef ref
    | none => do
      match ← manifestRev? with
      | some rev => pure rev
      | none => resolveGitRef "HEAD"
  let toolchain ← IO.FS.readFile "lean-toolchain"
  return { rev, slug := toolchainSlug toolchain }

/-- Runs a Lake logging action, and throws if it fails. -/
def runLogger (x : LoggerIO α) : IO α := do
  let some a ← x.toBaseIO
    | throw <| IO.userError "the Lake cache operation failed"
  return a

/-- The packages that `dir` stages: each subdirectory with an `outputs.jsonl`, by name, mathlib
last. -/
def stagedPackages (dir : FilePath) : IO (Array (String × FilePath)) := do
  let mut pkgs := #[]
  for entry in ← dir.readDir do
    if (← entry.path.isDir) && (← (entry.path / stagedOutputsFile).pathExists) then
      pkgs := pkgs.push (entry.fileName, entry.path)
  let sorted := pkgs.qsort (·.1 < ·.1)
  return sorted.filter (·.1 != mathlibName) ++ sorted.filter (·.1 == mathlibName)

/--
Uploads the packages that `stagingDir` stages, one subdirectory per package, as
`lake cache stage` writes it. The upload root is `MATHLIB_LAKE_CACHE_PUT_URL`, an S3 URL of the
form `https://endpoint/bucket[/prefix]`.

All artifacts go first, and then the revision files, mathlib's last. A reader that finds a
revision file therefore finds its artifacts. `put` skips an artifact that the bucket already
holds, and overwrites a revision file.
-/
def put (stagingDir : FilePath) (target : Target) : CacheM Unit := do
  let some root := normalizeBaseURL (← IO.getEnv "MATHLIB_LAKE_CACHE_PUT_URL")
    | throw <| IO.userError "cache lake put needs MATHLIB_LAKE_CACHE_PUT_URL"
  discard (IO.ofExcept (s3EndpointSplit root))
  let signArgs := s3CurlArgs (← getS3Auth) (← getS3Region)
  discard <| validateCurl (upload := true)
  let pkgs ← stagedPackages stagingDir
  if pkgs.isEmpty then
    throw <| IO.userError s!"{stagingDir} stages no package: no subdirectory has an \
      {stagedOutputsFile}"
  let config := curlConfigIn stagingDir
  for (name, dir) in pkgs do
    let scope := packageScope name target.slug
    let map ← runLogger (CacheMap.load (dir / stagedOutputsFile) (platformIndependent := true))
    let descrs ← runLogger map.collectOutputDescrs
    let uploads ← descrs.mapM fun descr => do
      let file := dir / descr.relPath
      unless ← file.pathExists do
        throw <| IO.userError s!"{file}: the staged artifact is missing"
      return (file, artifactURL root scope descr)
    putFilesViaCurl s!"{root}/artifacts/{scope}" uploads config (overwrite := false)
      (signArgs ++ #["-H", s!"Content-Type: {CacheService.artifactContentType}"])
  for (name, dir) in pkgs do
    let scope := packageScope name target.slug
    putFilesViaCurl s!"{root}/revisions/{scope}"
      #[(dir / stagedOutputsFile, revisionURL root scope target.rev)] config (overwrite := true)
      (signArgs ++ #["-H", s!"Content-Type: {CacheService.mapContentType}"])

/-- The packages that `get` downloads: mathlib and the packages of mathlib's manifest. -/
def packageNames : CacheM (Array String) := do
  let entries ← Lake.Manifest.tryLoadEntries ((← read).mathlibDepPath / "lake-manifest.json")
  return #[mathlibName] ++ entries.map (·.name.toString (escape := false))

/-- The build directory of each dependency in the manifest of the workspace in the current
directory, by package name. The directory is the default `.lake/build` of the package, which every
package of mathlib's workspace uses. -/
def dependencyBuildDirs : IO (Std.HashMap String FilePath) := do
  let some manifest ← Lake.Manifest.load? "lake-manifest.json"
    | return {}
  let pkgsDir := manifest.packagesDir?.getD defaultPackagesDir
  return manifest.packages.foldl (init := {}) fun dirs entry =>
    let pkgDir := match entry.src with
      | .git (subDir? := some subDir) .. => pkgsDir / entry.dirName / subDir
      | .git .. => pkgsDir / entry.dirName
      | .path dir _ => dir
    dirs.insert entry.dirName (pkgDir / defaultBuildDir)

/--
Downloads the revision file and the artifacts of every package into Lake's cache for the
workspace in the current directory: `LAKE_CACHE_DIR`, which `lake exe` and `lake env` set to that
cache, and `.lake/cache` when it is empty or unset.
The download root is `MATHLIB_LAKE_CACHE_GET_URL`, `defaultGetURL` when it is empty or unset.

A missing revision file of mathlib is an error. A missing revision file of a dependency is a
warning, and that dependency builds from source. With `force := true`, `get` downloads the revision
files and the artifacts again, also when Lake's cache holds them.

Lake can download the build archive of a dependency from Reservoir or from a GitHub release when
the dependency has no build directory. `get` creates the build directory of every package of
mathlib's workspace, so Lake builds these packages only from Lake's cache and from source.
-/
def get (target : Target) (force := false) : CacheM Unit := do
  let root := (normalizeBaseURL (← IO.getEnv "MATHLIB_LAKE_CACHE_GET_URL")).getD defaultGetURL
  let cacheDir := (← getEnvNonEmpty "LAKE_CACHE_DIR").getD ".lake/cache"
  let cache : Lake.Cache := ⟨cacheDir⟩
  let service := CacheService.downloadService s!"{root}/artifacts" s!"{root}/revisions"
  let buildDirs ← dependencyBuildDirs
  for name in ← packageNames do
    if let some dir := buildDirs[name]? then
      IO.FS.createDirAll dir
    let scope := CacheServiceScope.ofString (packageScope name target.slug)
    let some map ←
        runLogger (service.downloadRevisionOutputs? target.rev cache name scope (force := force))
      | if name == mathlibName then
          throw <| IO.userError s!"the Lake cache has no outputs of {name} for \
            commit {target.rev}"
        else
          IO.eprintln s!"Warning: the Lake cache has no outputs of {name} for commit \
            {target.rev}; {name} builds from source"
          continue
    cache.writeMap name map (remoteScope? := some scope)
    runLogger (do service.downloadArtifacts (← map.collectOutputDescrs) cache scope force)

/-- The environment variable that selects `--lake` for `get`, `get!` and `put`. -/
def lakeEnvVar : String := "MATHLIB_CACHE_LAKE"

/-- The commands that accept `--lake`. -/
def lakeCommands : List String := ["get", "get!", "put"]

/-- Whether `cache` runs `command` on Lake's cache: `--lake` is in `options`, or `command` accepts
`--lake` and `MATHLIB_CACHE_LAKE` is on. -/
def selected (command : String) (options : List String) : IO Bool := do
  if Cli.parseFlagOpt "lake" options then
    return true
  return lakeCommands.contains command && (← getEnvFlag lakeEnvVar (ifUnset := false))

/--
Runs a command of `cache` on Lake's cache. `args` are the positional arguments and `options` the
`--` options of the command line. `--scope=REF` selects the mathlib commit (`resolveTarget`).
`put` uploads the staging directory of `--staging-dir=DIR`.
-/
def main (args options : List String) : CacheM Unit := do
  let viaEnv := !Cli.parseFlagOpt "lake" options
  let fail {α} (msg : String) : CacheM α := do
    IO.eprintln msg
    if viaEnv then
      IO.eprintln s!"Note: {lakeEnvVar} selects `--lake` for {", ".intercalate lakeCommands}."
    IO.Process.exit 1
  for o in options do
    unless o == "--lake" || o.startsWith "--scope=" || o.startsWith "--staging-dir=" do
      fail s!"The option '{o}' does not work with `--lake`.\n\
        Note: `--lake` accepts `--scope=REF` and `--staging-dir=DIR`."
  let target ← resolveTarget (← Cli.parseNamedOpt "scope" options)
  match args with
  | ["get"] => get target
  | ["get!"] => get target (force := true)
  | ["put"] =>
    let some dir ← Cli.parseNamedOpt "staging-dir" options
      | fail "`cache put --lake` needs `--staging-dir=DIR`."
    put dir target
  | "get" :: _ | "get!" :: _ =>
    fail "`cache get --lake` takes no module or file arguments.\n\
      Note: `--lake` downloads the outputs of every package of mathlib's workspace."
  | cmd :: _ =>
    fail s!"The command '{cmd}' does not work with `--lake`.\n\
      Note: `--lake` works with {", ".intercalate lakeCommands}."
  | [] => fail "`--lake` needs a command."

end Cache.LakeCache
