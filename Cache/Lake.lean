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
its manifest in the format of Lake's cache (`lake cache`). Every package has an artifact scope, and
a revision scope for each mathlib commit:

    artifacts/mathlib4/<name>/<toolchain-slug>/<content-hash>.art
    revisions/mathlib4/<name>/<toolchain-slug>/<mathlib-commit>/<package-revision>.jsonl

`<package-revision>` is the revision of the package that mathlib's manifest pins, and the mathlib
commit for mathlib. `put` uploads with the S3 credentials of `cache put` (`getS3Auth`), which can
include a session token. `get` calls the Lake functions that `lake cache get` calls, with these
scopes. `Cache/README.md` explains the layout, the keying of the dependencies, and the Lake changes
that would replace this module.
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

/-- The artifact scope of a package. -/
def artifactScope (name slug : String) : String :=
  s!"{scopePrefix}/{name}/{slug}"

/-- The revision scope of a package in the build of the mathlib commit `commit`. -/
def revisionScope (name slug commit : String) : String :=
  s!"{artifactScope name slug}/{commit}"

/-- The default download root of `get`. Mathlib CI publishes to it. -/
def defaultGetURL : String := "https://lakecache.mathlib.org"

/-- The URL of an artifact under `root`. Lake names every remote artifact `<hash>.art`, whatever
the extension of the local file. -/
def artifactURL (root scope : String) (descr : ArtifactDescr) : String :=
  s!"{root}/artifacts/{scope}/{descr.hash.hex}.art"

/-- The URL of the revision file of the package revision `rev` under `root`. -/
def revisionURL (root scope rev : String) : String :=
  s!"{root}/revisions/{scope}/{rev}.jsonl"

/-- The mathlib commit and the toolchain slug that select the revision files. -/
structure Target where
  rev : String
  slug : String

/-- The revision of mathlib that the manifest `manifestFile` pins: the `rev` of its Git entry named
`mathlib`. `none` when the manifest is missing or has no such entry, as in mathlib's own
manifest. -/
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

/-- The packages of mathlib's workspace and their revisions: mathlib at `commit`, and every Git
package of the manifest of the mathlib checkout of `CacheM` at the revision that it pins. -/
def packageRevs (commit : String) : CacheM (Array (String × String)) := do
  let entries ← Lake.Manifest.tryLoadEntries ((← read).mathlibDepPath / "lake-manifest.json")
  let deps := entries.filterMap fun entry =>
    match entry.src with
    | .git (rev := rev) .. => some (entry.prettyName, rev)
    | .path .. => none
  return #[(mathlibName, commit)] ++ deps

/--
Uploads the packages that `stagingDir` stages, one subdirectory per package, as
`lake cache stage` writes it. The upload root is `MATHLIB_LAKE_CACHE_PUT_URL`, an S3 URL of the
form `https://endpoint/bucket[/prefix]`.

All artifacts go first, and then the revision files, mathlib's last. A reader that finds a
revision file therefore finds its artifacts. `put` skips an artifact that the bucket already
holds, and overwrites a revision file. Every staged package must be mathlib or a Git package of
mathlib's manifest, which gives its revision (`packageRevs`).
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
  let revs := Std.HashMap.ofList (← packageRevs target.rev).toList
  for (name, _) in pkgs do
    unless revs.contains name do
      throw <| IO.userError s!"{stagingDir / name}: {name} is not a Git package of mathlib's \
        manifest"
  let config := curlConfigIn stagingDir
  for (name, dir) in pkgs do
    let scope := artifactScope name target.slug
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
    let scope := revisionScope name target.slug target.rev
    putFilesViaCurl s!"{root}/revisions/{scope}"
      #[(dir / stagedOutputsFile, revisionURL root scope revs[name]!)] config (overwrite := true)
      (signArgs ++ #["-H", s!"Content-Type: {CacheService.mapContentType}"])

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
cache. Lake chooses the directory, for example a cache of the toolchain under elan, so `get` fails
when `LAKE_CACHE_DIR` is empty or unset.
The download root is `MATHLIB_LAKE_CACHE_GET_URL`, `defaultGetURL` when it is empty or unset.

`get` downloads the packages of `packageRevs`. Lake keeps the local copy of a revision file at
`revisions/<name>/<mathlib-commit>/<package-revision>.jsonl` in its cache. A missing revision file
of mathlib is an error. A missing revision file of a dependency is a warning, and that dependency
builds from source. With `force := true`, `get` downloads the revision
files and the artifacts again, also when Lake's cache holds them.

Lake can download the build archive of a dependency from Reservoir or from a GitHub release when
the dependency has no build directory. `get` creates the build directory of every package of
mathlib's workspace, so Lake builds these packages only from Lake's cache and from source.
-/
def get (target : Target) (force := false) : CacheM Unit := do
  let root := (normalizeBaseURL (← IO.getEnv "MATHLIB_LAKE_CACHE_GET_URL")).getD defaultGetURL
  let some cacheDir ← getEnvNonEmpty "LAKE_CACHE_DIR"
    | throw <| IO.userError "`cache get --lake` needs LAKE_CACHE_DIR.\n\
        Note: `lake exe` and `lake env` set it to the Lake cache of the workspace.\n\
        Hint: run `lake exe cache get --lake`."
  let cache : Lake.Cache := ⟨cacheDir⟩
  let service := CacheService.downloadService s!"{root}/artifacts" s!"{root}/revisions"
  let buildDirs ← dependencyBuildDirs
  for (name, rev) in ← packageRevs target.rev do
    if let some dir := buildDirs[name]? then
      IO.FS.createDirAll dir
    let artScope := CacheServiceScope.ofString (artifactScope name target.slug)
    let revScope := CacheServiceScope.ofString (revisionScope name target.slug target.rev)
    let some map ← runLogger <|
        service.downloadRevisionOutputs? rev cache s!"{name}/{target.rev}" revScope (force := force)
      | if name == mathlibName then
          throw <| IO.userError s!"the Lake cache has no outputs of {name} for \
            commit {target.rev}"
        else
          IO.eprintln s!"Warning: the Lake cache has no outputs of {name} for commit \
            {target.rev}; {name} builds from source"
          continue
    cache.writeMap name map (remoteScope? := some artScope)
    runLogger (do service.downloadArtifacts (← map.collectOutputDescrs) cache artScope force)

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
