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

`cache put --lake` and `cache get --lake` transfer the outputs of mathlib and of its dependencies
in the format of Lake's cache (`lake cache`). `MATHLIB_CACHE_LAKE=1` selects `--lake` for these
commands. Every package keeps its artifacts and its revision files under its own scope,
`mathlib4/<name>/<toolchain-slug>`:

    artifacts/mathlib4/<name>/<toolchain-slug>/<content-hash>.art
    revisions/mathlib4/<name>/<toolchain-slug>/<mathlib-sha>.jsonl

`<name>` is the package name, `mathlib` for mathlib. The revision file of every package is named
by the mathlib commit, not by the package's own commit. The mathlib commit fixes the revisions of
all the packages in its manifest, so a revision file holds exactly the outputs of one build. Two
mathlib commits that pin one aesop revision against different batteries revisions therefore keep
separate revision files, and an artifact with identical bytes is stored once.

Lake stores a downloaded revision file as `revisions/<name>/<rev>.jsonl` in its local cache, and
reuses it. With the mathlib commit as `<rev>`, the local file also identifies exactly one build.

`put` signs its uploads with the S3 credentials of `cache put` (`getS3Auth`), so it accepts a
temporary credential with a session token. `get` makes the calls of `lake cache get` with the
revision file and the artifacts under these scopes.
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

/-- The public download root of `get`: the bucket that mathlib's CI publishes to. -/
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

/-- Resolves the target. `rev?` is a git ref of the Mathlib checkout of `CacheM`, `HEAD` when
absent. The toolchain slug comes from the `lean-toolchain` of the workspace in the current
directory, which names the toolchain that builds with the outputs. -/
def resolveTarget (rev? : Option String) : CacheM Target := do
  let rev ← resolveGitRef (rev?.getD "HEAD")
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
revision file therefore finds its artifacts. An artifact that is already present is not
overwritten. A revision file is.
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

Lake downloads the build archive of a dependency from Reservoir or from a GitHub release when the
dependency has no build directory. `get` creates the build directory of every package of mathlib's
workspace, so Lake builds these packages only from Lake's cache and from source.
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
    let some map ← runLogger (service.downloadRevisionOutputs? target.rev cache name scope (force := force))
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
`--` options of the command line. `--scope=REF` selects the mathlib commit, `HEAD` by default.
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
