/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

public import Cache.Upload
public import Lake.Config.Cache
public import Lake.Load.Manifest
import Lake.Load.Workspace
import Cache.Cli
import Cache.Env

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lake's cache, keyed by the mathlib commit

`cache put --lake-cache` and `cache get --lake-cache` transfer the outputs of mathlib and of the
packages in its manifest in the format of Lake's cache (`lake cache`). Every package has an artifact
scope, and a revision scope for each mathlib commit:

```
artifacts/mathlib4/<name>/<toolchain-slug>/<content-hash>.art
revisions/mathlib4/<name>/<toolchain-slug>/<mathlib-commit>/<package-revision>.jsonl
```

`<package-revision>` is the revision of the package that mathlib's manifest pins, and the mathlib
commit for mathlib. `put` uploads with the S3 credentials of `cache put` (`getS3Auth`), which can
include a session token. `get` calls the Lake functions of `lake cache get` with these scopes.

The outputs of a dependency depend on the packages that it imports, so the revision scope of every
package contains the mathlib commit. A revision file thus holds the outputs of exactly one build.
-/

public section

namespace Cache.LakeCache

open Lake System Cache.IO Cache.Requests

/-- The package name of mathlib in the cache layout and in Lake's local cache. -/
def mathlibName : String := "mathlib"

/-- The file that `lake cache stage` writes in a staging directory. -/
def stagedOutputsFile : FilePath := "outputs.jsonl"

/-- The directory name of a toolchain. Lake's `normalizeToolchain` gives one name to the spellings
that elan resolves to the same toolchain, such as `v4.37.0` and `leanprover/lean4:v4.37.0`. Then
every character outside `A-Za-z0-9._-` becomes `-`. -/
def toolchainSlug (toolchain : String) : String :=
  (normalizeToolchain toolchain.trimAscii.copy).map fun c =>
    if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '-'

/-- The first component of every scope. -/
def scopePrefix : String := "mathlib4"

/-- The artifact scope of a package. -/
def artifactScope (name slug : String) : String :=
  s!"{scopePrefix}/{name}/{slug}"

/-- The revision scope of a package in the build of the mathlib commit `commit`. -/
def revisionScope (name slug commit : String) : String :=
  s!"{artifactScope name slug}/{commit}"

/-- The cache service that mathlib's lakefile declares. Both `get` and `lake build` resolve this
name through Lake's configuration. The mappings that `get` writes name it as well. -/
def serviceName : String := "mathlib-lakecache"

/-- The URL of an artifact under `root`. Lake names every remote artifact `<hash>.art`, whatever
the extension of the local file. -/
def artifactURL (root scope : String) (descr : ArtifactDescr) : String :=
  s!"{root}/artifacts/{scope}/{descr.hash.hex}.art"

/-- The URL of the revision file of the package revision `rev` under `root`. -/
def revisionURL (root scope rev : String) : String :=
  s!"{root}/revisions/{scope}/{rev}.jsonl"

/-- Whether `s` is a full commit SHA in lower case. Only such a value goes into a URL or a local
path. -/
def isCommitSha (s : String) : Bool :=
  s.length == 40 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Resolves the git ref `ref` to the full SHA of a commit in the mathlib checkout of `CacheM`.
Throws when `ref` names no commit. -/
def resolveCommit (ref : String) : CacheM String := do
  let out ← IO.Process.output {
    cmd := "git"
    args := #["rev-parse", "--verify", "--quiet", "--end-of-options", ref ++ "^{commit}"]
    cwd := (← read).mathlibDepPath }
  let sha := out.stdout.trimAscii.toString
  unless out.exitCode == 0 && isCommitSha sha do
    throw <| IO.userError s!"'{ref}' names no commit of the mathlib checkout."
  return sha

/-- The mathlib commit and the toolchain slug that select the revision files. -/
structure Target where
  rev : String
  slug : String
  /-- The name of mathlib in the workspace manifest. Lake keeps the mappings of a package under
  the name that the workspace gives it. -/
  name : String := mathlibName

/-- The name and the revision of the Git entry of mathlib in the manifest entries `entries`. A
workspace can require mathlib under any name, so the entry is the one that pins `head?`, the `HEAD`
commit of the mathlib checkout. Without `head?`, or when no entry pins it, the entry is the one
named `mathlib`. `none` when no entry matches, as in mathlib's own manifest. -/
def mathlibEntry? (entries : Array PackageEntry) (head? : Option String) :
    Option (String × String) :=
  let gitEntries := entries.filterMap fun entry =>
    match entry.src with
    | .git (rev := rev) .. => some (entry.prettyName, rev)
    | .path .. => none
  (head?.bind fun head => gitEntries.find? (·.2 == head)) <|>
    gitEntries.find? (·.1 == mathlibName)

/--
Resolves the target. The mathlib commit is:

* `scope?` when it is a full commit SHA in lower case;
* `scope?` resolved by git to a commit of the mathlib checkout of `CacheM`, for any other ref;
* without `scope?`, the revision of mathlib's entry in the manifest of the workspace in the current
  directory (`mathlibEntry?`);
* otherwise, the `HEAD` commit of the mathlib checkout.

The name of mathlib is the name of that entry, else `mathlib`. The `HEAD` commit that selects the
entry is best effort: when git cannot read the checkout, the entry named `mathlib` is mathlib's, so
a project that requires mathlib under that name needs no Git repository.

The toolchain slug comes from the `lean-toolchain` of the workspace in the current directory, which
names the toolchain that builds with the outputs.
-/
def resolveTarget (scope? : Option String) : CacheM Target := do
  let head? ← try some <$> resolveCommit "HEAD" catch _ => pure none
  let entries := (← Lake.Manifest.load? "lake-manifest.json").map (·.packages) |>.getD #[]
  let entry? := mathlibEntry? entries head?
  let rev ← match scope?, entry?, head? with
    | some ref, _, _ => if isCommitSha ref then pure ref else resolveCommit ref
    | none, some (_, rev), _ =>
      unless isCommitSha rev do
        throw <| IO.userError s!"lake-manifest.json pins mathlib at '{rev}', which is not a \
          full commit SHA."
      pure rev
    | none, none, some head => pure head
    | none, none, none => resolveCommit "HEAD"
  let toolchain ← try IO.FS.readFile "lean-toolchain" catch _ =>
    throw <| IO.userError "`--lake-cache` needs the file lean-toolchain in the current directory.\n\
      Note: run the command in the root directory of the workspace."
  return { rev, slug := toolchainSlug toolchain, name := entry?.map (·.1) |>.getD mathlibName }

/-- Runs a Lake logging action with the log configuration `cfg`, and throws if it fails. -/
def runLogger (x : LoggerIO α) (cfg : LogConfig := {}) : IO α := do
  let some a ← x.toBaseIO cfg
    | throw <| IO.userError "the Lake cache operation failed"
  return a

/-- Resolve the same named service as `lake build`, including user and package configuration.
Lake's loader reads `LAKE_CONFIG`, or `~/.lake/config.toml` by default. -/
def downloadService : IO CacheService := do
  let (elan?, lean?, lake?) ← findInstall?
  let some lean := lean?
    | throw <| IO.userError "cannot find the Lean installation"
  let some lake := lake?
    | throw <| IO.userError "cannot find the Lake installation"
  let lakeEnv ← (Env.compute lake lean elan?).toIO IO.userError
  let ws ← runLogger <| loadWorkspace {
    lakeEnv, wsDir := ← IO.Process.getCurrentDir, updateToolchain := false }
  let some service := ws.findCacheService? serviceName
    | throw <| IO.userError s!"Lake cache service '{serviceName}' is not configured."
  return service

/-- Runs `x`, Lake's download of the `total` artifacts of the package `name`, and throws if it
fails. Lake logs each downloaded artifact at the level `info`. One progress line replaces these
entries and ends with the number of downloads. The line updates every 100 ms in a terminal and
every 5 s otherwise, because a CI log shows each update on a separate line. Lake's warnings and
errors pass through. -/
def downloadWithProgress (name : String) (total : Nat) (x : LoggerIO α) : IO α := do
  let stdout ← IO.getStdout
  let clearLine := if (← IO.getEnv "TERM").isSome then "\x1b[K" else ""
  let interval := if ← stdout.isTty then 100 else 5000
  let passThrough : MonadLog BaseIO ← ({ outLv := .warning } : LogConfig).getLogger
  let done ← IO.mkRef 0
  let last ← IO.mkRef (← IO.monoMsNow)
  -- Whether a progress line without a line break is on the screen.
  let lineOpen ← IO.mkRef false
  let logger : MonadLog BaseIO := ⟨fun e => do
    if e.level matches .info && e.message.contains "downloaded artifact" then
      let n ← done.modifyGet fun n => (n + 1, n + 1)
      let now ← IO.monoMsNow
      if now - (← last.get) ≥ interval then
        last.set now
        lineOpen.set true
        discard <| (do
          stdout.putStr s!"\r{name}: downloaded {n}/{total} artifacts{clearLine}"
          stdout.flush).toBaseIO
    else
      if ← lineOpen.get then
        lineOpen.set false
        discard <| (do stdout.putStrLn ""; stdout.flush).toBaseIO
      passThrough.logEntry e⟩
  let result ← (x.run logger).toBaseIO
  let downloaded ← done.get
  let .ok a := result
    | if ← lineOpen.get then stdout.putStrLn ""
      throw <| IO.userError "the Lake cache operation failed"
  stdout.putStrLn
    s!"\r{name}: {total} artifacts in Lake's cache ({downloaded} downloaded){clearLine}"
  return a

/-- The packages that `dir` stages: each subdirectory with an `outputs.jsonl`, by name, mathlib
last. -/
def stagedPackages (dir : FilePath) : IO (Array (String × FilePath)) := do
  let mut pkgs := #[]
  for entry in ← dir.readDir do
    if (← entry.path.isDir) && (← (entry.path / stagedOutputsFile).pathExists) then
      pkgs := pkgs.push (entry.fileName, entry.path)
  let (mathlib, deps) := pkgs.partition (·.1 == mathlibName)
  return deps.qsort (·.1 < ·.1) ++ mathlib

/-- The packages of mathlib's workspace and their revisions: mathlib at `commit`, and every Git
package of the manifest of the mathlib checkout of `CacheM` at the revision that it pins. -/
def packageRevs (commit : String) : CacheM (Array (String × String)) := do
  let entries ← Lake.Manifest.tryLoadEntries ((← read).mathlibDepPath / "lake-manifest.json")
  let deps := entries.filterMap fun entry =>
    match entry.src with
    | .git (rev := rev) .. => some (entry.prettyName, rev)
    | .path .. => none
  for (name, rev) in deps do
    unless isCommitSha rev do
      throw <| IO.userError s!"mathlib's lake-manifest.json pins {name} at '{rev}', which is \
        not a full commit SHA."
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
    | throw <| IO.userError "`cache put --lake-cache` needs MATHLIB_LAKE_CACHE_PUT_URL."
  discard (IO.ofExcept (s3EndpointSplit root))
  let signArgs := s3CurlArgs (← getS3Auth) (← getS3Region)
  discard <| validateCurl (upload := true)
  let pkgs ← stagedPackages stagingDir
  if pkgs.isEmpty then
    throw <| IO.userError s!"{stagingDir} stages no package: no subdirectory has an \
      {stagedOutputsFile}"
  let revs := Std.HashMap.ofArray (← packageRevs target.rev)
  for (name, _) in pkgs do
    unless revs.contains name do
      throw <| IO.userError s!"{stagingDir / name}: {name} is not a Git package of mathlib's \
        manifest"
  let config := curlConfigIn stagingDir
  for (name, dir) in pkgs do
    let scope := artifactScope name target.slug
    let map ← runLogger (CacheMap.load (dir / stagedOutputsFile) (platformIndependent := true))
    let descrs ← runLogger map.collectOutputDescrs
    -- The upload skips an artifact that the bucket holds (`overwrite := false`), and Lake rejects
    -- a download whose content does not match its hash. A wrong upload would therefore fail every
    -- later `get` that needs the artifact.
    let uploads ← descrs.mapM fun descr => do
      let file := dir / descr.relPath
      unless ← file.pathExists do
        throw <| IO.userError s!"{file}: the staged artifact is missing"
      unless Hash.ofByteArray (← IO.FS.readBinFile file) == descr.hash do
        throw <| IO.userError s!"{file}: the content of the staged artifact does not match \
          its hash {descr.hash.hex}"
      return (file, artifactURL root scope descr)
    putFilesViaCurl s!"{root}/artifacts/{scope}" uploads config (overwrite := false)
      (signArgs ++ #["-H", s!"Content-Type: {CacheService.artifactContentType}"])
  for (name, dir) in pkgs do
    let scope := revisionScope name target.slug target.rev
    putFilesViaCurl s!"{root}/revisions/{scope}"
      #[(dir / stagedOutputsFile, revisionURL root scope revs[name]!)] config (overwrite := true)
      (signArgs ++ #["-H", s!"Content-Type: {CacheService.mapContentType}"])

/-- The commit `rev` and its ancestors in the mathlib checkout of `CacheM`, newest first, at most
`max` commits. The list follows every parent of a merge commit, so it reaches the master commits
that a branch merged. A shallow clone lists only the commits that it holds. -/
def ancestors (rev : String) (max : Nat := 100) : CacheM (List String) := do
  let out ← IO.Process.output {
    cmd := "git"
    args := #["rev-list", s!"--max-count={max}", rev]
    cwd := (← read).mathlibDepPath }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"git rev-list failed:\n{out.stderr.trimAscii}"
  return out.stdout.splitOn "\n" |>.filter isCommitSha

/-- The target of the newest commit among `target.rev` and its ancestors (`ancestors`) for which
Lake's cache holds outputs of mathlib. The download leaves the revision file of that commit in
`cache`. Throws when the cache holds none of these commits. -/
def nearestAncestor (service : CacheService) (cache : Lake.Cache) (target : Target) :
    CacheM Target := do
  let revs ← ancestors target.rev
  for rev in revs do
    let revScope := CacheServiceScope.ofString (revisionScope mathlibName target.slug rev)
    let localScope := s!"{mathlibName}/{target.slug}/{rev}"
    let map? ← runLogger (service.downloadRevisionOutputs? rev cache localScope revScope)
      { outLv := .warning }
    if map?.isSome then
      IO.println s!"Lake's cache holds the outputs of mathlib for commit {rev}."
      return { target with rev }
  throw <| IO.userError s!"The Lake cache has no outputs of mathlib for commit {target.rev} or \
    for its {revs.length - 1} newest ancestors in this checkout, for toolchain {target.slug}."

/--
Downloads the revision file and the artifacts of every package of `packageRevs` into
`LAKE_CACHE_DIR`. `lake exe` and `lake env` set it to the Lake cache of the workspace, which Lake
chooses (under elan, a cache of the toolchain), so `get` fails when it is empty or unset.
`downloadService` resolves the `mathlib-lakecache` service for both revision and artifact downloads.

Lake keeps the local copy of a revision file at
`revisions/<name>/<toolchain-slug>/<mathlib-commit>/<package-revision>.jsonl` in its cache. `get`
writes the mappings of mathlib under `target.name`, the name that the workspace gives mathlib,
because `lake build` reads them there. A missing revision file of mathlib is an error. A missing
revision file of a dependency is a warning, and that dependency builds from source. With
`force := true`, `get` downloads the revision files and the artifacts again. `get` warns when the
workspace pins a package of mathlib's manifest at another revision, or takes it from a local
directory: Lake then builds that package and its importers from source.

With `ancestor := true`, `get` downloads the outputs of the newest commit among `target.rev` and
its ancestors that Lake's cache holds (`nearestAncestor`). Lake looks up a module by its input
hash, so `lake build` takes from these outputs the modules that have the same inputs at
`target.rev`, and compiles the others.

With `mappingsOnly := true`, `get` writes the mappings and downloads no artifact. `lake build` then
downloads the artifacts of the modules that it builds, from the same named service. A user
configuration overrides that service for both commands.

Lake can download the build archive of a dependency from Reservoir or from a GitHub release when
the dependency has no build directory. After it finds mathlib's revision file, `get` creates the
build directory of every Git package of mathlib's workspace, so the outputs come only from Lake's
cache or from a local build. Path dependencies get no directory.
-/
def get (target : Target) (force := false) (mappingsOnly := false) (ancestor := false) :
    CacheM Unit := do
  let some cacheDir ← getEnvNonEmpty "LAKE_CACHE_DIR"
    | throw <| IO.userError "`cache get --lake-cache` needs LAKE_CACHE_DIR.\n\
        Note: `lake exe` and `lake env` set it to the Lake cache of the workspace.\n\
        Hint: run `lake exe cache get --lake-cache`."
  let cache : Lake.Cache := ⟨cacheDir⟩
  let service ← downloadService
  let target ← if ancestor then nearestAncestor service cache target else pure target
  let quiet : LogConfig := { outLv := .warning }
  let workspace ← Lake.Manifest.load? "lake-manifest.json"
  let deps := workspace.map (·.packages) |>.getD #[]
  let pkgsDir := (workspace.bind (·.packagesDir?)).getD defaultPackagesDir
  let pkgs ← packageRevs target.rev
  -- The name of a package of `packageRevs` in the workspace manifest.
  let wsName (name : String) := if name == mathlibName then target.name else name
  for (name, rev) in pkgs do
    match (deps.find? (·.prettyName == wsName name)).map
        (fun entry : Lake.PackageEntry => entry.src) with
    | some (.git (rev := actualRev) ..) =>
      unless actualRev == rev || name == mathlibName do
        IO.eprintln s!"Warning: the workspace pins {name} at {actualRev}, and mathlib's manifest \
          pins it at {rev}. Lake builds {name} and the packages that import it from source."
    | some (.path ..) =>
      IO.eprintln s!"Warning: the workspace takes {name} from a local directory. Lake builds \
        {name} and the packages that import it from source."
    | none => pure ()
  for (name, rev) in pkgs do
    let artScope := CacheServiceScope.ofString (artifactScope name target.slug)
    let revScope := CacheServiceScope.ofString (revisionScope name target.slug target.rev)
    let localScope := s!"{name}/{target.slug}/{target.rev}"
    let map? ← runLogger (
        service.downloadRevisionOutputs? rev cache localScope revScope (force := force)
      ) quiet
    if map?.isNone && name == mathlibName then
      throw <| IO.userError s!"The Lake cache has no outputs of mathlib for commit {target.rev} \
        and toolchain {target.slug}.\n\
        Note: the Lake cache holds the master commits that mathlib CI publishes, for the \
        toolchain that mathlib pins.\n\
        Hint: for another commit, run `lake exe cache get --lake-cache=false`."
    -- `pkgs` starts with mathlib, so `get` creates directories only after it finds mathlib's
    -- revision file.
    if let some dep := deps.find? (·.prettyName == wsName name) then
      if let .git (subDir? := subDir?) .. := dep.src then
        let pkgDir := pkgsDir / dep.dirName
        let pkgDir := subDir?.map (pkgDir / ·) |>.getD pkgDir
        IO.FS.createDirAll (pkgDir / defaultBuildDir)
    let some map := map?
      | IO.eprintln s!"Warning: the Lake cache has no outputs of {name} for commit \
          {target.rev}; {name} builds from source."
        continue
    cache.writeMap (wsName name) map (service? := some (.ofString serviceName))
      (remoteScope? := some artScope)
    if mappingsOnly then continue
    let descrs ← runLogger map.collectOutputDescrs
    downloadWithProgress name descrs.size (service.downloadArtifacts descrs cache artScope force)
  if mappingsOnly then
    IO.println "Lake's cache has the mappings of mathlib and its dependencies. `lake build` \
      downloads the artifacts of the modules that it builds."

/-- The environment variable that selects Lake's cache for downloads. -/
def lakeEnvVar : String := "MATHLIB_USE_LAKE_CACHE"

/-- The commands that accept `--lake-cache`. -/
def lakeCommands : List String := ["get", "get!", "put"]

/-- The commands affected by `lakeEnvVar`. Include `get-` so it fails instead of silently
using the legacy cache. Uploads require an explicit `--lake-cache`. -/
def lakeEnvCommands : List String := ["get", "get!", "get-"]

/-- The value of the option `--lake-cache` in `options`, from its last occurrence: `--lake-cache`
is `true`, and `--lake-cache=V` takes `1`, `true`, `0` or `false`, in any case. `none` when the
option is absent. -/
def lakeCacheOpt? (options : List String) : Except String (Option Bool) :=
  match options.findRev? fun o => o == "--lake-cache" || o.startsWith "--lake-cache=" with
  | none => .ok none
  | some "--lake-cache" => .ok (some true)
  | some o =>
    match (o.drop "--lake-cache=".length).toString.toLower with
    | "1" | "true" => .ok (some true)
    | "0" | "false" => .ok (some false)
    | _ => .error s!"The option '{o}' takes 1, true, 0 or false."

/-- Runs a command of `cache` on Lake's cache and returns `true` when `--lake-cache` or
`MATHLIB_USE_LAKE_CACHE` selects it. Otherwise returns `false`, and the caller uses the legacy
cache. The variable affects only downloads; `get-` is unsupported and fails. The option overrides
the variable. `--scope=REF` selects the mathlib commit, and `put` needs `--staging-dir=DIR`.
`--ancestor` makes `get` take the newest commit that Lake's cache holds among that commit and its
ancestors.
With module or file arguments, `get` writes only the mappings. Exits with code 1 on an invalid
option or command, and when the command fails. -/
def runIfSelected (args options : List String) : CacheM Bool := do
  let override? ← match lakeCacheOpt? options with
    | .ok value => pure value
    | .error msg =>
      IO.eprintln msg
      IO.Process.exit 1
  let enabled ← override?.getDM do
    return lakeEnvCommands.contains (args.headD "") &&
      (← getEnvFlag lakeEnvVar (ifUnset := false))
  unless enabled do return false
  let viaEnv := override?.isNone
  let fail {α} (msg : String) : CacheM α := do
    IO.eprintln msg
    if viaEnv then
      IO.eprintln s!"Note: {lakeEnvVar} selects `--lake-cache` for {", ".intercalate lakeEnvCommands}."
    IO.Process.exit 1
  for o in options do
    unless o == "--lake-cache" || o.startsWith "--lake-cache=" || o.startsWith "--scope=" ||
        o.startsWith "--staging-dir=" || o == "--ancestor" do
      fail s!"The option '{o}' does not work with `--lake-cache`.\n\
        Note: `--lake-cache` accepts `--scope=REF`, `--ancestor` and `--staging-dir=DIR`."
  let ancestor := Cli.parseFlagOpt "ancestor" options
  let run : Target → CacheM Unit ← match args with
    | ["get"] => pure (get · (ancestor := ancestor))
    | ["get!"] => pure (get · (force := true) (ancestor := ancestor))
    | ["put"] =>
      let some dir ← Cli.parseNamedOpt "staging-dir" options
        | fail "`cache put --lake-cache` needs `--staging-dir=DIR`."
      pure (put dir ·)
    -- Lake selects the artifacts of the modules: `lake build` downloads the ones that it needs.
    | "get" :: _ => pure (get · (mappingsOnly := true))
    | "get!" :: _ => pure (get · (force := true) (mappingsOnly := true))
    | "get-" :: _ =>
      fail "`cache get-` does not work with Lake's cache.\n\
        Hint: use `lake exe cache get --lake-cache`, or use \
        `lake exe cache get- --lake-cache=false` for the legacy cache."
    | cmd :: _ =>
      fail s!"The command '{cmd}' does not work with `--lake-cache`.\n\
        Note: `--lake-cache` works with {", ".intercalate lakeCommands}."
    | [] => fail "`--lake-cache` needs a command."
  try
    run (← resolveTarget (← Cli.parseNamedOpt "scope" options))
    return true
  catch e =>
    IO.eprintln e
    IO.Process.exit 1

end Cache.LakeCache
