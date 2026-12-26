/-
Copyright (c) 2023 Arthur Paulino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Paulino, Marcelo Lynch
-/
module

public import Cache.Hashing
public import Cache.Location
import Lake.Load.Manifest

set_option doc.verso true
set_option doc.verso.suggestions false

public section

namespace Cache.Requests

open System (FilePath)

/--
Resolved repository identity for cache lookups.
-/
structure RepoInfo where
  repo : String
  deriving Repr, BEq

/--
Helper function to extract repository name from a git remote URL
-/
def extractRepoFromUrl (url : String) : Option String := do
  let url := url.dropSuffix ".git"
  let pos ← url.revFind? (· == '/')
  let pos ← (url.sliceTo pos).revFind? (fun c => c == '/' || c == ':')
  return url.sliceFrom (String.Slice.Pos.ofSliceTo pos).next! |>.copy

/-- Spot check if a URL is valid for a git remote -/
def isRemoteURL (url : String) : Bool :=
  "https://".isPrefixOf url || "http://".isPrefixOf url || "git@github.com:".isPrefixOf url

/--
Helper function to get repository from a remote name
-/
def getRepoFromRemote (mathlibDepPath : FilePath) (remoteName : String) (errorContext : String) : IO (Option String) := do
  -- If the remote is already a valid URL, attempt to extract the repo from it. This happens with `gh pr checkout`
  if isRemoteURL remoteName then
    repoFromURL remoteName
  else
  -- If not, we use `git remote get-url` to find the URL of the remote. This assumes the remote has a
  -- standard name like `origin` or `upstream` or it errors out.
  let out ← IO.Process.output
    {cmd := "git", args := #["remote", "get-url", remoteName], cwd := mathlibDepPath}
  -- If `git remote get-url` fails then return none.
  let output := out.stdout.trimAscii
  unless out.exitCode == 0 do
    IO.println s!"\
      Warning: failed to run Git to determine Mathlib's repository from {remoteName} remote\n\
      {errorContext}\n\
      Continuing to fetch the cache from {MATHLIBREPO}."
    return none
  -- Finally attempt to extract the repository from the remote URL returned by `git remote get-url`
  repoFromURL output.copy
where repoFromURL (url : String) : IO (Option String) := do
    if let some repo := extractRepoFromUrl url then
      return some repo
    else
      IO.println s!"\
        Warning: Failed to extract repository from remote URL: {url}.\n\
        {errorContext}\n\
        Continuing to fetch the cache from {MATHLIBREPO}."
      return none

/--
Finds the remote name that points to `leanprover-community/mathlib4` repository.
Returns the remote name and prints warnings if the setup doesn't follow conventions.
-/
def findMathlibRemote (mathlibDepPath : FilePath) : IO String := do
  let remotesInfo ← IO.Process.output
    {cmd := "git", args := #["remote", "-v"], cwd := mathlibDepPath}

  unless remotesInfo.exitCode == 0 do
    throw <| IO.userError s!"\
      Failed to run Git to list remotes (exit code: {remotesInfo.exitCode}).\n\
      Ensure Git is installed.\n\
      Stdout:\n{remotesInfo.stdout.trimAscii}\nStderr:\n{remotesInfo.stderr.trimAscii}\n"

  let remoteLines := remotesInfo.stdout.splitToList (· == '\n')
  let mut mathlibRemote : Option String := none
  let mut originPointsToMathlib : Bool := false

  for line in remoteLines do
    let parts := line.trimAscii.copy.splitToList (· == '\t')
    if parts.length >= 2 then
      let remoteName := parts[0]!
      let remoteUrl := parts[1]!.takeWhile (· != ' ') |>.copy -- Remove (fetch) or (push) suffix

      -- Check if this remote points to leanprover-community/mathlib4
      let isMathlibRepo := remoteUrl.contains "leanprover-community/mathlib4"

      if isMathlibRepo then
        if remoteName == "origin" then
          originPointsToMathlib := true
        mathlibRemote := some remoteName

  match mathlibRemote with
  | none =>
    throw <| IO.userError "Could not find a remote pointing to leanprover-community/mathlib4"
  | some remoteName =>
    if remoteName != "upstream" then
      let mut warning := s!"Some Mathlib ecosystem tools assume that the git remote for `leanprover-community/mathlib4` is named `upstream`. You have named it `{remoteName}` instead. We recommend changing the name to `upstream`."
      if originPointsToMathlib then
        warning := warning ++ " Moreover, `origin` should point to your own fork of the mathlib4 repository."
      warning := warning ++ " You can set this up with `git remote add upstream https://github.com/leanprover-community/mathlib4.git`."
      IO.println s!"Warning: {warning}"
    return remoteName

/--
Extracts PR number from a git ref like "refs/remotes/upstream/pr/1234"
-/
def extractPRNumber (ref : String) : Option Nat := do
  let parts := ref.splitToList (· == '/')
  if parts.length >= 2 && parts[parts.length - 2]! == "pr" then
    let prStr := parts[parts.length - 1]!
    prStr.toNat?
  else
    none

/--
Inner implementation: may throw if git is unavailable or the directory has no
git checkout. Callers should use `getRemoteRepo` instead.
-/
private def getRemoteRepoImpl (mathlibDepPath : FilePath) : IO (Option RepoInfo) := do
  let currentBranch ← IO.Process.output
    {cmd := "git", args := #["rev-parse", "--abbrev-ref", "HEAD"], cwd := mathlibDepPath}

  if currentBranch.exitCode == 0 then
    let branchName := currentBranch.stdout.trimAscii.dropPrefix "heads/"
    IO.println s!"Current branch: {branchName}"

    -- Only search for PR refs if we're not on a regular branch like master, bump/*, or nightly-testing*
    -- let isSpecialBranch := branchName == "master" || branchName.startsWith "bump/" ||
    --                       branchName.startsWith "nightly-testing"

    -- TODO: this code is currently broken in two ways: 1. you need to write `%(refname)` in quotes and
    -- 2. it is looking in the wrong place when in detached HEAD state.
    -- We comment it out for now, but we should fix it later.
    -- Check if the current commit coincides with any PR ref
    -- if !isSpecialBranch then
    --   let mathlibRemoteName ← findMathlibRemote mathlibDepPath
    --   let currentCommit ← IO.Process.output
    --     {cmd := "git", args := #["rev-parse", "HEAD"], cwd := mathlibDepPath}
    --
    --   if currentCommit.exitCode == 0 then
    --     let commit := currentCommit.stdout.trim
    --     -- Get all PR refs that contain this commit
    --     let prRefPattern := s!"refs/remotes/{mathlibRemoteName}/pr/*"
    --     let refsInfo ← IO.Process.output
    --       {cmd := "git", args := #["for-each-ref", "--contains", commit, prRefPattern, "--format=%(refname)"], cwd := mathlibDepPath}
    --     -- The code below is for debugging purposes currently
    --     IO.println s!"`git for-each-ref --contains {commit} {prRefPattern} --format=%(refname)` returned:
    --     {refsInfo.stdout.trim} with exit code {refsInfo.exitCode} and stderr: {refsInfo.stderr.trim}."
    --     let refsInfo' ← IO.Process.output
    --       {cmd := "git", args := #["for-each-ref", "--contains", commit, prRefPattern, "--format=\"%(refname)\""], cwd := mathlibDepPath}
    --     IO.println s!"`git for-each-ref --contains {commit} {prRefPattern} --format=\"%(refname)\"` returned:
    --     {refsInfo'.stdout.trim} with exit code {refsInfo'.exitCode} and stderr: {refsInfo'.stderr.trim}."
    --
    --     if refsInfo.exitCode == 0 && !refsInfo.stdout.trim.isEmpty then
    --       let prRefs := refsInfo.stdout.trim.split (· == '\n')
    --       -- Extract PR numbers from refs like "refs/remotes/upstream/pr/1234"
    --       for prRef in prRefs do
    --         if let some prNumber := extractPRNumber prRef then
    --           -- Get PR details using gh
    --           let prInfo ← IO.Process.output
    --             {cmd := "gh", args := #["pr", "view", toString prNumber, "--json", "headRefName,headRepositoryOwner,number"], cwd := mathlibDepPath}
    --           if prInfo.exitCode == 0 then
    --             if let .ok json := Lean.Json.parse prInfo.stdout.trim then
    --               if let .ok owner := json.getObjValAs? Lean.Json "headRepositoryOwner" then
    --                 if let .ok login := owner.getObjValAs? String "login" then
    --                   if let .ok repoName := json.getObjValAs? String "headRefName" then
    --                     if let .ok prNum := json.getObjValAs? Nat "number" then
    --                       let repo := s!"{login}/mathlib4"
    --                       IO.println s!"Using cache from PR #{prNum} source: {login}/{repoName} (commit {commit.take 8} found in PR ref)"
    --                       let useFirst := if login != "leanprover-community" then true else false
    --                       return {repo := repo, useFirst := useFirst}

  -- Use the remote that the current branch tracks.
  let trackingRemote ← IO.Process.output
    {cmd := "git", args := #["config", "--get", s!"branch.{currentBranch.stdout.trimAscii}.remote"], cwd := mathlibDepPath}

  let remoteName := if trackingRemote.exitCode == 0 then
    trackingRemote.stdout.trimAscii.copy
  else
    -- If no tracking remote is configured, fall back to origin
    "origin"

  let repo? ← getRepoFromRemote mathlibDepPath remoteName
    s!"Ensure Git is installed and the '{remoteName}' remote points to its GitHub repository."
  match repo? with
  | some repo =>
    IO.println s!"Using cache from {remoteName}: {repo?}"
    return some {repo := repo}
  | none =>
    IO.println s!"Using cache from {MATHLIBREPO}."
    return none

/--
Attempts to determine the GitHub repository of a version of Mathlib from its Git remote:
the remote that the current branch tracks, or `origin` when the branch tracks none.

Returns `none` if git is unavailable, the path is not inside a git checkout, or
the remote cannot be resolved. This is the expected outcome when `cache get` is
invoked on a dependency that was fetched as an archive rather than a git clone;
callers fall back to `MATHLIBREPO` and the master container.
-/
def getRemoteRepo (mathlibDepPath : FilePath) : IO (Option RepoInfo) := do
  try
    return (← getRemoteRepoImpl mathlibDepPath)
  catch _ =>
    return none

/--
Resolve the GitHub repo for cache reads from a single `getRemoteRepo` probe.

Returns `(detectedRepo?, resolvedRepo)`:

* `detectedRepo?` is what the git remote reports (`none` if it can't be
  determined); the warning path compares it against an explicit `--repo=` to
  tell whether the user is overriding the checkout's repo.
* `resolvedRepo` applies the override precedence `--repo=` > git remote >
  `MATHLIBREPO`, and is what the read path uses.

`getRemoteRepo` shells out to git and prints branch/remote diagnostics;
resolving here lets the read path, the warning, and the HEAD hint share a
single probe keyed on `mathlibDepPath`.
-/
def resolveRepo (repo? : Option String) : IO.CacheM (Option String × String) := do
  let mathlibDepPath := (← read).mathlibDepPath
  let detected? := (← getRemoteRepo mathlibDepPath).map (·.repo)
  return (detected?, repo?.getD (detected?.getD MATHLIBREPO))

/--
Process-wide override for the container fallback list, set by the `--cache-from`
CLI flag. When `none`, downloads use `defaultContainersForRepo`; when `some cs`,
all repos use `cs` instead.
-/
initialize cacheFromOverride : IO.Ref (Option (List Container)) ← IO.mkRef none

/-- Pair each container in a lookup chain with the read base (`getBaseURL`), in
the chain's trust order. `MATHLIB_CACHE_GET_URL` replaces the `master`
container with a user-supplied endpoint. -/
private def chainWithGetBases (containers : List Container) :
    BaseIO (List (Option Container × String)) := do
  let base ← getBaseURL
  let endpoint? := normalizeBaseURL (← IO.getEnv "MATHLIB_CACHE_GET_URL")
  return containers.map fun c =>
    match c, endpoint? with
    | .master, some url => (none, url)
    | c, _ => (some c, base)

/--
Resolve the read bases for a GitHub repo. Each base carries its container
identity. The bases retain the lookup chain's trust order. A user-supplied
endpoint has no container identity and names its complete root URL.

`MATHLIB_CACHE_GET_URL` names a single anonymous URL that replaces the `master`
container in the lookup chain. The other containers read under `getBaseURL`.

Precedence of the lookup chain (most specific wins):
1. `--cache-from` CLI override (via `cacheFromOverride`).
2. `MATHLIB_CACHE_FROM` env var (same comma-separated shape as `--cache-from`):
   how CI widens the lookup chain to match its write target without touching
   each `cache get` call. The (repo, branch) → chain mapping lives in CI config,
   not here.
3. `defaultContainersForRepo repo`: the repo-level fallback when nothing
   overrides it.

An empty value means unset for both variables here, as it does for
`MATHLIB_CACHE_BASE_URL`. `nonEmptyEnvValue` holds that rule.
-/
def effectiveGetBases (repo : String) : IO (List (Option Container × String)) := do
  if let some cliOverride ← cacheFromOverride.get then
    return ← chainWithGetBases cliOverride
  let envOverride? ← do
    match (← getEnvNonEmpty "MATHLIB_CACHE_FROM") with
    | none => pure none
    | some s =>
      match parseCacheFromList s with
      | some cs => pure (some cs)
      | none =>
        IO.eprintln s!"Warning: ignoring MATHLIB_CACHE_FROM={s} \
          (unrecognized container name). Known containers: \
          {", ".intercalate (Container.all.map Container.name)}."
        pure none
  chainWithGetBases (envOverride?.getD (defaultContainersForRepo repo))

/--
`curl` flags that let a cache read follow a redirect, so a read base may answer
with the blob's current home. `%{http_code}` reports the final response, so a
hit reads as a hit and a miss as a miss.

A redirect may target only `https`, and the chain is short. These bounds limit
the transport rather than the trust: the host that answers a read serves the
artifact bytes in either case. They keep a redirect from moving a transfer to a
plaintext protocol or through a long chain of hops.
-/
def curlFollowRedirectArgs : Array String :=
  #["--location", "--proto-redir", "=https", "--max-redirs", "5"]

/--
Retry flags for a cache transfer. Set `supportLegacyCurl` on a path that must
run on a curl older than 7.71, which rejects `--retry-all-errors`.
-/
def curlRetryArgs (supportLegacyCurl : Bool) : Array String :=
  #["--retry", "5"] ++ (if supportLegacyCurl then #[] else #["--retry-all-errors"])

/-- Fail a download whose connection takes over 30 s to set up (`--connect-timeout`), or that
averages under 1 byte/s for 30 s after that (`--speed-limit`, `--speed-time`); both give curl
exit 28. The speed limit is the lowest possible, so a slow transfer that still moves bytes
passes, and curl measures each transfer on its own. A connect timeout leaves no connection, so
`--retry` opens a new one. The `--retry`-triggered attempts of a stalled transfer reuse the
frozen connection, so we rely on the second download pass in `downloadFiles` to actually
retry these. -/
def curlStallArgs : Array String :=
  #["--connect-timeout", "30", "--speed-time", "30", "--speed-limit", "1"]

/-- The `--parallel-max` flag from `MATHLIB_CACHE_PARALLEL_MAX`; empty when the
variable is unset or not a number. -/
def curlParallelMaxArgs : IO (Array String) := do
  let some value ← getEnvNonEmpty "MATHLIB_CACHE_PARALLEL_MAX" | return #[]
  let some n := value.toNat? | do
    IO.eprintln s!"Warning: ignoring MATHLIB_CACHE_PARALLEL_MAX={value} (expected a number)."
    return #[]
  return #["--parallel-max", toString n]

/--
Separates curl's JSON report from the raw header values after it on the
same line. JSON allows no raw control character other than whitespace
(RFC 8259), so the first 0x1F (ASCII unit separator) ends the report.
-/
def curlFieldSep : String := "\x1f"

/-- The response headers that the get path records, in output order. -/
def curlGetHeaders : List String := ["cf-ray", "cf-cache-status", "content-length"]

/--
`--write-out` format for the get path: curl's `%{json}` report, then the
value of each header in `curlGetHeaders`, each after `curlFieldSep`.
curl writes a header value unescaped, so the values stay outside the JSON.

`%header{…}` requires curl 7.84 or later.
-/
def curlGetWriteOut : String :=
  "%{json}" ++ String.join (curlGetHeaders.map (curlFieldSep ++ "%header{" ++ · ++ "}")) ++ "\n"

/-- Splits a `--write-out` line into curl's JSON report and the header
values after it. A line without `curlFieldSep` is all report. -/
def splitWriteOut (line : String) : String × List String :=
  match line.splitOn curlFieldSep with
  | report :: headers => (report, headers)
  | [] => (line, [])

/--
Process-wide override for the per-SHA scope, set by the `--scope=` CLI flag.
When set, it wins over `MATHLIB_CACHE_REPO_SCOPE`.
-/
initialize scopeOverride : IO.Ref (Option String) ← IO.mkRef none

/--
Whether `scope` is a well-formed per-commit scope: a nonempty run of hex
digits, at most 64 of them (a commit SHA, abbreviated or full). The scope
lands in URL paths and in file names — the fork namespace `f/{repo}/{scope}/`,
the marker `m/{repo}/{scope}`, and the marker's local temp file — so anything
else (a path separator, `..`, an unresolved ref name) is a misconfiguration
that must fail loudly rather than leak into a path.
-/
def isValidScope (scope : String) : Bool :=
  !scope.isEmpty && scope.length ≤ 64 &&
    scope.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/--
Resolved repo-scope SHA. Precedence: `--scope=` flag > `MATHLIB_CACHE_REPO_SCOPE`
env var > `none`. Both sources mean "the user has explicitly opted into a
SHA-scoped read"; the non-default-scope warning fires for either. A scope that
is not a hex SHA (see `isValidScope`) throws: every consumer embeds the scope
in a URL path or a file name.
-/
def getRepoScope : IO (Option String) := do
  let scope? ← do
    if let some s ← scopeOverride.get then pure (some s)
    else getEnvNonEmpty "MATHLIB_CACHE_REPO_SCOPE"
  let some scope := scope? | return none
  unless isValidScope scope do
    throw <| IO.userError s!"invalid cache scope '{scope}': a scope is a commit SHA (hex \
      digits; --scope also accepts any ref `git rev-parse` can resolve from inside a git checkout)"
  return some scope

/-- Resolve a Git ref in the Mathlib checkout selected by `CacheM`. -/
def resolveGitRef (ref : String) : IO.CacheM String := do
  let out ← IO.Process.output
    {cmd := "git", args := #["rev-parse", ref], cwd := (← read).mathlibDepPath}
  unless out.exitCode == 0 do
    throw <| IO.userError
      s!"git rev-parse {ref} failed (exit code {out.exitCode}):\n{out.stderr.trimAscii}"
  pure out.stdout.trimAscii.toString

/-- The HEAD commit of the Mathlib checkout selected by `CacheM`. -/
def getGitCommitHash : IO.CacheM String :=
  resolveGitRef "HEAD"

section Get

/-- Formats the config file for `curl`, containing the list of files to be
downloaded from one location (`Location.fileURL`). -/
def mkGetConfigContent (location : Location) (hashMap : IO.ModuleHashMap) : BaseIO String := do
  hashMap.toArray.foldlM (init := "") fun acc ⟨_, hash⟩ => do
    let fileName := hash.asLTar
    -- Below we use `String.quote`, which is intended for quoting for use in Lean code
    -- this does not exactly match the requirements for quoting for curl:
    -- ```
    -- If the parameter contains whitespace (or starts with : or =),
    --  the parameter must be enclosed within quotes.
    -- Within double quotes, the following escape sequences are available:
    --  \, ", \t, \n, \r and \v.
    -- A backslash preceding any other letter is ignored.
    -- ```
    -- If this becomes an issue we can implement the curl spec.

    -- Note we append `IO.PARTSUFFIX` to the filenames here, which `downloadFiles` then
    -- removes when the download is successful. The suffix carries this process's tag, so a
    -- concurrent `cache` run sharing this `CACHEDIR` writes its own in-flight files, not ours.
    pure <| acc ++ s!"url = {location.fileURL fileName}\n\
      -o {(IO.CACHEDIR / (fileName ++ IO.PARTSUFFIX)).toString.quote}\n"

/--
Whether an HTTP status returned for a single-file read should be treated as a
cache miss (fall through to the next location) rather than a
transfer failure worth reporting: `404` is the only miss.
-/
def isCacheMissStatus (httpCode : Nat) : Bool :=
  httpCode == 404

/--
Whether an HTTP status means that the object already exists. A non-overwrite
`put` (`If-None-Match: *`) gets this status when the store declines to
overwrite. Both codes count: 409 is what the stores return in practice, and
412 is the conditional-header spec's code for an unmet `If-None-Match`. The
caller decides whether the status is benign: the upload path skips the file,
and reads treat the status as a failure.
-/
def isAlreadyPresentStatus (httpCode : Nat) : Bool :=
  httpCode == 409 || httpCode == 412

/-- Direction of a cache transfer. -/
inductive TransferDirection where
  | download
  | upload
  deriving Repr, DecidableEq

instance : ToString TransferDirection where
  toString
    | .download => "download"
    | .upload => "upload"

/-- What one finished transfer amounts to. The index restricts each verdict to
the direction where it has meaning. -/
inductive TransferVerdict : TransferDirection → Type where
  /-- The transfer completed in full. -/
  | delivered {d : TransferDirection} : TransferVerdict d
  /-- The server does not have the file; not an error. -/
  | miss : TransferVerdict .download
  /-- The server already has the file, so there is nothing to transfer; not an
  error. -/
  | skip : TransferVerdict .upload
  /-- The transfer failed. -/
  | failed {d : TransferDirection} : TransferVerdict d
  deriving Repr, DecidableEq

/--
Classify one finished download; the parallel and serial paths share this
table. A transfer delivers only when the status is 200/201 and curl exited
cleanly: a nonzero exit code after a 200 means the body is truncated. The
status alone decides a miss. `httpCode?` is `none` when there is no status
to parse.
-/
def classifyDownload (httpCode? : Option Nat) (exitCode : Nat) : TransferVerdict .download :=
  match httpCode? with
  | some 200 | some 201 => if exitCode == 0 then .delivered else .failed
  | some code => if isCacheMissStatus code then .miss else .failed
  | none => .failed

/--
Classify one finished upload. A transfer delivers only on a clean 200/201,
as in `classifyDownload`. With `treatExistsAsSkip` (a non-overwrite put), a
409/412 is a skip: the blob is already on the server. Every other answer, a
404 included, is a failure.
-/
def classifyUpload (httpCode? : Option Nat) (exitCode : Nat)
    (treatExistsAsSkip : Bool) : TransferVerdict .upload :=
  match httpCode? with
  | some 200 | some 201 => if exitCode == 0 then .delivered else .failed
  | some code => if treatExistsAsSkip && isAlreadyPresentStatus code then .skip else .failed
  | none => .failed

/-- Calls `curl` to download a single file from `location` to `CACHEDIR`
(`.cache`). -/
def downloadFile (location : Location) (hash : UInt64) : IO (TransferVerdict .download) := do
  let fileName := hash.asLTar
  let url := location.fileURL fileName
  let path := IO.CACHEDIR / fileName
  let partFileName := fileName ++ IO.PARTSUFFIX
  let partPath := IO.CACHEDIR / partFileName
  let out ← IO.Process.output
    { cmd := (← IO.getCurl),
      args := #[url, "--silent"] ++ curlFollowRedirectArgs ++ curlStallArgs ++
        curlRetryArgs (supportLegacyCurl := true) ++
        #["--write-out", "%{http_code}", "-o", partPath.toString] }
  -- Anything short of a delivery leaves at most an error body in the part file.
  let verdict := classifyDownload out.stdout.trimAscii.toNat? out.exitCode.toNat
  if verdict matches .delivered then
    IO.FS.rename partPath path
  else if ← partPath.pathExists then
    IO.FS.removeFile partPath
  return verdict

/-- Extract hash from filename (e.g., "/path/to/.cache/00012345.ltar" → 0x12345).
    Handles a finished `<hash>.ltar`, an in-flight `<hash>.ltar<PARTSUFFIX>`, and a
    `<hash>.ltar.part` left in the cache by a version that wrote untagged temporaries. -/
def hashFromFileName (path : FilePath) : Option UInt64 :=
  let peel (name : String) := (FilePath.mk name).fileStem.getD name
  let name := path.fileName.getD path.toString
  -- Peel one extension at a time — `.part`, this process's tag, `.ltar` — and take the first stem
  -- that parses as a hash, so all three shapes above resolve without knowing which one this is.
  [name, peel name, peel (peel name), peel (peel (peel name))].findSome? String.parseHexToUInt64?

/-- Decompress a batch of files using a single leantar invocation -/
def decompressBatch (files : Array (FilePath × Lean.Name))
    (force : Bool) (isMathlibRoot : Bool) (mathlibDepPath : FilePath) :
    IO Unit := do
  if files.isEmpty then return

  -- Build JSON config for all files in batch (similar to unpackCache logic)
  let config := files.map fun (path, mod) =>
    if isMathlibRoot || !IO.isFromMathlib mod then
      .str path.toString
    else
      .mkObj [("file", path.toString), ("base", mathlibDepPath.toString)]

  -- Spawn leantar for this batch
  let exitCode ← IO.spawnLeanTarDecompress config force
  if exitCode != 0 then
    let fileList := files.map (fun (p, m) => s!"{m} ({p})") |>.toList |> String.intercalate ", "
    let firstFew := if files.size ≤ 3 then fileList else
      let preview := files.extract 0 3 |>.map (fun (p, m) => s!"{m} ({p})") |>.toList |> String.intercalate ", "
      s!"{preview}, ... and {files.size - 3} more"
    throw <| IO.userError s!"leantar exited with code {exitCode} on batch of {files.size} files: {firstFew}"

/-- Configuration for decompression during download -/
structure DecompConfig where
  hashToMod : Std.HashMap UInt64 Lean.Name  -- filename hash → module name
  force : Bool
  isMathlibRoot : Bool
  mathlibDepPath : FilePath

/-- Decompression pipeline state, carried from each download round into the
next. A round can end with downloads queued (`pending`) or in a running
leantar batch (`currentTask`); `downloadFiles` hands each round's final state
to the next, and `finalizeDecomp` drains what remains after the last round. -/
structure DecompState where
  /-- Downloaded files waiting to be dispatched in a leantar batch. -/
  pending : Array (FilePath × Lean.Name) := #[]
  /-- The in-flight leantar batch, if any. -/
  currentTask : Option (Task (Except IO.Error Unit)) := none
  /-- Size of the batch `currentTask` is processing. -/
  lastBatchSize : Nat := 0
  /-- Files decompressed, cumulative across rounds. -/
  decompressed : Nat := 0
  /-- Decompression failures, cumulative across rounds. -/
  decompFailed : Nat := 0

structure TransferState where
  last : Nat := 0
  success : Nat := 0
  failed : Nat := 0
  done : Nat := 0
  speed : Nat := 0
  /-- Failed downloads. When curl reports fewer transfers than requested, every unserved
  file counts as failed. -/
  failedHashes : Std.HashSet UInt64 := ∅
  /-- Decompression pipeline state; used only when a `DecompConfig` is set. -/
  decomp : DecompState := {}

/-- Harvest the result of a completed decompression task, updating counters.
    Returns `(successful, failed, error?)`. -/
def harvestDecompTask (task : Task (Except IO.Error Unit)) (batchSize : Nat)
    (decompressed decompFailed : Nat) : Nat × Nat × Option IO.Error :=
  match task.get with
  | .ok () => (decompressed + batchSize, decompFailed, none)
  | .error e => (decompressed, decompFailed + batchSize, some e)

/-- Dispatch a new decompression batch if there are pending files -/
def dispatchDecompBatch (pending : Array (FilePath × Lean.Name)) (config : DecompConfig)
    : IO (Option (Task (Except IO.Error Unit))) := do
  if pending.isEmpty then return none
  let task ← IO.asTask (decompressBatch pending config.force config.isMathlibRoot config.mathlibDepPath)
  return some task

/-- Drain the decompression pipeline after the last download round: harvest the
in-flight leantar batch, then decompress the pending files. Returns the final
`(decompressed, decompFailed)` counters. -/
def finalizeDecomp (state : DecompState) (config : DecompConfig) : IO (Nat × Nat) := do
  let mut {pending, currentTask, lastBatchSize, decompressed, decompFailed} := state
  if currentTask.isSome || !pending.isEmpty then
    IO.eprintln "Still decompressing downloaded files..."
  if let some task := currentTask then
    let (d, f, err?) := harvestDecompTask task lastBatchSize decompressed decompFailed
    decompressed := d
    decompFailed := f
    if let some e := err? then
      IO.eprintln s!"Decompression error: {e}"
  if !pending.isEmpty then
    try
      decompressBatch pending config.force config.isMathlibRoot config.mathlibDepPath
      decompressed := decompressed + pending.size
    catch e =>
      IO.eprintln s!"Decompression error: {e}"
      decompFailed := decompFailed + pending.size
  return (decompressed, decompFailed)

/--
Returns the per-transfer detail for a failure line, as `key=value` pairs.
A status and an exit code say that a transfer failed; these say how.

* `bytes` — the payload this transfer moved, over the size that
  `content-length` promised when that header arrived. `bytes=4096/1421777`
  locates a truncation, and `bytes=0/1421777` means nothing arrived.
* `cf_ray` — Cloudflare's request id. The suffix names the Cloudflare data
  center, and the id finds the request in Cloudflare's logs.
* `cf_cache_status` — whether the edge cache served the body, or the read
  reached a backend.
* `http_version` — the HTTP version of the transfer.
* `time_total` — how long the attempt lasted, which separates an immediate
  reset from a slow stall.

`report` is curl's own JSON report. `headers` holds the values of
`curlGetHeaders`, in order, and is empty on the upload path. `dir` picks
the counter that holds the payload: a download reads `size_download`, an
upload `size_upload`.

Each value describes curl's final attempt, because `--retry` hides the
earlier ones. The function skips an absent or empty value, so a backend
without `cf-*` headers gives fewer pairs.
-/
def transferDiagnostics (dir : TransferDirection) (report : Lean.Json)
    (headers : List String) : String :=
  let payloadKey := match dir with
    | .download => "size_download"
    | .upload => "size_upload"
  let nonEmpty (s : String) : Option String := if s.isEmpty then none else some s
  let header (name : String) : Option String :=
    ((curlGetHeaders.zip headers).lookup name).bind nonEmpty
  let field (key : String) : Option String :=
    (report.getObjVal? key).toOption.bind fun
      | .str s => nonEmpty s
      | .null  => none
      | value  => some value.compress
  let pair (key : String) (value : Option String) : Option String :=
    value.map fun value => s!"{key}={value}"
  let bytes := (field payloadKey).map fun got =>
    match header "content-length" with
    | some want => s!"bytes={got}/{want}"
    | none      => s!"bytes={got}"
  " ".intercalate <| List.reduceOption
    [bytes, pair "cf_ray" (header "cf-ray"), pair "cf_cache_status" (header "cf-cache-status"),
      pair "http_version" (field "http_version"), pair "time_total" (field "time_total")]

def monitorCurl {dir : TransferDirection} (args : Array String) (size : Nat)
    (caption : String) (speedVar : String)
    (classify : Option Nat → Nat → TransferVerdict dir) (removeOnError := false)
    (decompConfig : Option DecompConfig := none)
    (decompState : DecompState := {}) : IO (TransferState × Std.HashSet UInt64) := do
  let useAnsi := (← IO.getEnv "TERM").isSome
  -- Hashes of the files this pass fetched, used to decide what the next
  -- location still needs to retry.
  let servedRef ← IO.mkRef (∅ : Std.HashSet UInt64)
  let mkStatus (s : TransferState) : String := Id.run do
    let speedStr :=
      if s.speed != 0 then
        s!", {s.speed / 1000} KB/s"
      else ""
    let mut msg := s!"\r{caption}: {s.success} file(s) [attempted {s.done}/{size} = {100*s.done/size}%{speedStr}]"
    if s.failed != 0 then
      msg := msg ++ s!", {s.failed} {dir} failed"
    -- Clear to end of line to avoid remnants from longer previous messages
    if useAnsi then
      msg := msg ++ "\x1b[K"
    return msg
  let init : TransferState := { last := (← IO.monoMsNow), decomp := decompState }
  let (s, exitCode, stderr) ← IO.runCurlStreaming (upload := dir == .upload) args init fun a line => do
    let mut {last, success, failed, done, speed, failedHashes, decomp} := a
    let mut {pending, currentTask, lastBatchSize, decompressed, decompFailed} := decomp
    -- Classify each finished transfer: rename a delivered part file, report a
    -- failure, and remove the part file on any non-delivery.
    let line := line.trimAscii
    -- Only curl's report decides the verdict. The header values reach only
    -- the failure line.
    let (report, headers) := splitWriteOut line.copy
    if !line.isEmpty then
      match Lean.Json.parse report with
      | .ok result =>
        let code? := result.getObjValAs? Nat "http_code"
        let fn? := result.getObjValAs? String "filename_effective"
        let exitCode := (result.getObjValAs? Nat "exitcode").toOption.getD 0
        let verdict := classify code?.toOption exitCode
        if verdict matches .delivered then
          if let .ok fn := fn? then
            -- Match this process's own suffix, not a bare `.part`: a concurrent run's
            -- in-flight file is not ours to rename, and curl only reports our transfers.
            if (← System.FilePath.pathExists fn) && fn.endsWith IO.PARTSUFFIX then
              let finalPath := (fn.dropEnd IO.PARTSUFFIX.length).copy
              IO.FS.rename fn finalPath
              let hash? := hashFromFileName finalPath
              if let some hash := hash? then servedRef.modify (·.insert hash)
              -- Add to decompression queue if enabled
              if let some config := decompConfig then
                let some hash := hash? | do
                  IO.eprintln s!"Warning: Failed to extract hash from filename: {finalPath}"
                  decompFailed := decompFailed + 1
                let some mod := config.hashToMod[hash]? | do
                  IO.eprintln s!"Warning: No module mapping found for hash {hash} (file: {finalPath})"
                  decompFailed := decompFailed + 1
                pending := pending.push (finalPath, mod)
                -- Check if we should dispatch a batch
                match currentTask with
                | some task =>
                  if (← IO.hasFinished task) then
                    -- Harvest completed task
                    let (d, f, err?) := harvestDecompTask task lastBatchSize decompressed decompFailed
                    decompressed := d
                    decompFailed := f
                    if let some e := err? then
                      IO.eprintln s!"Decompression error: {e}"
                    -- Dispatch new batch with all pending files
                    lastBatchSize := pending.size
                    currentTask ← dispatchDecompBatch pending config
                    pending := #[]
                  -- else: task still running, just accumulate
                | none =>
                  -- No task running, dispatch immediately
                  lastBatchSize := pending.size
                  currentTask ← dispatchDecompBatch pending config
                  pending := #[]
          success := success + 1
        else
          if verdict matches .failed then
            failed := failed + 1
            if dir matches .download then
              if let .ok fn := fn? then
                if let some hash := hashFromFileName fn then
                  failedHashes := failedHashes.insert hash
            let mkFailureMsg code? fn? msg? : String := Id.run do
              let mut msg := "Transfer failed"
              if let .ok fn := fn? then
                msg := s!"{fn}: {msg}"
              if let .ok code := code? then
                msg := s!"{msg} (error code: {code})"
              if exitCode != 0 then
                msg := s!"{msg} (curl exit code: {exitCode})"
              if let .ok errMsg := msg? then
                msg := s!"{msg}: {errMsg}"
              let diag := transferDiagnostics dir result headers
              if !diag.isEmpty then
                msg := s!"{msg} [{diag}]"
              return msg
            let msg? := result.getObjValAs? String "errormsg"
            -- A download is named by its part file, an upload by its URL.
            -- The URL is query-stripped, so a credential in the query string
            -- is not printed.
            let src? : Except String String := match dir with
              | .download => fn?
              | .upload =>
                (result.getObjValAs? String "url_effective").map
                  fun url => (url.splitOn "?").headD url
            IO.println (mkFailureMsg code? src? msg?)
          -- The part file holds a truncated body (failure) or an error body
          -- (miss); remove it either way.
          if removeOnError then
            if let .ok fn := fn? then
              if (← System.FilePath.pathExists fn) && fn.endsWith IO.PARTSUFFIX then
                IO.FS.removeFile fn
        done := done + 1
        let now ← IO.monoMsNow
        if now - last ≥ 100 then -- max 10/s update rate
          speed := match result.getObjValAs? Nat speedVar with
            | .ok speed => speed | .error _ => speed
          let decompNow : DecompState :=
            {pending, currentTask, lastBatchSize, decompressed, decompFailed}
          IO.eprint (mkStatus {last, success, failed, done, speed, decomp := decompNow})
          last := now
       | .error e =>
        IO.println s!"Non-JSON output from curl:\n  {line}\n{e}"
    let decompNow : DecompState :=
      {pending, currentTask, lastBatchSize, decompressed, decompFailed}
    pure {last, success, failed, done, speed, failedHashes, decomp := decompNow}
  -- Count transfers without a completion report as failures.
  let s ← if s.done < size then do
      IO.eprintln s!"\ncurl exited with code {exitCode} after it reported {s.done} of {size} transfers"
      unless stderr.isEmpty do IO.eprintln stderr.trimAscii
      pure { s with failed := s.failed + (size - s.done) }
    else pure s
  if s.done > 0 then
    -- to avoid confusingly moving on without finishing the count
    IO.eprintln (mkStatus s)
  return (s, ← servedRef.get)

/-- Download files from one location. Returns the transfer state and the delivered hashes.
Delivered files land in `CACHEDIR` under their final names. Parallel mode continues the
decompression pipeline in `decompState`; serial mode passes it through. -/
private def downloadFilesFromLocation (location : Location)
    (hashMap : IO.ModuleHashMap)
    (mode : IO.CurlMode) (decompConfig : Option DecompConfig) (decompState : DecompState) :
    IO (TransferState × Std.HashSet UInt64) := do
  let size := hashMap.size
  if mode.parallel then
    IO.FS.writeFile IO.CURLCFG (← mkGetConfigContent location hashMap)
    let args := #["--request", "GET", "--parallel", "--silent", "--show-error"] ++
      (← curlParallelMaxArgs) ++
      -- Avoid passing `--fail` here: it slows parallel transfers on curl
      -- 8.13.0, and it makes `--retry-all-errors` retry every 404 miss.
      curlFollowRedirectArgs ++ curlStallArgs ++
      (if mode.retry then curlRetryArgs (supportLegacyCurl := false) else #[]) ++
      #["--write-out", curlGetWriteOut, "--config", IO.CURLCFG.toString]
    let (s, served) ← monitorCurl args size "Downloaded" "speed_download"
      classifyDownload (removeOnError := true)
      decompConfig decompState
    IO.FS.removeFile IO.CURLCFG
    -- curl omitted reports, so every unserved file counts as failed.
    let s := if s.done < size then
        { s with failedHashes := hashMap.fold (init := s.failedHashes) fun acc _ hash =>
            if served.contains hash then acc else acc.insert hash }
      else s
    return (s, served)
  else
    let r ← hashMap.foldM (init := []) fun acc _ hash => do
      pure <| (hash, ← IO.asTask do
        downloadFile location hash) :: acc
    -- Anything but a delivery or a 404 miss is a failure, including a task that threw.
    let (served, failedHashes) :=
      r.foldl (init := ((∅ : Std.HashSet UInt64), (∅ : Std.HashSet UInt64)))
        fun (served, failedHashes) (hash, t) =>
          match t.get with
          | .ok .delivered => (served.insert hash, failedHashes)
          | .ok .miss => (served, failedHashes)
          | _ => (served, failedHashes.insert hash)
    return ({ failedHashes, decomp := decompState }, served)

/-- Build read locations from bases paired with optional container identities.
`Container.location` adds each container's segment. A URL without a container
identity is the complete root of a user-supplied endpoint.

Without `--unsafe` (`unsafeScopes` empty), produce one location per input base
at `scope?`. When no explicit scope applies, `headScope?` supplies the scope
only for the `forks` container. This lets a plain `cache get` read the fork
artifacts for the checked-out commit. Other locations do not inherit HEAD.

With `--unsafe`, produce one forks location per discovered SHA, in the supplied
order. Every other input base produces one unscoped location, including an
endpoint override. The explicit `scope?` and `headScope?` are ignored. -/
def readLocationsFrom (repo : String) (containerBases : List (Option Container × String))
    (scope? : Option String) (unsafeScopes : List String)
    (headScope? : Option String := none) : List Location :=
  containerBases.flatMap fun (c, base) =>
    let location scope? := match c with
      | some c => c.location base repo scope?
      -- The read endpoint is flat for every repo.
      | none => Location.ofEndpoint base "MATHLIB_CACHE_GET_URL" MATHLIBREPO none
    if unsafeScopes.isEmpty then
      [location (if c == some Container.forks then scope? <|> headScope? else scope?)]
    else if c == some Container.forks then
      unsafeScopes.map fun sha => location (some sha)
    else
      [location none]

/--
The locations a read for `repo` tries, most trusted first: the lookup chain of
`effectiveGetBases`, resolved by `readLocationsFrom` at the
resolved scope (`getRepoScope`), with the Mathlib checkout's HEAD as the default
scope of the `forks` round. `unsafeScopes` is the list of SHA scopes
discovered by `cache get --unsafe` (empty for a normal read).
-/
def readLocations (repo : String) (unsafeScopes : List String := []) :
    IO.CacheM (List Location) := do
  let containerBases ← effectiveGetBases repo
  let scope? ← getRepoScope
  -- With no explicit scope, the forks round defaults to HEAD: `cache get` on a
  -- checked-out commit retrieves what CI built for exactly that commit, fork
  -- included. This adds no trust over an unscoped forks read — the namespace
  -- can only hold artifacts built from the commit the reader already has.
  let headScope? ← if scope?.isNone && unsafeScopes.isEmpty then
      try pure (some (← getGitCommitHash)) catch _ => pure none
    else pure none
  return readLocationsFrom repo containerBases scope? unsafeScopes headScope?

/-- `missing` counts the files no location served. `failed` counts those among them that
failed in the last pass, and sets the exit code. -/
structure DownloadResult where
  failed : Nat := 0
  missing : Nat := 0

/-- Download files to `CACHEDIR`. The first pass tries `locations` in order; a second pass
retries the failed files in fresh `curl` processes. Parallel mode decompresses files during
the download when `decompress` is true. With `unsafeMode`, the download reports how many
files each commit scope served. `repo` labels the messages. The caller explains missing
files. -/
def downloadFiles
    (repo : String) (locations : List Location) (hashMap : IO.ModuleHashMap)
    (forceDownload : Bool) (mode : IO.CurlMode)
    (decompress : Bool := false)
    (isMathlibRoot : Bool := false) (mathlibDepPath : FilePath := ".")
    (unsafeMode : Bool := false) : IO DownloadResult := do
  let hashMap ← if forceDownload then pure hashMap else hashMap.filterExists false
  if hashMap.isEmpty then IO.println "No files to download"; return {}
  IO.FS.createDirAll IO.CACHEDIR

  if locations.isEmpty then
    IO.eprintln "No cache locations configured for download"
    return { failed := hashMap.size }

  -- Set up one decompression config for all download rounds, with the pipeline
  -- state carried between them via `decompState`.
  -- The pipeline carries only files that arrive from the server, and the filter
  -- above keeps only hashes that the cache directory lacks. Each of these files
  -- is therefore a new artifact, so overwrite always: a skip here can only keep
  -- an artifact that the new one replaces.
  let decompConfig ← if decompress then
    let hashToMod : Std.HashMap UInt64 Lean.Name := hashMap.fold (init := ∅) fun acc mod hash =>
      acc.insert hash mod
    pure (some { hashToMod, force := true, isMathlibRoot, mathlibDepPath : DecompConfig })
  else
    pure none

  -- `batch`: files the current pass still needs. `missing`: files no round has served.
  let mut batch := hashMap
  let mut missing := hashMap.size
  let mut decompState : DecompState := {}
  let mut scopeServed : Std.HashMap String Nat := ∅
  -- The first pass tries every file. The second pass retries the hard failures
  -- that no location served.
  for retry in [false, true] do
    if batch.isEmpty then break
    if retry then
      IO.println s!"Retrying {batch.size} failed download(s)"
    let mut failedHashes : Std.HashSet UInt64 := ∅
    for location in locations do
      if batch.isEmpty then break
      let scopeNote := match location.sha? with | some s => s!" (scope {s})" | none => ""
      IO.println s!"Attempting to download {batch.size} file(s) from {repo} cache at \
        {location.root}{scopeNote}"
      let before := batch.size
      let (s, served) ← downloadFilesFromLocation location batch mode
        decompConfig decompState
      decompState := s.decomp
      failedHashes := failedHashes.insertMany s.failedHashes
      batch := batch.filter fun _ hash => !served.contains hash
      let fetched := before - batch.size
      missing := missing - fetched
      if unsafeMode && fetched > 0 then
        if let some sha := location.sha? then
          scopeServed := scopeServed.insert sha (scopeServed.getD sha 0 + fetched)
    batch := batch.filter fun _ hash => failedHashes.contains hash
  let downloadFailed := batch.size

  -- `--unsafe`: report which fork commits actually contributed files, so the
  -- user knows whose artifacts they ended up trusting.
  if unsafeMode then
    if scopeServed.isEmpty then
      IO.eprintln "--unsafe: no fork scopes supplied files."
    else
      IO.eprintln s!"--unsafe: cache served from {scopeServed.size} fork commit scope(s):"
      for (sha, n) in scopeServed do
        IO.eprintln s!"  {sha} → {n} file(s)"
      if missing > 0 then
        IO.eprintln s!"  {missing} file(s) still missing after all scopes."

  -- Drain the decompression pipeline accumulated across all rounds.
  if let some config := decompConfig then
    let (decompressed, decompFailed) ← finalizeDecomp decompState config
    IO.println s!"Decompressed {decompressed} file(s)"
    if decompFailed > 0 then
      IO.println s!"{decompFailed} decompression(s) failed"
      IO.Process.exit 1

  if downloadFailed > 0 then
    IO.println s!"{downloadFailed} download(s) failed"
  return { failed := downloadFailed, missing }

/-- Check if the project's `lean-toolchain` file matches mathlib's.
Print and error and exit the process with error code 1 otherwise. -/
def checkForToolchainMismatch : IO.CacheM Unit := do
  let mathlibToolchainFile := (← read).mathlibDepPath / "lean-toolchain"
  let downstreamToolchain ← IO.FS.readFile "lean-toolchain"
  let mathlibToolchain ← IO.FS.readFile mathlibToolchainFile
  if !(mathlibToolchain.trimAscii == downstreamToolchain.trimAscii) then
    IO.println "Dependency Mathlib uses a different lean-toolchain"
    IO.println s!"  Project uses {downstreamToolchain.trimAscii}"
    IO.println s!"  Mathlib uses {mathlibToolchain.trimAscii}"
    IO.println "\nThe cache will not work unless your project's toolchain matches Mathlib's toolchain"
    IO.println s!"This can be achieved by copying the contents of the file `{mathlibToolchainFile}`
into the `lean-toolchain` file at the root directory of your project"
    if !System.Platform.isWindows then
      IO.println s!"You can use `cp {mathlibToolchainFile} ./lean-toolchain`"
    else
      IO.println s!"On powershell you can use `cp {mathlibToolchainFile} ./lean-toolchain`"
      IO.println s!"On Windows CMD you can use `copy {mathlibToolchainFile} lean-toolchain`"
    IO.Process.exit 1
  return ()

/-- A human-readable description of a manifest package entry's source. -/
def packageEntrySrcDesc (entry : Lake.PackageEntry) : String :=
  match entry.src with
  | .git _ rev _ _ => (rev.take 12).toString
  | .path dir _ => s!"path:{dir}"

/-- Check whether two manifest package entries refer to the same source. -/
def packageEntrySrcMatch (a b : Lake.PackageEntry) : Bool :=
  match a.src, b.src with
  | .git urlA revA _ subDirA, .git urlB revB _ subDirB =>
    urlA == urlB && revA == revB && subDirA == subDirB
  | .path dirA _, .path dirB _ => dirA == dirB
  | _, _ => false

/-- Check if the project's `lake-manifest.json` pins shared dependencies at different versions
than mathlib's `lake-manifest.json`. Print a warning and exit if so, since the cache will compute
wrong hashes. -/
def checkForManifestMismatch : IO.CacheM Unit := do
  let mathlibDepPath := (← read).mathlibDepPath
  let downstreamEntries ← Lake.Manifest.tryLoadEntries "lake-manifest.json"
  let mathlibEntries ← Lake.Manifest.tryLoadEntries (mathlibDepPath / "lake-manifest.json")
  let downstreamByName : Std.HashMap Lean.Name Lake.PackageEntry :=
    downstreamEntries.foldl (init := ∅) fun m e => m.insert e.name e
  let mut directMismatches : Array (String × String × String) := #[]
  let mut inheritedMismatches : Array (String × String × String) := #[]
  for mathlibEntry in mathlibEntries do
    if let some downstreamEntry := downstreamByName[mathlibEntry.name]? then
      unless packageEntrySrcMatch mathlibEntry downstreamEntry do
        let name := mathlibEntry.name.toString
        let downstreamDesc := packageEntrySrcDesc downstreamEntry
        let mathlibDesc := packageEntrySrcDesc mathlibEntry
        if downstreamEntry.inherited then
          inheritedMismatches := inheritedMismatches.push (name, downstreamDesc, mathlibDesc)
        else
          directMismatches := directMismatches.push (name, downstreamDesc, mathlibDesc)
  let allMismatches := directMismatches ++ inheritedMismatches
  unless allMismatches.isEmpty do
    IO.println "Warning: your project pins different versions of some dependencies than Mathlib."
    IO.println "This will cause `lake exe cache get` to compute wrong hashes.\n"
    for (name, downstreamDesc, mathlibDesc) in allMismatches do
      IO.println s!"  {name}:"
      IO.println s!"    project: {downstreamDesc}"
      IO.println s!"    mathlib: {mathlibDesc}"
    if !directMismatches.isEmpty then
      IO.println "\nRemove these dependencies from your lakefile and let them come \
        transitively from Mathlib."
    if !inheritedMismatches.isEmpty then
      IO.println "\nSome mismatched dependencies come transitively from other packages \
        in your lakefile. \
        Try putting `require mathlib` last in your lakefile so that Mathlib's versions take \
        precedence, then run `lake update`."
    IO.Process.exit 1

/-- Downloads missing files, and unpacks files.

Returns the number of files no location served, so the caller can print the
appropriate missing-files guidance (see `warnIfMissingFiles`).

`repo` is the already-resolved GitHub repo (see `resolveRepo`). `readLocations`
resolves the locations to try, including endpoint and container overrides,
explicit scopes, and the forks HEAD fallback. Without an override, the fork
lookup chain starts with `master`, which supplies shared upstream artifacts.

`rootHash` is the root hash of the current checkout. It decides whether the
unpack overwrites every file; see `IO.rootHashChanged`. `fullRun` states that
`hashMap` holds every module of the cache, which a `cache get` with a module
argument does not. Only a full run records the root hash. -/
def getFiles
    (repo : String) (hashMap : IO.ModuleHashMap)
    (forceDownload forceUnpack : Bool) (mode : IO.CurlMode) (decompress : Bool)
    (rootHash : UInt64) (fullRun : Bool)
    (unsafeScopes : List String := [])
    : IO.CacheM Nat := do
  let isMathlibRoot ← IO.isMathlibRoot
  unless isMathlibRoot do
    checkForToolchainMismatch
    checkForManifestMismatch

  -- The per-module check in `IO.needsDecompression` cannot see a change of the
  -- toolchain, the lakefile or the manifest. Overwrite every already-cached
  -- file when the root hash differs. See `IO.rootHashChanged`.
  let forceUnpack := forceUnpack || (← IO.rootHashChanged rootHash)

  let mathlibDepPath := (← read).mathlibDepPath
  let startTime ← IO.monoMsNow

  -- Start background decompression of already-cached files before downloading.
  -- Skip when forceDownload is set, since downloadFiles will re-download (and pipeline-decompress)
  -- all files including already-cached ones, which would race with this background task.
  let bgDecomp ← if decompress && !forceDownload then
    if let some plan ← IO.prepareDecompConfig hashMap forceUnpack then
      if plan.alreadyDecompressed > 0 then
        IO.println s!"Decompressing {plan.needsDecomp} already-cached file(s) \
          ({plan.alreadyDecompressed} already decompressed)"
      else
        IO.println s!"Decompressing {plan.needsDecomp} already-cached file(s)"
      let task ← IO.asTask (IO.spawnLeanTarDecompress plan.config forceUnpack)
      pure (some (task, plan.needsDecomp))
    else pure none
  else pure none

  let result ← downloadFiles repo (← readLocations repo unsafeScopes) hashMap forceDownload
    mode
    (decompress := decompress)
    isMathlibRoot mathlibDepPath (unsafeMode := !unsafeScopes.isEmpty)
  if result.failed > 0 then
    IO.println s!"Downloading {result.failed} files failed"
    IO.Process.exit 1

  -- Wait for decompression of already-cached files to complete
  if let some (task, size) := bgDecomp then
    match task.get with
    | .ok exitCode =>
      if exitCode != 0 then
        IO.eprintln s!"Decompression of already-cached files failed (exit code {exitCode})"
        IO.Process.exit 1
      IO.println s!"Decompressed {size} already-cached file(s)"
    | .error e =>
      IO.eprintln s!"Decompression of already-cached files error: {e}"
      IO.Process.exit 1

  let elapsed := (← IO.monoMsNow) - startTime
  if decompress then
    if mode.parallel then
      -- No sweep here. The pipeline unpacks every file that it fetches, and
      -- the background task unpacks every already-cached file that needs it.
      -- With `forceDownload` there is no background task, and the pipeline
      -- fetches and unpacks everything instead. A failure on either side
      -- exits above, so no work is left at this point.
      IO.println s!"Completed successfully in {elapsed} ms!"
      -- Files that the server lacks stay stale in the build directory. The
      -- record is still safe to write, because these files are also absent
      -- from the cache directory, so a later run downloads them and the
      -- pipeline overwrites them without a check. This write is sound only
      -- while the pipeline overwrites every file that it fetches.
      if fullRun then IO.writeUnpackedRootHash rootHash
    else
      -- Serial mode downloads without the pipeline, so unpack everything here.
      IO.unpackCache hashMap forceUnpack rootHash fullRun
  else if result.missing == 0 then
    IO.println "Downloaded all files successfully!"
  else
    IO.println s!"Downloaded all available files ({result.missing} not in the cache)."
  return result.missing

end Get

section Stage

def copyCmd : String := if System.Platform.isWindows then "COPY" else "cp"

/-- Copies cached files to a directory, intended for 'staging' -/
def stageFiles
    (destinationPath : FilePath) (fileNames : Array String) : IO Unit := do
  let size := fileNames.size
  if size > 0 then
    IO.FS.createDirAll destinationPath
    let paths := fileNames.map (s!"{IO.CACHEDIR / ↑·}")
    let args := paths.push destinationPath.toString
    IO.println s!"Copying {size} file(s) to {destinationPath}"
    discard <| IO.runCmd copyCmd args
  else IO.println "No files to stage"

/-- Copies staged files into the local cache directory. -/
def unstageFiles (stagingDir : FilePath) (overwrite : Bool) : IO Unit := do
  unless (← stagingDir.isDir) do
    IO.println "--staging-dir must be a directory"
    return
  let files ← IO.getFilesWithExtension stagingDir "ltar"
  let enumerationSize := files.size
  IO.println s!"{enumerationSize} files found in staging directory"
  let files ← if overwrite then pure files else
    files.filterM fun file => do
      let dest := IO.CACHEDIR / file.fileName.get!
      return !(← dest.pathExists)
  let size := files.size
  if !overwrite then
    IO.println s!"{enumerationSize -  size} files will be skipped because they exist in the cache"

  if size > 0 then
    IO.FS.createDirAll IO.CACHEDIR
    let args := files.map (·.toString) ++ #[IO.CACHEDIR.toString]
    IO.println s!"Placing {size} file(s) from {stagingDir} into {IO.CACHEDIR}"
    discard <| IO.runCmd copyCmd args
  else
    IO.println "No files to unstage"

end Stage

end Cache.Requests
