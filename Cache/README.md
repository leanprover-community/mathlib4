# Mathlib Cache

This directory contains the implementation of Mathlib's build cache system (`lake exe cache`), which downloads pre-built `.olean` files to avoid recompiling the entire library.

> **Trust model & security**: see [`SECURITY.md`](./SECURITY.md) for the
> trust model behind the multi-container split.

## Quick Start

```bash
# Download and unpack cache for all of Mathlib
lake exe cache get

# Force re-download everything
lake exe cache get!

# Download cache for specific files only (and their dependencies)
lake exe cache get Mathlib/Algebra/Group/Basic.lean
lake exe cache get Mathlib.Algebra.Group.Basic
```

## Commands

### Reading and local maintenance

| Command         | Description                                                         |
|-----------------|---------------------------------------------------------------------|
| `get [ARGS]`    | Download linked files missing on the local cache and decompress     |
| `get! [ARGS]`   | Download all linked files and decompress (force re-download)        |
| `get- [ARGS]`   | Download linked files missing to local cache, but do not decompress |
| `pack`          | Compress non-compressed build files into the local cache            |
| `pack!`         | Compress build files into the local cache (no skipping)             |
| `unpack`        | Decompress linked already downloaded files                          |
| `unpack!`       | Decompress linked already downloaded files (no skipping)            |
| `clean`         | Delete non-linked files                                             |
| `clean!`        | Delete everything on the local cache                                |
| `lookup [ARGS]` | Show information about cache files for the given Lean files         |
| `query`         | Find the most recent commit with cached entries on the current branch |


### Operating an external cache

The upload commands (`put`, `put!`, `put-staged`) are internal to mathlib CI and documented in [`CI.md`](./CI.md); public consumers of this tool should not rely on their details.

A custom cache can rely on the staging commands:

| Command     | Description                                                          |
|-------------|----------------------------------------------------------------------|
| `stage`     | Copy files not already `pack`ed to `--staging-dir`                   |
| `stage!`    | Copy all linked cache files to `--staging-dir`                       |
| `unstage`   | Copy `*.ltar` files from `--staging-dir` into the local cache        |
| `unstage!`  | Same, overwriting files that already exist in the local cache        |

To operate an external cache, run `stage` to produce the artifact set, upload
it under an `f/` prefix with any storage client, and point readers at the
endpoint with `MATHLIB_CACHE_GET_URL`. `get` requests
`{endpoint}/f/{hash}.ltar`; `stage` writes the `.ltar` files flat into the
staging directory, so the upload adds the `f/` segment.

The endpoint replaces the `master` container in the read chain (see
[Trust-ordered containers](#trust-ordered-containers)). The variable has no
effect on the `forks` container: on a fork commit, `get` reads the endpoint
first and then the fork cache of that commit from the public cache endpoint.
On a fork, pass `--cache-from=master` to read only the endpoint.

Example:

```bash
# Produce the artifact set for your endpoint:
lake exe cache stage --staging-dir=./cache-out
# Upload it under the endpoint's f/ prefix, with any storage client:
rclone copy ./cache-out remote:my-bucket/my-prefix/f/
# Point readers at the endpoint:
MATHLIB_CACHE_GET_URL=https://cache.example.org/my-prefix lake exe cache get
```

### Arguments

The `get`, `get!`, `get-`, and `lookup` commands accept:

- Module names: `Mathlib.Algebra.Group.Basic`
- File paths: `Mathlib/Algebra/Group/Basic.lean`
- Folder names: `Mathlib/Data/` (finds all Lean files inside)
- Glob patterns: `Mathlib/**/Order/*.lean` (via shell expansion)

When arguments are provided, only the specified files and their transitive imports are downloaded.

### Options

| Option              | Description                                                                                |
|---------------------|--------------------------------------------------------------------------------------------|
| `--repo=OWNER/REPO` | Override the repository to fetch cache from (e.g., `--repo=leanprover-community/mathlib4`) |
| `--cache-from=LIST` | For `get`/`get!`/`get-`/`lookup`: trust-ordered, comma-separated list of containers to read from. Overrides the per-repo default (see [Trust-ordered containers](#trust-ordered-containers)). |
| `--scope=REF`       | For `get`/`get!`/`get-`: read from the SHA-scoped namespace for the given git ref (anything `git rev-parse` accepts: `HEAD`, branch, tag, SHA). Use the SHA reported by `cache query`. Triggers the non-default-scope security notice. |
| `--unsafe`          | For `get`/`get!`/`get-`: instead of pinning one `--scope`, automatically walk this branch's history and read the `forks` container at the most recent cached fork commit (newest first if `--unsafe-window` allows more than one), until the cache is satisfied (see [Unsafe automatic scope walk](#unsafe-automatic-scope-walk)). Mutually exclusive with `--scope`; always triggers the security notice. |
| `--unsafe-window=N` | Number of cached fork commits `--unsafe` will try (default `1`). Implies `--unsafe`. |
| `--staging-dir=DIR` | For `stage`/`stage!`/`unstage`/`unstage!`: the staging directory. |
| `--lake-cache`      | For `get`/`get!`/`put`: transfer Lake's cache (see [Lake's cache](#lakes-cache)). Accepts only `--scope=REF` and `--staging-dir=DIR`. `--lake-cache=false` turns it off. |

## Trust-ordered containers

The cache is split across multiple containers, logical namespaces in the URL
contract `/{container}/{key}`. Container names accepted by `--cache-from=LIST`:
`master`, `forks`.

`cache get` resolves a file by trying a default chain of containers in
order, depending on the repo:

| GitHub repo                             | Container order tried |
|-----------------------------------------|-----------------------|
| `leanprover-community/mathlib4`         | `master`              |
| any fork (PRs)                          | `master`, `forks`     |
| downstream with mathlib as a dependency | `master`              |

Override the read chain with `--cache-from=LIST`:

```bash
# Read only from the master container
lake exe cache get --cache-from=master

# Read master first, then forks
lake exe cache get --cache-from=master,forks
```

## Public cache endpoint

`cache get` reads artifacts through `https://cache.mathlib.org`, the public cache endpoint for mathlib artifacts.

## Environment Variables

| Variable                         | Description                        | Default                                         |
|----------------------------------|------------------------------------|-------------------------------------------------|
| `MATHLIB_CACHE_DIR`              | Directory for cached `.ltar` files | `$XDG_CACHE_HOME/mathlib` or `~/.cache/mathlib` |
| `MATHLIB_CACHE_GET_URL`          | Download the `master` cache from this single URL as a flat namespace (see [Operating an external cache](#operating-an-external-cache)) | unset |
| `MATHLIB_USE_LAKE_CACHE`         | `1` or `true` selects `--lake-cache` for `get` and `get!`; `get-` fails. Uploads and other commands are unaffected. | unset |

An empty value means unset. The upload variables are internal to mathlib CI;
see [`CI.md`](./CI.md).

## Lake's cache

Support for Lake's native cache for `mathlib4` and its dependencies is still considered experimental and opt-in (via the `--lake-cache` flag). It will eventually become the default mode for `lake exe cache`.

`lake exe cache get --lake-cache` downloads the outputs of mathlib and of every package in its manifest into Lake's cache. `lake build` then takes these outputs from Lake's cache and compiles only the modules of your project:

```bash
lake exe cache get --lake-cache
lake build
```

Lake's cache holds the builds of master commits, which mathlib CI publishes to `https://lakecache.mathlib.org`. For any other commit, such as a pull request branch, use `lake exe cache get --lake-cache=false`, which also overrides `MATHLIB_USE_LAKE_CACHE`.

- `--scope=REF` selects the mathlib commit. The default is the revision of mathlib that your `lake-manifest.json` pins, or the `HEAD` commit of a mathlib checkout. The revisions of the dependencies come from the manifest of the mathlib checkout, so `REF` should be the checked-out commit, or a commit with the same manifest. In a project that requires mathlib, `REF` should be a full commit SHA, because the branches in Lake's copy of mathlib can be out of date.
- With module or file arguments, such as `lake exe cache get --lake-cache MyProject.Basic`, the command writes only the mappings. `lake build MyProject.Basic` then downloads the artifacts that it needs, one at a time. For a whole build, the command without arguments is faster.
- `get! --lake-cache` downloads the revision files and the artifacts again.
- `MATHLIB_USE_LAKE_CACHE=1` selects `--lake-cache` for `get` and `get!`, also in the `lake update` hook of mathlib. It makes `get-` fail because Lake's cache does not support that command. `--lake-cache=false` overrides the variable for one command. Uploads require an explicit `--lake-cache`; the variable does not affect them.
- `query` always checks the legacy cache, even when `MATHLIB_USE_LAKE_CACHE` is set. Its result does not establish whether Lake's cache has that commit.
- Run the command through `lake exe`, which sets `LAKE_CACHE_DIR` to the Lake cache of the workspace. Under elan, this cache is a directory of the toolchain.
- The command warns if your workspace pins a package of mathlib's manifest at another revision, or takes it from a local directory. Lake then builds that package and every package that imports it, mathlib included, from source.
- The command fails if the cache has no revision file of mathlib for the commit. If a dependency has no revision file, the command warns and Lake builds that dependency from source.

### Custom download endpoints

`lake exe cache get --lake-cache` and later `lake build` commands resolve the same
`mathlib-lakecache` service. By default, mathlib's lakefile points it at
`https://lakecache.mathlib.org`.

To change both revision and artifact downloads, override the service in
`~/.lake/config.toml`, or in a file selected by `LAKE_CONFIG`:

```toml
[[cache.service]]
name = "mathlib-lakecache"
type = "s3"
artifactEndpoint = "https://example.invalid/cache/artifacts"
revisionEndpoint = "https://example.invalid/cache/revisions"
```

Replace `https://example.invalid/cache` with your cache root. Lake requires both endpoint
fields. Keep the same configuration for `get` and `build`; for a temporary cache, set
`LAKE_CONFIG` to an absolute path in both commands' environment. Use a separate
`LAKE_CACHE_DIR` for an isolated test, so existing local artifacts cannot satisfy it.
Trust the configured publisher; see [the security notes](./SECURITY.md#lakes-cache).

### Layout

```
artifacts/mathlib4/<name>/<toolchain-slug>/<content-hash>.art
revisions/mathlib4/<name>/<toolchain-slug>/<mathlib-commit>/<package-revision>.jsonl
```

- `<name>` is `mathlib` or the name of a package in mathlib's manifest.
- `<toolchain-slug>` is the `lean-toolchain` of the workspace in Lake's normal form (`leanprover/lean4:v4.37.0` for `v4.37.0`), with every character outside `A-Za-z0-9._-` replaced by `-`.
- `<package-revision>` is the revision of the package that mathlib's manifest pins, and the mathlib commit for mathlib itself.

The outputs of a dependency depend on the packages that it imports. For example, two mathlib commits can pin one Aesop revision against two Batteries revisions, and the two builds of Aesop then differ. The path of a revision file therefore contains the mathlib commit, and a revision file holds the outputs of exactly one build. The path of an artifact contains no mathlib commit, so an artifact is stored once for each package and toolchain.

Mathlib CI uploads the artifacts before the revision files, so a published revision file has all its artifacts.

### Lake commands without `lake exe cache`

The pre-built outputs of mathlib reach a project only through `lake exe cache get`, which unpacks `.ltar` files or, with `--lake-cache`, writes mappings into Lake's cache. In a project that requires mathlib, the Lake commands behave as follows:

- `lake update` runs the post-update hook of mathlib, which runs `lake exe cache get`. `MATHLIB_NO_CACHE_ON_UPDATE=1` turns the hook off.
- `lake build` without a previous `lake exe cache get` compiles mathlib and its dependencies from source. So does every command that builds, such as `lake test`, and the language server. For a dependency that has the scope `leanprover` or `leanprover-community` and no build directory, Lake first asks Reservoir for a build archive.
- `lake cache get` asks Reservoir, the default cache service of Lake, for the outputs of each package at that package's own Git revision. Mathlib CI publishes only to `https://lakecache.mathlib.org`, so the command fails with `no outputs found` for each package that Reservoir does not hold.
- `lake cache get --service=mathlib-lakecache` selects the right service, but its default lookup does not use the mathlib-commit scopes described above. Use `lake exe cache get --lake-cache` to select those scopes and write the mappings that `lake build` needs.

### Why the tool wraps Lake's cache

`lake cache get` and `lake cache put` differ from `--lake-cache` in the points below. With a Lake change for each point, `get --lake-cache` reduces to `lake cache get`.

- A package can name a download service only for itself (`downloadCacheService`). A dependency that names no service gets the default service, Reservoir, which mathlib cannot change.
- `lake cache get` looks up each package of a workspace by that package's own Git revision, searches back through its history (`--max-revs`), and rejects `--rev`. Its command line takes one scope for the revision files and the artifacts. The tool calls Lake's API, which takes a revision scope apart from the artifact scope, and puts the mathlib commit in the revision scope only.
- Lake puts the toolchain in the path of a revision file only without a scope or with a repository scope (`--repo`), and puts it in no artifact path. The tool puts the toolchain slug in both scopes.
- Lake keeps a downloaded revision file at `revisions/<package>/<rev>.jsonl` and reuses it unless `--force-download` is set, so this path must identify one build. The tool passes the local scope `<name>/<toolchain-slug>/<mathlib-commit>`.
- `lake cache put` signs its uploads with `LAKE_CACHE_KEY` alone. Mathlib CI uploads with a short-lived credential, which needs a session token.
- `lake build` can download a build archive from Reservoir or from a GitHub release for a dependency that has no build directory. `get --lake-cache` creates the build directory of every Git package of mathlib's manifest, so the outputs come only from Lake's cache or from a local build.

## How It Works

### File Hashing

Each Lean file's cache is identified by a hash computed from:

1. **Root hash**: A combination of:
   - The content of the root hash files: `lakefile.lean`, `lean-toolchain` and `lake-manifest.json` by default
   - The generation number (bumped to invalidate all caches)
   - The lists `rootHashFiles` and `buildFiles` of the [cache configuration](#cache-configuration). With 64-bit hashes, the root hash mixes them only when they differ from the defaults

2. **File hash**: Mixing:
   - The root hash
   - The file's path relative to its package
   - The file's content hash
   - Hashes of all imported files

This ensures that any change to toolchain, dependencies, or source files produces a different cache key.

The hashes are SHA-256 digests when `rootHashGeneration` in the [cache configuration](#cache-configuration) is 6 or more. The name of a cache file then has 64 hexadecimal digits.

A checkout with a number below 6 has 64-bit hashes, and its cache files have names of 16 digits. The checkout selects the scheme, and not the `cache` executable, because CI runs the `cache` of the `master` branch on the checkout of each pull request. Thus a branch keeps its cache files until it merges the commit that sets the number 6.

### Cache Configuration

`Cache/config.json` in the Mathlib checkout holds the values that give each `.ltar` file its name and its content. `cache` reads them from the checkout that it runs on, so the hashes of a checkout do not depend on the `cache` that computes them. Every field is optional. A checkout without the file, or without a field, has a default value, which is a constant of `cache`.

| Field | Description |
|-------|-------------|
| `compatibilityVersion` | The compatibility version of the checkout. See below. |
| `rootHashGeneration` | A number in the root hash. A new number gives a new name to every `.ltar` file. A number of 6 or more selects SHA-256 hashes. |
| `moduleRoots` | The first name components of the modules in the cache, such as `Mathlib` and `Batteries`. The hash of a module mixes only the imports with these roots. A package that Mathlib requires should have its library roots here. |
| `rootHashFiles` | The files whose content the root hash mixes, as paths in the checkout. |
| `buildFiles` | The build files of a module that an `.ltar` file holds: the directory (`lib` for `.lake/build/lib/lean`, `ir` for `.lake/build/ir`), the extension, and whether `cache` needs the file to pack the module. The `trace` file is first. |

The name of an `.ltar` file covers every field except `compatibilityVersion`, which does not change the content of the file. A change to `rootHashGeneration`, `rootHashFiles` or `buildFiles` gives a new name to every `.ltar` file. A change to `moduleRoots` changes the hashes of the modules that import a module of an added or removed root.

`cache` fails on a checkout with a `compatibilityVersion` lower than its `minCompatibilityVersion` (in `Cache/Config.lean`), and tells the user to merge `master`. When `cache` needs a change in every checkout that it runs on, the PR with the change should add 1 to `minCompatibilityVersion` and set `compatibilityVersion` to the new number.

`cache` rejects a file with a field that it does not know. A new field therefore needs two PRs: the first teaches `cache` the field, and the second adds the field to the file.

### Cache File Format

Cache files use the `.ltar` format (Lean tar), handled by [leantar](https://github.com/digama0/leangz). Each `.ltar` contains:

- `.olean` files (compiled Lean)
- `.ilean` files (interface info)
- `.trace` files (build traces)
- `.c` files (generated C code)
- Associated `.hash` files

### Cached Packages

The cache covers the modules whose root is in `moduleRoots` of `Cache/config.json`
(see [Cache Configuration](#cache-configuration)).

CI uploads `MathlibTest` only for commits that write the `master` container.
`lake exe cache get` without arguments does not fetch it. To fetch it, run
`lake exe cache get 'MathlibTest.+'`.

## Finding Cached Commits with `query`

For branches with per-commit SHA scoping (e.g., fork PRs), you can use
`lake exe cache query` to discover which recent commits on your branch have
cached entries. This is useful when your current branch has diverged from
upstream and you want to avoid waiting for CI to build everything.

```bash
# Find the most recent cached commit on the current branch
lake exe cache query

# Example output (on a fork checkout; the canonical repo has no
# per-commit namespace and `query` says so instead):
# Most recent cached commit on this branch for fork alice/mathlib4: 5a3c7e9a...
#
# To use this cache, run:
#   lake exe cache get --scope=5a3c7e9a...
```

The `query` command walks Mathlib's git log backwards from `HEAD`, stopping at the
merge base with `master` or a hard cap of 50 commits (whichever comes first),
and probes each commit for a completed SHA-scoped upload in the `forks`
container. That signal is written by `cache put` only after a successful
upload, so its presence is a reliable "this commit was cached" signal. `query`
prints the SHA to stdout (and does not auto-apply it) — you manually copy the
result into your `cache get` command if desired.

If `query` finds nothing, run a plain `cache get`. Either CI had nothing
fork-specific to upload (for example, for a tooling-only PR), so the master cache
serves every file, or CI has not built your commits yet. In the second case, run
`cache get` again after CI finishes.

### Boolean probe on a single commit

`lake exe cache query <REF>` checks a specific commit and exits with 0 (cached)
or 1 (not cached). The ref can be `HEAD`, a branch name, a tag, or a SHA — anything
`git rev-parse` accepts.

```bash
# Is the current checkout's HEAD cached?
lake exe cache query HEAD && echo "yes" || echo "no"

# Is a specific SHA cached?
lake exe cache query 5a3c7e9a2f8c1d6b4e0f9a2c3d4e5f6a7b8c9d0e
# prints "cached: 5a3c7e9a..." (exit 0) or "not cached: 5a3c7e9a..." (exit 1)
```

All Git lookups use the Mathlib source directory, including HEAD, scope refs,
and history walks. In a downstream project, this is the Mathlib dependency
directory. By default, `query` targets that checkout's Git remote. Pass
`--repo=` to override the remote without changing where refs resolve.

### Unsafe automatic scope walk

`cache get --unsafe` folds the `query` discovery into the download itself: rather
than asking you to copy one SHA into `--scope=`, it walks your branch history
(`HEAD` back to the merge base with `master`) for commits that have a cached fork
build and reads the `forks` container at their scope. By
default it uses just the single most recent such commit; `--unsafe-window=N`
widens this to the `N` most recent, tried newest first with files fetched in one
round dropped from the next.

```bash
lake exe cache get --unsafe             # use the most recent cached fork commit
lake exe cache get --unsafe-window=10   # try the 10 most recent (implies --unsafe)
```

The trust-ordered container chain is unchanged: `master` is still tried first and
serves the bulk of every fork's files by hash; only the `forks` round is expanded
into one round per discovered SHA. If no cached fork commit is found in range,
`--unsafe` falls back to a plain unscoped read.

`--unsafe` trusts the artifacts of *every* commit it tries, so it always prints
the [non-default-scope security notice](#security-warning-non-default-scope). It
is mutually exclusive with `--scope=` (which pins exactly one commit).

### Missing-files note from `cache get`

If some files are not found in any container, `cache get` prints a note to
stderr. On a fork branch whose HEAD has no fork cache, the note points you at
`cache query`. Otherwise, it says that your checkout has diverged from upstream.

## Security Warning: Non-Default Scope

When you read cache artifacts at a non-default scope, the cache tool prints a
security warning to stderr. This happens when:

1. **`--unsafe` is passed** — you are letting the tool walk history and trust the
   artifacts of whichever recent fork commit(s) it finds cached.
2. **`--scope=` is passed** — you are reading from a specific commit's
   namespace instead of the repo's default trust chain.
3. **`--cache-from` selects a list that is not a prefix of the default read chain.**
   On a fork, `--cache-from=master` drops the fallback and stays silent.
   `--cache-from=forks` skips `master` and triggers a warning.
4. **`--repo` overrides the detected git remote** — you are reading cache for a
   different repository than the Mathlib checkout's git remote.

Example warning:

```
=================================================================
SECURITY: reading cache at a non-default scope
=================================================================
You are reading cache artifacts at a scope outside the default trust
boundary for this repo. The cache cannot verify the contents of these
artifacts; you are choosing to trust whoever uploaded them.

Repository: leanprover-community/mathlib4
Reason: --scope=5a3c7e9a2f8c1d6b4e0f9a2c3d4e5f6a7b8c9d0e (explicit per-commit scope)
=================================================================
```

This warning is always printed — it cannot be suppressed with `--quiet`. The
warning is purely informational; it does not prompt for confirmation (so it
doesn't interfere with CI).

## Tests

The cache tool's pure logic (container URL construction, per-repo allowlist,
CLI parsing) is covered by a standalone test exe:

```bash
lake exe cache-test
```

The exe builds only `Cache.*` and its direct deps — it does not require
Mathlib or `MathlibTest`. Exits 0 on success, non-zero on failure.

> A Lake package has a single `testDriver`, which the enclosing `mathlib`
> package already binds to `MathlibTest`. If the cache tool ever moves to
> its own Lake project, the `cache-test` exe can be promoted to that
> project's `testDriver` so `lake test` invokes it directly.

## Dependencies

The cache system automatically downloads and manages:

- **curl** (>=7.84) - for parallel downloads
- **leantar** - for `.ltar` compression/decompression

Downloads use a static curl on Linux x86_64 and aarch64 if the system version is too old.
On other platforms, older curl versions use serial downloads.
curl 8.18 and 8.19 run parallel downloads without retries (these versions hang on parallel retries).
Uploads require curl >=8.20 on `PATH`.

## File Locations

| Path                        | Description                  |
|-----------------------------|------------------------------|
| `~/.cache/mathlib/`         | Default cache directory      |
| `~/.cache/mathlib/*.ltar`   | Cached build artifacts       |
| `~/.cache/mathlib/*.ltar.<pid>.part` | Downloads in flight, renamed on success |
| `~/.cache/mathlib/curl-<pid>.cfg` | Temporary curl configuration |
| `.lake/build/lib/lean/`     | Unpacked `.olean` files      |
| `.lake/build/ir/`           | Unpacked `.c` files          |

The cache directory is per user, not per checkout, so several `cache` runs can
be in flight in it at once. Everything temporary is therefore named with the
writing process's id, and one run only ever renames or removes its own files.
