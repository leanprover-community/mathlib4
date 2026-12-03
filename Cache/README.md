# Mathlib Cache

This directory contains the implementation of Mathlib's build cache system (`lake exe cache`), which downloads pre-built `.olean` files to avoid recompiling the entire library.

> **Note**: A new `lake cache` command is currently being designed and implemented in Lake itself. This will eventually replace the Mathlib-specific `lake exe cache` and work for all repositories. Until then, this cache system remains the primary way to get pre-built artifacts for Mathlib.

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
| `MATHLIB_CACHE_GET_URL`          | Download from this single URL as a flat namespace (see [Operating an external cache](#operating-an-external-cache)) | unset |

An empty value means unset. The upload variables are internal to mathlib CI;
see [`CI.md`](./CI.md).

## How It Works

### File Hashing

Each Lean file's cache is identified by a hash computed from:

1. **Root hash**: A combination of:
   - `lakefile.lean` content
   - `lean-toolchain` content
   - `lake-manifest.json` content
   - The content of the `embedded` paths in `external-inputs.json` (see
     [Embedded files](#embedded-files))
   - The Lean compiler's git hash
   - A generation counter (bumped to invalidate all caches)

2. **File hash**: Mixing:
   - The root hash
   - The file's path relative to its package
   - The file's content hash
   - Hashes of all imported files

This ensures that any change to toolchain, dependencies, or source files produces a different cache key.
`Cache/KeyInputs.lean` holds the data that these hashes cover.

### Embedded files

The `embedded` field of `external-inputs.json` lists the files outside the Lean sources whose
content goes into build outputs, for example through `include_str`. Each path names a file,
relative to the repository root. The content of these files goes into the root hash.
`lakefile.lean` reads the same list, so Lake also rebuilds Mathlib when one of these files
changes. A module that embeds a new file should have that file in the list.

Every Mathlib module depends on these files, not only the modules that read them. Lake adds a
dependency (`needs`) to all modules of a library and cannot add one to a single module. The
cache key follows Lake: each cached module contains the `.trace` file that Lake wrote, and Lake
rebuilds a module when that trace does not agree with its own. Because the root hash includes
these files, the two agree for every module. These files change rarely, so the full rebuild
after a change costs little.

### Other files that modules read

The `read` field of `external-inputs.json` lists the other files outside the Lean sources that
modules read while they elaborate, for example the data of a linter. Their content does not go
into build outputs, so the cache key does not cover them. In a CI build, `lean` can read the
`embedded` and `read` files and no other file outside the Lean sources and the build outputs
(see [SECURITY.md](SECURITY.md)). A module that reads a new file should have that file in one
of the two lists.

### Cache File Format

Cache files use the `.ltar` format (Lean tar), handled by [leantar](https://github.com/digama0/leangz). Each `.ltar` contains:

- `.olean` files (compiled Lean)
- `.ilean` files (interface info)
- `.trace` files (build traces)
- `.c` files (generated C code)
- Associated `.hash` files

### Cached Packages

The cache covers these packages:

- `Mathlib`
- `Batteries`
- `Aesop`
- `Cli`
- `ImportGraph`
- `LeanSearchClient`
- `Plausible`
- `Qq`
- `ProofWidgets`
- `Archive`
- `Counterexamples`
- `MathlibTest`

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
3. **`--cache-from` widens the read chain** — you are explicitly telling the tool
   to trust containers beyond the repo default.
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
