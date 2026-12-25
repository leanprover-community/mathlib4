# Cache trust model & security notes

## Background

The mathlib build cache holds CI-built artifacts shared across every
contributor's local checkout. A PR can run arbitrary code during its CI build
(Lean executes user code at elaboration time), so it can write any bytes into
the artifacts that are then packed and uploaded. The infrastructure cannot
validate artifact content; verifying integrity would mean re-running the build,
defeating the point of caching.

The cache thus cannot prevent a malicious build from producing a poisoned
artifact; it prevents delivery of that artifact to a higher-trust consumer.
Artifacts produced at trust level T are only readable by consumers at level T
or below.

## Lake's cache

`lake exe cache get --lake-cache` reads a separate cache at
`https://lakecache.mathlib.org`. It is intended for builds of master commits
published by mathlib CI. The container hierarchy and enforcement layers below
describe the legacy `.ltar` cache, not this separate service.

Lake checks downloaded artifacts against the content hashes in the revision
mappings. This detects bytes that do not match those mappings. It does not
prove that an artifact comes from the claimed source: a publisher that controls
the mappings can supply matching hashes for arbitrary bytes. Readers must
trust the publisher of the mappings and its build process. The commit and
toolchain components in the URL identify a build; they do not authenticate it.
The service must restrict publication to trusted CI writers.

Both `get --lake-cache` and later `lake build` downloads resolve the named
`mathlib-lakecache` service, which defaults to the production endpoint.
A user configuration can select another publisher for both paths; see
[custom download endpoints](./README.md#custom-download-endpoints).
`MATHLIB_LAKE_CACHE_PUT_URL` selects the upload destination.

A missing mathlib revision is an error; the tool does not fall back to the
legacy cache. `--unsafe` and `--cache-from` do not apply to Lake's cache and
are rejected. Use `--lake-cache=false` to select the legacy cache explicitly,
also when `MATHLIB_USE_LAKE_CACHE` is set.

## Trust hierarchy and containers

The model spans two storage containers, each written by a distinct class of
CI job and assigned a trust level:

| Container             | Who may write                                          | Trust  |
|-----------------------|--------------------------------------------------------|--------|
| `master`              | mathlib4 `master`/`staging`, `v4.*` release tags       | high   |
| `forks`               | mathlib4 PR builds, non-master branches, `bors try`    | medium |

Each writer identity is granted write access to exactly one container, enforced
by the storage backend. An upload aimed at any other container is rejected,
regardless of what the cache binary requests.

On the read side, each repo has a default lookup chain — the ordered list of
containers a consumer reads from:

| Consumer                | Default lookup chain |
|-------------------------|----------------------|
| mathlib4                | `master`             |
| forks (PRs)             | `master`, `forks`    |

## Four enforcement layers

The first two enforce the trust boundary; the last two provide correctness
guarantees and additional containment.

### 1. Token-scoped uploads (server-side)

Before uploading, the workflow obtains a short-lived credential for the writer
identity tied to its container. The identity provider issues the credential
only when the workflow's identity — stamped by GitHub from the repo, event
type, and ref — matches a pre-registered grant. The credential's scope is
fixed when it is issued and cannot be widened afterward.

CI mints the credential per job. It is an S3-compatible key pair scoped to
one container's namespace, and the cache tool signs each request with it
(SigV4).

The `forks` credential covers the whole container. Inside it, the trusted upload
tool selects the repo and scope from GitHub's event data (Layer 2),
so a fork PR cannot choose where its artifacts land.

This is the boundary's anchor: a compromised cache binary, a tampered workflow,
or a malicious PR that captures and replays the credential still cannot upload
outside the one container the credential grants.

### 2. Isolation of the cache binary

The cache binary is built from a trusted branch, never from the PR's checkout,
so the PR's toolchain never reaches the compiler that produces it. The binary
runs in two separate jobs — one that fetches and packs artifacts, one that
uploads them — and each job builds its own copy from the trusted source. The
PR's own build writes only its artifacts, which the trusted binary later packs.

The two jobs also run on different runner pools, and the upload token is minted
only in the upload job, so it never reaches the build host; a compromised build
host cannot extract it.

### 3. Read-only source tree during the build

The PR build, where untrusted code runs, executes inside a sandbox that makes
the source tree read-only. This keeps the inputs to the cache key honest while
they are being hashed: without it, a malicious build could rewrite a hash input
(such as the toolchain) between hashing and packing, aligning its keys with a
target branch's and bypassing the partitioning below.

Inside that sandbox, each `lean` process of the build runs in a sandbox of its
own, so the code that runs while a module elaborates can change the build
outputs of that module only. In the checkout, that code can read only `.lake/`,
the directories of the cached libraries and the files in
`Cache/unkeyed-inputs.json`. A module outside these directories, such as one in
`Cache/`, does not build there, so the key of a module covers all its imports
from the checkout. A checkout without the list is readable as a whole.

### 4. Hash partitioning

Cache keys derive from the source content, its imports, and the build's
toolchain and configuration. Branches with different toolchains therefore live
in disjoint key spaces, so even within one container their artifacts cannot
collide unless an attacker aligns all of those inputs — which Layer 3 prevents.

A 64-bit key does not identify its inputs: other inputs with the same key are
easy to construct. A SHA-256 key (`"hash": "sha256"` in `Cache/config.json`)
does.

This layer is not sufficient alone: it relies on Layer 2 for an honest binary
computing the keys, Layer 3 to keep the inputs honest, and Layer 1 to bound the
damage if partitioning ever fails.

## How CI routes each job

A routing policy decides, for each CI job, which container it writes to and
which lookup chain it reads from. The policy is loaded from the trusted branch,
not from the PR, so a PR cannot route itself to a higher-trust container.

This routing applies only in CI. User machines fall back to the strict per-repo
default and must opt into a wider lookup chain explicitly.

## Per-commit namespace for fork uploads

Within the fork container, uploads are further namespaced by the build's head
commit. This closes a replay window: artifacts from a closed, hidden, or
force-pushed-away PR live under a different commit, so a later honest build of
the same repo cannot read them. Uploads to `master` are not commit-scoped:
`master` receives uploads from a single trust level, so the container boundary
alone isolates them.

By default a `cache get` reads the fork namespace at the checked-out HEAD, after
the shared scope (below). That namespace can only serve artifacts built from the
commit the reader already has, so it adds no trust over the fork container
itself and prints no notice. (CI pins
the same namespace explicitly via `MATHLIB_CACHE_REPO_SCOPE`, set to the build
SHA.) A reader opts into a *different* commit's namespace with
`cache get --scope=SHA`, or lets `cache get --unsafe` discover the most recent
cached fork commits automatically (`--unsafe-window=N` reads the `N` most
recent, default `1`). Either way the reader is choosing to trust whoever
produced those fork artifacts — the per-commit namespace bounds *replay*, not
the trust decision itself — so both forms print the non-default-scope security
notice before reading. Neither runs in CI; CI routing (above) is loaded from
the trusted branch.

### Shared scope

A repo in the fork container also has a shared scope, `f/{repo}/shared/`, which
a `cache get` reads before the commit namespace. Every commit of the repo reads
the same files there, so a build reuses the artifacts of earlier commits.

The shared scope must keep the property that the commit namespace has by
construction: the tree at a commit explains the artifacts that the commit gets.
Otherwise a PR could poison the artifact of a module in one commit, and then
remove the code that did it. The property holds when an artifact depends only on
the inputs of its key. The upload job runs only trusted code. It selects the
shared scope when the built commit meets these conditions:

- `lakefile.lean`, `lean-toolchain` and `lake-manifest.json` are the same as at
  the merge base with `master`, which is a reviewed commit. Lake then runs no
  code of the PR outside the sandbox of a `lean` process (Layer 3).
- `Cache/unkeyed-inputs.json` exists at the merge base and is the same there.
  That sandbox then lets a module read only the files that Layer 3 names.
- The keys are SHA-256 digests, so a key identifies its inputs.

The code of a module can still read a source or a build output that the module
does not import, or a file in `Cache/unkeyed-inputs.json`. The key does not
cover that data, but the code that reads it is in the tree of the commit.

The author of a PR selects its merge base, so an old version of these four files
stays eligible after `master` changes it. A security fix in one of them must
also exclude the merge bases before the fix.

The shared scope has no commit marker, so `cache query` does not find it.

## Explicitly out of scope

The trust model does not attempt to defend against:

- **Compromised upstream Lean releases** — a malicious toolchain on the trusted
  branch builds the cache binary itself.
- **Compromised storage tenant** — admin-level compromise defeats the access
  grants.
- **Substituted read endpoint** — the cache does not verify downloaded bytes, so
  whichever host answers a read carries the storage tenant's trust. That is the
  default read host `https://cache.mathlib.org`, or a host named by
  `MATHLIB_CACHE_GET_URL`.
- **Substituted write endpoint** — the cache does not verify the host it uploads
  to: whichever host `MATHLIB_CACHE_PUT_URL` or `MATHLIB_CACHE_PUT_BASE_URL`
  names receives the upload, and on the azure backend the bearer token with it.
  The trusted branch's workflow defines the upload job's environment, and a
  token captured this way stays bounded by Layer 1.
- **Sandbox escape via kernel vulnerability** — invalidates Layer 3.
- **Maintainer trust on the trusted branches** — write access to a branch the
  cache binary is built from can land a bad tool, workflow, or toolchain.
- **Compromised CI platform credentials** — forged identity tokens break the
  upload boundary.
- **Validation of artifact byte-identity** — the cache key identifies inputs,
  not bytes; containment is trust-bounded delivery, not fetch-time detection.

## Code pointers

| Concern                                        | File(s)                                                          |
|------------------------------------------------|------------------------------------------------------------------|
| Container model, URL shape, per-repo defaults  | [`Cache/Infra.lean`](Infra.lean)                                 |
| Where files live: the URLs of reads and uploads | [`Cache/Location.lean`](Location.lean) (`Location`)             |
| Read-fallback resolution, dispatch             | [`Cache/Requests.lean`](Requests.lean) (`effectiveGetBases`, `readLocations`) |
| Backend selection, location arbitration        | [`Cache/Upload/Defs.lean`](Upload/Defs.lean) (`UploadBackend`, `uploadLocation`), [`Cache/Upload.lean`](Upload.lean) (`runPut`) |
| Upload backends: credentials, signing, transfer | [`Cache/Upload/Azure.lean`](Upload/Azure.lean), [`Cache/Upload/S3.lean`](Upload/S3.lean) |
| Transfer tool mechanics                        | [`Cache/Upload/Curl.lean`](Upload/Curl.lean), [`Cache/Upload/Rclone.lean`](Upload/Rclone.lean) |
| Trust property tests                           | [`Cache/Test.lean`](Test.lean)                                   |
| User-facing CLI surface, env vars              | [`Cache/Main.lean`](Main.lean), [`Cache/README.md`](README.md), [`Cache/CI.md`](CI.md) |
| OIDC mint + per-job dispatch                   | [`.github/workflows/build_template.yml`](../.github/workflows/build_template.yml) (`upload_cache` and `upload_test_cache` jobs) |
| (repo, ref) → trust class policy table         | [`.github/actions/cache-trust-dispatch/action.yml`](../.github/actions/cache-trust-dispatch/action.yml) |
| Caller `cache_environment` wiring              | [`.github/workflows/build.yml`](../.github/workflows/build.yml), [`bors.yml`](../.github/workflows/bors.yml), [`build_fork.yml`](../.github/workflows/build_fork.yml), [`ci_dev.yml`](../.github/workflows/ci_dev.yml), [`release_cache.yml`](../.github/workflows/release_cache.yml) |
