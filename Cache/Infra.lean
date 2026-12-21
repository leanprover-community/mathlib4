/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch, Arthur Paulino
-/
module

public import Cache.Env

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-!
# Cache backend infrastructure

The multi-container model: the trust-classified storage containers, the
per-repo lookup chain, and the GitHub repo names that the cache tool dispatches on.

This lives apart from `Cache.Requests` so the container model and trust ordering
stand on their own, independent of the HTTP/curl machinery that consumes them.
-/

public section

namespace Cache.Requests

open System (FilePath)

/-- The full name of the main Mathlib GitHub repository. -/
def MATHLIBREPO := "leanprover-community/mathlib4"

/-- Whether `repo` is the canonical Mathlib repo. Every other repo caches into the
per-commit `forks` namespace. -/
def isCanonicalRepo (repo : String) : Bool :=
  repo == MATHLIBREPO

/--
Canonical form of a GitHub `owner/repo` name for use as a cache blob path
segment.

GitHub treats owner and repository names case-insensitively, while storage
paths are case-sensitive. Lowercasing yields one shared key whatever
capitalization a remote URL or the GitHub Actions context supplies, so a fork's
uploads and downloads always meet at the same path.
-/
def normalizeRepo (repo : String) : String := repo.toLower

/--
Trust-classified storage containers for the Mathlib cache.

A container is a namespace in the URL contract `/{container}/{key}` that
every cache host serves. `Container.location` resolves a container to a
`Location`. A CI job at a given trust level may write only to its
corresponding container, and `cache get` tries the most trusted container
first.
-/
inductive Container where
  /-- Most-trusted container (`mathlib4-master`); only master CI writes here. -/
  | master
  /-- Container for fork PR builds and mathlib4 development branches. -/
  | forks
  deriving DecidableEq, Repr, BEq, Inhabited

namespace Container

/-- Canonical short name for a container, used in CLI flags and URLs. -/
def name : Container → String
  | .master => "master"
  | .forks  => "forks"

/-- All known containers, listed in their canonical declaration order. -/
def all : List Container :=
  [.master, .forks]

/-- Parse a short name back into a `Container`. Matching is case-insensitive. -/
def parse? (s : String) : Option Container :=
  match s.toLower with
  | "master" => some .master
  | "forks"  => some .forks
  | _        => none

/--
The container's segment in the URL contract `{base}/{pathSegment}/{key}`
(`Container.urlUnder`). A bucket backend uses the same string as its key
prefix.

Every container follows the `mathlib4-{name}` convention.
-/
def pathSegment (c : Container) : String :=
  s!"mathlib4-{c.name}"

/-- The container's URL under `base`: `{base}/{pathSegment}`. `base` is a host
or an upload base that serves the `/{container}/{key}` namespace. -/
def urlUnder (c : Container) (base : String) : String :=
  s!"{base}/{c.pathSegment}"

/--
Whether file lookups in this container use the flat `/f/<hash>` layout, or
namespace under `/f/<repo>/<hash>`.

The layout is fixed per container, not per repo, because one container holds
artifacts from several writers whose `repo` need not match the container's
trust level, and a stable per-container layout is what keeps readers and
writers in sync.

* `master` is flat: RBAC admits only master CI, whose writes all carry
  `repo == MATHLIBREPO`, so a single hash never collides.
* `forks` always namespaces by repo. It collects artifacts from many writers —
  different forks and canonical-repo builds whose
  trust is fork-equivalent (`ci-dev/*`, `bors trying`) — so identical hashes
  from different writers must stay on distinct paths.
-/
def flatPath : Container → Bool
  | .master => true
  | .forks => false

end Container

/--
The public Mathlib cache endpoint. It serves the `/{container}/{key}`
namespace and caches artifacts at its edge.
-/
def publicCacheEndpoint : String := "https://cache.mathlib.org"

/--
Base URL for reads: `MATHLIB_CACHE_BASE_URL` if set, otherwise
`publicCacheEndpoint`. `normalizeBaseURL` reads the value: it trims it,
removes trailing slashes, and treats an empty value as unset.

A read URL is `{base}/{pathSegment}/{key}`, the namespace every cache
host serves. Any host that mirrors that namespace is therefore a valid base.
This override differs from `MATHLIB_CACHE_GET_URL`. That variable serves
external consumers: it names one flat endpoint that replaces the `master`
container in the lookup chain. `MATHLIB_CACHE_BASE_URL` serves internal
consumers, that is, CI and contributors to the mathlib4 repository. It keeps
every container in the lookup chain and rebases each container read under the
given host.

The tool uses this base only for reads, and `uploadLocation` for uploads and
marker writes.
-/
def getBaseURLFrom (envValue? : Option String) : String :=
  (normalizeBaseURL envValue?).getD publicCacheEndpoint

/--
Base URL for reads, resolved from the environment.
Written on top of the pure function above, which is separate to be testable.
-/
def getBaseURL : BaseIO String := do
  return getBaseURLFrom (← IO.getEnv "MATHLIB_CACHE_BASE_URL")

/--
Comma-separated list parser for `--cache-from=a,b,c`.

Returns `none` if any element is unrecognized.
-/
def parseCacheFromList (s : String) : Option (List Container) := do
  let parts := s.splitOn ","
  parts.mapM (fun p => Container.parse? p.trimAscii.toString)

/--
Trust-ordered containers to try when downloading for a given GitHub repo, most
trusted first. Each repo reads from its own trust-level container.

Fork chains lead with `master`. The layout is fixed per container
(`Container.flatPath`), so the `master` container is read flat at `/f/{hash}`
whatever the `repo` is, and a fork build finds the master-built deps that make
up the bulk of its files there; the fork's own container then supplies the
PR-specific files at `/f/{repo}/...`.
-/
def defaultContainersForRepo (repo : String) : List Container :=
  if repo == MATHLIBREPO then
    [.master]
  else
    -- Forks and everything else: `master` for shared upstream deps, the fork's
    -- own container for PR-specific files.
    [.master, .forks]
