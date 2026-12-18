/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

public import Cache.Infra

/-!
# Cache locations

A location is a root URL and an optional scope. A scope names a repo and,
optionally, a commit or the repo's shared namespace (`sharedScopeName`).
Files use the scope as a directory under `f`. A commit marker uses the same
scope as a file under `m`. Flat locations, the shared scope and repo scopes
without a commit have no marker.

`Container.location` selects the layout of a known container.
`Location.ofEndpoint` selects the layout of a user-supplied endpoint.
Both constructors trim whitespace and remove trailing slashes from URLs.
The location constructs the file paths and derives its marker. Reads try
locations in trust order (`readLocations`). Uploads write to one location
(`uploadLocation`). `Cache/Marker.lean` defines the marker read and write
operations.
-/

public section

namespace Cache.Requests

/--
The scope name of a repo's shared namespace. CI writes it only from builds in which each
module's outputs come from that module's own `lean` process, so its files are valid at every
commit of the repo. A commit SHA consists of hex digits, so it cannot equal this name.
-/
def sharedScopeName : String := "shared"

/-- The repo namespace, optionally restricted to a named scope: a commit SHA or
`sharedScopeName`. -/
structure Scope where
  repo : String
  name? : Option String
  deriving Repr, BEq, Inhabited

/-- The commit SHA of the scope, if the scope names a commit. -/
def Scope.sha? (scope : Scope) : Option String :=
  scope.name?.filter (· != sharedScopeName)

/-- The shared path under the file and marker trees. -/
def Scope.path (scope : Scope) : String :=
  let repo := normalizeRepo scope.repo
  match scope.name? with
  | none => repo
  | some name => s!"{repo}/{name}"

/-- A cache root and its scope. An absent scope selects the flat file layout.
`root` has no trailing slash. `label` names the location in messages. -/
structure Location where
  root : String
  label : String
  scope? : Option Scope
  deriving Repr, BEq, Inhabited

namespace Location

/-- Normalize a URL without treating an empty value as an absent endpoint. -/
private def normalizeRoot (url : String) : String :=
  (url.trimAscii.dropEndWhile '/').copy

/-- The directory of cache files relative to the root. -/
def filesDir (location : Location) : String :=
  match location.scope? with
  | none => "f"
  | some scope => s!"f/{scope.path}"

/-- The URL of one cache file. -/
def fileURL (location : Location) (fileName : String) : String :=
  s!"{location.root}/{location.filesDir}/{fileName}"

/-- The commit SHA for read messages and summaries, if the scope names one. -/
def sha? (location : Location) : Option String :=
  location.scope?.bind (·.sha?)

/-- A resolved commit marker. Its SHA also supplies the marker's contents. -/
structure Marker where
  root : String
  path : String
  sha : String
  deriving Repr, BEq, Inhabited

/-- The URL of a resolved marker. -/
def Marker.url (marker : Marker) : String :=
  s!"{marker.root}/{marker.path}"

/-- Derive the marker an upload writes after its files. Flat locations, the
shared scope and repo scopes without a SHA have no marker. A commit scope is a
directory under `f` and a marker file under `m`. -/
def marker? (location : Location) : Option Marker := do
  let scope ← location.scope?
  let sha ← scope.sha?
  return { root := location.root, path := s!"m/{scope.path}", sha }

/-- The URL of the location's marker, if present. -/
def markerURL? (location : Location) : Option String :=
  location.marker?.map (·.url)

/-- An endpoint follows the repo's layout: flat for the canonical repo. -/
def ofEndpoint (url label repo : String) (name? : Option String) : Location :=
  { root := normalizeRoot url, label,
    scope? := if normalizeRepo repo == MATHLIBREPO then none
      else some { repo, name? } }

end Location

/-- The location of container `c` under `base`. The constructor adds the
container segment and selects a flat layout or a repo scope. The location
constructs the file and marker paths. -/
def Container.location (c : Container) (base repo : String)
    (name? : Option String) : Location :=
  { root := c.urlUnder (Location.normalizeRoot base), label := c.name,
    scope? := if c.flatPath then none else some { repo, name? } }

end Cache.Requests
