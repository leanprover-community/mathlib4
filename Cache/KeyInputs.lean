/-
Copyright (c) 2023 Arthur Paulino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Paulino, Jon Eugster, Marcelo Lynch
-/
module

public section

/-!
# What the cache key covers

Here we define which modules the cache covers and what goes into their hashes. `Cache.Hashing`
computes the hashes from these definitions.
-/

namespace Cache.KeyInputs

open Lean System

/-- Bump this number to invalidate the cache, in case the existing hashing inputs are insufficient.
It is not a global counter, and can be reset to 0 as long as the lean githash or lake manifest has
changed since the last time this counter was touched.

NOTE: making changes to the generated `.ltar` files invalidates them while it *does not* change
the file hash! This means any such change needs to be accompanied by a change
to the root hash affecting *all* files
(e.g. any modification to lakefile, lean-toolchain or manifest). -/
def rootHashGeneration : UInt64 := 5

/--
The files whose content goes into the root hash, and thus into the hash of every module,
relative to the Mathlib source directory.
-/
def rootFiles : List FilePath := ["lakefile.lean", "lean-toolchain", "lake-manifest.json"]

/--
The modules that hashing starts from, with their files relative to the Mathlib source
directory.
-/
def rootModules : Array (Name × FilePath) := #[(`Mathlib, "Mathlib.lean")]

/--
Whether the module `mod` belongs to a package whose build outputs the cache stores: Mathlib's
libraries, Mathlib's dependencies, and packages that PRs add for testing. We hash only the imports
that belong to these packages. A new dependency of Mathlib should be in this list, otherwise Lake
builds its modules locally.
-/
def isPartOfMathlibCache (mod : Name) : Bool := #[
  `Mathlib,
  `Batteries,
  `BatteriesRecycling,
  `Aesop,
  `Cli,
  `ImportGraph,
  `LeanSearchClient,
  `Plausible,
  `Qq,
  `ProofWidgets,
  `Archive,
  `Counterexamples,
  `Wanted,
  `MathlibTest,
  -- Allow PRs to upload oleans for Reap for testing.
  `Requests,
  `OpenAIClient,
  `Reap,
  -- Allow PRs to upload oleans for Canonical for testing.
  `Canonical,
  -- Allow PRs to upload oleans for LeanHammer for testing.
  `Duper,
  `Auto,
  `PremiseSelection,
  `Hammer].contains mod.getRoot

/--
The file where we list the external inputs of Mathlib modules (files outside the Lean sources),
relative to the Mathlib source directory. In its `embedded` field, we list the files whose content
goes into build outputs (for example through `include_str`). Each entry is the path of a file, with
`/` as the separator on every platform. The files must be UTF-8 text.

From a cache perspective, we make every Mathlib module depend on these files: the content of the
`embedded` files goes into the root hash. This aligns with the way we can express this dependency
in Lake (only via `needs`, which affects the whole library: see how `lakefile.lean` processes this
same list).

TODO: if Lake supports `needs` for single modules, add each `embedded` file only to the modules
that read it, both here and in Lake (also see `embeddedInputs` in `lakefile.lean`).

In its `read` field, we list the other files that modules read while they elaborate, for example
the data of a linter. Their content does not go into build outputs, and the cache key does not
cover them. In CI, `lean` can read the `embedded` and `read` files and no other file outside the
Lean sources and the build outputs (see `Cache/SECURITY.md`).
-/
def externalInputsFile : FilePath := "external-inputs.json"

end Cache.KeyInputs
