/-
Copyright (c) 2023 Arthur Paulino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Paulino, Jon Eugster, Marcelo Lynch
-/
module

public section

/-!
# What the cache key covers

The data that decides which modules the cache covers and what goes into their hashes.
`Cache.Hashing` computes the hashes from it.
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
libraries, Mathlib's dependencies, and packages that PRs add for testing. Hashing follows imports
only into these packages. A new dependency of Mathlib should be in this list, otherwise its modules
build locally.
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
The file that lists the external inputs of Mathlib modules (files outside the Lean sources),
relative to the Mathlib source directory. Its `embedded` field lists the files whose content goes
into build outputs (for example through `include_str`). Each path names a file and uses `/` on
every platform. The files must be UTF-8 text.

The content of the `embedded` files goes into the root hash. `lakefile.lean` reads the same
file, so that Lake rebuilds Mathlib when one of these files changes.

Every Mathlib module depends on these files, not only the modules that read them. Lake adds
`needs` to all modules of a library and cannot add a dependency to one module. The root hash
gives the cache key the same dependencies, so the `.trace` file in each cached module agrees with
the trace that Lake computes. These files change rarely, so a full rebuild after a change costs
little.

TODO: when Lake supports `needs` for single modules, map each `embedded` file to the modules that
read it. Then use the mapping in both `lakefile.lean` and the hashes of those modules, in place of
the root hash. The two must change together, so that the `.trace` files in the cache agree with
Lake.
-/
def externalInputsFile : FilePath := "external-inputs.json"

end Cache.KeyInputs
