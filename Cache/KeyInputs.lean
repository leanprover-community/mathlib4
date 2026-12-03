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

/-- Determine if the package `mod` is part of the mathlib cache.

TODO: write a better predicate. -/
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
The files outside the Lean sources whose content goes into build outputs (for example through
`include_str`), with the modules that read them. Each path is relative to the Mathlib source
directory, uses `/` on every platform, and stands for all files below it if it is a directory.
The files must be UTF-8 text.

The hash of a module includes the content of the files that it reads, so a change to one of these
files reaches the modules that import it as well. A module that embeds a new file should have
that file in this list.

Files that affect messages only, for example a linter configuration, are not in this list.
A module from the cache shows the messages of the build that produced it until it builds again.
-/
def embeddedFiles : List (String × List Name) := [
  ("widget/src/penrose", [`Mathlib.Tactic.Widget.CommDiag, `Mathlib.Tactic.Widget.StringDiagram])]

end Cache.KeyInputs
