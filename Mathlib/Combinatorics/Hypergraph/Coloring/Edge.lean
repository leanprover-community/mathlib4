/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.HypergraphLike.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Coloring of a hypergraph

We define a coloring of a hypergraph to be a labeling of its edges such that adjacent edges are
labeled differently.

## Main definitions

* `HypergraphLike.EdgeLabeling H K`: A labeling of the edges of a hypergraph `H` with labels in `K`.
* `HypergraphLike.EdgeColoring H K`: A coloring of the edges of a hypergraph `H` with colors in `K`.
-/

public section

variable {V I E F : Type*} (H : F) [HypergraphLike V I E H] (K K' : Type*)

namespace HypergraphLike

/-- An edge-labeling of a hypergraph `H` with labels in type `K`. Sometimes this is called an
edge-coloring, but we reserve that terminology for labelings where adjacent edges are labeled
differently. -/
structure EdgeLabeling where
  /-- The assignment from edges of `H` to labels in `K`. -/
  labeling : edges H → K

/-- An edge-coloring of a hypergraph `H` with labels in type `K` is an edge-labeling where adjacent
edges are labeled differently. -/
structure EdgeColoring extends EdgeLabeling H K where
  isValid : ∀ e e' : edges H, EAdj H e.val e'.val → labeling e = labeling e' → e = e'

variable {H K K'}

/-- Compose an edge-labeling of a hypergraph with a function on the type of colors. -/
def EdgeLabeling.compRight (c : EdgeLabeling H K) (f : K → K') : EdgeLabeling H K' where
  labeling := f ∘ c.labeling

@[simp]
theorem EdgeLabeling.compRight_labeling (c : EdgeLabeling H K) (f : K → K') :
    (c.compRight f).labeling = f ∘ c.labeling := by
  rfl

/-- Compose an edge-labeling of a hypergraph with an injective function on the type of colors. -/
def EdgeColoring.compRight (c : EdgeColoring H K) {f : K → K'} (hf : f.Injective) :
    EdgeColoring H K' where
  __ := c.toEdgeLabeling.compRight f
  isValid := by simpa [hf.eq_iff] using c.isValid

@[simp]
theorem EdgeColoring.compRight_labeling (c : EdgeColoring H K) {f : K → K'} (hf : f.Injective) :
    (c.compRight hf).labeling = f ∘ c.labeling :=
  c.toEdgeLabeling.compRight_labeling f

end HypergraphLike
