/-
Copyright (c) 2025 Matteo Cipollina, Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Vertex-induced quivers

Given `S : Set V`, the induced quiver on `S` has an arrow `a ⟶ b` whenever `a.val ⟶ b.val`
in the ambient quiver. Cf. `SimpleGraph.induce` and `SimpleGraph.Walk.induce`.
-/

@[expose] public section

namespace Quiver

variable {V : Type*} [Quiver V] (S : Set V)

/-- The quiver on `S` induced by the ambient quiver on `V`. -/
@[reducible]
def induce : Quiver S :=
  ⟨fun a b => a.val ⟶ b.val⟩

attribute [local instance] induce

/-- Inclusion of the induced quiver into the ambient quiver. -/
def inducePrefunctor : Prefunctor S V where
  obj := Subtype.val
  map := id

namespace Path

/-- A path in `V` whose vertices stay in `S` induces a path in the induced quiver on `S`. -/
protected def induce {i j : V} (p : Path i j) (hp : ∀ k, k ∈ p.vertices → k ∈ S) :
    Path (V := S) ⟨i, hp i (start_mem_vertices p)⟩ ⟨j, hp j (end_mem_vertices p)⟩ :=
  match j, p, hp with
  | _, .nil, _ => .nil
  | _, .cons p e, hp =>
    .cons (Path.induce p fun k hk ↦ hp k ((mem_vertices_cons p e).2 (.inl hk))) e

end Path

end Quiver
