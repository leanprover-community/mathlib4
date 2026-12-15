/-
Copyright (c) 2026 Jun Kwon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jun Kwon
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Combinatorics.HypergraphLike.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite hypergraph-like objects

Defines various finiteness conditions for hypergraph-like objects.

# Main definitions
* `FiniteVertexFibers`: each vertex has finitely many incidences.
* `FiniteEdgeFibers`: each edge has finitely many incidences.
* `Finite`: the hypergraph-like object is finite when its vertex, incidence, and edge sets are
  finite.
* `LocallyFinite`: the hypergraph-like object is locally finite when each vertex and edge has
  finitely many incidences.

-/

@[expose] public section

namespace HypergraphLike

variable {V ι E Gr : Type*} {G : Gr} [HypergraphLike V ι E G]

/-! ## Vertex and edge fibers -/

/-- Each vertex has finitely many incidences. -/
abbrev FiniteVertexFibers (G : Gr) [HypergraphLike V ι E G] := ∀ v : V, Finite (vertexFiber G v)

/-- Each edge has finitely many incidences. -/
abbrev FiniteEdgeFibers (G : Gr) [HypergraphLike V ι E G] := ∀ e : E, Finite (edgeFiber G e)

lemma finiteVertexFibers_iff : FiniteVertexFibers G ↔ ∀ v ∈ V(G), Finite (vertexFiber G v) := by
  refine ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
  by_cases hv : v ∈ V(G)
  · exact h v hv
  rw [vertexFiber_of_notMem_verts hv]
  infer_instance

lemma finiteEdgeFibers_iff : FiniteEdgeFibers G ↔ ∀ e ∈ E(G), Finite (edgeFiber G e) := by
  refine ⟨fun h e _ ↦ h e, fun h e ↦ ?_⟩
  by_cases he : e ∈ E(G)
  · exact h e he
  rw [edgeFiber_of_notMem_edges he]
  infer_instance

/-! ## Finiteness of the incidence set -/

instance [Finite I(G)] (v : V) : Finite (vertexFiber G v) :=
  ((Set.toFinite I(G)).subset vertexFiber_subset_incs).to_subtype

instance [Finite I(G)] (e : E) : Finite (edgeFiber G e) :=
  ((Set.toFinite I(G)).subset edgeFiber_subset_incs).to_subtype

instance [Finite V(G)] [FiniteVertexFibers G] : Finite I(G) := by
  rw [← biUnion_vertexFiber G]
  exact ((Set.toFinite V(G)).biUnion fun v _ ↦ Set.toFinite (vertexFiber G v)).to_subtype

instance [Finite E(G)] [FiniteEdgeFibers G] : Finite I(G) := by
  rw [← biUnion_edgeFiber G]
  exact ((Set.toFinite E(G)).biUnion fun e _ ↦ Set.toFinite (edgeFiber G e)).to_subtype

lemma finiteVertexFibers_iff_finite_incs [Finite V(G)] : FiniteVertexFibers G ↔ Finite I(G) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

lemma finiteEdgeFibers_iff_finite_incs [Finite E(G)] : FiniteEdgeFibers G ↔ Finite I(G) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-! ## Local finiteness -/

/-- Each vertex and each edge has finitely many incidences, counting multiplicity. -/
protected class LocallyFinite (G : Gr) [HypergraphLike V ι E G] : Prop where
  vertexFiberFinite : FiniteVertexFibers G
  edgeFiberFinite : FiniteEdgeFibers G

attribute [instance] LocallyFinite.vertexFiberFinite LocallyFinite.edgeFiberFinite

instance LocallyFinite.of_finite_fibers [FiniteVertexFibers G] [FiniteEdgeFibers G] :
    HypergraphLike.LocallyFinite G :=
  ⟨inferInstance, inferInstance⟩

instance [Finite I(G)] : HypergraphLike.LocallyFinite G := LocallyFinite.of_finite_fibers

lemma locallyFinite_iff : HypergraphLike.LocallyFinite G ↔
    (∀ v ∈ V(G), Finite (vertexFiber G v)) ∧ (∀ e ∈ E(G), Finite (edgeFiber G e)) := by
  rw [← finiteVertexFibers_iff, ← finiteEdgeFibers_iff]
  exact ⟨fun h ↦ ⟨h.vertexFiberFinite, h.edgeFiberFinite⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-! ## Global finiteness -/

/-- A hypergraph-like object is finite when its vertex, incidence, and edge sets are finite. -/
protected class Finite (G : Gr) [HypergraphLike V ι E G] : Prop where
  vertexSet_finite : Finite V(G)
  incSet_finite : Finite I(G)
  edgeSet_finite : Finite E(G)

attribute [instance] Finite.vertexSet_finite Finite.incSet_finite Finite.edgeSet_finite

instance [Finite V(G)] [Finite I(G)] [Finite E(G)] : HypergraphLike.Finite G :=
  ⟨inferInstance, inferInstance, inferInstance⟩

lemma finite_iff :
    HypergraphLike.Finite G ↔ Finite V(G) ∧ Finite E(G) ∧ HypergraphLike.LocallyFinite G :=
  ⟨fun h ↦ ⟨h.vertexSet_finite, h.edgeSet_finite, inferInstance⟩, fun ⟨_, _, _⟩ ↦ inferInstance⟩

/-! ## Incident vertices and edges -/

instance (e : E) [Finite (edgeFiber G e)] : Finite (incVerts G e) :=
  ((Set.toFinite (edgeFiber G e)).of_finite_image Subtype.val_injective.injOn).image
    (fun i : I(G) ↦ (attach' i : V))

instance (v : V) [Finite (vertexFiber G v)] : Finite (incEdges G v) :=
  ((Set.toFinite (vertexFiber G v)).of_finite_image Subtype.val_injective.injOn).image
    (fun i : I(G) ↦ (edgeMap' i : E))

instance [Finite V(G)] (e : E) : Finite (incVerts G e) :=
  (Set.toFinite V(G)).subset incVerts_subset_verts

instance [Finite E(G)] (v : V) : Finite (incEdges G v) :=
  (Set.toFinite E(G)).subset incEdges_subset_edges

end HypergraphLike
