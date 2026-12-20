/-
Copyright (c) 2026 Immanuel Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Immanuel Albrecht
-/
module

public import Mathlib.Combinatorics.Digraph.Routing
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.Minor.Restrict

/-!
# Gammoids

Let `D` be a digraph on a finite vertex type `V` and `T : Set V` a set of _targets_. The sets
`X : Set V` from which there is a routing to `T` in `D` (pairwise vertex-disjoint paths, one
starting at each `x ∈ X`, all ending in `T`) are the independent sets of a matroid, the
_strict gammoid_ `Matroid.strictGammoid D T`. Its restrictions `Matroid.gammoid D T E` are the
_gammoids_. With dot notation on digraphs they are also available as `D.strictGammoid T` and
`D.gammoid T E`.

The augmentation property is the main step: if `X` and `Y` route to `T` and `X.ncard < Y.ncard`,
then some `y ∈ Y \ X` can be added to `X`. We prove it using the Linkage Lemma
(`Digraph.linkable_iff_isTransversal`): routings to `T` correspond to sets whose complements are
independent in the dual of a transversal matroid, where augmentation is available.

## Main definitions

* `Matroid.strictGammoid D T`: the strict gammoid of `D` with targets `T`.
* `Matroid.gammoid D T E`: the gammoid of `D` with targets `T` on the ground set `E`.
* `Digraph.strictGammoid`, `Digraph.gammoid`: abbreviations of these, for dot notation.

## Main results

* `Digraph.Routable.exists_insert_of_ncard_lt`: the augmentation property of routings.
* `Matroid.strictGammoid_indep_iff`, `Matroid.gammoid_indep_iff`: the independent sets.

## References

* {cite "mason1972"}[J. H. Mason, _On a class of matroids arising from paths in graphs_]
* {cite "welsh1976"}[D. J. A. Welsh, _Matroid Theory_]
* {cite "albrecht2018"}[I. Albrecht, _Contributions to the Problems of Recognizing and Coloring
  Gammoids_], Theorem 1.5.30 and Section 2.1
-/

@[expose] public section

open Set

variable {V : Type*} [Finite V] {D : Digraph V} {X Y T J : Set V}

namespace Digraph

/-- The start set of a linking onto `T` is independent in the dual of the transversal matroid of
any subfamily `(D.linkageFamily v)_{v ∈ J}`, `J ⊆ Tᶜ`, of the linkage family. -/
theorem Linkable.dual_indep_transversal (h : D.Linkable X T) (hJ : J ⊆ Tᶜ) :
    (Matroid.transversal D.linkageFamily J)✶.Indep X := by
  obtain ⟨P', hP'X, hP'⟩ := (linkable_iff_isTransversal.mp h).exists_subset hJ
  rw [Matroid.dual_indep_iff_exists']
  exact ⟨subset_univ _, P', hP'.isBase, disjoint_left.mpr fun x hx hx' ↦ hP'X hx' hx⟩

/-- **Augmentation of routings**: if `X` and `Y` both route to `T` in `D` and
`X.ncard < Y.ncard`, then `insert y X` routes to `T` for some `y ∈ Y \ X`. -/
theorem Routable.exists_insert_of_ncard_lt (hX : D.Routable X T) (hY : D.Routable Y T)
    (h : X.ncard < Y.ncard) : ∃ y ∈ Y \ X, D.Routable (insert y X) T := by
  obtain ⟨P, hP⟩ := hX
  obtain ⟨Q, hQ⟩ := hY
  /- the sets of end vertices of the two routings -/
  set A := {t | ∃ x, (P x).getLast? = some t}
  set B := {t | ∃ y, (Q y).getLast? = some t}
  set M := Matroid.transversal D.linkageFamily (A ∪ B)ᶜ
  have hXi : M✶.Indep X :=
    Linkable.dual_indep_transversal ⟨P, hP.isLinking_ends⟩
      (compl_subset_compl.mpr subset_union_left)
  have hYi : M✶.Indep Y :=
    Linkable.dual_indep_transversal ⟨Q, hQ.isLinking_ends⟩
      (compl_subset_compl.mpr subset_union_right)
  obtain ⟨y, hy, hyi⟩ := hXi.augment hYi (by
    rw [← (toFinite X).cast_ncard_eq, ← (toFinite Y).cast_ncard_eq]
    exact_mod_cast h)
  /- `insert y X` avoids a base `C` of `M`, which is a transversal since `(A ∪ B)ᶜ` is one -/
  obtain ⟨-, C, hC, hdisj⟩ := Matroid.dual_indep_iff_exists'.mp hyi
  have hCt : C.IsTransversal D.linkageFamily (A ∪ B)ᶜ :=
    hC.isTransversal (.of_bijOn (bijOn_id _) fun p _ ↦ mem_linkageFamily_self p)
  rw [← compl_compl C] at hCt
  /- so `Cᶜ ⊇ insert y X` links onto `A ∪ B ⊆ T` -/
  obtain ⟨R, hR⟩ := linkable_of_isTransversal hCt
  exact ⟨y, hy, _, hR.toIsRouting.mono (fun v hv hvC ↦ disjoint_left.mp hdisj hv hvC)
    (union_subset hP.ends_subset hQ.ends_subset)⟩

end Digraph

/-! ### Strict gammoids and gammoids -/

namespace Matroid

variable (D) in
/-- The _strict gammoid_ of `D` with targets `T`: the matroid on `V` whose independent sets are
the sets `X` with a routing from `X` to `T` in `D`. -/
def strictGammoid (T : Set V) : Matroid V :=
  (IndepMatroid.ofFinite finite_univ (D.Routable · T) (Digraph.routable_empty T)
    (fun _ _ hJ hIJ ↦ hJ.mono hIJ subset_rfl)
    (fun _ _ hI hJ h ↦ by
      obtain ⟨y, hy, hyI⟩ := hI.exists_insert_of_ncard_lt hJ h
      exact ⟨y, hy.1, hy.2, hyI⟩)
    (fun _ _ ↦ subset_univ _)).matroid

@[simp]
theorem strictGammoid_ground : (strictGammoid D T).E = univ := rfl

@[simp]
theorem strictGammoid_indep_iff : (strictGammoid D T).Indep X ↔ D.Routable X T := Iff.rfl

theorem strictGammoid_indep_of_subset (h : X ⊆ T) : (strictGammoid D T).Indep X :=
  Digraph.routable_of_subset h

variable (D) in
/-- The _gammoid_ of `D` with targets `T` on the ground set `E`: the restriction of the strict
gammoid `Matroid.strictGammoid D T` to `E`. -/
def gammoid (T E : Set V) : Matroid V :=
  (strictGammoid D T).restrict E

@[simp]
theorem gammoid_ground (T E : Set V) : (gammoid D T E).E = E := rfl

@[simp]
theorem gammoid_indep_iff {E : Set V} : (gammoid D T E).Indep X ↔ D.Routable X T ∧ X ⊆ E :=
  restrict_indep_iff

end Matroid

namespace Digraph

variable (D)

/-- `D.strictGammoid T` is `Matroid.strictGammoid D T`, for dot notation on digraphs. -/
abbrev strictGammoid (T : Set V) : Matroid V :=
  Matroid.strictGammoid D T

/-- `D.gammoid T E` is `Matroid.gammoid D T E`, for dot notation on digraphs. -/
abbrev gammoid (T E : Set V) : Matroid V :=
  Matroid.gammoid D T E

end Digraph
