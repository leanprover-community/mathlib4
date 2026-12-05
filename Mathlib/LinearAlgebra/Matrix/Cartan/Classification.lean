/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.Leaf

import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.Exceptional
import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.TypeA
import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.TypeB
import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.TypeD
import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.TypeE

/-!
# Classification of finite Cartan matrices

We prove that every indecomposable finite Cartan matrix is, after relabelling its index set, one
of `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`.

## Strategy

We induct on the number of indices and remove one index at a time.

1. Some index `v` is a *leaf*: it is joined to exactly one other index `u`
   (`Matrix.IsFiniteCartan.exists_ne_and_apply_ne_zero_and`). Removing a leaf does not disconnect
   the Dynkin diagram `Matrix.dynkinGraph`
   (`SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one`), so by
   induction the rest of the matrix is one of the listed matrices `K`.
2. Our matrix is then `addLeaf K u a b` after relabelling, where `a = M u v` and `b = M v u`.
3. For each listed `K` we go through the possible positions `u` and bonds `(a, b)` (files
   `Classification/TypeA.lean`, …, `Classification/Exceptional.lean`). Each result is either
   again in the list, or it is ruled out by one of two tests:
   * the *master inequality* (`Matrix.IsFiniteCartan.sum_mul_lt_four_of_path`, used through
     `Matrix.IsFiniteCartan.bonds_lt_four` and `Matrix.IsFiniteCartan.path_bonds_lt_four`): the
     bonds leaving a path of simple bonds number fewer than four (this handles too many bonds at
     an index, two branch points, two double bonds, and a branch point together with a double
     bond, whatever their distance);
   * a *null vector*: a principal submatrix with a non-zero kernel vector has determinant zero,
     contradicting `Matrix.IsFiniteCartan.det_pos` (this handles the affine diagrams of type
     `E₆`, `E₇`, `E₈` and `F₄`, which occur when an arm becomes too long).

Compared with Humphreys §11.4, step 3 replaces the shape theorem and the recognition of the shape:
since the new index is always attached to a matrix that we already know explicitly, the
relabelling `e : ι ≃ Fin n` is built one index at a time.

## Main results

* `Matrix.IsFiniteCartan.hasDynkinType`: the induction.
* `Matrix.IsFiniteCartan.exists_A_or_B_or_C_or_D_or_E_or_F_or_G`: the classification.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  §11.4
-/

public section

open Finset Function CartanMatrix

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The Dynkin diagram -/

/-- The Dynkin diagram of `M`, forgetting the multiplicities of the bonds: distinct indices `i` and
`j` are adjacent if `M i j ≠ 0` or `M j i ≠ 0`. -/
def dynkinGraph (M : Matrix ι ι ℤ) : SimpleGraph ι := .fromRel fun i j ↦ M i j ≠ 0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma dynkinGraph_submatrix {M : Matrix ι ι ℤ} {f : κ → ι} (hf : Injective f) :
    (M.submatrix f f).dynkinGraph = M.dynkinGraph.comap f := by
  ext i j
  simp [dynkinGraph, hf.ne_iff]

namespace IsGeneralizedCartan

variable {M : Matrix ι ι ℤ} (hM : M.IsGeneralizedCartan)
include hM

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma dynkinGraph_adj {i j : ι} : M.dynkinGraph.Adj i j ↔ i ≠ j ∧ M i j ≠ 0 := by
  simp [dynkinGraph, hM.zero_comm j i]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A generalized Cartan matrix is indecomposable if and only if its Dynkin diagram is
connected. -/
lemma isIndecomposable_iff_connected [Finite ι] [Nonempty ι] :
    M.IsIndecomposable ↔ M.dynkinGraph.Connected := by
  rw [isIndecomposable_iff_reflTransGen, SimpleGraph.connected_iff, and_iff_left ‹_›]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    induction h i j with
    | refl => rfl
    | @tail b c _ hbc ih =>
      by_cases hb : b = c
      · exact hb ▸ ih
      · exact ih.tail (hM.dynkinGraph_adj.mpr ⟨hb, hbc⟩)
  · exact Relation.ReflTransGen.mono (fun _ _ h ↦ (hM.dynkinGraph_adj.mp h).2) _ _
      ((SimpleGraph.reachable_iff_reflTransGen i j).mp (h i j))

end IsGeneralizedCartan

/-! ### The induction -/

namespace IsFiniteCartan

variable {M : Matrix ι ι ℤ} (hM : M.IsFiniteCartan)
include hM

/-- If `v` is a leaf with neighbour `u` and the rest of the matrix is the listed matrix `K`, then
our matrix is `addLeaf K u a b` after relabelling. -/
lemma hasDynkinType_of_leaf {u v : ι} (huv : u ≠ v) (hu : M u v ≠ 0)
    (honly : ∀ w, w ≠ v → w ≠ u → M w v = 0) {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (e : ({v}ᶜ : Set ι) ≃ Fin k)
    (he : (M.submatrix ((↑) : ({v}ᶜ : Set ι) → ι) (↑)).reindex e e = K)
    (hstep : ∀ u' a b, (a, b) ∈ bondPairs →
      (addLeaf K u' a b).IsFiniteCartan → (addLeaf K u' a b).HasDynkinType) :
    M.HasDynkinType := by
  have hne (j : Fin k) : (e.symm j : ι) ≠ v := (e.symm j).property
  let E : ι ≃ Fin (k + 1) :=
    { toFun i := if h : i = v then Fin.last k else (e ⟨i, h⟩).castSucc
      invFun := Fin.lastCases v fun j ↦ e.symm j
      left_inv i := by by_cases h : i = v <;> simp [h]
      right_inv j := by induction j using Fin.lastCases <;> simp [hne] }
  have hE (j : Fin k) : E.symm j.castSucc = e.symm j := by simp [E]
  have hEv : E.symm (Fin.last k) = v := by simp [E]
  have hKe (i j : Fin k) : K i j = M (e.symm i) (e.symm j) := by rw [← he]; simp
  have hiff (j : Fin k) : (e.symm j : ι) = u ↔ j = e ⟨u, huv⟩ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    rw [← e.apply_symm_apply j]
    exact congrArg e (Subtype.ext h)
  have hME : M.reindex E E = addLeaf K (e ⟨u, huv⟩) (M u v) (M v u) := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [hEv, hM.diag]
    · rename_i j
      simp only [reindex_apply, submatrix_apply, hEv, hE, addLeaf_last_castSucc]
      split_ifs with h
      · rw [(hiff j).mpr h]
      · rw [hM.zero_comm, honly _ (hne j) (mt (hiff j).mp h)]
    · rename_i i
      simp only [reindex_apply, submatrix_apply, hEv, hE, addLeaf_castSucc_last]
      split_ifs with h
      · rw [(hiff i).mpr h]
      · rw [honly _ (hne i) (mt (hiff i).mp h)]
    · simp [hE, hKe]
  exact HasDynkinType.of_reindex E (hME ▸ hstep _ _ _
    (hM.mem_bondPairs huv hu) (hME ▸ hM.reindex E))

omit hM [Fintype κ] [DecidableEq κ] in
lemma isIndecomposable_of_reindex {k : ℕ} {X : Matrix κ κ ℤ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hX : X.IsIndecomposable) (e : κ ≃ Fin k) (he : X.reindex e e = K) : K.IsIndecomposable := by
  have := Finite.of_equiv _ e.symm
  rw [isIndecomposable_iff_reflTransGen] at hX ⊢
  intro i j
  have := Relation.ReflTransGen.lift e (p := fun i j ↦ K i j ≠ 0)
    (fun x y h ↦ by simpa [← he, onFun] using h) _ _ (hX (e.symm i) (e.symm j))
  simpa [onFun] using this

end IsFiniteCartan

universe u in
/-- The induction behind the classification: remove a leaf, classify the rest, and attach the
leaf back. -/
theorem IsFiniteCartan.hasDynkinType (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ {M : Matrix ι ι ℤ}, M.IsFiniteCartan → M.IsIndecomposable → M.HasDynkinType := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro ι _ _ hn M hM hM'
  obtain rfl | rfl | hn₂ : n = 0 ∨ n = 1 ∨ 2 ≤ n := by lia
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    exact .inl ⟨0, Fintype.equivFinOfCardEq hn, by ext i; exact i.elim0⟩
  · obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hn
    refine .inl ⟨1, Fintype.equivFinOfCardEq hn, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simp [A, hM.diag]
  -- Remove a leaf `v`, joined only to `u`.
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by lia)
  obtain ⟨v, u, hvu, hvu', hleaf⟩ := hM.exists_ne_and_apply_ne_zero_and hM'
  have huv : u ≠ v := hvu.symm
  have hu : M u v ≠ 0 := by rwa [Ne, ← hM.zero_comm]
  have honly (w : ι) (hwv : w ≠ v) (hwu : w ≠ u) : M w v = 0 := by
    rw [← hM.zero_comm]
    exact not_not.mp fun h ↦ hwu (hleaf w hwv h)
  classical
  have hG := hM.isIndecomposable_iff_connected.mp hM'
  have hv := hG.induce_compl_singleton_of_degree_eq_one (v := v) <| by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨u, hM.dynkinGraph_adj.mpr ⟨hvu, hvu'⟩, fun w hw ↦ ?_⟩
    exact hleaf w (hM.dynkinGraph_adj.mp hw).1.symm (hM.dynkinGraph_adj.mp hw).2
  have := hv.nonempty
  have hX' := (hM.submatrix Subtype.val_injective).isIndecomposable_iff_connected.mpr <| by
    rw [dynkinGraph_submatrix Subtype.val_injective]
    exact hv
  have hL : Fintype.card ({v}ᶜ : Set ι) = n - 1 := by
    rw [Fintype.card_compl_set]
    simp [hn]
  have hXD := ih (n - 1) (by lia) hL (hM.submatrix Subtype.val_injective) hX'
  -- `M` is a listed matrix with the leaf `v` attached: apply the step for that matrix
  have hleaf {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ} :=
    hM.hasDynkinType_of_leaf (K := K) huv hu honly
  rcases hXD with ⟨k, e, he⟩ | ⟨k, e, he⟩ | ⟨k, e, he⟩ | ⟨k, e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ |
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact hleaf e he fun _ _ _ hab h ↦ h.hasDynkinType_addLeaf_A hab
  · exact hleaf e he fun _ _ _ hab h ↦ h.hasDynkinType_addLeaf_B hab
  · exact hleaf e he fun _ _ _ hab h ↦ h.hasDynkinType_addLeaf_C hab
  · exact hleaf e he fun _ _ _ hab h ↦
      h.hasDynkinType_addLeaf_D hab (IsFiniteCartan.isIndecomposable_of_reindex hX' e he)
  · exact hleaf e he fun _ _ _ hab h ↦ h.hasDynkinType_addLeaf_E hab (by simp)
  · exact hleaf e he fun _ _ _ hab h ↦ h.hasDynkinType_addLeaf_E hab (by simp)
  · exact hleaf e he fun _ _ _ hab h ↦ h.hasDynkinType_addLeaf_E hab (by simp)
  · exact hleaf e he fun u' _ _ hab h ↦ (not_isFiniteCartan_addLeaf_F₄ u' hab h).elim
  · exact hleaf e he fun u' _ _ hab h ↦ (not_isFiniteCartan_addLeaf_G₂ u' hab h).elim

/-- **Classification of finite Cartan matrices.** An indecomposable finite Cartan matrix is, after
relabelling, one of `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
theorem IsFiniteCartan.exists_A_or_B_or_C_or_D_or_E_or_F_or_G {l : Type*} [Fintype l]
    [DecidableEq l] {M : Matrix l l ℤ} (hM : M.IsFiniteCartan) (hM' : M.IsIndecomposable) :
    (∃ n e, M.reindex e e = CartanMatrix.A n) ∨
    (∃ n e, M.reindex e e = CartanMatrix.B n) ∨
    (∃ n e, M.reindex e e = CartanMatrix.C n) ∨
    (∃ n e, M.reindex e e = CartanMatrix.D n) ∨
    (∃ e, M.reindex e e = CartanMatrix.E 6) ∨
    (∃ e, M.reindex e e = CartanMatrix.E 7) ∨
    (∃ e, M.reindex e e = CartanMatrix.E 8) ∨
    (∃ e, M.reindex e e = CartanMatrix.F₄) ∨
    (∃ e, M.reindex e e = CartanMatrix.G₂) :=
  hasDynkinType _ rfl hM hM'

end Matrix
