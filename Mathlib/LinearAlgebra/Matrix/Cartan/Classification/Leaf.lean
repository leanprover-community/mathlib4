/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Bonds

/-!
# Attaching a leaf to a Cartan matrix

Infrastructure for the classification of finite Cartan matrices
(`Mathlib.LinearAlgebra.Matrix.Cartan.Classification`). The classification attaches one index at
a time to a matrix that is already known to be one of `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`; this
file defines the operation and the tests used to decide the outcome.

## Main definitions

* `Matrix.HasDynkinType`: `M` is a relabelling of one of `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`.
* `Matrix.addLeaf`: attach a new index to a matrix indexed by `Fin n`.
* `CartanMatrix.bondPairs`: the possible entries `(Mᵢⱼ, Mⱼᵢ)` of a bond.

## Main results

* `Matrix.HasDynkinType.submatrix_iff`, `Matrix.HasDynkinType.transpose`: invariance under
  relabelling and transposition.
* `Matrix.hasDynkinType_addLeaf_iff_of_submatrix_eq`,
  `Matrix.isFiniteCartan_addLeaf_iff_of_submatrix_eq`: a symmetry of `X` moves the leaf.
* `Matrix.IsFiniteCartan.bonds_lt_four`: fewer than four bonds meet at an index.
* `Matrix.IsFiniteCartan.path_bonds_lt_four`: fewer than four bonds leave a path.
* `Matrix.IsFiniteCartan.mulVec_ne_zero`: no principal submatrix has a non-zero null vector.
* `CartanMatrix.one_le_mul_of_mem`, `CartanMatrix.eq_neg_one_or_two_le_mul_of_mem`: the bond of
  a new leaf.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  §11.4
-/

@[expose] public section

open Finset Function CartanMatrix

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Matrices of Dynkin type -/

/-- `M` is, after relabelling, one of the Cartan matrices `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
def HasDynkinType (M : Matrix ι ι ℤ) : Prop :=
  (∃ n e, M.reindex e e = A n) ∨ (∃ n e, M.reindex e e = B n) ∨
    (∃ n e, M.reindex e e = C n) ∨ (∃ n e, M.reindex e e = D n) ∨
    (∃ e, M.reindex e e = E 6) ∨ (∃ e, M.reindex e e = E 7) ∨ (∃ e, M.reindex e e = E 8) ∨
    (∃ e, M.reindex e e = F₄) ∨ (∃ e, M.reindex e e = G₂)

namespace HasDynkinType

variable {M : Matrix ι ι ℤ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma of_reindex (e : ι ≃ κ) (h : (M.reindex e e).HasDynkinType) : M.HasDynkinType := by
  have key {n : ℕ} (e' : κ ≃ Fin n) :
      (M.reindex e e).reindex e' e' = M.reindex (e.trans e') (e.trans e') := by
    ext; simp
  unfold HasDynkinType at h ⊢
  simp only [key] at h
  grind

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] lemma submatrix_iff (σ : κ ≃ ι) :
    (M.submatrix σ σ).HasDynkinType ↔ M.HasDynkinType := by
  refine ⟨fun h ↦ of_reindex σ.symm h, fun h ↦ of_reindex σ ?_⟩
  convert h using 2
  ext; simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- To show that `M` has Dynkin type, exhibit it as a relabelling of a matrix of Dynkin type. -/
lemma of_eq_submatrix {K : Matrix κ κ ℤ} (σ : ι ≃ κ) (h : M = K.submatrix σ σ)
    (hK : K.HasDynkinType) : M.HasDynkinType :=
  h ▸ (submatrix_iff σ).mpr hK

omit [Fintype ι] [DecidableEq ι] in
lemma transpose (h : M.HasDynkinType) : Mᵀ.HasDynkinType := by
  -- `F₄` and `G₂` are transposed by reversing the order of the indices
  have hF : F₄ᵀ.reindex Fin.revPerm Fin.revPerm = F₄ := by decide
  have hG : G₂ᵀ.reindex Fin.revPerm Fin.revPerm = G₂ := by decide
  have key {n : ℕ} (e : ι ≃ Fin n) (e' : Fin n ≃ Fin n) :
      (M.reindex (e.trans e') (e.trans e'))ᵀ = ((M.reindex e e)ᵀ).reindex e' e' := by
    ext; simp
  unfold HasDynkinType at h ⊢
  simp only [← transpose_reindex]
  -- `A`, `D` and `E` are symmetric, while `B` and `C` are transposes of each other
  grind [A_transpose, B_transpose, C_transpose, D_transpose, E_transpose]

end HasDynkinType

/-! The listed matrices have Dynkin type. -/

lemma hasDynkinType_A (n : ℕ) : (A n).HasDynkinType := .inl ⟨n, .refl _, by simp⟩

lemma hasDynkinType_B (n : ℕ) : (B n).HasDynkinType := .inr <| .inl ⟨n, .refl _, by simp⟩

lemma hasDynkinType_C (n : ℕ) : (C n).HasDynkinType := .inr <| .inr <| .inl ⟨n, .refl _, by simp⟩

lemma hasDynkinType_D (n : ℕ) : (D n).HasDynkinType :=
  .inr <| .inr <| .inr <| .inl ⟨n, .refl _, by simp⟩

lemma hasDynkinType_E_six : (E 6).HasDynkinType :=
  .inr <| .inr <| .inr <| .inr <| .inl ⟨.refl _, by simp⟩

lemma hasDynkinType_E_seven : (E 7).HasDynkinType :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨.refl _, by simp⟩

lemma hasDynkinType_E_eight : (E 8).HasDynkinType :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨.refl _, by simp⟩

lemma hasDynkinType_F₄ : F₄.HasDynkinType :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨.refl _, by simp⟩

lemma hasDynkinType_G₂ : G₂.HasDynkinType :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨.refl _, by simp⟩

/-! ### Attaching a leaf -/

/-- Attach a new node `Fin.last n` to the node `u` of `X`, with `a` in position `(u, last)` and `b`
in position `(last, u)`. -/
def addLeaf {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (u : Fin n) (a b : ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  of fun i j ↦
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then X ⟨i, hi⟩ ⟨j, hj⟩ else if (i : ℕ) = u then a else 0
    else if (j : ℕ) < n then (if (j : ℕ) = u then b else 0) else 2

section addLeaf

variable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (u : Fin n) (a b : ℤ)

@[simp] lemma addLeaf_castSucc_castSucc (i j : Fin n) :
    addLeaf X u a b i.castSucc j.castSucc = X i j := by
  simp [addLeaf]

@[simp] lemma addLeaf_castSucc_last (i : Fin n) :
    addLeaf X u a b i.castSucc (Fin.last n) = if i = u then a else 0 := by
  simp [addLeaf, Fin.ext_iff]

@[simp] lemma addLeaf_last_castSucc (j : Fin n) :
    addLeaf X u a b (Fin.last n) j.castSucc = if j = u then b else 0 := by
  simp [addLeaf, Fin.ext_iff]

@[simp] lemma addLeaf_last_last : addLeaf X u a b (Fin.last n) (Fin.last n) = 2 := by
  simp [addLeaf]

lemma addLeaf_transpose : (addLeaf X u a b)ᵀ = addLeaf Xᵀ u b a := by
  ext i j
  simp only [addLeaf, transpose_apply, of_apply]
  split_ifs <;> rfl

lemma addLeaf_submatrix (σ : Equiv.Perm (Fin n)) :
    addLeaf (X.submatrix σ σ) u a b =
      (addLeaf X (σ u) a b).submatrix (finSuccEquivLast.symm.permCongr σ.optionCongr)
        (finSuccEquivLast.symm.permCongr σ.optionCongr) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Equiv.permCongr_apply, finSuccEquivLast_castSucc, σ.injective.eq_iff]

/-- If a permutation `σ` fixes `X`, then attaching a leaf at `u` or at `σ u` gives the same matrix
up to relabelling; this is the form in which symmetries of `Aₙ` and `Dₙ` are used. -/
lemma isFiniteCartan_addLeaf_iff_of_submatrix_eq {σ : Equiv.Perm (Fin n)}
    (hσ : X.submatrix σ σ = X) :
    (addLeaf X (σ u) a b).IsFiniteCartan ↔ (addLeaf X u a b).IsFiniteCartan := by
  conv_rhs => rw [← hσ, addLeaf_submatrix]
  simp

/-- See `Matrix.isFiniteCartan_addLeaf_iff_of_submatrix_eq`. -/
lemma hasDynkinType_addLeaf_iff_of_submatrix_eq {σ : Equiv.Perm (Fin n)}
    (hσ : X.submatrix σ σ = X) :
    (addLeaf X (σ u) a b).HasDynkinType ↔ (addLeaf X u a b).HasDynkinType := by
  conv_rhs => rw [← hσ, addLeaf_submatrix]
  simp

end addLeaf

/-! ### Three tests ruling out a configuration -/

namespace IsFiniteCartan

variable {M : Matrix ι ι ℤ} (hM : M.IsFiniteCartan)
include hM

/-- A version of `Matrix.IsFiniteCartan.sum_mul_lt_four_of_notMem` for an explicit list of distinct
neighbours. This is step (4) of [humphreys1972] §11.4. -/
lemma bonds_lt_four (i : ι) (l : List ι) (hl : (i :: l).Nodup) :
    (l.map fun j ↦ M i j * M j i).sum < 4 := by
  rw [List.nodup_cons] at hl
  rw [← List.sum_toFinset _ hl.2]
  exact hM.sum_mul_lt_four_of_notMem (by simpa using hl.1)

/-- A version of `Matrix.IsFiniteCartan.sum_mul_lt_four_of_path` for an explicit list of bonds
leaving the path `f 0, …, f k`. Each entry `(t, j)` of `l` is an index `j` off the path together
with the position `t` of the path index it is joined to. This is steps (6) and (7) of
[humphreys1972] §11.4. -/
lemma path_bonds_lt_four {k : ℕ} (f : Fin (k + 1) → ι) (hf : Injective f)
    (hadj : ∀ i : Fin k, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1)
    (l : List (Fin (k + 1) × ι))
    (hl : (l.map Prod.snd).Nodup) (hoff : ∀ p ∈ l, p.2 ∉ Set.range f) :
    (l.map fun p ↦ M (f p.1) p.2 * M p.2 (f p.1)).sum < 4 := by
  set g : ι → ℤ := fun j ↦ ∑ i, M (f i) j * M j (f i)
  calc (l.map fun p ↦ M (f p.1) p.2 * M p.2 (f p.1)).sum
      ≤ (l.map fun p ↦ g p.2).sum := List.sum_le_sum fun p _ ↦
        single_le_sum (f := fun i ↦ M (f i) p.2 * M p.2 (f i))
          (fun i _ ↦ hM.mul_nonneg_of_ne (f i) p.2) (mem_univ p.1)
    _ = ∑ j ∈ (l.map Prod.snd).toFinset, g j := by rw [List.sum_toFinset _ hl, List.map_map]; rfl
    _ < 4 := hM.sum_mul_lt_four_of_path f hf hadj fun i hi ↦ by
        obtain ⟨p, hp, h⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        exact hoff p hp ⟨i, h.symm⟩

/-- A principal submatrix of a finite Cartan matrix has no non-zero null vector, since its
determinant is positive. This rules out the affine diagrams, cf. step (8) of [humphreys1972]
§11.4. -/
lemma mulVec_ne_zero {k : ℕ} {f : Fin k → ι} (hf : Injective f) {x : Fin k → ℤ}
    (hx : x ≠ 0) : M.submatrix f f *ᵥ x ≠ 0 :=
  fun h ↦ hx (eq_zero_of_mulVec_eq_zero (hM.submatrix hf).det_pos.ne' h)

end IsFiniteCartan

end Matrix

namespace CartanMatrix

/-! ### The bond of a new leaf -/

/-- The possible entries `(Mᵢⱼ, Mⱼᵢ)` of a finite Cartan matrix at two indices joined by a bond, cf.
`Matrix.IsFiniteCartan.pair_apply_apply_mem_set`. -/
def bondPairs : Set (ℤ × ℤ) := {(-1, -1), (-1, -2), (-2, -1), (-1, -3), (-3, -1)}

variable {a b : ℤ}

lemma mem_bondPairs_iff : (a, b) ∈ bondPairs ↔ a = -1 ∧ b = -1 ∨ a = -1 ∧ b = -2 ∨
    a = -2 ∧ b = -1 ∨ a = -1 ∧ b = -3 ∨ a = -3 ∧ b = -1 := by
  simp [bondPairs]

lemma swap_mem_bondPairs (h : (a, b) ∈ bondPairs) : (b, a) ∈ bondPairs := by
  grind [mem_bondPairs_iff]

lemma _root_.Matrix.IsFiniteCartan.mem_bondPairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsFiniteCartan) {i j : ι} (hij : i ≠ j) (h : M i j ≠ 0) :
    (M i j, M j i) ∈ bondPairs := by
  simpa [bondPairs, h] using hM.pair_apply_apply_mem_set hij

/-- A leaf joined by a simple, double or triple bond carries at least one bond. -/
lemma one_le_mul_of_mem (h : (a, b) ∈ bondPairs) : 1 ≤ a * b := by
  grind [mem_bondPairs_iff]

/-- A leaf joined by a simple, double or triple bond is joined by a simple bond or carries at
least two bonds. -/
lemma eq_neg_one_or_two_le_mul_of_mem (h : (a, b) ∈ bondPairs) : a = -1 ∧ b = -1 ∨ 2 ≤ a * b := by
  grind [mem_bondPairs_iff]

end CartanMatrix
