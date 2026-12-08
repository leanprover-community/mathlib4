/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.Cartan.Bonds
public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType

/-!
# Lemmas for the classification of Cartan matrices

These lemmas are used in `Mathlib.LinearAlgebra.Matrix.Cartan.Classification`.

## Main results

* `CartanMatrix.addLeaf_apply`: the entries of `addLeaf X u a b`, in a form that `simp` can
  evaluate at numerals.
* `CartanMatrix.hasDynkinType_addLeaf_iff_of_submatrix_eq`: if a permutation `σ` fixes `X`, then
  `addLeaf X (σ u) a b` has Dynkin type if and only if `addLeaf X u a b` does.
* `Matrix.IsFiniteCartan.bonds_lt_four`: an index has fewer than four bonds.
* `Matrix.IsFiniteCartan.path_bonds_lt_four`: a path of simple bonds has fewer than four bonds to
  the other indices.
* `Matrix.IsFiniteCartan.mulVec_ne_zero`: a principal submatrix has trivial kernel.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  §11.4
-/

public section

open CartanMatrix Finset Function

namespace CartanMatrix

variable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (u : Fin n) (a b : ℤ)

lemma addLeaf_apply (i j : Fin (n + 1)) :
    addLeaf X u a b i j =
      if hi : (i : ℕ) < n then
        if hj : (j : ℕ) < n then X ⟨i, hi⟩ ⟨j, hj⟩ else if (i : ℕ) = u then a else 0
      else if (j : ℕ) < n then (if (j : ℕ) = u then b else 0) else 2 := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [Fin.ext_iff]

/-- See `CartanMatrix.isFiniteCartan_addLeaf_iff_of_submatrix_eq`. -/
lemma hasDynkinType_addLeaf_iff_of_submatrix_eq {σ : Equiv.Perm (Fin n)}
    (hσ : X.submatrix σ σ = X) :
    (addLeaf X (σ u) a b).HasDynkinType ↔ (addLeaf X u a b).HasDynkinType := by
  conv_rhs => rw [← hσ, addLeaf_submatrix]
  simp

end CartanMatrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsFiniteCartan

variable {M : Matrix ι ι ℤ} (hM : M.IsFiniteCartan)
include hM

/-- An index `i` has fewer than four bonds to the distinct indices in `l`, as in step (4) of
[humphreys1972] §11.4. -/
lemma bonds_lt_four (i : ι) (l : List ι) (hl : (i :: l).Nodup) :
    (l.map fun j ↦ M i j * M j i).sum < 4 := by
  rw [List.nodup_cons] at hl
  rw [← List.sum_toFinset _ hl.2]
  exact hM.sum_mul_lt_four_of_notMem (by simpa using hl.1)

/-- A path `f` of simple bonds has fewer than four bonds to indices off the path. The bonds are
listed in `l` as pairs `(t, j)`, from `f t` to `j`, with the indices `j` distinct. See steps (6)
and (7) of [humphreys1972] §11.4. -/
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

/-- A principal submatrix of a finite Cartan matrix has trivial kernel. -/
lemma mulVec_ne_zero {k : ℕ} {f : Fin k → ι} (hf : Injective f) {x : Fin k → ℤ}
    (hx : x ≠ 0) : M.submatrix f f *ᵥ x ≠ 0 :=
  fun h ↦ hx (eq_zero_of_mulVec_eq_zero (hM.submatrix hf).det_pos.ne' h)

end IsFiniteCartan


end Matrix
