/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, Richard Hill
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Continuous cohomology of discrete groups

We show that the continuous cohomology of a topological representation `A` of a discrete group `G`
agrees with the group cohomology of the underlying representation.

## Main definitions

* `TopRep.resolutionEval`: views an element of `resolutionX A m = C(G, C(G, ⋯, C(G, A)))` as a
  function `(Fin m → G) → A` of `m` variables.
-/

@[expose] public section

universe u v w

open CategoryTheory

/-- Removing a nonzero entry of a tuple and taking its tail commute. We state this lemma in a
non-dependent setting, as otherwise it would involve a cast. -/
lemma Fin.tail_removeNth_succ {α : Sort*} {n : ℕ} (i : Fin (n + 1)) (f : Fin (n + 2) → α) :
    Fin.tail (i.succ.removeNth f) = i.removeNth (Fin.tail f) := by
  ext j
  simp [Fin.removeNth, Fin.tail]

lemma Fin.tail_smul {M : Type*} {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, SMul M (α i)] (a : M)
    (x : ∀ i, α i) : Fin.tail (a • x) = a • Fin.tail x := rfl

namespace TopRep

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (A : TopRep k G)

/-- Given a way `f` to view elements of `resolutionX A n` as functions of `n` variables, views an
element `F` of `resolutionX A (n + 1) = C(G, resolutionX A n)` as the function
`x ↦ f (F (x 0)) (Fin.tail x)` of `n + 1` variables. -/
def resolutionEvalSucc (n : ℕ) (f : resolutionX A n →ₗ[k] (Fin n → G) → A) :
    resolutionX A (n + 1) →ₗ[k] ((Fin (n + 1) → G) → A) where
  toFun x vg := f (x (vg 0)) (Fin.tail vg)
  map_add' x y := by ext; simp
  map_smul' x y := by ext; simp

/-- An element of `resolutionX A m = C(G, C(G, ⋯, C(G, A)))` as a function of `m` variables,
the first variable being the outermost one. -/
def resolutionEval : (m : ℕ) → resolutionX A m →ₗ[k] ((Fin m → G) → A)
  | 0 => LinearMap.const (R := k)
  | n + 1 => resolutionEvalSucc A n (resolutionEval n)

lemma resolutionEval_zero_apply (v : resolutionX A 0) (x : Fin 0 → G) :
    resolutionEval A 0 v x = v := rfl

lemma resolutionEval_succ_apply (m : ℕ) (F : resolutionX A (m + 1)) (x : Fin (m + 1) → G) :
    resolutionEval A (m + 1) F x = resolutionEval A m (F (x 0)) (Fin.tail x) := rfl

lemma resolutionEval_succ_cons (m : ℕ) (F : resolutionX A (m + 1)) (g : G) (y : Fin m → G) :
    resolutionEval A (m + 1) F (Fin.cons g y) = resolutionEval A m (F g) y := rfl

lemma resolutionEval_injective : (m : ℕ) → Function.Injective (resolutionEval A m)
  | 0 => fun v ↦ by simp [resolutionEval]
  | m + 1 => fun _ _ h ↦ ContinuousMap.ext fun _ ↦ (resolutionEval_injective m).eq_iff.1 <|
      funext fun _ ↦ by simpa [← resolutionEval_succ_cons _] using congr($h _)

/-- In terms of `resolutionEval`, the differential `d A m` is the usual homogeneous
coboundary. -/
lemma resolutionEval_d : (m : ℕ) → (F : resolutionX A m) → (x : Fin (m + 1) → G) →
    resolutionEval A (m + 1) ((d A m).hom F) x =
      ∑ j : Fin (m + 1), (-1 : k) ^ (j : ℕ) • resolutionEval A m F (Fin.removeNth j x)
  | 0, v, x => by simp [resolutionEval_succ_apply _, d_zero]
  | m + 1, F, x => by
    simp [hom_d_succ, sub_eq_add_neg, resolutionEval_succ_apply (m := m + 1) _, resolutionEval_d m,
      ← Finset.sum_neg_distrib, ← neg_smul, Fin.sum_univ_succ (n := m + 1), pow_succ']
    simp [resolutionEval_succ_apply _, Fin.removeNth, Fin.tail_removeNth_succ]

/-- In terms of `resolutionEval`, `G` acts on `resolutionX A m` diagonally. -/
lemma resolutionEval_ρ : (m : ℕ) → (g : G) → (F : resolutionX A m) → (x : Fin m → G) →
    resolutionEval A m ((resolutionX A m).ρ g F) x = A.ρ g (resolutionEval A m F (g⁻¹ • x))
  | 0, g, v, x => by rw [resolutionEval_zero_apply, resolutionEval_zero_apply]
  | m + 1, g, F, x => by
    rw [resolutionEval_succ_apply, resolutionEval_succ_apply, ContRepresentation.coind₁_apply_apply,
      resolutionEval_ρ m, Pi.smul_apply, smul_eq_mul, Fin.tail_smul]

lemma resolutionEval_smul_of_mem_invariants (m : ℕ) {σ : resolutionX A m}
    (hσ : σ ∈ (resolutionX A m).ρ.invariants) (g : G) (x : Fin m → G) :
    resolutionEval A m σ (g • x) = A.ρ g (resolutionEval A m σ x) := by
  conv_lhs => rw [← (ContRepresentation.mem_invariants σ).1 hσ g, resolutionEval_ρ, inv_smul_smul]

end TopRep
