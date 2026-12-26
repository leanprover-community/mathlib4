/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, Richard Hill
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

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

open CategoryTheory groupCohomology ContRepresentation

namespace TopRep

section resolutionEval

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

/-- For a discrete group `G`, every function of `m` variables comes from an element of
`resolutionX A m`. -/
lemma resolutionEval_surjective [DiscreteTopology G] :
    (m : ℕ) → Function.Surjective (resolutionEval A m)
  | 0 => fun f ↦ ⟨f ![], funext fun x ↦ by rw [resolutionEval_zero_apply, Matrix.empty_eq x]⟩
  | m + 1 => fun f ↦ by
    choose F hF using fun g ↦ resolutionEval_surjective m fun y ↦ f (Fin.cons g y)
    refine ⟨⟨F, continuous_of_discreteTopology⟩, funext fun x ↦ ?_⟩
    simp [resolutionEval_succ_apply _, hF]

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
  nth_rw 1 [← (ContRepresentation.mem_invariants σ).1 hσ g, resolutionEval_ρ, inv_smul_smul]

/-- An element of `resolutionX A m` whose evaluation is `G`-equivariant is `G`-invariant. -/
lemma mem_invariants_of_resolutionEval_smul (m : ℕ) {σ : resolutionX A m} (hσ : ∀ (g : G)
    (x : Fin m → G), resolutionEval A m σ (g • x) = A.ρ g (resolutionEval A m σ x)) :
    σ ∈ (resolutionX A m).ρ.invariants := (mem_invariants σ).2 fun g ↦
  (resolutionEval_injective A m).eq_iff.1 <| funext fun x ↦ by
    rw [resolutionEval_ρ, ← hσ, smul_inv_smul]

end resolutionEval

section comparison

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (A : TopRep.{u} k G)

/-- The map from the homogeneous continuous `n`-cochains of `A` to the inhomogeneous `n`-cochains
of the underlying representation, sending `σ` to `(g₁, …, gₙ) ↦ σ(1, g₁, g₁g₂, …, g₁⋯gₙ)`. -/
noncomputable def toInhomogeneousCochainsX (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj ((homogeneousCochains A).X n) ⟶
      (inhomogeneousCochains ((forget₂ (TopRep k G) (Rep k G)).obj A)).X n :=
  ModuleCat.ofHom
  { toFun σ g := resolutionEval A (n + 1) σ.val (Fin.partialProd g)
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }

lemma toInhomogeneousCochainsX_apply (n : ℕ) (σ) (g : Fin n → G) :
    (toInhomogeneousCochainsX A n).hom σ g = resolutionEval A (n + 1) σ.val (Fin.partialProd g) :=
  rfl

lemma toInhomogeneousCochainsX_comm (n : ℕ) :
    toInhomogeneousCochainsX A n ≫
      (inhomogeneousCochains ((forget₂ (TopRep k G) (Rep k G)).obj A)).d n (n + 1) =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map ((homogeneousCochains A).d n (n + 1)) ≫
        toInhomogeneousCochainsX A (n + 1) := by
  ext ⟨σ, hσ⟩ g
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    toInhomogeneousCochainsX_apply, TopModuleCat.forget₂_ModuleCat_map_hom_apply,
    homogeneousCochains.d_apply]
  simp [inhomogeneousCochains.d_hom_apply, toInhomogeneousCochainsX_apply _, resolutionEval_d _,
    Fin.sum_univ_succ (n := n + 1), Fin.tail_partialProd, Fin.tail_def (q := g),
    Fin.removeNth_succ_partialProd, resolutionEval_smul_of_mem_invariants _ _ hσ]

/-- The map from the homogeneous continuous cochains of `A` to the inhomogeneous cochains of the
underlying representation, as a map of cochain complexes. It is an isomorphism when `G` is
discrete. -/
noncomputable def toInhomogeneousCochains :
    ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).obj
      (homogeneousCochains A) ⟶
        inhomogeneousCochains ((forget₂ (TopRep k G) (Rep k G)).obj A) where
  f := toInhomogeneousCochainsX A
  comm' := by simpa using toInhomogeneousCochainsX_comm A

lemma toInhomogeneousCochains_f (n : ℕ) :
    (toInhomogeneousCochains A).f n = toInhomogeneousCochainsX A n :=
  rfl

/-- The map from the `n`-th continuous cohomology of `A` to the `n`-th group cohomology of the
underlying representation. It is an isomorphism when `G` is discrete. -/
noncomputable def toGroupCohomology (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n A) ⟶
      groupCohomology ((forget₂ (TopRep k G) (Rep k G)).obj A) n :=
  (((homogeneousCochains A).sc n).mapHomologyIso (forget₂ (TopModuleCat k) (ModuleCat k))).inv ≫
    HomologicalComplex.homologyMap (toInhomogeneousCochains A) n

/-- The map `toInhomogeneousCochainsX A n` is injective for every topological group `G`. -/
lemma toInhomogeneousCochainsX_injective (n : ℕ) :
    Function.Injective (toInhomogeneousCochainsX A n).hom := by
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
  refine Subtype.ext ((resolutionEval_injective A (n + 1)).eq_iff.1 (funext fun x ↦ ?_))
  have := congr($h fun i ↦ (x i.castSucc)⁻¹ * x i.succ)
  rw [toInhomogeneousCochainsX_apply, toInhomogeneousCochainsX_apply] at this
  rw [← Fin.partialProd_left_inv x, resolutionEval_smul_of_mem_invariants _ _ hσ,
    resolutionEval_smul_of_mem_invariants _ _ hτ, this]

/-- The map `toInhomogeneousCochainsX A n` is surjective when `G` is discrete. -/
lemma toInhomogeneousCochainsX_surjective [DiscreteTopology G] (n : ℕ) :
    Function.Surjective (toInhomogeneousCochainsX A n).hom := by
  intro f
  obtain ⟨σ, hσ⟩ := resolutionEval_surjective A (n + 1) fun x ↦
    A.ρ (x 0) (f fun i ↦ (x i.castSucc)⁻¹ * x i.succ)
  refine ⟨⟨σ, mem_invariants_of_resolutionEval_smul A (n + 1) fun g x ↦ ?_⟩, funext fun g ↦ ?_⟩
  · simp [hσ, mul_assoc]
  · simp [toInhomogeneousCochainsX_apply _, hσ, Fin.partialProd_right_inv]

instance [DiscreteTopology G] (n : ℕ) : IsIso (toInhomogeneousCochainsX A n) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨toInhomogeneousCochainsX_injective A n, toInhomogeneousCochainsX_surjective A n⟩

instance [DiscreteTopology G] : IsIso (toInhomogeneousCochains A) := by
  have (n : ℕ) : IsIso ((toInhomogeneousCochains A).f n) := by
    rw [toInhomogeneousCochains_f]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

instance [DiscreteTopology G] (n : ℕ) : IsIso (toGroupCohomology A n) := IsIso.comp_isIso

/-- For a discrete group `G`, the continuous cohomology of a topological representation `A` is
isomorphic to the group cohomology of the underlying representation. -/
noncomputable def continuousCohomologyIsoGroupCohomology [DiscreteTopology G] (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n A) ≅
      groupCohomology ((forget₂ (TopRep k G) (Rep k G)).obj A) n :=
  asIso (toGroupCohomology A n)

end comparison

end TopRep
