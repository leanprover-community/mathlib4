/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Real.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Constructions
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Products of mixed Hodge structures

The product `V × V'` of two mixed Hodge structures, with complexification `VC × VC'`
(the instance in `Mathlib.RingTheory.TensorProduct.IsBaseChangePi`) and componentwise
filtrations.

## Main definitions

* Instances `WeightFiltration K (V × V')`, `HodgeFiltration (VC × VC')` : the componentwise
  filtrations.
* Instance `IsMixedHodge K (V × V') (VC × VC')` : the product of mixed Hodge structures.

## Main statements

* `Module.BaseChange.conjₛₗ_prod` : complex conjugation on a product is componentwise.

* `IsComplexMixedHodge.prod` : the product of complex mixed Hodge structures, with opposite
  filtration `fun p ↦ (F'' p).prod (G'' p)`. This is a theorem rather than an instance, because
  instance search cannot recognise this opposite filtration in other forms (for instance `F _`).
-/

public section

variable {K V VC V' VC' : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']

/-! ### Filtrations -/

namespace WeightFiltration

/-- The componentwise weight filtration `W_k (V × V') = W_k V × W_k V'`. -/
instance [WeightFiltration K V] [WeightFiltration K V'] :
    WeightFiltration K (V × V') :=
  .ofMonotone (fun k ↦ (W K V k).prod (W K V' k))
    (fun _ _ h ↦ Submodule.prod_mono (W_mono h) (W_mono h))
    (by
      obtain ⟨k, hk, hk'⟩ := (monotone_W K V).exists_eq_bot_and_eq_bot (monotone_W K V')
        (exists_W_eq_bot K V) (exists_W_eq_bot K V')
      exact ⟨k, by simp [hk, hk']⟩)
    (by
      obtain ⟨k, hk, hk'⟩ := (monotone_W K V).exists_eq_top_and_eq_top (monotone_W K V')
        (exists_W_eq_top K V) (exists_W_eq_top K V')
      exact ⟨k, by simp [hk, hk']⟩)

end WeightFiltration

namespace HodgeFiltration

/-- The componentwise Hodge filtration `F^p (VC × VC') = F^p VC × F^p VC'`. -/
instance [HodgeFiltration VC] [HodgeFiltration VC'] :
    HodgeFiltration (VC × VC') :=
  .ofAntitone (fun p ↦ (F VC p).prod (F VC' p))
    (fun _ _ h ↦ Submodule.prod_mono (F_anti h) (F_anti h))
    (by
      obtain ⟨p, hp, hp'⟩ := (antitone_F VC).exists_eq_top_and_eq_top (antitone_F VC')
        (exists_F_eq_top VC) (exists_F_eq_top VC')
      exact ⟨p, by simp [hp, hp']⟩)
    (by
      obtain ⟨p, hp, hp'⟩ := (antitone_F VC).exists_eq_bot_and_eq_bot (antitone_F VC')
        (exists_F_eq_bot VC) (exists_F_eq_bot VC')
      exact ⟨p, by simp [hp, hp']⟩)

end HodgeFiltration

@[simp]
theorem WeightFiltration.W_prod [WeightFiltration K V] [WeightFiltration K V'] (k : ℤ) :
    W K (V × V') k = (W K V k).prod (W K V' k) := (rfl)

@[simp]
theorem HodgeFiltration.F_prod [HodgeFiltration VC] [HodgeFiltration VC'] (p : ℤ) :
    F (VC × VC') p = (F VC p).prod (F VC' p) := (rfl)

/-! ### Complex mixed Hodge structures -/

section Complex

variable [Algebra K ℂ] [IsScalarTower K ℂ VC] [IsScalarTower K ℂ VC']
  [Module.BaseChange K V ℂ VC] [Module.BaseChange K V' ℂ VC'] [WeightFiltration K V]
  [WeightFiltration K V']

@[simp]
theorem WeightFiltration.WC_prod (k : ℤ) :
    WC K (V × V') (VC × VC') k = (WC K V VC k).prod (WC K V' VC' k) := by
  rw [WC_def, WC_def, WC_def, W_prod, Submodule.prod_coe, Module.BaseChange.ι_prod_eq_prodMap,
    LinearMap.coe_prodMap, Set.prodMap_image_prod]
  apply Submodule.span_prod_eq <;> exact ⟨0, zero_mem _, map_zero _⟩

variable [HodgeFiltration VC] [HodgeFiltration VC']

/-- The product of complex mixed Hodge structures, with opposite filtration
`fun p ↦ (F'' p).prod (G'' p)`. -/
theorem IsComplexMixedHodge.prod {F'' : ℤ → Submodule ℂ VC} {G'' : ℤ → Submodule ℂ VC'}
    (h : IsComplexMixedHodge K V VC F'') (h' : IsComplexMixedHodge K V' VC' G'') :
    IsComplexMixedHodge K (V × V') (VC × VC') (fun p ↦ (F'' p).prod (G'' p)) where
  triple := by
    rw [show WeightFiltration.WC K (V × V') (VC × VC') = _
        from funext WeightFiltration.WC_prod,
      show HodgeFiltration.F (VC × VC') = _ from funext HodgeFiltration.F_prod]
    exact h.triple.prod h'.triple

end Complex

/-! ### Mixed Hodge structures -/

section Real

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
  [IsScalarTower K ℂ VC'] [Module.BaseChange K V ℂ VC] [Module.BaseChange K V' ℂ VC']

/-- Complex conjugation on a product is componentwise. -/
@[simp]
theorem Module.BaseChange.conjₛₗ_prod (x : VC × VC') :
    conjₛₗ K (V × V') x = (conjₛₗ K V x.1, conjₛₗ K V' x.2) := by
  simp only [conjₛₗ_apply]
  exact (isBaseChange K V ℂ VC).semilinearMap_prodMap _ (isBaseChange K V' ℂ VC') x

variable [HodgeFiltration VC] [HodgeFiltration VC']

@[simp]
theorem HodgeFiltration.Fbar_prod (p : ℤ) :
    Fbar K (V × V') (VC × VC') p = (Fbar K V VC p).prod (Fbar K V' VC' p) := by
  ext; simp

variable [WeightFiltration K V] [WeightFiltration K V']

/-- The product of two mixed Hodge structures is a mixed Hodge structure. -/
instance [h : IsMixedHodge K V VC] [h' : IsMixedHodge K V' VC'] :
    IsMixedHodge K (V × V') (VC × VC') := by
  rw [isMixedHodge_iff_isComplexMixedHodge,
    show HodgeFiltration.Fbar K (V × V') (VC × VC') = _ from funext HodgeFiltration.Fbar_prod]
  exact (isMixedHodge_iff_isComplexMixedHodge.1 h).prod (isMixedHodge_iff_isComplexMixedHodge.1 h')

end Real

end
