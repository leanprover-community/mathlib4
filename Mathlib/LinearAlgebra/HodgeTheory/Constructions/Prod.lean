/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Real.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Constructions

/-!
# Products of mixed Hodge structures

The product `V × V'` of two mixed Hodge structures, with complex model `VC × VC'`
(`ComplexModel.prod`, `Complexification.prod`) and componentwise filtrations.

## Main definitions

* `WeightFiltration.prod`, `HodgeFiltration.prod` : the componentwise filtrations.
* `IsComplexMixedHodge.prod` and `IsMixedHodge.prod` : the product structures.
-/

public section

variable {K V VC V' VC' : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']

/-! ### Filtrations -/

instance WeightFiltration.prod [WeightFiltration K V] [WeightFiltration K V'] :
    WeightFiltration K (V × V') :=
  .ofMonotone (fun k ↦ (W K V k).prod (W K V' k))
    (fun _ _ h ↦ Submodule.prod_mono (W_mono h) (W_mono h))
    (by
      obtain ⟨k, hk, hk'⟩ := (monotone K V).exists_eq_bot_and_eq_bot (monotone K V')
        (exists_W_eq_bot K V) (exists_W_eq_bot K V')
      exact ⟨k, by simp [hk, hk']⟩)
    (by
      obtain ⟨k, hk, hk'⟩ := (monotone K V).exists_eq_top_and_eq_top (monotone K V')
        (exists_W_eq_top K V) (exists_W_eq_top K V')
      exact ⟨k, by simp [hk, hk']⟩)

instance HodgeFiltration.prod [HodgeFiltration VC] [HodgeFiltration VC'] :
    HodgeFiltration (VC × VC') :=
  .ofAntitone (fun p ↦ (F VC p).prod (F VC' p))
    (fun _ _ h ↦ Submodule.prod_mono (F_anti h) (F_anti h))
    (by
      obtain ⟨p, hp, hp'⟩ := (antitone VC).exists_eq_top_and_eq_top (antitone VC')
        (exists_F_eq_top VC) (exists_F_eq_top VC')
      exact ⟨p, by simp [hp, hp']⟩)
    (by
      obtain ⟨p, hp, hp'⟩ := (antitone VC).exists_eq_bot_and_eq_bot (antitone VC')
        (exists_F_eq_bot VC) (exists_F_eq_bot VC')
      exact ⟨p, by simp [hp, hp']⟩)

@[simp]
theorem WeightFiltration.W_prod [WeightFiltration K V] [WeightFiltration K V'] (k : ℤ) :
    W K (V × V') k = (W K V k).prod (W K V' k) := (rfl)

@[simp]
theorem HodgeFiltration.F_prod [HodgeFiltration VC] [HodgeFiltration VC'] (p : ℤ) :
    F (VC × VC') p = (F VC p).prod (F VC' p) := (rfl)

/-! ### Complex mixed Hodge structures -/

section Complex

variable [Algebra K ℂ] [IsScalarTower K ℂ VC] [IsScalarTower K ℂ VC']
  [ComplexModel K V VC] [ComplexModel K V' VC'] [WeightFiltration K V] [WeightFiltration K V']

@[simp]
theorem ComplexModel.weightC_prod (k : ℤ) :
    weightC K (V × V') (VC := VC × VC') k =
      (weightC K V (VC := VC) k).prod (weightC K V' (VC := VC') k) := by
  simp only [weightC_def, WeightFiltration.W_prod, extend_prod]

variable [HodgeFiltration VC] [HodgeFiltration VC']

instance IsComplexMixedHodge.prod {F'' : ℤ → Submodule ℂ VC} {G'' : ℤ → Submodule ℂ VC'}
    [h : IsComplexMixedHodge K V VC F''] [h' : IsComplexMixedHodge K V' VC' G''] :
    IsComplexMixedHodge K (V × V') (VC × VC') (fun p ↦ (F'' p).prod (G'' p)) where
  triple := by
    rw [show ComplexModel.weightC K (V × V') (VC := VC × VC') = _
        from funext ComplexModel.weightC_prod,
      show HodgeFiltration.F (VC × VC') = _ from funext HodgeFiltration.F_prod]
    exact h.triple.prod h'.triple

end Complex

/-! ### Mixed Hodge structures -/

section Real

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
  [IsScalarTower K ℂ VC'] [Complexification K V VC] [Complexification K V' VC']
  [HodgeFiltration VC] [HodgeFiltration VC']

@[simp]
theorem Complexification.conjF_prod (p : ℤ) :
    conjF K (V × V') (VC := VC × VC') p =
      (conjF K V (VC := VC) p).prod (conjF K V' (VC := VC') p) := by
  ext; simp

variable [WeightFiltration K V] [WeightFiltration K V']

instance IsMixedHodge.prod [h : IsMixedHodge K V VC] [h' : IsMixedHodge K V' VC'] :
    IsMixedHodge K (V × V') (VC × VC') where
  triple := by
    rw [show ComplexModel.weightC K (V × V') (VC := VC × VC') = _
        from funext ComplexModel.weightC_prod,
      show HodgeFiltration.F (VC × VC') = _ from funext HodgeFiltration.F_prod,
      show Complexification.conjF K (V × V') (VC := VC × VC') = _
        from funext Complexification.conjF_prod]
    exact h.triple.prod h'.triple

end Real

end
