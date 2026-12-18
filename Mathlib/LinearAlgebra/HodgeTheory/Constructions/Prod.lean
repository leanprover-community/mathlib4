/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Complex.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Real.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Constructions

/-!
# Products of mixed Hodge structures

The product `V × V'` of two mixed Hodge structures, with complex model `VC × VC'` and
componentwise filtrations and conjugation.

## Main definitions

* `ComplexModel K (V × V') (VC × VC')`, `Complexification K (V × V') (VC × VC')`.
* `WeightFiltration K (V × V')`, `HodgeFiltration (VC × VC')` : the componentwise filtrations.
* `IsComplexMixedHodge K (V × V') (VC × VC') (fun p ↦ (F'' p).prod (G'' p))` and
  `IsMixedHodge K (V × V') (VC × VC')`.
-/

@[expose] public section

variable {K V VC V' VC' : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']

/-! ### Filtrations -/

instance WeightFiltration.prod [WeightFiltration K V] [WeightFiltration K V'] :
    WeightFiltration K (V × V') where
  toHom := ⟨fun k ↦ (WeightFiltration.W (K := K) (V := V) k).prod (WeightFiltration.W (V := V') k),
    fun _ _ h ↦ Submodule.prod_mono (WeightFiltration.monotone h) (WeightFiltration.monotone h)⟩
  exists_eq_bot := by
    obtain ⟨k, hk⟩ := WeightFiltration.exists_eq_bot (K := K) (V := V)
    obtain ⟨k', hk'⟩ := WeightFiltration.exists_eq_bot (K := K) (V := V')
    refine ⟨min k k', ?_⟩
    change (WeightFiltration.W (K := K) (V := V) _).prod (WeightFiltration.W (V := V') _) = ⊥
    rw [eq_bot_iff.2 ((WeightFiltration.monotone (min_le_left k k')).trans hk.le),
      eq_bot_iff.2 ((WeightFiltration.monotone (min_le_right k k')).trans hk'.le),
      Submodule.prod_bot]
  exists_eq_top := by
    obtain ⟨k, hk⟩ := WeightFiltration.exists_eq_top (K := K) (V := V)
    obtain ⟨k', hk'⟩ := WeightFiltration.exists_eq_top (K := K) (V := V')
    refine ⟨max k k', ?_⟩
    change (WeightFiltration.W (K := K) (V := V) _).prod (WeightFiltration.W (V := V') _) = ⊤
    rw [eq_top_iff.2 (hk.ge.trans (WeightFiltration.monotone (le_max_left k k'))),
      eq_top_iff.2 (hk'.ge.trans (WeightFiltration.monotone (le_max_right k k'))),
      Submodule.prod_top]

instance HodgeFiltration.prod [HodgeFiltration VC] [HodgeFiltration VC'] :
    HodgeFiltration (VC × VC') where
  toHom := ⟨fun p ↦ (HodgeFiltration.F (VC := VC) (OrderDual.ofDual p)).prod
      (HodgeFiltration.F (VC := VC') (OrderDual.ofDual p)),
    fun _ _ h ↦ Submodule.prod_mono (HodgeFiltration.antitone h) (HodgeFiltration.antitone h)⟩
  exists_eq_top := by
    obtain ⟨p, hp⟩ := HodgeFiltration.exists_eq_top (VC := VC)
    obtain ⟨p', hp'⟩ := HodgeFiltration.exists_eq_top (VC := VC')
    refine ⟨min p p', ?_⟩
    change (HodgeFiltration.F (VC := VC) (min p p')).prod
      (HodgeFiltration.F (VC := VC') (min p p')) = ⊤
    rw [eq_top_iff.2 (hp.ge.trans (HodgeFiltration.antitone (min_le_left p p'))),
      eq_top_iff.2 (hp'.ge.trans (HodgeFiltration.antitone (min_le_right p p'))),
      Submodule.prod_top]
  exists_eq_bot := by
    obtain ⟨p, hp⟩ := HodgeFiltration.exists_eq_bot (VC := VC)
    obtain ⟨p', hp'⟩ := HodgeFiltration.exists_eq_bot (VC := VC')
    refine ⟨max p p', ?_⟩
    change (HodgeFiltration.F (VC := VC) (max p p')).prod
      (HodgeFiltration.F (VC := VC') (max p p')) = ⊥
    rw [eq_bot_iff.2 ((HodgeFiltration.antitone (le_max_left p p')).trans hp.le),
      eq_bot_iff.2 ((HodgeFiltration.antitone (le_max_right p p')).trans hp'.le),
      Submodule.prod_bot]

theorem WeightFiltration.W_prod [WeightFiltration K V] [WeightFiltration K V'] (k : ℤ) :
    WeightFiltration.W (K := K) (V := V × V') k =
      (WeightFiltration.W (K := K) (V := V) k).prod (WeightFiltration.W (V := V') k) := rfl

theorem HodgeFiltration.F_prod [HodgeFiltration VC] [HodgeFiltration VC'] (p : ℤ) :
    HodgeFiltration.F (VC := VC × VC') p =
      (HodgeFiltration.F (VC := VC) p).prod (HodgeFiltration.F (VC := VC') p) := rfl

/-! ### Layer 1a -/

section Complex

variable [Algebra K ℂ] [IsScalarTower K ℂ VC] [IsScalarTower K ℂ VC']
  [ComplexModel K V VC] [ComplexModel K V' VC']

instance ComplexModel.prod : ComplexModel K (V × V') (VC × VC') where
  toScalarExtension := inferInstance
  extend := ⟨fun U : Submodule K (V × V') ↦
      Submodule.span ℂ (ScalarExtension.toExt (A := K) (B := ℂ) '' (U : Set (V × V'))),
    fun _ _ h ↦ Submodule.span_mono (Set.image_mono h)⟩
  extend_eq _ := rfl

theorem ComplexModel.extend_prod (U : Submodule K V) (U' : Submodule K V') :
    extend (K := K) (V := V × V') (VC := VC × VC') (U.prod U') =
      (extend (K := K) (V := V) (VC := VC) U).prod (extend (K := K) (V := V') (VC := VC') U') := by
  rw [extend_eq, extend_eq, extend_eq, Submodule.prod_coe, ScalarExtension.toExt_prod,
    LinearMap.coe_prodMap, Set.prodMap_image_prod]
  apply Submodule.span_prod_eq <;> exact ⟨0, zero_mem _, map_zero _⟩

variable [WeightFiltration K V] [WeightFiltration K V']

theorem ComplexModel.weightC_prod :
    weightC (K := K) (V := V × V') (VC := VC × VC') =
      fun k ↦ (weightC (K := K) (V := V) (VC := VC) k).prod (weightC (K := K) (V := V') k) :=
  funext fun _ ↦ extend_prod _ _

variable [HodgeFiltration VC] [HodgeFiltration VC']

instance IsComplexMixedHodge.prod {F'' : ℤ → Submodule ℂ VC} {G'' : ℤ → Submodule ℂ VC'}
    [h : IsComplexMixedHodge K V VC F''] [h' : IsComplexMixedHodge K V' VC' G''] :
    IsComplexMixedHodge K (V × V') (VC × VC') (fun p ↦ (F'' p).prod (G'' p)) where
  triple := by rw [ComplexModel.weightC_prod]; exact h.triple.prod h'.triple

end Complex

/-! ### Layer 1b -/

section Real

variable [Algebra K ℝ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC] [IsScalarTower K ℂ VC']
  [inst : Complexification K V VC] [inst' : Complexification K V' VC']

/-- Componentwise complex conjugation on `VC × VC'`. -/
def Complexification.conjProd : (VC × VC') ≃ₛₗ[starRingEnd ℂ] (VC × VC') :=
  { inst.conjEquiv.toAddEquiv.prodCongr inst'.conjEquiv.toAddEquiv with
    map_smul' := fun c _ ↦ Prod.ext (inst.conjEquiv.map_smulₛₗ c _)
      (inst'.conjEquiv.map_smulₛₗ c _) }

instance Complexification.prod : Complexification K (V × V') (VC × VC') where
  conjEquiv := conjProd
  conj_conj x := Prod.ext (inst.conj_conj x.1) (inst'.conj_conj x.2)
  conj_toExt v := Prod.ext (inst.conj_toExt v.1) (inst'.conj_toExt v.2)

variable [HodgeFiltration VC] [HodgeFiltration VC']

theorem Complexification.conjF_prod :
    conjF (K := K) (V := V × V') (VC := VC × VC') =
      fun p ↦ (conjF (inst := inst) p).prod (conjF (inst := inst') p) := by
  funext p
  ext ⟨x, y⟩
  simp only [conjF, HodgeFiltration.F_prod, Submodule.mem_map, Submodule.mem_prod, Prod.exists,
    Prod.ext_iff]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩

variable [WeightFiltration K V] [WeightFiltration K V']

instance IsMixedHodge.prod [h : IsMixedHodge K V VC] [h' : IsMixedHodge K V' VC'] :
    IsMixedHodge K (V × V') (VC × VC') where
  triple := by
    rw [ComplexModel.weightC_prod, Complexification.conjF_prod]
    exact h.triple.prod h'.triple

end Real

end
