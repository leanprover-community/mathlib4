/-
Copyright (c) 2024 Yakov Pechersky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yakov Pechersky
-/
module

public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.RingTheory.Valuation.ValuationRing

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Ring of integers under a given valuation in a multiplicatively archimedean codomain
-/

public section

section Field

variable {F Γ₀ O : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
  [CommRing O] [Algebra O F] {v : Valuation F Γ₀}

instance MonoidWithZeroHom.instLinearOrderedCommGroupWithZeroMrange (v : F →*₀ Γ₀) :
    LinearOrderedCommGroupWithZero (MonoidHom.mrange v) where
  bot := ⟨⊥, by simp [bot_eq_zero]⟩
  bot_le a := by simp [bot_eq_zero, ← Subtype.coe_le_coe]
  isBot_zero a := by simp [← Subtype.coe_le_coe]
  mul_lt_mul_of_pos_left := by
    simp only [← Subtype.coe_lt_coe, val_mrange_zero, Submonoid.coe_mul, Subtype.forall,
      MonoidHom.mem_mrange, forall_exists_index, forall_apply_eq_imp_iff]
    rintro a ha b c hbc
    gcongr

instance Valuation.instLinearOrderedCommGroupWithZeroMrange :
    LinearOrderedCommGroupWithZero (MonoidHom.mrange v) :=
  inferInstanceAs (LinearOrderedCommGroupWithZero (MonoidHom.mrange (v : F →*₀ Γ₀)))

namespace Valuation.IsIntegers

open scoped Function in
lemma wfDvdMonoid_iff_wellFounded_gt_on_v (hv : IsIntegers v O) :
    WfDvdMonoid O ↔ WellFounded ((· > ·) on (v ∘ algebraMap O F)) := by
  refine ⟨fun _ ↦ wellFounded_dvdNotUnit.mono ?_, fun h ↦ h.mono ?_⟩ <;>
  simp [Function.onFun, hv.dvdNotUnit_iff_lt]

open scoped Function in
@[deprecated IsIntegers.wfDvdMonoid_iff_wellFounded_gt_on_v +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.wfDvdMonoid_iff_wellFounded_gt_on_v (hv : Integers v O) :
    WfDvdMonoid O ↔ WellFounded ((· > ·) on (v ∘ algebraMap O F)) :=
  IsIntegers.wfDvdMonoid_iff_wellFounded_gt_on_v hv

open scoped Function WithZero in
lemma wellFounded_gt_on_v_iff_discrete_mrange [Nontrivial (MonoidHom.mrange v)ˣ]
    (hv : IsIntegers v O) :
    WellFounded ((· > ·) on (v ∘ algebraMap O F)) ↔
      Nonempty (MonoidHom.mrange v ≃*o ℤᵐ⁰) := by
  rw [←
    LinearOrderedCommGroupWithZero.wellFoundedOn_setOfPred_ge_gt_iff_nonempty_discrete_of_ne_zero
    one_ne_zero, ← Set.wellFoundedOn_range]
  classical
  refine ⟨fun h ↦ (h.mapsTo Subtype.val ?_).mono' (by simp), fun h ↦ (h.mapsTo ?_ ?_).mono' ?_⟩
  · rintro ⟨_, x, rfl⟩
    simp only [← Subtype.coe_le_coe, OneMemClass.coe_one, Set.mem_ofPred_eq, Set.mem_range,
      Function.comp_apply]
    intro hx
    obtain ⟨y, rfl⟩ := hv.exists_of_le_one hx
    exact ⟨y, by simp⟩
  · exact fun x ↦ if hx : x ∈ MonoidHom.mrange v then ⟨x, hx⟩ else 1
  · intro
    simp only [Set.mem_range, Function.comp_apply, MonoidHom.mem_mrange, Set.mem_ofPred_eq,
      forall_exists_index]
    rintro x rfl
    simp [← Subtype.coe_le_coe, hv.map_le_one]
  · simp [Function.onFun]

open scoped Function WithZero in
@[deprecated IsIntegers.wellFounded_gt_on_v_iff_discrete_mrange +typeChanged
  (since := "2026-12-17")]
lemma _root_.Valuation.Integers.wellFounded_gt_on_v_iff_discrete_mrange
    [Nontrivial (MonoidHom.mrange v)ˣ] (hv : Integers v O) :
    WellFounded ((· > ·) on (v ∘ algebraMap O F)) ↔
      Nonempty (MonoidHom.mrange v ≃*o ℤᵐ⁰) :=
  IsIntegers.wellFounded_gt_on_v_iff_discrete_mrange hv

lemma isPrincipalIdealRing_iff_not_denselyOrdered [MulArchimedean (MonoidHom.mrange v)]
    (hv : IsIntegers v O) :
    IsPrincipalIdealRing O ↔ ¬ DenselyOrdered (Set.range v) := by
  refine ⟨fun _ ↦ not_denselyOrdered_of_isPrincipalIdealRing hv, fun H ↦ ?_⟩
  rcases subsingleton_or_nontrivial (MonoidHom.mrange v)ˣ with hs | _
  · have := bijective_algebraMap_of_subsingleton_units_mrange hv
    exact .of_surjective (RingEquiv.ofBijective (algebraMap O F) this).symm.toRingHom
      (RingEquiv.ofBijective (algebraMap O F) this).symm.surjective
  have : IsDomain O := hv.hom_inj.isDomain
  have : ValuationRing O := ValuationRing.of_isIntegers v hv
  have := ((IsBezout.tfae (R := O)).out 2 4)
  rw [this, hv.wfDvdMonoid_iff_wellFounded_gt_on_v, hv.wellFounded_gt_on_v_iff_discrete_mrange,
    LinearOrderedCommGroupWithZero.discrete_iff_not_denselyOrdered]
  exact H

@[deprecated IsIntegers.isPrincipalIdealRing_iff_not_denselyOrdered +typeChanged
  (since := "2026-12-17")]
lemma _root_.Valuation.Integers.isPrincipalIdealRing_iff_not_denselyOrdered
    [MulArchimedean (MonoidHom.mrange v)] (hv : Integers v O) :
    IsPrincipalIdealRing O ↔ ¬ DenselyOrdered (Set.range v) :=
  IsIntegers.isPrincipalIdealRing_iff_not_denselyOrdered hv

lemma isPrincipalIdealRing_iff_not_denselyOrdered_mrange [MulArchimedean (MonoidHom.mrange v)]
    (hv : IsIntegers v O) :
    IsPrincipalIdealRing O ↔ ¬ DenselyOrdered (MonoidHom.mrange v) :=
  isPrincipalIdealRing_iff_not_denselyOrdered hv

@[deprecated IsIntegers.isPrincipalIdealRing_iff_not_denselyOrdered_mrange +typeChanged
  (since := "2026-12-17")]
lemma _root_.Valuation.Integers.isPrincipalIdealRing_iff_not_denselyOrdered_mrange
    [MulArchimedean (MonoidHom.mrange v)] (hv : Integers v O) :
    IsPrincipalIdealRing O ↔ ¬ DenselyOrdered (MonoidHom.mrange v) :=
  IsIntegers.isPrincipalIdealRing_iff_not_denselyOrdered_mrange hv

end Valuation.IsIntegers

end Field
