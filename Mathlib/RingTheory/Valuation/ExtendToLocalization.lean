/-
Copyright (c) 2022 Adam Topaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Topaz
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Extending valuations to a localization

We show that, given a valuation `v` taking values in a linearly ordered commutative *group*
with zero `Γ`, and a submonoid `S` of `v.supp.primeCompl`, the valuation `v` can be naturally
extended to the localization `S⁻¹A`.
-/

@[expose] public section

variable {A : Type*} [CommRing A] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation A Γ) {S : Submonoid A} (hS : S ≤ v.supp.primeCompl) (B : Type*) [CommRing B]
  [Algebra A B] [IsLocalization S B]

/-- We can extend a valuation `v` on a ring to a localization at a submonoid of
the complement of `v.supp`. -/
noncomputable def Valuation.extendToLocalization : Valuation B Γ :=
  let f := IsLocalization.toLocalizationMap S B
  { f.liftGroupWithZero v.toMonoidWithZeroHom fun s hs ↦ (v.mem_supp_iff s).not.mp (hS hs) with
    map_add_le_max' := fun x y => by
      obtain ⟨a, b, s, rfl, rfl⟩ : ∃ (a b : A) (s : S), f.mk' a s = x ∧ f.mk' b s = y := by
        obtain ⟨a, s, rfl⟩ := f.mk'_surjective x
        obtain ⟨b, t, rfl⟩ := f.mk'_surjective y
        use a * t, b * s, s * t
        constructor
        all_goals
          rw [f.mk'_eq_iff_eq, Submonoid.coe_mul]
          ring_nf
      have : f.mk' (a + b) s = f.mk' a s + f.mk' b s := by
        rw [f.mk'_eq_iff_eq_mul, add_mul, f.mk'_spec, f.mk'_spec]
        simp [f]
      simp only [ZeroHom.toFun_eq_coe, MonoidWithZeroHom.toZeroHom_coe, ← this,
        f.liftGroupWithZero_mk', div_eq_mul_inv, max_mul_mul_right]
      gcongr
      exact v.map_add a b }

@[simp]
theorem Valuation.extendToLocalization_mk' (x : A) (y : S) :
    (v.extendToLocalization hS B) (IsLocalization.mk' _ x y) = v x * (v y)⁻¹ :=
  (Submonoid.LocalizationMap.liftGroupWithZero_mk' _ _
    (fun s hs ↦ (v.mem_supp_iff s).not.mp (hS hs)) _ _).trans (div_eq_mul_inv _ _)

@[simp]
theorem Valuation.extendToLocalization_apply_map_apply (a : A) :
    v.extendToLocalization hS B (algebraMap A B a) = v a :=
  Submonoid.LocalizationMap.liftGroupWithZero_eq _ _
    (fun s hs ↦ (v.mem_supp_iff s).not.mp (hS hs)) a
