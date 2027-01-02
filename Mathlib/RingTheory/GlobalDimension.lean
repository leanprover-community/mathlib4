/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.ENat.WithBot
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The Global Dimension of a Ring

In this file, we define the (left) global dimension of ring and proved some of its basic properties.

# Main definition and results

* `globalDimension` : The (left) global (homological) dimension of a ring defined as
  the supremum of projective dimension over all modules.

* `globalDimension_le_tfae` : For natrual number `n`, `globalDimension R ≤ n` iff all
  finitely generated modules over `R` has projective dimension not exceeding `n` iff for all
  `Ext N M (n + 1)` vanish.

* `globalDimension_eq_sup_projectiveDimension_finite` : The (left) global dimension is equal to
  the supremum of projective dimension over finitely generated modules.

* `globalDimension_eq_sup_injectiveDimension` : The (left) global dimension of a ring is equal to
  the supremum of injective dimension over all modules.

# TODO
Prove that global dimension is invariant of universe if assuming `Small.{v} R`. (@Thmoas-Guan)

-/

public section

universe v u

open CategoryTheory

section GlobalDimension

variable (R : Type u) [Ring R]

open Abelian

/-- The (left) global (homological) dimension of a ring is defined as
the supremum of projective dimension over all modules. -/
@[expose]
noncomputable def globalDimension : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{v} R), projectiveDimension.{v} M

@[simp]
lemma globalDimension_eq_bot_iff [Small.{v} R] : globalDimension.{v} R = ⊥ ↔ Subsingleton R := by
  simp only [globalDimension, iSup_eq_bot, projectiveDimension_eq_bot_iff,
    ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h ↦ (equivShrink.{v} R).subsingleton_congr.mpr (h (ModuleCat.of R (Shrink.{v} R))),
    fun h M ↦ Module.subsingleton R M⟩

lemma globalDimension_le_iff (n : ℕ) : globalDimension.{v} R ≤ n ↔
    ∀ M : ModuleCat.{v} R, HasProjectiveDimensionLE M n := by
  simp [globalDimension, projectiveDimension_le_iff]

lemma globalDimension_le_tfae [Small.{v} R] (n : ℕ) :
    [globalDimension.{v} R ≤ n,
    ∀ M : ModuleCat.{v} R, [Module.Finite R M] → HasProjectiveDimensionLE M n,
    ∀ (N M : ModuleCat.{v} R), Subsingleton (Ext N M (n + 1)),
    ∀ M : ModuleCat.{v} R, HasInjectiveDimensionLE M n].TFAE := by
  tfae_have 1 → 2 := by
    simpa only [globalDimension, iSup_le_iff, projectiveDimension_le_iff]
      using fun h M _ ↦ h M
  tfae_have 2 → 4 := fun h M ↦ (ModuleCat.hasInjectiveDimensionLT_of_quotients M (n + 1)
    (fun I ↦ ((h (ModuleCat.of R (Shrink.{v} (R ⧸ I)))).subsingleton _ _ _ (le_refl _) M)))
  tfae_have 4 → 3 := fun h N M ↦ (h M).subsingleton _ _ _ (le_refl _) N
  tfae_have 3 → 1 := by
    intro h
    simp only [globalDimension, iSup_le_iff, projectiveDimension_le_iff]
    exact fun M ↦ hasProjectiveDimensionLT_of_enoughInjectives M _ (h M)
  tfae_finish

lemma globalDimension_eq_biSup_module_finite_projectiveDimension [Small.{v} R] :
    globalDimension.{v} R =
      ⨆ (M : ModuleCat.{v} R), ⨆ (_ : Module.Finite R M), projectiveDimension.{v} M := by
  refine eq_of_forall_ge_iff (fun N ↦ ?_)
  induction N using ENat.WithBot.recBotTopCoe with
  | top => simp
  | bot =>
    simp only [le_bot_iff, globalDimension_eq_bot_iff, iSup_eq_bot,
      projectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun h M _ ↦ Module.subsingleton R M, fun h ↦
      (equivShrink.{v} R).subsingleton_congr.mpr (h (ModuleCat.of R (Shrink.{v} R)) inferInstance)⟩
  | coe n => simp [projectiveDimension_le_iff, (globalDimension_le_tfae R n).out 1 2]

lemma globalDimension_eq_iSup_injectiveDimension [Small.{v} R] : globalDimension.{v} R =
    ⨆ (M : ModuleCat.{v} R), injectiveDimension.{v} M := by
  refine eq_of_forall_ge_iff (fun N ↦ ?_)
  induction N using ENat.WithBot.recBotTopCoe with
  | top => simp
  | bot =>
    simp only [le_bot_iff, globalDimension_eq_bot_iff, iSup_eq_bot,
      injectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun h M ↦ Module.subsingleton R M,
      fun h ↦ (equivShrink.{v} R).subsingleton_congr.mpr (h (ModuleCat.of R (Shrink.{v} R)))⟩
  | coe n => simp [injectiveDimension_le_iff, (globalDimension_le_tfae R n).out 1 4]

end GlobalDimension
