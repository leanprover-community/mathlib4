/-
Copyright (c) 2019 Amelia Livingston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amelia Livingston
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.MonoidLocalization.Maps

import Mathlib.RingTheory.OreLocalization.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Localizations of commutative monoids with zeroes
-/

@[expose] public section

section CommMonoidWithZero

variable {M : Type*} [CommMonoidWithZero M] (S : Submonoid M) (N : Type*) [CommMonoidWithZero N]
  {P : Type*} [CommMonoidWithZero P]

namespace Submonoid

variable {S N}

/-- If `S` contains `0` then the localization at `S` is trivial. -/
theorem LocalizationMap.subsingleton (f : LocalizationMap S N) (h : 0 ∈ S) : Subsingleton N where
  allEq a b := by
    rw [← f.mk'_sec a, ← f.mk'_sec b, f.eq]
    exact ⟨⟨0, h⟩, by simp only [zero_mul]⟩

theorem LocalizationMap.subsingleton_iff (f : LocalizationMap S N) : Subsingleton N ↔ 0 ∈ S :=
  ⟨fun _ ↦ have ⟨c, eq⟩ := f.exists_of_eq (Subsingleton.elim (f 0) (f 1))
    by rw [mul_zero, mul_one] at eq; exact eq ▸ c.property, f.subsingleton⟩

theorem LocalizationMap.nontrivial (f : LocalizationMap S N) (h : 0 ∉ S) : Nontrivial N := by
  rwa [← not_subsingleton_iff_nontrivial, f.subsingleton_iff]

protected theorem LocalizationMap.map_zero (f : LocalizationMap S N) : f 0 = 0 := by
  have ⟨ms, eq⟩ := f.surj 0
  rw [← zero_mul, map_mul, ← eq, zero_mul, mul_zero]

protected theorem IsLocalizationMap.map_zero {F} [FunLike F M N] [MulHomClass F M N] {f : F}
    (hf : IsLocalizationMap S f) : f 0 = 0 :=
  LocalizationMap.map_zero ⟨MulHomClass.toMulHom f, hf⟩

instance : MonoidWithZeroHomClass (LocalizationMap S N) M N where
  map_zero f := by
    have ⟨ms, eq⟩ := f.surj 0
    rw [← zero_mul, map_mul, ← eq, zero_mul, mul_zero]

end Submonoid

namespace Localization

variable {S}

theorem mk_zero (x : S) : mk 0 (x : S) = 0 := OreLocalization.zero_oreDiv' _

instance : CommMonoidWithZero (Localization S) where
  zero_mul := fun x ↦ Localization.induction_on x fun y => by
    simp only [← Localization.mk_zero y.2, mk_mul, mk_eq_mk_iff, mul_zero, zero_mul, r_of_eq]
  mul_zero := fun x ↦ Localization.induction_on x fun y => by
    simp only [← Localization.mk_zero y.2, mk_mul, mk_eq_mk_iff, mul_zero, r_of_eq]

theorem liftOn_zero {p : Type*} (f : M → S → p) (H) : liftOn 0 f H = f 0 1 := by
  rw [← mk_zero 1, liftOn_mk]

end Localization

variable {S N}

namespace Submonoid

@[simp]
theorem LocalizationMap.sec_zero_fst {f : LocalizationMap S N} : f (f.sec 0).fst = 0 := by
  rw [LocalizationMap.sec_spec', mul_zero]

namespace LocalizationMap

/-- Given a Localization map `f : M →*₀ N` for a Submonoid `S ⊆ M` and a map of
`CommMonoidWithZero`s `g : M →*₀ P` such that `g y` is invertible for all `y : S`, the
homomorphism induced from `N` to `P` sending `z : N` to `g x * (g y)⁻¹`, where `(x, y) : M × S`
are such that `z = f x * (f y)⁻¹`. -/
noncomputable def lift₀ (f : LocalizationMap S N) (g : M →*₀ P)
    (hg : ∀ y : S, IsUnit (g y)) : N →*₀ P :=
  { @LocalizationMap.lift _ _ _ _ _ _ _ f g.toMonoidHom hg with
    map_zero' := by
      dsimp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe]
      rw [LocalizationMap.lift_spec f hg 0 0, mul_zero, ← map_zero g, ← g.toMonoidHom_coe]
      refine f.eq_of_eq hg ?_
      rw [LocalizationMap.sec_zero_fst]
      exact (map_zero f).symm }

lemma lift₀_def (f : LocalizationMap S N) (g : M →*₀ P) (hg : ∀ y : S, IsUnit (g y)) :
    ⇑(f.lift₀ g hg) = f.lift (g := g) hg := rfl

lemma lift₀_apply (f : LocalizationMap S N) (g : M →*₀ P) (hg : ∀ y : S, IsUnit (g y)) (x) :
    f.lift₀ g hg x = g (f.sec x).1 * (IsUnit.liftRight (g.domRestrict S) hg (f.sec x).2)⁻¹ := rfl

@[simp]
theorem lift₀_eq (f : LocalizationMap S N) (g : M →*₀ P) (hg : ∀ y : S, IsUnit (g y)) (x : M) :
    f.lift₀ g hg (f x) = g x :=
  f.lift_eq _ x

@[simp]
theorem lift₀_comp (f : LocalizationMap S N) (g : M →*₀ P) (hg : ∀ y : S, IsUnit (g y)) :
    (f.lift₀ g hg : N →* P).comp f.toMonoidHom = g :=
  f.lift_comp _

theorem lift₀_unique (f : LocalizationMap S N) (g : M →*₀ P) (hg : ∀ y : S, IsUnit (g y))
    {j : N →*₀ P} (hj : ∀ x, j (f x) = g x) : f.lift₀ g hg = j :=
  MonoidWithZeroHom.toMonoidHom_injective (f.lift_unique _ hj)

section liftGroupWithZero

variable {G₀ : Type*} [CommGroupWithZero G₀] (f : LocalizationMap S N) (g : M →*₀ G₀)
  (hg : ∀ y ∈ S, g y ≠ 0)

/-- Let `f` be a localization map from `M` to `N` at `S` and let `g : M →*₀ G₀` be a homomorphism
to a commutative group with zero that does not vanish on `S`. This is the extension of `g` to `N`,
sending `f.mk' x y` to `g x / g y`. -/
noncomputable def liftGroupWithZero : N →*₀ G₀ :=
  f.lift₀ g fun y ↦ isUnit_iff_ne_zero.mpr (hg y y.prop)

@[simp]
theorem liftGroupWithZero_eq (x : M) : f.liftGroupWithZero g hg (f x) = g x :=
  f.lift₀_eq _ _ x

@[simp]
theorem liftGroupWithZero_mk' (x : M) (y : S) :
    f.liftGroupWithZero g hg (f.mk' x y) = g x / g y := by
  rw [eq_div_iff (hg _ y.prop), ← liftGroupWithZero_eq f g hg (y : M), ← map_mul, f.mk'_spec,
    liftGroupWithZero_eq]

@[simp]
theorem liftGroupWithZero_comp :
    (f.liftGroupWithZero g hg : N →* G₀).comp f.toMonoidHom = g :=
  f.lift₀_comp _ _

theorem liftGroupWithZero_unique {j : N →*₀ G₀} (hj : ∀ x, j (f x) = g x) :
    f.liftGroupWithZero g hg = j :=
  f.lift₀_unique _ _ hj

theorem liftGroupWithZero_mk'_eq_zero_iff (x : M) (y : S) :
    f.liftGroupWithZero g hg (f.mk' x y) = 0 ↔ g x = 0 := by
  simp [hg _ y.prop]

end liftGroupWithZero

/-- Given a Localization map `f : M →*₀ N` for a Submonoid `S ⊆ M`,
if `M` is a cancellative monoid with zero, and all elements of `S` are
regular, then N is a cancellative monoid with zero. -/
theorem isCancelMulZero (f : LocalizationMap S N) [IsCancelMulZero M] : IsCancelMulZero N := by
  simp_rw [isCancelMulZero_iff_forall_isRegular, Commute.isRegular_iff (Commute.all _),
    ← Commute.isRightRegular_iff (Commute.all _)]
  intro n hn
  have ⟨ms, eq⟩ := f.surj n
  refine (eq ▸ f.map_isRegular (isCancelMulZero_iff_forall_isRegular.mp ‹_› ?_)).right.of_mul
  refine fun h ↦ hn ?_
  rwa [h, map_zero, (f.map_units _).mul_left_eq_zero] at eq

theorem map_eq_zero_iff (f : LocalizationMap S N) {m : M} : f m = 0 ↔ ∃ s : S, s * m = 0 := by
  simp_rw [← f.map_zero, eq_iff_exists, mul_zero]

theorem mk'_eq_zero_iff (f : LocalizationMap S N) (m : M) (s : S) :
    f.mk' m s = 0 ↔ ∃ s : S, s * m = 0 := by
  rw [← (f.map_units s).mul_left_inj, mk'_spec, zero_mul, map_eq_zero_iff]

@[simp] theorem mk'_zero (f : LocalizationMap S N) (s : S) : f.mk' 0 s = 0 := by
  rw [eq_comm, eq_mk'_iff_mul_eq, zero_mul, f.map_zero]

theorem nonZeroDivisors_le_comap (f : LocalizationMap S N) :
    nonZeroDivisors M ≤ (nonZeroDivisors N).comap f := by
  refine fun m hm ↦ nonZeroDivisorsRight_eq_nonZeroDivisors (M₀ := N) ▸ fun n h0 ↦ ?_
  have ⟨ms, eq⟩ := f.surj n
  rw [← (f.map_units ms.2).mul_left_eq_zero, mul_right_comm, eq, ← map_mul, map_eq_zero_iff] at h0
  simp_rw [← mul_assoc, mul_right_mem_nonZeroDivisorsRight_eq_zero_iff hm.2] at h0
  rwa [← (f.map_units ms.2).mul_left_eq_zero, eq, map_eq_zero_iff]

theorem map_nonZeroDivisors_le (f : LocalizationMap S N) :
    (nonZeroDivisors M).map f ≤ nonZeroDivisors N :=
  map_le_iff_le_comap.mpr f.nonZeroDivisors_le_comap

theorem noZeroDivisors (f : LocalizationMap S N) [NoZeroDivisors M] : NoZeroDivisors N := by
  refine noZeroDivisors_iff_forall_mem_nonZeroDivisors.mpr fun n hn ↦ ?_
  have ⟨ms, eq⟩ := f.surj n
  have hs : ms.1 ≠ 0 := fun h ↦ hn (by rwa [h, f.map_zero, (f.map_units _).mul_left_eq_zero] at eq)
  exact And.left <| mul_mem_nonZeroDivisors.mp
    (eq ▸ f.map_nonZeroDivisors_le ⟨_, mem_nonZeroDivisors_of_ne_zero hs, rfl⟩)

end LocalizationMap

end Submonoid

end CommMonoidWithZero
