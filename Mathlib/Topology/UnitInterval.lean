/-
Copyright (c) 2020 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Kim Morrison
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# The unit interval, as a topological space

Use `open unitInterval` to turn on the notation `I := Set.Icc (0 : ℝ) (1 : ℝ)`.

We provide basic instances, as well as a custom tactic for discharging
`0 ≤ ↑x`, `0 ≤ 1 - ↑x`, `↑x ≤ 1`, and `1 - ↑x ≤ 1` when `x : I`.
-/

@[expose] public section

noncomputable section

open Set Int Set.Icc

/-! ## The unit interval -/

/-- The unit interval `[0,1]` in ℝ. -/
abbrev unitInterval : Set ℝ :=
  Set.Icc 0 1

@[inherit_doc]
scoped[unitInterval] notation "I" => unitInterval

namespace unitInterval

theorem zero_mem : (0 : ℝ) ∈ I :=
  ⟨le_rfl, zero_le_one⟩

theorem one_mem : (1 : ℝ) ∈ I :=
  ⟨zero_le_one, le_rfl⟩

theorem mul_mem {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : x * y ∈ I :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

theorem div_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) : x / y ∈ I :=
  ⟨div_nonneg hx hy, div_le_one_of_le₀ hxy hy⟩

theorem fract_mem (x : ℝ) : fract x ∈ I :=
  ⟨fract_nonneg _, (fract_lt_one _).le⟩

lemma univ_eq_Icc : (univ : Set I) = Icc (0 : I) (1 : I) := Icc_bot_top.symm

@[norm_cast] theorem coe_ne_zero {x : I} : (x : ℝ) ≠ 0 ↔ x ≠ 0 := coe_eq_zero.not

@[norm_cast] theorem coe_ne_one {x : I} : (x : ℝ) ≠ 1 ↔ x ≠ 1 := coe_eq_one.not

@[simp, norm_cast] theorem coe_pos {x : I} : (0 : ℝ) < x ↔ 0 < x := Iff.rfl

@[simp, norm_cast] theorem coe_lt_one {x : I} : (x : ℝ) < 1 ↔ x < 1 := Iff.rfl

theorem mul_le_left {x y : I} : x * y ≤ x :=
  Subtype.coe_le_coe.mp <| mul_le_of_le_one_right x.property.1 y.property.2

theorem mul_le_right {x y : I} : x * y ≤ y :=
  Subtype.coe_le_coe.mp <| mul_le_of_le_one_left y.property.1 x.property.2

theorem eq_closedBall : I = Metric.closedBall 2⁻¹ 2⁻¹ := by
  simp [unitInterval, Real.Icc_eq_closedBall]

/-- Unit interval central symmetry. -/
def symm : I → I := fun t => ⟨1 - t, Icc.mem_iff_one_sub_mem.mp t.prop⟩

@[inherit_doc]
scoped notation "σ" => unitInterval.symm

@[simp, grind =]
theorem symm_zero : σ 0 = 1 :=
  Subtype.ext <| by simp [symm]

@[simp, grind =]
theorem symm_one : σ 1 = 0 :=
  Subtype.ext <| by simp [symm]

/-- The midpoint `1 / 2` of the unit interval. -/
def half : I := (⟨(1 / 2 : ℝ), by norm_num⟩ : I)

@[simp]
lemma coe_half : (half : ℝ) = 1 / 2 := rfl

@[grind =]
theorem symm_half : σ half = half :=
  Subtype.ext <| by norm_num [symm]

@[simp, grind =]
theorem symm_symm (x : I) : σ (σ x) = x :=
  Subtype.ext <| by simp [symm]

theorem symm_involutive : Function.Involutive (symm : I → I) := symm_symm

theorem symm_bijective : Function.Bijective (symm : I → I) := symm_involutive.bijective

@[simp, grind =]
theorem coe_symm_eq (x : I) : (σ x : ℝ) = 1 - x :=
  rfl

lemma image_coe_preimage_symm {s : Set I} :
    Subtype.val '' σ ⁻¹' s = (1 - ·) ⁻¹' Subtype.val '' s := by
  simp [symm_involutive, ← Function.Involutive.image_eq_preimage_symm, image_image]

@[simp]
theorem symm_projIcc (x : ℝ) :
    symm (projIcc 0 1 zero_le_one x) = projIcc 0 1 zero_le_one (1 - x) := by
  ext
  rcases le_total x 0 with h₀ | h₀
  · simp [projIcc_of_le_left, projIcc_of_right_le, h₀]
  · rcases le_total x 1 with h₁ | h₁
    · lift x to I using ⟨h₀, h₁⟩
      simp_rw [← coe_symm_eq, projIcc_val]
    · simp [projIcc_of_le_left, projIcc_of_right_le, h₁]

@[continuity, fun_prop]
theorem continuous_symm : Continuous σ :=
  Continuous.subtype_mk (by fun_prop) _

/-- `unitInterval.symm` as a `Homeomorph`. -/
@[simps]
def symmHomeomorph : I ≃ₜ I where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm

theorem antitone_symm : Antitone σ := fun _ _ h ↦ sub_le_sub_left (α := ℝ) h _

theorem strictAnti_symm : StrictAnti σ := fun _ _ h ↦ sub_lt_sub_left (α := ℝ) h _

@[simp]
theorem symm_inj {i j : I} : σ i = σ j ↔ i = j := symm_bijective.injective.eq_iff

theorem half_le_symm_iff (t : I) : 1 / 2 ≤ (σ t : ℝ) ↔ (t : ℝ) ≤ 1 / 2 := by
  rw [coe_symm_eq, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, sub_half]

@[simp]
lemma symm_eq_one {i : I} : σ i = 1 ↔ i = 0 := by
  rw [← symm_zero, symm_inj]

@[simp]
lemma symm_eq_zero {i : I} : σ i = 0 ↔ i = 1 := by
  rw [← symm_one, symm_inj]

@[simp]
theorem symm_le_symm {i j : I} : σ i ≤ σ j ↔ j ≤ i := by
  simp only [symm, Subtype.mk_le_mk, sub_le_sub_iff, add_le_add_iff_left, Subtype.coe_le_coe]

theorem le_symm_comm {i j : I} : i ≤ σ j ↔ j ≤ σ i := by
  rw [← symm_le_symm, symm_symm]

theorem symm_le_comm {i j : I} : σ i ≤ j ↔ σ j ≤ i := by
  rw [← symm_le_symm, symm_symm]

@[simp]
theorem symm_lt_symm {i j : I} : σ i < σ j ↔ j < i := by
  simp only [symm, Subtype.mk_lt_mk, sub_lt_sub_iff_left, Subtype.coe_lt_coe]

theorem lt_symm_comm {i j : I} : i < σ j ↔ j < σ i := by
  rw [← symm_lt_symm, symm_symm]

theorem symm_lt_comm {i j : I} : σ i < j ↔ σ j < i := by
  rw [← symm_lt_symm, symm_symm]

theorem symm_image_Icc (a b : I) : σ '' Icc a b = Icc (σ b) (σ a) := by
  ext
  simp [symm_involutive.image_eq_preimage_symm, le_symm_comm, symm_le_comm, and_comm]

instance : ConnectedSpace I :=
  Subtype.connectedSpace ⟨nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩

/-- Verify there is an instance for `CompactSpace I`. -/
example : CompactSpace I := by infer_instance

theorem nonneg (x : I) : 0 ≤ (x : ℝ) :=
  x.property.1

theorem one_sub_nonneg (x : I) : 0 ≤ 1 - (x : ℝ) := by simpa using x.property.2

@[deprecated (since := "2026-10-06")] alias one_minus_nonneg := one_sub_nonneg

theorem le_one (x : I) : (x : ℝ) ≤ 1 :=
  x.property.2

theorem one_sub_le_one (x : I) : 1 - (x : ℝ) ≤ 1 := by simpa using x.property.1

@[deprecated (since := "2026-10-06")] alias one_minus_le_one := one_sub_nonneg

theorem add_pos {t : I} {x : ℝ} (hx : 0 < x) : 0 < (x + t : ℝ) :=
  add_pos_of_pos_of_nonneg hx <| nonneg _

/-- like `unitInterval.nonneg`, but with the inequality in `I`. -/
theorem nonneg' {t : I} : 0 ≤ t :=
  t.property.1

/-- like `unitInterval.le_one`, but with the inequality in `I`. -/
theorem le_one' {t : I} : t ≤ 1 :=
  t.property.2

protected lemma pos_iff_ne_zero {x : I} : 0 < x ↔ x ≠ 0 := bot_lt_iff_ne_bot

protected lemma lt_one_iff_ne_one {x : I} : x < 1 ↔ x ≠ 1 := lt_top_iff_ne_top

lemma eq_one_or_eq_zero_of_le_mul {i j : I} (h : i ≤ j * i) : i = 0 ∨ j = 1 := by
  contrapose! h
  rw [← unitInterval.lt_one_iff_ne_one, ← coe_lt_one, ← unitInterval.pos_iff_ne_zero,
    ← coe_pos] at h
  rw [← Subtype.coe_lt_coe, coe_mul]
  simpa using mul_lt_mul_of_pos_right h.right h.left

instance : Nontrivial I := ⟨⟨1, 0, (one_ne_zero <| congrArg Subtype.val ·)⟩⟩

theorem mul_pos_mem_iff {a t : ℝ} (ha : 0 < a) : a * t ∈ I ↔ t ∈ Set.Icc (0 : ℝ) (1 / a) := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor
  · exact nonneg_of_mul_nonneg_right h₁ ha
  · rwa [le_div_iff₀ ha, mul_comm]
  · exact mul_nonneg ha.le h₁
  · rwa [le_div_iff₀ ha, mul_comm] at h₂

theorem two_mul_sub_one_mem_iff {t : ℝ} : 2 * t - 1 ∈ I ↔ t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The affine map `t ↦ 2t` sends the left half of the unit interval onto `[0,1]`. -/
lemma image_two_mul_Icc_zero_half :
    (fun t : I ↦ (2 : ℝ) * t) '' Icc 0 half = Icc 0 1 := by
  simp [ContinuousOn.image_Icc_of_monotoneOn nonneg' (by fun_prop)
    (Subtype.val_monotone _ |>.const_mul zero_le_two |>.monotoneOn _)]

/-- The unit interval as a submonoid of ℝ. -/
def submonoid : Submonoid ℝ where
  carrier := unitInterval
  one_mem' := unitInterval.one_mem
  mul_mem' := unitInterval.mul_mem

@[simp] theorem coe_unitIntervalSubmonoid : submonoid = unitInterval := rfl
@[simp] theorem mem_unitIntervalSubmonoid {x} : x ∈ submonoid ↔ x ∈ unitInterval :=
  Iff.rfl

protected theorem prod_mem {ι : Type*} {t : Finset ι} {f : ι → ℝ}
    (h : ∀ c ∈ t, f c ∈ unitInterval) :
    ∏ c ∈ t, f c ∈ unitInterval := _root_.prod_mem (S := unitInterval.submonoid) h

instance : LinearOrderedCommMonoidWithZero I where
  isBot_zero x := x.property.1
  mul_lt_mul_of_pos_left i hi j k hjk := by
    simp only [← Subtype.coe_lt_coe, coe_mul]; gcongr

lemma subtype_Iic_eq_Icc (x : I) : Subtype.val ⁻¹' (Iic ↑x) = Icc 0 x := by
  rw [preimage_subtypeVal_Iic]
  exact Icc_bot.symm

lemma subtype_Iio_eq_Ico (x : I) : Subtype.val ⁻¹' (Iio ↑x) = Ico 0 x := by
  rw [preimage_subtypeVal_Iio]
  exact Ico_bot.symm

lemma subtype_Ici_eq_Icc (x : I) : Subtype.val ⁻¹' (Ici ↑x) = Icc x 1 := by
  rw [preimage_subtypeVal_Ici]
  exact Icc_top.symm

lemma subtype_Ioi_eq_Ioc (x : I) : Subtype.val ⁻¹' (Ioi ↑x) = Ioc x 1 := by
  rw [preimage_subtypeVal_Ioi]
  exact Ioc_top.symm

/-! ### Self-maps of the unit interval -/

/-- The submonoid of `Function.End I` consisting of monotone maps. -/
def monotoneSubmonoid : Submonoid (Function.End I) where
  carrier := {f | Monotone f}
  one_mem' := monotone_id
  mul_mem' := by
    rintro f g hf hg
    exact hf.comp hg

/-- The submonoid of `Function.End I` consisting of maps fixing both endpoints. -/
def fixEndsSubmonoid : Submonoid (Function.End I) where
  carrier := {f | f 0 = 0 ∧ f 1 = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro f g ⟨hf0, hf1⟩ ⟨hg0, hg1⟩
    exact ⟨by change f (g 0) = 0; rw [hg0, hf0], by change f (g 1) = 1; rw [hg1, hf1]⟩

/-- The submonoid of `Function.End I` consisting of continuous maps fixing both endpoints. Its
elements are the reparametrisations of paths, see `Path.reparamMap`. -/
def continuousFixEndsSubmonoid : Submonoid (Function.End I) where
  carrier := {f | Continuous f ∧ f 0 = 0 ∧ f 1 = 1}
  one_mem' := ⟨continuous_id, rfl, rfl⟩
  mul_mem' := by
    rintro f g hf hg
    exact ⟨hf.1.comp hg.1, fixEndsSubmonoid.mul_mem' hf.2 hg.2⟩

/-- Build an element of `continuousFixEndsSubmonoid` from a continuous map fixing both
endpoints. -/
def mkContinuousFixEndsSubmonoid (f : I → I) (hf : Continuous f) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    continuousFixEndsSubmonoid := ⟨f, hf, h₀, h₁⟩

@[simp]
theorem coe_mkContinuousFixEndsSubmonoid (f : I → I) (hf : Continuous f) (h₀ : f 0 = 0)
    (h₁ : f 1 = 1) : (mkContinuousFixEndsSubmonoid f hf h₀ h₁).val = f := rfl

theorem continuousFixEndsSubmonoid_le_fixEndsSubmonoid :
    continuousFixEndsSubmonoid ≤ fixEndsSubmonoid := fun _ hf => ⟨hf.2.1, hf.2.2⟩

instance : CoeFun (↥continuousFixEndsSubmonoid) (fun _ => I → I) := ⟨fun f t => f.val t⟩

/-- An element of `continuousFixEndsSubmonoid` is a surjective map, by the intermediate value
theorem. -/
theorem continuousFixEndsSubmonoid_surjective (f : continuousFixEndsSubmonoid) :
    Function.Surjective ⇑f := by
  have h := (f.property.1.continuousOn (s := univ)).surjOn_Icc (Set.mem_univ (0 : I))
    (Set.mem_univ (1 : I))
  rw [f.property.2.1, f.property.2.2, ← univ_eq_Icc] at h
  exact Set.surjOn_univ.mp h

/-- The submonoid of `Function.End I` consisting of continuous monotone maps fixing both endpoints.
These are the monotone reparametrisations of paths. Reparametrising a path by an element of this
submonoid preserves its length (`Path.length`). -/
def continuousMonotoneFixEndsSubmonoid : Submonoid (Function.End I) where
  carrier := {f | Continuous f ∧ Monotone f ∧ f 0 = 0 ∧ f 1 = 1}
  one_mem' := ⟨continuous_id, monotone_id, rfl, rfl⟩
  mul_mem' := by
    rintro f g hf hg
    exact ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, fixEndsSubmonoid.mul_mem' hf.2.2 hg.2.2⟩

/-- Build an element of `continuousMonotoneFixEndsSubmonoid` from a continuous monotone map fixing
both endpoints. -/
def mkContinuousMonotoneFixEndsSubmonoid (f : I → I) (hf : Continuous f) (hm : Monotone f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) : continuousMonotoneFixEndsSubmonoid := ⟨f, hf, hm, h₀, h₁⟩

@[simp]
theorem coe_mkContinuousMonotoneFixEndsSubmonoid (f : I → I) (hf : Continuous f) (hm : Monotone f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    (mkContinuousMonotoneFixEndsSubmonoid f hf hm h₀ h₁).val = f := rfl

theorem continuousMonotoneFixEndsSubmonoid_le_continuousFixEndsSubmonoid :
    continuousMonotoneFixEndsSubmonoid ≤ continuousFixEndsSubmonoid := fun _ hf => ⟨hf.1, hf.2.2⟩

theorem continuousMonotoneFixEndsSubmonoid_le_monotoneSubmonoid :
    continuousMonotoneFixEndsSubmonoid ≤ monotoneSubmonoid := fun _ hf => hf.2.1

instance : CoeFun (↥continuousMonotoneFixEndsSubmonoid) (fun _ => I → I) := ⟨fun f t => f.val t⟩

end unitInterval

section partition

namespace Set.Icc

variable {α} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
  {a b c d : α} (h : a ≤ b) {δ : α}

-- TODO: Set.projIci, Set.projIic
/-- `Set.projIcc` is a contraction. -/
lemma _root_.Set.abs_projIcc_sub_projIcc : (|projIcc a b h c - projIcc a b h d| : α) ≤ |c - d| := by
  wlog hdc : d ≤ c generalizing c d
  · rw [abs_sub_comm, abs_sub_comm c]; exact this (le_of_not_ge hdc)
  rw [abs_eq_self.2 (sub_nonneg.2 hdc),
    abs_eq_self.2 (sub_nonneg.2 <| mod_cast monotone_projIcc h hdc)]
  rw [← sub_nonneg] at hdc
  refine (max_sub_max_le_max _ _ _ _).trans (max_le (by rwa [sub_self]) ?_)
  refine ((le_abs_self _).trans <| abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rwa [sub_self, abs_zero]
  · exact (abs_eq_self.mpr hdc).le

/-- When `h : a ≤ b` and `δ > 0`, `addNSMul h δ` is a sequence of points in the closed interval
`[a,b]`, which is initially equally spaced but eventually stays at the right endpoint `b`. -/
def addNSMul (δ : α) (n : ℕ) : Icc a b := projIcc a b h (a + n • δ)

omit [IsOrderedAddMonoid α] in
lemma addNSMul_zero : addNSMul h δ 0 = a := by
  rw [addNSMul, zero_smul, add_zero, projIcc_left]

lemma addNSMul_eq_right [Archimedean α] (hδ : 0 < δ) :
    ∃ m, ∀ n ≥ m, addNSMul h δ n = b := by
  obtain ⟨m, hm⟩ := Archimedean.arch (b - a) hδ
  refine ⟨m, fun n hn ↦ ?_⟩
  rw [addNSMul, coe_projIcc, add_comm, min_eq_left_iff.mpr, max_eq_right h]
  exact sub_le_iff_le_add.mp (hm.trans <| nsmul_le_nsmul_left hδ.le hn)

lemma monotone_addNSMul (hδ : 0 ≤ δ) : Monotone (addNSMul h δ) :=
  fun _ _ hnm ↦ monotone_projIcc h <| (add_le_add_iff_left _).mpr (nsmul_le_nsmul_left hδ hnm)

lemma abs_sub_addNSMul_le (hδ : 0 ≤ δ) {t : Icc a b} (n : ℕ)
    (ht : t ∈ Icc (addNSMul h δ n) (addNSMul h δ (n + 1))) :
    (|t - addNSMul h δ n| : α) ≤ δ :=
  calc
    (|t - addNSMul h δ n| : α) = t - addNSMul h δ n := abs_eq_self.2 <| sub_nonneg.2 ht.1
    _ ≤ projIcc a b h (a + (n + 1) • δ) - addNSMul h δ n := by apply sub_le_sub_right; exact ht.2
    _ ≤ (|projIcc a b h (a + (n + 1) • δ) - addNSMul h δ n| : α) := le_abs_self _
    _ ≤ |a + (n + 1) • δ - (a + n • δ)| := abs_projIcc_sub_projIcc h
    _ ≤ δ := by
          rw [add_sub_add_comm, sub_self, zero_add, succ_nsmul', add_sub_cancel_right]
          exact (abs_eq_self.mpr hδ).le

/--
Form a convex linear combination of two points in a closed interval.

This should be removed once a general theory of convex spaces is available in Mathlib.
-/
def convexComb {a b : ℝ} (x y : Icc a b) (t : unitInterval) : Icc a b :=
  ⟨(1 - t) * x + t * y, by
    constructor
    · nlinarith [x.property.1, y.property.1, t.property.1, t.property.2]
    · nlinarith [x.property.2, y.property.2, t.property.1, t.property.2]⟩

@[simp, grind =]
theorem coe_convexComb {a b : ℝ} (x y : Icc a b) (t : unitInterval) :
  (convexComb x y t : ℝ) = (1 - t) * x + t * y := rfl

@[simp, grind =]
theorem convexComb_zero {a b : ℝ} (x y : Icc a b) : convexComb x y 0 = x := by
  simp [convexComb]

@[simp, grind =]
theorem convexComb_one {a b : ℝ} (x y : Icc a b) : convexComb x y 1 = y := by
  simp [convexComb]

@[simp, grind =]
theorem convexComb_zero_one (t : unitInterval) : convexComb 0 1 t = t := by
  simp [convexComb]

@[simp, grind =]
theorem convexComb_eq {a b : ℝ} (x : Icc a b) (t : unitInterval) : convexComb x x t = x := by
  simp [convexComb, sub_mul]

@[simp, grind =]
theorem convexComb_symm {a b : ℝ} (x y : Icc a b) (t : unitInterval) :
    convexComb x y (unitInterval.symm t) = convexComb y x t := by
  simp [convexComb]
  abel

@[grind .]
theorem le_convexComb {a b : ℝ} {x y : Icc a b} (h : x ≤ y) (t : unitInterval) :
    x ≤ convexComb x y t := by
  rw [← Subtype.coe_le_coe] at h ⊢
  simp
  nlinarith [t.property.1, t.property.2]

@[grind .]
theorem convexComb_le {a b : ℝ} {x y : Icc a b} (h : x ≤ y) (t : unitInterval) :
    convexComb x y t ≤ y := by
  rw [← Subtype.coe_le_coe] at h ⊢
  simp
  nlinarith [t.property.1, t.property.2]

@[continuity, fun_prop]
theorem continuous_convexComb {a b : ℝ} (x y : Icc a b) : Continuous (convexComb x y) := by
  unfold Icc.convexComb
  fun_prop

@[continuity, fun_prop]
theorem continuous_convexComb_prod {a b : ℝ} :
    Continuous fun x : Icc a b × Icc a b × unitInterval ↦ Icc.convexComb x.1 x.2.1 x.2.2 := by
  unfold Icc.convexComb
  fun_prop

/--
Helper definition for `convexComb_assoc`, giving one of the coefficients appearing
when we reassociate a convex combination.
-/
abbrev convexComb_assoc_coeff₁ (s t : unitInterval) : unitInterval :=
  ⟨s * (1 - t) / (1 - s * t),
    by
      apply div_nonneg
      · nlinarith [s.property.1, t.property.2]
      · nlinarith [s.property.2, t.property.2, t.property.1],
    by
      apply div_le_one_of_le₀
      · nlinarith [s.property.2]
      · nlinarith [s.property.2, t.property.2, t.property.1]⟩

/--
Helper definition for `convexComb_assoc`, giving one of the coefficients appearing
when we reassociate a convex combination.
-/
abbrev convexComb_assoc_coeff₂ (s t : unitInterval) : unitInterval := s * t

theorem convexComb_assoc {a b : ℝ} (x y z : Icc a b) (s t : unitInterval) :
    convexComb x (convexComb y z t) s =
      convexComb (convexComb x y (convexComb_assoc_coeff₁ s t)) z
        (convexComb_assoc_coeff₂ s t) := by
  simp only [convexComb, coe_mul, Subtype.mk.injEq]
  by_cases hs : (s : ℝ) = 1
  · simp only [hs]
    by_cases ht : (t : ℝ) = 1
    · simp [ht]
    · have : (1 - t : ℝ) ≠ 0 := by grind
      field_simp
      simp
  · by_cases ht : (t : ℝ) = 1
    · simp [ht]
    · have : (1 - s * t : ℝ) ≠ 0 := by
        intro h
        have : 1 ≤ (t : ℝ) := by nlinarith [s.property.2, t.property.1]
        grind
      field_simp
      ring_nf

/--
Helper definition for `convexComb_assoc'`, giving one of the coefficients appearing
when we reassociate a convex combination in the reverse direction.
-/
abbrev convexComb_assoc_coeff₁' (s t : unitInterval) : unitInterval :=
  unitInterval.symm (convexComb_assoc_coeff₂ (unitInterval.symm t) (unitInterval.symm s))

/--
Helper definition for `convexComb_assoc'`, giving one of the coefficients appearing
when we reassociate a convex combination in the reverse direction.
-/
abbrev convexComb_assoc_coeff₂' (s t : unitInterval) : unitInterval :=
  unitInterval.symm (convexComb_assoc_coeff₁ (unitInterval.symm t) (unitInterval.symm s))

theorem convexComb_assoc' {a b : ℝ} (x y z : Icc a b) (s t : unitInterval) :
    convexComb (convexComb x y s) z t =
      convexComb x (convexComb y z (convexComb_assoc_coeff₂' s t))
        (convexComb_assoc_coeff₁' s t) := by
  rw [← convexComb_symm, ← convexComb_symm y x, convexComb_assoc, ← convexComb_symm x,
    ← convexComb_symm z y]
  rw [convexComb_assoc_coeff₁', convexComb_assoc_coeff₂', unitInterval.symm_symm]

set_option backward.privateInPublic true in
private theorem eq_convexComb.zero_le {a b : ℝ} {x y z : Icc a b} (hxy : x ≤ y) (hyz : y ≤ z) :
    0 ≤ ((y - x) / (z - x) : ℝ) := by
  by_cases h : (z - x : ℝ) = 0
  · simp_all
  · replace hxy : (x : ℝ) ≤ (y : ℝ) := hxy
    replace hyz : (y : ℝ) ≤ (z : ℝ) := hyz
    apply div_nonneg <;> grind

set_option backward.privateInPublic true in
private theorem eq_convexComb.le_one {a b : ℝ} {x y z : Icc a b} (hxy : x ≤ y) (hyz : y ≤ z) :
    ((y - x) / (z - x) : ℝ) ≤ 1 := by
  by_cases h : (z - x : ℝ) = 0
  · simp_all
  · replace hxy : (x : ℝ) ≤ (y : ℝ) := hxy
    replace hyz : (y : ℝ) ≤ (z : ℝ) := hyz
    apply div_le_one_of_le₀ <;> grind

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/--
A point between two points in a closed interval
can be expressed as a convex combination of them.
-/
theorem eq_convexComb {a b : ℝ} {x y z : Icc a b} (hxy : x ≤ y) (hyz : y ≤ z) :
    y = convexComb x z ⟨((y - x) / (z - x)),
          eq_convexComb.zero_le hxy hyz, eq_convexComb.le_one hxy hyz⟩ := by
  ext
  simp only [coe_convexComb]
  by_cases h : (z - x : ℝ) = 0
  · simp_all only [div_zero, sub_zero, one_mul, zero_mul, add_zero]
    replace hxy : (x : ℝ) ≤ (y : ℝ) := hxy
    replace hyz : (y : ℝ) ≤ (z : ℝ) := hyz
    linarith
  · field_simp
    ring_nf

end Set.Icc

open scoped unitInterval

/-- Any open cover `c` of a closed interval `[a, b]` in ℝ
can be refined to a finite partition into subintervals. -/
lemma exists_monotone_Icc_subset_open_cover_Icc {ι} {a b : ℝ} (h : a ≤ b) {c : ι → Set (Icc a b)}
    (hc₁ : ∀ i, IsOpen (c i)) (hc₂ : univ ⊆ ⋃ i, c i) : ∃ t : ℕ → Icc a b, t 0 = a ∧
      Monotone t ∧ (∃ m, ∀ n ≥ m, t n = b) ∧ ∀ n, ∃ i, Icc (t n) (t (n + 1)) ⊆ c i := by
  obtain ⟨δ, δ_pos, ball_subset⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂
  have hδ := half_pos δ_pos
  refine ⟨addNSMul h (δ/2), addNSMul_zero h,
    monotone_addNSMul h hδ.le, addNSMul_eq_right h hδ, fun n ↦ ?_⟩
  obtain ⟨i, hsub⟩ := ball_subset (addNSMul h (δ / 2) n) trivial
  exact ⟨i, fun t ht ↦ hsub ((abs_sub_addNSMul_le h hδ.le n ht).trans_lt <| half_lt_self δ_pos)⟩

/-- Any open cover of the unit interval can be refined to a finite partition into subintervals. -/
lemma exists_monotone_Icc_subset_open_cover_unitInterval {ι} {c : ι → Set I}
    (hc₁ : ∀ i, IsOpen (c i)) (hc₂ : univ ⊆ ⋃ i, c i) : ∃ t : ℕ → I, t 0 = 0 ∧
      Monotone t ∧ (∃ n, ∀ m ≥ n, t m = 1) ∧ ∀ n, ∃ i, Icc (t n) (t (n + 1)) ⊆ c i := by
  simp_rw [← Subtype.coe_inj]
  exact exists_monotone_Icc_subset_open_cover_Icc zero_le_one hc₁ hc₂

lemma exists_monotone_Icc_subset_open_cover_unitInterval_prod_self {ι} {c : ι → Set (I × I)}
    (hc₁ : ∀ i, IsOpen (c i)) (hc₂ : univ ⊆ ⋃ i, c i) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, ∀ m ≥ n, t m = 1) ∧
      ∀ n m, ∃ i, Icc (t n) (t (n + 1)) ×ˢ Icc (t m) (t (m + 1)) ⊆ c i := by
  obtain ⟨δ, δ_pos, ball_subset⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂
  have hδ := half_pos δ_pos
  simp_rw [Subtype.ext_iff]
  have h : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨addNSMul h (δ/2), addNSMul_zero h,
    monotone_addNSMul h hδ.le, addNSMul_eq_right h hδ, fun n m ↦ ?_⟩
  obtain ⟨i, hsub⟩ := ball_subset (addNSMul h (δ / 2) n, addNSMul h (δ / 2) m) trivial
  exact ⟨i, fun t ht ↦ hsub (Metric.mem_ball.mpr <| (max_le (abs_sub_addNSMul_le h hδ.le n ht.1) <|
    abs_sub_addNSMul_le h hδ.le m ht.2).trans_lt <| half_lt_self δ_pos)⟩

end partition

@[simp]
theorem projIcc_eq_zero {x : ℝ} : projIcc (0 : ℝ) 1 zero_le_one x = 0 ↔ x ≤ 0 :=
  projIcc_eq_left zero_lt_one

@[simp]
theorem projIcc_eq_one {x : ℝ} : projIcc (0 : ℝ) 1 zero_le_one x = 1 ↔ 1 ≤ x :=
  projIcc_eq_right zero_lt_one

namespace Mathlib.Tactic.Interactive

/--
`unit_interval` solves the goals `0 ≤ ↑x`, `0 ≤ 1 - ↑x`, `↑x ≤ 1`, and `1 - ↑x ≤ 1` for
any expression `x : I`.
-/
macro "unit_interval" : tactic =>
  `(tactic| (first
  | apply unitInterval.nonneg
  | apply unitInterval.one_sub_nonneg
  | apply unitInterval.le_one
  | apply unitInterval.one_sub_le_one))

example (x : unitInterval) : 0 ≤ (x : ℝ) := by unit_interval

end Mathlib.Tactic.Interactive

section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

-- We only need the ordering on `𝕜` here to avoid talking about flipping the interval over.
-- At the end of the day I only care about `ℝ`, so I'm hesitant to put work into generalizing.
/-- The image of `[0,1]` under the homeomorphism `fun x ↦ a * x + b` is `[b, a+b]`.
-/
theorem affineHomeomorph_image_I (a b : 𝕜) (h : 0 < a) :
    affineHomeomorph a b h.ne.symm '' Set.Icc 0 1 = Set.Icc b (a + b) := by simp [h]

/-- The affine homeomorphism from a nontrivial interval `[a,b]` to `[0,1]`.
-/
def iccHomeoI (a b : 𝕜) (h : a < b) : Set.Icc a b ≃ₜ Set.Icc (0 : 𝕜) (1 : 𝕜) := by
  let e := Homeomorph.image (affineHomeomorph (b - a) a (sub_pos.mpr h).ne.symm) (Set.Icc 0 1)
  refine (e.trans ?_).symm
  apply Homeomorph.setCongr
  rw [affineHomeomorph_image_I _ _ (sub_pos.2 h)]
  simp

@[simp]
theorem iccHomeoI_apply_coe (a b : 𝕜) (h : a < b) (x : Set.Icc a b) :
    ((iccHomeoI a b h) x : 𝕜) = (x - a) / (b - a) :=
  rfl

@[simp]
theorem iccHomeoI_symm_apply_coe (a b : 𝕜) (h : a < b) (x : Set.Icc (0 : 𝕜) (1 : 𝕜)) :
    ((iccHomeoI a b h).symm x : 𝕜) = (b - a) * x + a :=
  rfl

end

namespace unitInterval

open NNReal

/-- The coercion from `I` to `ℝ≥0`. -/
def toNNReal : I → ℝ≥0 := fun i ↦ ⟨i.val, i.property.1⟩

@[simp]
theorem toNNReal_mk (x : ℝ) (hx : x ∈ Set.Icc _ _) : toNNReal ⟨x, hx⟩ = NNReal.mk x hx.1 := rfl

@[simp] lemma toNNReal_zero : toNNReal 0 = 0 := rfl

@[simp] lemma toNNReal_one : toNNReal 1 = 1 := rfl

@[fun_prop] lemma toNNReal_continuous : Continuous toNNReal := by delta toNNReal; fun_prop

@[simp] lemma coe_toNNReal (x : I) : ((toNNReal x) : ℝ) = x := rfl

@[simp] lemma toNNReal_add_toNNReal_symm (x : I) : toNNReal x + toNNReal (σ x) = 1 := by ext; simp
@[simp] lemma toNNReal_symm_add_toNNReal (x : I) : toNNReal (σ x) + toNNReal x = 1 := by ext; simp

end unitInterval
