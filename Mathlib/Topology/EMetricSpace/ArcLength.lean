/-
Copyright (c) 2023 Junyan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyan Xu, Success Moses, Zhenhua Wu
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Arc length of curves

This file defines the arc length of a curve in a `WeakPseudoEMetricSpace` as the variation of the
curve on an interval `Set.Icc a b`, and develops a basic API for this definition.

## Main declarations

* `arcLength_sum_Ico`, `arcLength_sum`: the arc lengths along a monotone subdivision sum to the
whole arc length.
* `arcLength_comp_eq_of_monotoneOn`: arc length is preserved by monotone reparametrizations.
* `arcLength_comp_eq_of_antitoneOn`: arc length is preserved by antitone reparametrizations.
-/

open scoped ENNReal
open Set

@[expose] public noncomputable section

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
  (f : α → E) {a b c : α}

/-- The arc length of `f` on `[a, b]` is the variation of `f` on the interval `Set.Icc a b`.
This quantity is zero when `b ≤ a`. -/
def arcLength (a b : α) : ℝ≥0∞ :=
  eVariationOn f (Icc a b)

/-- The arc length on `[a, b]` vanishes when `b ≤ a`. -/
theorem arcLength_eq_zero_of_le (hba : b ≤ a) : arcLength f a b = 0 :=
  eVariationOn.subsingleton f <| by simp [hba]

variable {f} in
/-- The arc length on `[a, b]` vanishes if `f` is constant on this interval. -/
theorem Set.Subsingleton.arcLength_eq_zero (hf : (f '' Icc a b).Subsingleton) :
    arcLength f a b = 0 :=
  eVariationOn.constant_on hf

theorem Function.IsConst.arcLength {f : α → E} (hf : f.IsConst) (a b : α) :
    arcLength f a b = 0 :=
  Set.subsingleton_range_iff.mpr hf |>.anti (Set.image_subset_range _ _)
    |>.arcLength_eq_zero

@[simp]
theorem arcLength_const (x : E) (a b : α) : arcLength (Function.const α x) a b = 0 :=
  (Function.IsConst.const x).arcLength a b

@[simp]
theorem arcLength_fun_const (x : E) (a b : α) : arcLength (fun _ : α ↦ x) a b = 0 :=
  arcLength_const x a b

@[simp]
theorem arcLength_one [One E] (a b : α) : arcLength (1 : α → E) a b = 0 :=
  arcLength_const 1 a b

@[simp]
theorem arcLength_zero [Zero E] (a b : α) : arcLength (0 : α → E) a b = 0 :=
  arcLength_const 0 a b

/-- The arc length on the degenerate interval `[a, a]` is zero. -/
theorem arcLength_self (a : α) : arcLength f a a = 0 := arcLength_eq_zero_of_le _ le_rfl

/-- The endpoint distance on `[a, b]` is bounded above by the arc length. -/
theorem edist_le_arcLength (hab : a ≤ b) : edist (f a) (f b) ≤ arcLength f a b := by
  refine eVariationOn.edist_le f ?_ ?_ <;> simp [hab]

/-- Arc length is additive on adjacent intervals. -/
theorem arcLength_add_arcLength (hab : a ≤ b) (hbc : b ≤ c) :
    arcLength f a b + arcLength f b c = arcLength f a c := by
  unfold arcLength
  convert eVariationOn.Icc_add_Icc f hab hbc (mem_univ _) <;> simp

/-- If the arc length on `[a, b]` equals the distance between its endpoints, then the arc length
on every subinterval `[c, d] ⊆ [a, b]` equals the distance between its endpoints. -/
theorem arcLength_eq_edist_of_eq_edist {d : α} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (htop : edist (f a) (f b) < ⊤) (h : arcLength f a b = edist (f a) (f b)) :
    arcLength f c d = edist (f c) (f d) := by
  apply le_antisymm
  · have h_add : arcLength f a c + (arcLength f c d + arcLength f d b) = edist (f a) (f b) := by
      rwa [arcLength_add_arcLength f hcd hdb, arcLength_add_arcLength f hac (hcd.trans hdb)]
    have hle : arcLength f a c + (arcLength f c d + arcLength f d b) ≤
        arcLength f a c + (edist (f c) (f d) + arcLength f d b) := by
      calc
        _ = edist (f a) (f b) := h_add
        _ ≤ edist (f a) (f c) + (edist (f c) (f d) + edist (f d) (f b)) :=
              (edist_triangle (f a) (f c) (f b)).trans
                (add_le_add_right (edist_triangle (f c) (f d) (f b)) (edist (f a) (f c)))
        _ ≤ arcLength f a c + (edist (f c) (f d) + arcLength f d b) :=
              add_le_add (edist_le_arcLength f hac) (add_le_add le_rfl (edist_le_arcLength f hdb))
    have hle' : arcLength f c d + arcLength f d b ≤ edist (f c) (f d) + arcLength f d b :=
      ENNReal.le_of_add_le_add_left
        (ne_of_lt <| lt_of_le_of_lt (le_self_add.trans_eq h_add) htop) hle
    exact ENNReal.le_of_add_le_add_right
      (ne_of_lt <| lt_of_le_of_lt ((le_add_self.trans le_add_self).trans_eq h_add) htop) hle'
  · exact edist_le_arcLength f hcd

/-- The arc length along a monotone finite subdivision equals the arc length of the whole interval.
This version uses `Finset.Ico` and works for any locally finite order with successors. -/
theorem arcLength_sum_Ico {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [SuccOrder ι]
    {u : ι → α} {m n : ι} (hmn : m ≤ n) (hu : MonotoneOn u (Icc m n)) :
    ∑ i ∈ Finset.Ico m n, arcLength f (u i) (u (Order.succ i)) = arcLength f (u m) (u n) :=
  eVariationOn.sum_Ico' f hmn hu

/-- The arc length along a monotone finite subdivision equals the arc length of the whole
interval. -/
theorem arcLength_sum {n : ℕ} {u : ℕ → α} (hu : Monotone u) :
    ∑ i ∈ Finset.range n, arcLength f (u i) (u (i + 1)) = arcLength f (u 0) (u n) :=
  eVariationOn.sum' f hu

/-- Arc length is preserved by a monotone reparametrization whose image is exactly the target
interval. -/
theorem arcLength_comp_eq_of_monotoneOn {β : Type*} [LinearOrder β] {a b : β} (g : β → α)
    (hg : MonotoneOn g (Icc a b)) (himage : g '' Icc a b = Icc (g a) (g b)) :
    arcLength (f ∘ g) a b = arcLength f (g a) (g b) := by
  rw [arcLength, arcLength, eVariationOn.comp_eq_of_monotoneOn _ _ hg, himage]

/-- Arc length is preserved by an antitone reparametrization whose image is exactly the target
interval, with reversed endpoints. -/
theorem arcLength_comp_eq_of_antitoneOn {β : Type*} [LinearOrder β] {a b : β} (g : β → α)
    (hg : AntitoneOn g (Icc a b)) (himage : g '' Icc a b = Icc (g b) (g a)) :
    arcLength (f ∘ g) a b = arcLength f (g b) (g a) := by
  rw [arcLength, arcLength, eVariationOn.comp_eq_of_antitoneOn _ _ hg, himage]

end
