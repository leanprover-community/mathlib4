/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Domains and ranges of the complex Lambert W function

This file defines the domains and ranges of the complex Lambert W function on each branch.

## References

* [R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
  function*][corless1996]
-/

noncomputable section

namespace Complex.LambertW

open Real Set Filter Topology

open scoped ComplexConjugate

variable {k : ℤ} {x z w : ℂ}

section Definition

/-- The domain of the `k`-th branch of the Lambert W function: the whole plane for the principal
branch `k = 0`, and the punctured plane for other branches. -/
@[expose]
public def domain (k : ℤ) : Set ℂ :=
  if k = 0 then univ else {0}ᶜ

@[simp]
public theorem domain_zero : domain 0 = univ := rfl

public theorem domain_of_ne_zero (hk : k ≠ 0) : domain k = {0}ᶜ := ite_eq_right hk

/-- The range of the `k`-th branch of the Lambert W function, i.e., the set of points `w` in
the w-plane whose image `w * exp w` in the z-plane lies in the domain of this branch.

For `k ≠ 0, -1` it consists of the `w` with
`w.arg + w.im ∈ Ioc ((2 * k - 1) * π) ((2 * k + 1) * π)`.
The two exceptional branches are corrected on the negative real axis:
`range 0` omits `Iio (-1) ×ℂ {0}` while
`range (-1)` adds `Iic (-1) ×ℂ {0}`.

To visualize this, one can use
```mathematica
ContourPlot[y + Arg[x + y I], {x, -20, 20}, {y, -20, 20},
 Contours -> Function[{min, max}, Range[Floor[min / (2 * Pi)] * 2 * Pi - Pi, max + Pi, 2 * Pi]],
 ContourLabels -> Function[{x, y, z}, Text[Framed[Floor[z / Pi]], {x, y}, Background -> White]]]
```
-/
@[expose]
public def range (k : ℤ) : Set ℂ := match k with
  | 0 => {w | w.arg + w.im ∈ Ioc (-π) π} \ Iio (-1) ×ℂ {0}
  | -1 => {w | w.arg + w.im ∈ Ioc (-3 * π) (-π)} ∪ Iic (-1) ×ℂ {0}
  | _ => {w | w.arg + w.im ∈ Ioc ((2 * k - 1) * π) ((2 * k + 1) * π)}

end Definition

section

theorem arg_add_im_of_mem (hw : w ∈ Iic (-1) ×ℂ {0}) : w.arg + w.im = π := by
  have : w.arg = π := arg_eq_pi_iff.mpr ⟨hw.left.trans_lt neg_one_lt_zero, hw.right⟩
  simpa [(arg_eq_pi_iff.mp <| this).right]

public theorem mem_domain_zero : z ∈ domain 0 := trivial

public theorem mem_domain_of_ne_zero (hz : z ≠ 0) : z ∈ domain k :=
  em (k = 0) |>.elim (fun hk => hk ▸ trivial) (fun hk => domain_of_ne_zero hk ▸ hz)

public theorem mem_range_zero_iff :
    w ∈ range 0 ↔ w.arg + w.im ∈ Ioc (-π) π ∧ ¬(w.re < -1 ∧ w.im = 0) := by
  simp [range, mem_reProdIm]

public theorem mem_range_neg_one_iff :
    w ∈ range (-1) ↔ w.arg + w.im ∈ Ioc (-3 * π) (-π) ∨ (w.re ≤ -1 ∧ w.im = 0) := by
  simp [range, mem_reProdIm]

public theorem mem_range_iff_of_ne (hk : k ≠ 0) (hk' : k ≠ -1) :
    w ∈ range k ↔ w.arg + w.im ∈ Ioc ((2 * k - 1) * π) ((2 * k + 1) * π) := by
  simp [range]

public theorem zero_mem_range_zero : 0 ∈ range 0 := by
  simp [mem_range_zero_iff, pi_pos, pi_nonneg]

public theorem zero_notMem_range_neg_one : 0 ∉ range (-1) := by simp [range, mem_reProdIm]

public theorem zero_notMem_range (hk : k ≠ 0) : 0 ∉ range k := by
  by_cases hk' : k = -1
  · simp only [hk', zero_notMem_range_neg_one, not_false_eq_true]
  rw [mem_range_iff_of_ne hk hk', arg_zero, zero_im, add_zero, ← zero_mul π]
  simp [field, -zero_mul]
  norm_cast
  lia

public theorem ne_zero_of_mem_range (hk : k ≠ 0) (hz : z ∈ range k) : z ≠ 0 :=
  fun nh => False.elim <| zero_notMem_range hk <| nh ▸ hz

@[simp]
public theorem zero_mem_range_iff : 0 ∈ range k ↔ k = 0 := by
  grind [zero_notMem_range, zero_mem_range_zero]

@[simp]
public theorem neg_one_mem_range_neg_one : -1 ∈ range (-1) := by
  simp [mem_range_neg_one_iff]

@[simp]
public theorem neg_one_mem_range_zero : -1 ∈ range 0 := by
  simp [mem_range_zero_iff, pi_pos]

theorem mem_range_iff_of_mem (hw : w ∈ Iic (-1) ×ℂ {0}) :
    w ∈ range k ↔ k = -1 ∨ (k = 0 ∧ w.re = -1) := by
  simp only [mem_reProdIm, mem_Iic, mem_singleton_iff] at hw
  constructor
  · intro h
    rcases (show k = 0 ∨ k = -1 ∨ (k ≠ 0 ∧ k ≠ -1) by tauto) with rfl | rfl | ⟨hk, hk'⟩
    · grind [mem_range_zero_iff]
    · exact Or.inl rfl
    · rw [mem_range_iff_of_ne hk hk', arg_add_im_of_mem hw] at h
      simp [field] at h
      norm_cast at h
      lia
  · rintro (rfl | ⟨rfl, hre⟩)
    · exact mem_range_neg_one_iff.mpr (Or.inr ⟨hw.1, hw.2⟩)
    · exact mem_range_zero_iff.mpr <| by grind [arg_add_im_of_mem hw, pi_pos]

theorem mem_range_iff_of_notMem (hw : w ∉ Iic (-1) ×ℂ {0}) :
    w ∈ range k ↔ w.arg + w.im ∈ Ioc ((2 * k - 1) * π) ((2 * k + 1) * π) := by
  rcases (show k = 0 ∨ k = -1 ∨ (k ≠ 0 ∧ k ≠ -1) by tauto) with rfl | rfl | ⟨hk, hk'⟩
  · grind [mem_reProdIm, mem_range_zero_iff]
  · grind [mem_reProdIm, mem_range_neg_one_iff]
  · exact mem_range_iff_of_ne hk hk'

public theorem iUnion_range : ⋃ k, range k = univ := by
  refine eq_univ_iff_forall.mpr fun w => mem_iUnion.mpr ?_
  by_cases hw : w ∈ Iic (-1) ×ℂ {0}
  · use -1, Or.inr hw
  · refine ⟨toIocDiv two_pi_pos (-π) (w.arg + w.im), mem_range_iff_of_notMem hw |>.mpr ?_⟩
    grind [sub_toIocDiv_zsmul_mem_Ioc two_pi_pos (-π) (w.arg + w.im)]

theorem eq_of_mem_range_of_mem_range {i j : ℤ}
    (hi : w ∈ range i) (hj : w ∈ range j) (hw : w ≠ -1) : i = j := by
  by_cases hw' : w ∈ Iic (-1) ×ℂ {0}
  · have hre : w.re ≠ -1 := fun hre => hw (Complex.ext hre (by simpa using hw'.right))
    grind [mem_range_iff_of_mem hw']
  · rw [mem_range_iff_of_notMem hw'] at hi hj
    have := toIocDiv_eq_iff two_pi_pos (a := -π) (b := w.arg + w.im) (n := i) |>.mpr
    have := toIocDiv_eq_iff two_pi_pos (a := -π) (b := w.arg + w.im) (n := j) |>.mpr
    grind

-- TODO : refer to `Complex.LambertW.index`
public theorem existsUnique_mem_range_of_ne_neg_one (hw : w ≠ -1) :
    ∃! k : ℤ, w ∈ range k := by
  obtain ⟨k, hk⟩ : ∃ k, w ∈ range k := mem_iUnion.mp <| eq_univ_iff_forall.mp iUnion_range w
  exact ⟨k, hk, fun k' hk' => eq_of_mem_range_of_mem_range hk' hk hw⟩

end

end Complex.LambertW
