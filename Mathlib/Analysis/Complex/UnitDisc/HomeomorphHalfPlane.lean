/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-!
# The unit disc and the upper half-plane

In this file we define `Complex.UnitDisc.homeomorphUpperHalfPlane`,
a Möbius transformation between the unit disc and the upper half-plane,
and use it to transfer the actions of `GL (Fin 2) ℝ`, `PGL(2, ℝ)`, and `SL(2, ℝ)`
from the upper half-plane to the unit disc.
-/

open scoped MatrixGroups UpperHalfPlane ComplexConjugate

public noncomputable section

namespace Complex

namespace UnitDisc

private theorem homeomorphUpperHalfPlane_im_aux (z : 𝔻) :
    (I * (1 + z) / (1 - z)).im = (1 - ‖(z : ℂ)‖ ^ 2) / ‖(1 - z : ℂ)‖ ^ 2 := by
  simp [div_im, normSq_apply, ← normSq_eq_norm_sq, field]
  ring

/-- A Möbius transformation between the unit disc and the upper half-plane,
bundled as a homeomorphism.

The map is the inverse of the Cayley map `z ↦ (z - I) / (z + I)`. -/
def homeomorphUpperHalfPlane : 𝔻 ≃ₜ ℍ where
  toFun z := .mk (I * (1 + z) / (1 - z)) <| by
    rw [homeomorphUpperHalfPlane_im_aux]
    apply div_pos
    · simp [z.norm_lt_one]
    · simp [sub_eq_zero, z.coe_ne_one.symm]
  invFun z := .mk ((z - I) / (z + I)) <| by
    rw [norm_div, div_lt_one₀]
    · simpa using z.norm_sub_lt_norm_sub_conj .I
    · simpa using (z + .I).ne_zero
  left_inv z := by
    ext
    have : 1 - (z : ℂ) ≠ 0 := by simp [sub_eq_zero, z.coe_ne_one.symm]
    simp [field]
  right_inv z := by
    ext
    have : (z + I : ℂ) ≠ 0 := by
      simpa using (norm_nonneg _).trans_lt (z.norm_sub_lt_norm_sub_conj .I)
    simp [field]
  continuous_toFun := by
    simp only [UpperHalfPlane.isEmbedding_coe.continuous_iff, Function.comp_def]
    suffices ∀ (x : 𝔻), (1 - x : ℂ) ≠ 0 by fun_prop (disch := assumption)
    simp [sub_eq_zero, (coe_ne_one _).symm]
  continuous_invFun := by
    simp only [isEmbedding_coe.continuous_iff, Function.comp_def, coe_mk]
    have (z : ℍ) : (z : ℂ) + .I ≠ 0 := (z + .I).ne_zero
    fun_prop

theorem coe_homeomorphUpperHalfPlane_apply (z : 𝔻) :
    (homeomorphUpperHalfPlane z : ℂ) = I * (1 + z) / (1 - z) := by
  rfl

theorem coe_homeomorphUpperHalfPlane_symm_apply (z : ℍ) :
    (homeomorphUpperHalfPlane.symm z : ℂ) = (z - I) / (z + I) := by
  rfl

theorem re_homeomorphUpperHalfPlane_apply (z : 𝔻) :
    (homeomorphUpperHalfPlane z).re = -2 * z.im / ‖(1 - z : ℂ)‖ ^ 2 := by
  rw [← UpperHalfPlane.coe_re, coe_homeomorphUpperHalfPlane_apply, ← normSq_eq_norm_sq]
  simp [div_re, normSq_apply]
  ring

theorem im_homeomorphUpperHalfPlane_apply (z : 𝔻) :
    (homeomorphUpperHalfPlane z).im = (1 - ‖(z : ℂ)‖ ^ 2) / ‖(1 - z : ℂ)‖ ^ 2 :=
  homeomorphUpperHalfPlane_im_aux z

theorem re_homeomorphUpperHalfPlane_symm_apply (z : ℍ) :
    (homeomorphUpperHalfPlane.symm z).re = (‖(z : ℂ)‖ ^ 2 - 1) / ‖z + I‖ ^ 2 := by
  rw [← re_coe, coe_homeomorphUpperHalfPlane_symm_apply]
  simp [div_re, normSq_apply, ← normSq_eq_norm_sq]
  ring

theorem im_homeomorphUpperHalfPlane_symm_apply (z : ℍ) :
    (homeomorphUpperHalfPlane.symm z).im = -2 * z.re / ‖z + I‖ ^ 2 := by
  rw [← im_coe, coe_homeomorphUpperHalfPlane_symm_apply]
  simp [div_im, normSq_apply, ← normSq_eq_norm_sq]
  ring

instance : MulAction (GL (Fin 2) ℝ) 𝔻 :=
  homeomorphUpperHalfPlane.toEquiv.mulAction _

instance : MulAction PGL(2, ℝ) 𝔻 :=
  homeomorphUpperHalfPlane.toEquiv.mulAction _

instance : MulAction.IsPretransitive (GL (Fin 2) ℝ) 𝔻 where
  exists_smul_eq x y :=
    MulAction.exists_smul_eq (GL (Fin 2) ℝ) (homeomorphUpperHalfPlane x)
      (homeomorphUpperHalfPlane y) |>.imp fun c hc ↦ by simp [Equiv.smul_def, hc]

instance : MulAction.IsPretransitive PGL(2, ℝ) 𝔻 where
  exists_smul_eq x y :=
    MulAction.exists_smul_eq PGL(2, ℝ) (homeomorphUpperHalfPlane x)
      (homeomorphUpperHalfPlane y) |>.imp fun c hc ↦ by simp [Equiv.smul_def, hc]

instance : MulAction SL(2, ℝ) 𝔻 :=
  homeomorphUpperHalfPlane.toEquiv.mulAction _

theorem homeomorphUpperHalfPlane_sl_smul (g : SL(2, ℝ)) (z : 𝔻) :
    homeomorphUpperHalfPlane (g • z) = g • homeomorphUpperHalfPlane z := by
  simp [Equiv.smul_def]

/-- `SL(2, ℝ)` acts transitively on the unit disc. -/
instance : MulAction.IsPretransitive SL(2, ℝ) 𝔻 where
  exists_smul_eq x y :=
    MulAction.exists_smul_eq SL(2, ℝ) (homeomorphUpperHalfPlane x)
      (homeomorphUpperHalfPlane y) |>.imp fun c hc ↦ by simp [Equiv.smul_def, hc]

instance : FaithfulSMul PGL(2, ℝ) 𝔻 where
  eq_of_smul_eq_smul {a b} h := eq_of_smul_eq_smul (α := ℍ) fun x ↦ by
    simpa [Equiv.smul_def] using h <| homeomorphUpperHalfPlane.symm x

@[simp]
theorem pglMk_smul (g : GL (Fin 2) ℝ) (z : 𝔻) :
    (.mk g : PGL(2, ℝ)) • z = g • z := by
  simp [Equiv.smul_def]

/-- An explicit formula for the action of `GL (Fin 2) ℝ` on the unit disc,
the case of a matrix with a positive determinant. -/
theorem coe_gl_smul_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ)) (z : 𝔻) :
    (↑(g • z) : ℂ) =
      ((I * g 0 0 + g 1 0 - (g 0 1 - I * g 1 1)) * z + (I * g 0 0 + g 1 0 + (g 0 1 - I * g 1 1))) /
        ((I * g 0 0 - g 1 0 - (g 0 1 + I * g 1 1)) * z +
          (I * g 0 0 - g 1 0) + (g 0 1 + I * g 1 1)) := by
  rw [Equiv.smul_def]
  have : (1 - z : ℂ) ≠ 0 := by simp [sub_eq_zero, z.coe_ne_one.symm]
  have := (homeomorphUpperHalfPlane z).denom_ne_zero g
  simp [coe_homeomorphUpperHalfPlane_symm_apply, UpperHalfPlane.glPos_smul_def hg, field]
  simp [coe_homeomorphUpperHalfPlane_apply, UpperHalfPlane.num, UpperHalfPlane.denom, field]
  ring_nf
  rw [I_sq]
  ring

end UnitDisc

end Complex
