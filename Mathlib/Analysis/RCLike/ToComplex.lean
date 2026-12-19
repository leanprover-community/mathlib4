/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.Complex.Basic

/-! # `ℂ` as an algebra over an `RCLike` field, and the Galois conjugation -/

@[expose] public section

open scoped ComplexConjugate

namespace RCLike

variable (K : Type*) [RCLike K]

section algebraMap

variable {K}

theorem algebraMap_complex_apply (z : K) : algebraMap K ℂ z = ⟨re z, im z⟩ :=
  algebraMap_complex_ax z

@[simp]
theorem re_algebraMap_complex (z : K) : (algebraMap K ℂ z).re = re z := by
  rw [algebraMap_complex_apply]

@[simp]
theorem im_algebraMap_complex (z : K) : (algebraMap K ℂ z).im = im z := by
  rw [algebraMap_complex_apply]

variable (K) in
theorem coe_algebraMap_complex : ⇑(algebraMap K ℂ) = map K ℂ := by
  funext z
  apply Complex.ext <;> simp

@[simp]
theorem algebraMap_complex_ofReal (r : ℝ) : algebraMap K ℂ (r : K) = r := by
  apply Complex.ext <;> simp

@[simp]
theorem algebraMap_complex_I : algebraMap K ℂ I = (im (I : K) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem algebraMap_complex_conj (z : K) : algebraMap K ℂ (conj z) = conj (algebraMap K ℂ z) := by
  apply Complex.ext <;> simp

instance : IsScalarTower ℝ K ℂ := .of_algebraMap_eq fun r ↦ by
  simp [algebraMap_eq_ofReal]

instance : StarModule K ℂ where
  star_smul k z := by
    simp only [Algebra.smul_def, ← starRingEnd_apply, algebraMap_complex_conj, map_mul]

theorem range_algebraMap_complex (h : (I : K) = 0) :
    (algebraMap K ℂ).range = (algebraMap ℝ ℂ).range := by
  ext z
  simp only [RingHom.mem_range]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨re k, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, by simpa using hr⟩⟩
  rw [← hk]
  apply Complex.ext <;> simp [im_eq_zero h]

theorem algebraMap_complex_surjective (h : (I : K) ≠ 0) :
    Function.Surjective (algebraMap K ℂ) := fun z ↦
  ⟨z.re + z.im * I, by
    apply Complex.ext <;> simp [I_eq_zero_or_im_I_eq_one.resolve_left h]⟩

end algebraMap

section galoisConj

variable {K} in
theorem galoisConj_eq_self_iff {z : ℂ} : galoisConj K z = z ↔ z ∈ (algebraMap K ℂ).range :=
  galoisConj_eq_self_iff_ax z

variable {K} in
@[simp]
theorem galoisConj_algebraMap (z : K) : galoisConj K (algebraMap K ℂ z) = algebraMap K ℂ z :=
  galoisConj_eq_self_iff.mpr ⟨z, rfl⟩

@[simp]
theorem galoisConj_ofReal (r : ℝ) : galoisConj K (r : ℂ) = r := by
  simpa using galoisConj_algebraMap (K := K) (r : K)

@[simp] theorem galoisConj_real : galoisConj ℝ = starRingEnd ℂ := rfl

@[simp] theorem galoisConj_complex : galoisConj ℂ = RingHom.id ℂ := rfl

theorem galoisConj_eq_id_or_conj :
    galoisConj K = RingHom.id ℂ ∨ galoisConj K = starRingEnd ℂ := by
  let f : ℂ →ₐ[ℝ] ℂ := { galoisConj K with commutes' := galoisConj_ofReal K }
  obtain h | h := Complex.real_algHom_eq_id_or_conj f
  · exact .inl <| RingHom.ext fun z ↦ congr($h z)
  · exact .inr <| RingHom.ext fun z ↦ congr($h z)

variable {K} in
theorem galoisConj_eq_conj (h : (I : K) = 0) : galoisConj K = starRingEnd ℂ := by
  refine (galoisConj_eq_id_or_conj K).resolve_left fun h' ↦ ?_
  obtain ⟨k, hk⟩ :=
    galoisConj_eq_self_iff.mp (show galoisConj K Complex.I = Complex.I by simp [h'])
  simpa [im_eq_zero h] using congr(($hk).im)

variable {K} in
theorem galoisConj_eq_id (h : (I : K) ≠ 0) : galoisConj K = RingHom.id ℂ := by
  refine (galoisConj_eq_id_or_conj K).resolve_right fun h' ↦ ?_
  have him : im (I : K) = 1 := I_eq_zero_or_im_I_eq_one.resolve_left h
  have : galoisConj K Complex.I = Complex.I := galoisConj_eq_self_iff.mpr ⟨I, by simp [him]⟩
  simp [h', neg_eq_self] at this

theorem galoisConj_galoisConj (z : ℂ) : galoisConj K (galoisConj K z) = z := by
  obtain h | h := galoisConj_eq_id_or_conj K <;> simp [h]

theorem galoisConj_involutive : Function.Involutive (galoisConj K) := galoisConj_galoisConj K

theorem galoisConj_bijective : Function.Bijective (galoisConj K) :=
  (galoisConj_involutive K).bijective

theorem galoisConj_comp_galoisConj : (galoisConj K).comp (galoisConj K) = RingHom.id ℂ :=
  RingHom.ext (galoisConj_galoisConj K)

theorem galoisConj_conj (z : ℂ) : galoisConj K (conj z) = conj (galoisConj K z) := by
  obtain h | h := galoisConj_eq_id_or_conj K <;> simp [h]

theorem norm_galoisConj (z : ℂ) : ‖galoisConj K z‖ = ‖z‖ := by
  obtain h | h := galoisConj_eq_id_or_conj K <;> simp [h]

@[simp]
theorem galoisConj_re (z : ℂ) : (galoisConj K z).re = z.re := by
  obtain h | h := galoisConj_eq_id_or_conj K <;> simp [h]

variable {K} in
theorem galoisConj_smul (k : K) (z : ℂ) : galoisConj K (k • z) = k • galoisConj K z := by
  simp [Algebra.smul_def]

/-- `RCLike.galoisConj K` as a `K`-algebra automorphism of `ℂ`. -/
def galoisConjAlgEquiv : ℂ ≃ₐ[K] ℂ where
  toFun := galoisConj K
  invFun := galoisConj K
  left_inv := galoisConj_galoisConj K
  right_inv := galoisConj_galoisConj K
  map_mul' := map_mul _
  map_add' := map_add _
  map_smul' := galoisConj_smul

@[simp] theorem coe_galoisConjAlgEquiv : ⇑(galoisConjAlgEquiv K) = galoisConj K := rfl

@[simp] theorem galoisConjAlgEquiv_symm : (galoisConjAlgEquiv K).symm = galoisConjAlgEquiv K := rfl

instance : RingHomInvPair (galoisConj K) (galoisConj K) :=
  ⟨galoisConj_comp_galoisConj K, galoisConj_comp_galoisConj K⟩

instance : RingHomIsometric (galoisConj K) := ⟨fun {z} ↦ norm_galoisConj K z⟩

@[fun_prop]
theorem continuous_galoisConj : Continuous (galoisConj K) := by
  obtain h | h := galoisConj_eq_id_or_conj K <;> rw [h]
  · exact continuous_id
  · exact Complex.continuous_conj

end galoisConj

end RCLike
