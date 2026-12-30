/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Primitive normalization of polynomials over a localization

Let `R` be a normalized GCD domain and `S` a localization of `R` at a submonoid `M`. For a
polynomial `p` over `S`, `IsLocalization.primitiveNormalization M p` is the polynomial over `R`
obtained by clearing denominators in `p`, taking the primitive part, and normalizing.

## Main results

* `IsLocalization.isPrimitive_primitiveNormalization`: the primitive normalization of a nonzero
  polynomial is primitive.
* `IsLocalization.exists_eq_C_mul_map_primitiveNormalization`: a polynomial over `S` is a constant
  multiple of its primitive normalization.
* `IsLocalization.primitiveNormalization_C_mul`: multiplying by a nonzero constant does not change
  the primitive normalization.
* `IsLocalization.irreducible_primitiveNormalization`: the primitive normalization of a nonconstant
  irreducible polynomial is irreducible.
-/

@[expose] public section

open Polynomial

namespace IsLocalization

section NormalizedGCDMonoid

variable {R S : Type*} [CommRing R] [NormalizedGCDMonoid R] (M : Submonoid R) [CommRing S]
variable [Algebra R S] [IsLocalization M S] (p : S[X])

/-- For `p` a polynomial over a localization `S` of `R`, this is the normalized primitive part of
`integerNormalization M p`, or `0` if `p = 0`. If `p ≠ 0`, it is a primitive polynomial over `R`
which agrees with `p` up to a constant factor in `S`.

The case `p = 0` is treated separately because `primPart 0 = 1`. -/
noncomputable def primitiveNormalization :=
  letI := Classical.decEq S
  if p = 0 then 0 else
  normalize (integerNormalization M p).primPart

@[simp]
lemma primitiveNormalization_zero :
    primitiveNormalization M (0 : S[X]) = 0 := by
  simp [primitiveNormalization]

variable {p} in
lemma primitiveNormalization_of_ne_zero (hp : p ≠ 0) :
    primitiveNormalization M p = normalize (integerNormalization M p).primPart := by
  simp [primitiveNormalization, hp]

@[simp]
lemma normalize_primitiveNormalization :
    normalize (primitiveNormalization M p) = primitiveNormalization M p := by
  by_cases hp : p = 0 <;> simp [hp, primitiveNormalization]

@[simp]
lemma primitiveNormalization_eq_zero_iff :
    primitiveNormalization M p = 0 ↔ p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  simp [primitiveNormalization, hp, primPart_ne_zero]

variable {p} in
lemma primitiveNormalization_ne_zero (hp : p ≠ 0) :
    primitiveNormalization M p ≠ 0 := by simp [hp]

lemma primitiveNormalization_algebraMap [Nontrivial S] {p : R[X]} (hp : p ≠ 0) :
    primitiveNormalization M (p.map (algebraMap R S)) = normalize p.primPart := by
  have := (algebraMap R S).domain_nontrivial
  have : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have : p.map (algebraMap R S) ≠ 0 := by
    rwa [Polynomial.map_ne_zero_iff <| IsLocalization.injective S hM]
  obtain ⟨b, hbM, h1⟩ := integerNormalization_spec M (p.map (algebraMap R S))
  have : integerNormalization M (p.map (algebraMap R S)) = C b * p := by
    apply Polynomial.map_injective _ (IsLocalization.injective S hM)
    simp [← smul_eq_C_mul, h1]
  grind [primitiveNormalization, normalize_eq_normalize_iff_associated,
    associated_primPart_C_mul, nonZeroDivisors.ne_zero (hM hbM)]

@[simp]
theorem primitiveNormalization_C_mul {a : S} (ha : a ≠ 0) :
    primitiveNormalization M (C a * p) = primitiveNormalization M p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  have : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have := isDomain_of_le_nonZeroDivisors S hM
  simp only [primitiveNormalization, hp, mul_ne_zero (C_ne_zero.mpr ha) hp,
    ↓reduceIte, normalize_eq_normalize_iff_associated]
  obtain ⟨b, hbM, hb⟩ := integerNormalization_spec M p
  obtain ⟨c, hcM, hc⟩ := integerNormalization_spec M (C a * p)
  let y := (sec M a).2
  let z := (sec M a).1
  have : b * y ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero (hM hbM))
    (nonZeroDivisors.ne_zero (hM y.property))
  apply (associated_primPart_C_mul _ this).symm.trans
  have : Associated (C (b * (y : R)) * integerNormalization M (C a * p)).primPart
      (C (c * z) * integerNormalization M p).primPart := by
    apply Associated.of_eq <| congr_arg primPart
      <| map_injective _ (IsLocalization.injective S hM) _
    simp only [Polynomial.map_mul, map_C, hc, hb, map_mul, y, z, sec_spec' M a,
      ← algebraMap_smul S c, ← algebraMap_smul S b, smul_eq_C_mul]
    ring
  apply this.trans
  have : c * z ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero (hM hcM)) (sec_fst_ne_zero ha)
  exact associated_primPart_C_mul _ this

variable {p} in
theorem isPrimitive_primitiveNormalization (hp : p ≠ 0) :
    (primitiveNormalization M p).IsPrimitive := by
  rw [primitiveNormalization, ite_eq_right hp]
  exact isPrimitive_of_dvd (integerNormalization M p).isPrimitive_primPart (by simp)

variable {p} in
/-- The integer normalization of `p` is a constant multiple of its primitive normalization. -/
theorem exists_integerNormalization_eq_C_mul_primitiveNormalization (hp : p ≠ 0) :
    ∃ r : R, integerNormalization M p = C r * primitiveNormalization M p := by
  refine ⟨(integerNormalization M p).content *
    ↑(normUnit (integerNormalization M p).primPart.leadingCoeff)⁻¹, ?_⟩
  conv_lhs => rw [eq_C_content_mul_primPart (integerNormalization M p)]
  rw [primitiveNormalization_of_ne_zero M hp, normalize_apply, coe_normUnit, C_mul, mul_assoc,
    mul_left_comm (C _) (primPart _), ← C_mul, Units.inv_mul, C_1, mul_one]

/-- A polynomial over `S` is a constant multiple of its primitive normalization. -/
theorem exists_eq_C_mul_map_primitiveNormalization :
    ∃ c : S, p = C c * (primitiveNormalization M p).map (algebraMap R S) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨b, hb, hbp⟩ := integerNormalization_spec M p
  obtain ⟨u, hu⟩ := IsLocalization.map_units S ⟨b, hb⟩
  obtain ⟨r, hr⟩ := exists_integerNormalization_eq_C_mul_primitiveNormalization M hp
  refine ⟨↑u⁻¹ * algebraMap R S r, ?_⟩
  rw [C_mul, mul_assoc, ← map_C, ← Polynomial.map_mul, ← hr, hbp, ← algebraMap_smul S b p,
    smul_eq_C_mul, ← mul_assoc, ← C_mul, ← hu, Units.inv_mul, C_1, one_mul]

theorem map_primitiveNormalization_dvd :
    (primitiveNormalization M p).map (algebraMap R S) ∣ p := by
  obtain ⟨c, hc⟩ := exists_eq_C_mul_map_primitiveNormalization M p
  use C c
  grind

@[simp]
lemma degree_primitiveNormalization :
    (primitiveNormalization M p).degree = p.degree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [primitiveNormalization]
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  have : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have := isDomain_of_le_nonZeroDivisors S hM
  obtain ⟨_, hc⟩ := exists_eq_C_mul_map_primitiveNormalization M p
  nth_rw 2 [hc]
  rw [degree_mul, degree_C (by grind), zero_add, degree_eq_natDegree (by simp [hp]),
    degree_eq_natDegree (by grind), natDegree_map_of_leadingCoeff_ne_zero _
    (by simp [map_ne_zero_iff, IsLocalization.injective _ hM, hp])]

@[simp]
lemma natDegree_primitiveNormalization :
    (primitiveNormalization M p).natDegree = p.natDegree :=
  natDegree_eq_of_degree_eq (degree_primitiveNormalization M p)

variable {p} in
theorem irreducible_primitiveNormalization (hpdeg : p.natDegree ≠ 0)
    (hpirr : Irreducible p) : Irreducible (primitiveNormalization M p) := by
  have hp := hpirr.ne_zero
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  have : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have := isDomain_of_le_nonZeroDivisors S hM
  have hinj := IsLocalization.injective S hM
  have hprim := isPrimitive_primitiveNormalization M hp
  apply hprim.irreducible_of_irreducible_map_of_leadingCoeff_ne_zero (φ := algebraMap R S)
  · simp [map_ne_zero_iff, hinj, hp]
  have hassoc := hpirr.dvd_iff.mp (map_primitiveNormalization_dvd M p)
  refine ((hassoc).resolve_left ?_).irreducible_iff.mp hpirr
  intro hu
  apply hpdeg
  simpa [natDegree_map_eq_of_injective hinj] using natDegree_eq_zero_of_isUnit hu

end NormalizedGCDMonoid

end IsLocalization
