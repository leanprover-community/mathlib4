/-
Copyright (c) 2026 Jiaxi Mo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiaxi Mo
-/
module

public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Mathlib.RepresentationTheory.AlgebraRepresentation.TraceRepresentative

/-!
# Symmetric multiplication pairings and scalar normalization

When the left-separating pairing `(a, b) ↦ Φ (a * b)` is symmetric, every trace representative
`f` is central. For a finite-dimensional simple module `V` over an algebraically closed field,
Schur's lemma then makes the action of `f` a scalar. One can recover the reciprocal of this
scalar as `Φ (f * a) / Φ (f * (f * a))` whenever the denominator is nonzero.

The resulting central idempotent acts as the identity on `V` and as zero on every
nonisomorphic simple module. In characteristic zero one can take `a = 1` if `f * f ≠ 0`.
In positive characteristic the square can vanish even when `f` is nonzero. For example,
for the trivial module of the group algebra of a group of order two in characteristic two,
the sum of the two group elements represents the trace and has square zero.
-/

public section

section Pairing

variable {k : Type*} (A : Type*) [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (Φ : A →ₗ[k] k)

/-- The multiplication pairing induced by `Φ` is symmetric. -/
class IsSymmAlg : Prop where
  isSymm : ∀ a b : A, Φ (a * b) = Φ (b * a)

lemma isSymmAlg_iff : IsSymmAlg A Φ ↔ ((LinearMap.mul k A).compr₂ Φ).IsSymm :=
  ⟨fun h => ⟨h.isSymm⟩, fun h => ⟨h.eq⟩⟩

end Pairing

namespace IsTraceRepresentative

section Ring

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] {Φ : A →ₗ[k] k}
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSeparatingLeftAlg A Φ] [IsSymmAlg A Φ]

/-- For a symmetric pairing, the same factor moves across the trace representative. -/
lemma mem_center {f : A} (hf : IsTraceRepresentative V Φ f) : f ∈ Set.center A :=
  Semigroup.mem_center_iff.mpr fun a => hf.mul_eq_mul_of_apply_mul_eq (IsSymmAlg.isSymm a)

end Ring

section Field

variable {k A V W : Type*} [Field k] [Ring A] [Algebra k A] {Φ : A →ₗ[k] k}
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [AddCommGroup W] [Module A W]

/-- Normalize using the test element `a`. A zero denominator gives zero. -/
@[nolint unusedArguments]
def normalization {f : A} (_hf : IsTraceRepresentative V Φ f) (a : A) :
    A := (Φ (f * (f * a)))⁻¹ • Φ (f * a) • f

lemma normalization_def {a f : A} (hf : IsTraceRepresentative V Φ f) :
    hf.normalization a = (Φ (f * (f * a)))⁻¹ • Φ (f * a) • f := by
  rw [normalization]

/-- Normalization preserves the vanishing on nonisomorphic simple modules. -/
theorem normalization_smul_eq_zero_of_isEmpty [IsSeparatingLeftAlg A Φ] [IsSimpleModule A V]
    [IsSimpleModule A W] [IsEmpty (V ≃ₗ[A] W)] [Module.Finite (Module.End A V) V]
    {f : A} (hf : IsTraceRepresentative V Φ f)
    (a : A) (w : W) : hf.normalization a • w = 0 := by
  rw [normalization_def, Algebra.smul_def, Algebra.smul_def, mul_smul, mul_smul,
    hf.smul_eq_zero_of_isEmpty, smul_zero, smul_zero]

private lemma normalization_eq_smul_and_ne_zero {f a : A} (hf : IsTraceRepresentative V Φ f)
    {r : k} (ha : Φ (f * (f * a)) ≠ 0) (hr : f * f = r • f) :
    hf.normalization a = r⁻¹ • f ∧ r ≠ 0 := by
  rw [← mul_assoc, hr, smul_mul_assoc, map_smul, smul_eq_mul] at ha
  obtain ⟨hr₀, ha₀⟩ := mul_ne_zero_iff.mp ha
  refine ⟨?_, hr₀⟩
  rw [normalization_def, ← mul_assoc, hr, smul_mul_assoc, map_smul, smul_eq_mul, ← mul_smul,
    mul_inv, mul_assoc, inv_mul_cancel₀ ha₀, mul_one]

variable [Module.Finite k V]

/-- Burnside’s theorem supplies a rank-one operator with trace one. -/
lemma ne_zero_of_isAlgClosed [IsSimpleModule A V] [IsAlgClosed k] {f : A}
    (hf : IsTraceRepresentative V Φ f) : f ≠ 0 := by
  let : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k hv
  obtain ⟨a, ha⟩ := IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := A) k (g.smulRight v)
  by_contra
  simpa [this, ha, hg] using isTraceRepresentative_iff.mp hf a

variable [IsSeparatingLeftAlg A Φ] [IsSymmAlg A Φ] [IsSimpleModule A V] [IsAlgClosed k]

/-- If the trace representative acts as scalar `r`, its square is `r • f` in the algebra. -/
lemma exists_mul_self_eq_smul {f : A} (hf : IsTraceRepresentative V Φ f) :
    ∃ r : k, f * f = r • f ∧ ∀ v : V, f • v = r • v := by
  obtain ⟨r, hr⟩ := IsSimpleModule.smul_eq_smul_of_mem_center V k hf.mem_center
  refine ⟨r, ?_, hr⟩
  have h := hf.mul_eq_zero_of_forall_smul_eq_zero (a := f - r • (1 : A)) fun v => by
    rw [sub_smul, smul_assoc, one_smul, hr, sub_self]
  rwa [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h

/-- The normalized representative is idempotent, including when the test gives zero. -/
lemma normalization_isIdempotentElem {f : A} (hf : IsTraceRepresentative V Φ f) (a : A) :
    hf.normalization a ^ 2 = hf.normalization a := by
  by_cases ha : Φ (f * (f * a)) = 0
  · simp [normalization, ha]
  obtain ⟨r, hr, -⟩ := hf.exists_mul_self_eq_smul
  obtain ⟨heq, hr₀⟩ := hf.normalization_eq_smul_and_ne_zero ha hr
  rw [heq, pow_two, smul_mul_assoc, mul_smul_comm, hr, ← mul_smul r⁻¹ r,
    inv_mul_cancel₀ hr₀, one_smul]

lemma normalization_smul {f a : A} (hf : IsTraceRepresentative V Φ f)
    (ha : Φ (f * (f * a)) ≠ 0) (v : V) : hf.normalization a • v = v := by
  obtain ⟨r, hr, hv⟩ := hf.exists_mul_self_eq_smul
  obtain ⟨heq, hr₀⟩ := hf.normalization_eq_smul_and_ne_zero ha hr
  rw [heq, smul_assoc, hv, ← mul_smul, inv_mul_cancel₀ hr₀, one_smul]

/-- All tests with nonzero denominator give the same element. -/
lemma normalization_eq_normalization_of_ne_zero {a b f : A} (hf : IsTraceRepresentative V Φ f)
    (ha : Φ (f * (f * a)) ≠ 0) (hb : Φ (f * (f * b)) ≠ 0) :
    hf.normalization a = hf.normalization b := by
  obtain ⟨r, hr, -⟩ := hf.exists_mul_self_eq_smul
  exact (hf.normalization_eq_smul_and_ne_zero ha hr).1.trans
    (hf.normalization_eq_smul_and_ne_zero hb hr).1.symm

/-- In characteristic zero the identity suffices as a test when the square is nonzero. -/
lemma normalization_smul_of_charZero [CharZero k] {f : A} (hf : IsTraceRepresentative V Φ f)
    (hff : f * f ≠ 0) (v : V) : hf.normalization 1 • v = v := by
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨r, hr, -⟩ := hf.exists_mul_self_eq_smul
  have hr₀ : r ≠ 0 := fun h => hff (by rw [hr, h, zero_smul])
  apply hf.normalization_smul _ v
  rw [mul_one, hr, map_smul, smul_eq_mul]
  exact mul_ne_zero hr₀ hf.ne_zero_of_charZero

theorem normalization_smul_of_nonempty [Nonempty (V ≃ₗ[A] W)] {f a : A}
    (hf : IsTraceRepresentative V Φ f) (ha : Φ (f * (f * a)) ≠ 0) (w : W) :
    hf.normalization a • w = w := by
  obtain ⟨e⟩ := ‹Nonempty (V ≃ₗ[A] W)›
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [← e.map_smul, normalization_smul hf ha v]

lemma normalization_smul_of_nonempty_charZero [CharZero k] [Nonempty (V ≃ₗ[A] W)] {f : A}
    (hf : IsTraceRepresentative V Φ f) (hff : f * f ≠ 0) (w : W) :
    hf.normalization 1 • w = w := by
  obtain ⟨e⟩ := ‹Nonempty (V ≃ₗ[A] W)›
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [← e.map_smul, normalization_smul_of_charZero hf hff v]

end Field

end IsTraceRepresentative
