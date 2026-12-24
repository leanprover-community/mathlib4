/-
Copyright (c) 2026 Robert Shlyakhtenko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Shlyakhtenko
-/

module

public import Mathlib.RingTheory.Ideal.HasGoingUp

/-!
# Integral extensions

In this file we prove that an injective integral homomorphism of commutative rings
preserves Krull dimension.

## Main results

- `RingHom.IsIntegral.ringKrullDim_eq_of_injective`: injective integral homomorphisms of
  commutative rings preserve Krull dimension.
- `RingHom.IsIntegral.ringKrullDim_quotient_ker_eq`: for an integral extension `f : A →+* B`,
  the Krull dimension of `B` is equal to the Krull dimension of `A ⧸ RingHom.ker f`.

We also prove the analogous results for integral extensions of algebras.
-/

@[expose] public section

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Given an `A`-algebra `B` with the going up property, if the induced map `Spec B → Spec A`
is surjective, then `ringKrullDim A ≤ ringKrullDim B`. -/
theorem Algebra.HasGoingUp.ringKrullDim_le_of_comap_surjective
    [Algebra A B] [Algebra.HasGoingUp A B]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A B))) :
    ringKrullDim A ≤ ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  refine Order.krullDim_le_of_gt_fibration f ?_ hsurj
  intro P q hpq
  obtain ⟨Q, hPQ, hQprime, hQover⟩ := Ideal.exists_ideal_gt_liesOver_of_lt
    (p := (f P).asIdeal) (q := q.asIdeal) P.asIdeal ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hpq)
  exact ⟨⟨Q, hQprime⟩, hPQ, PrimeSpectrum.ext_iff.mpr hQover.over.symm⟩


  -- refine iSup_le fun l ↦ ?_
  -- obtain ⟨P, hP⟩ := hsurj l.head
  -- have : P.asIdeal.LiesOver l.head.asIdeal := ⟨by simp [hP.symm]⟩
  -- obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  -- exact hlen ▸ le_iSup (fun L : LTSeries (PrimeSpectrum B) ↦ (L.length : WithBot ℕ∞)) L

namespace RingHom.IsIntegral

variable {f : A →+* B} (hf : f.IsIntegral)

include hf

/-- An integral ring homomorphism cannot increase Krull dimension. -/
theorem ringKrullDim_le : ringKrullDim B ≤ ringKrullDim A := by
  algebraize [f]
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
    (fun _ _ hPQ ↦ Ideal.IsIntegral.under_lt_under hPQ)

/-- An injective integral ring homomorphism preserves Krull dimension. -/
theorem ringKrullDim_eq_of_injective
    (hinj : Function.Injective f) : ringKrullDim A = ringKrullDim B := by
  algebraize [f]
  exact le_antisymm (Algebra.HasGoingUp.ringKrullDim_le_of_comap_surjective
    (hf.comap_surjective hinj)) hf.ringKrullDim_le

/-- A generalization of `RingHom.IsIntegral.ringKrullDim_eq_of_injective`.
For an integral extension `f : A →+* B`, the Krull dimension of `B`
is equal to the Krull dimension of `A ⧸ RingHom.ker f`. -/
theorem ringKrullDim_quotient_ker_eq :
    ringKrullDim (A ⧸ RingHom.ker f) = ringKrullDim B :=
  hf.kerLift.ringKrullDim_eq_of_injective f.kerLift_injective

end RingHom.IsIntegral

namespace Algebra.IsIntegral

variable [Algebra A B] [hI : Algebra.IsIntegral A B]

/-- Integral extensions of algebras cannot increase Krull dimension. -/
theorem ringKrullDim_le : ringKrullDim B ≤ ringKrullDim A :=
  (algebraMap_isIntegral_iff.mpr hI).ringKrullDim_le

/-- An injective integral extension of algebras preserves Krull dimension. -/
theorem ringKrullDim_eq_of_injective (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B :=
  (algebraMap_isIntegral_iff.mpr hI).ringKrullDim_eq_of_injective hinj

/-- If `B` is an integral algebra extension of `A`, then the Krull dimension of `B`
is the Krull dimension of `A ⧸ RingHom.ker (algebraMap A B).` -/
theorem ringKrullDim_quotient_ker_eq :
    ringKrullDim (A ⧸ RingHom.ker (algebraMap A B)) = ringKrullDim B :=
  (algebraMap_isIntegral_iff.mpr hI).ringKrullDim_quotient_ker_eq

end Algebra.IsIntegral
