/-
Copyright (c) 2026 Robert Shlyakhtenko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Shlyakhtenko
-/

module

public import Mathlib.RingTheory.Ideal.HasGoingUp

/-!
# Integral extensions

In this file we prove that an injective integral extensions of algebras preserve Krull dimension.
preserves Krull dimension.

## Main results

- `Algebra.IsIntegral.ringKrullDim_eq_of_injective`: injective integral extensions of
  algebras preserve Krull dimension.
- `Algebra.IsIntegral.ringKrullDim_quotient_ker_eq`: for an integral extension of algebras,
  the Krull dimension of `B` is equal to the Krull dimension of `A ⧸ RingHom.ker (algebraMap A B)`.

We also prove the analogous results for integral ring homomorphisms.
-/

@[expose] public section

variable {A B : Type*} [CommRing A] [CommRing B]

namespace Algebra.IsIntegral

variable [Algebra A B] [hI : Algebra.IsIntegral A B]

/-- Integral extensions of algebras cannot increase Krull dimension. -/
theorem ringKrullDim_le : ringKrullDim B ≤ ringKrullDim A :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    (fun _ _ hPQ ↦ Ideal.IsIntegral.under_lt_under hPQ)

/-- A faithful integral extension of algebras preserves Krull dimension. -/
theorem ringKrullDim_eq [FaithfulSMul A B] : ringKrullDim A = ringKrullDim B :=
  le_antisymm (Algebra.HasGoingUp.ringKrullDim_le_of_comap_surjective (comap_surjective A B))
    (ringKrullDim_le)

/-- An injective integral extension of algebras preserves Krull dimension. -/
theorem ringKrullDim_eq_of_injective (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B :=
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  ringKrullDim_eq

/-- If `B` is an integral algebra extension of `A`, then the Krull dimension of `B`
is the Krull dimension of `A ⧸ RingHom.ker (algebraMap A B).` -/
theorem ringKrullDim_quotient_ker_eq :
    ringKrullDim (A ⧸ RingHom.ker (algebraMap A B)) = ringKrullDim B := by
  rw [RingHom.ker_eq_comap_bot, ← (RingEquiv.quotientBot B).ringKrullDim]
  exact ringKrullDim_eq

end Algebra.IsIntegral

namespace RingHom.IsIntegral

variable {f : A →+* B} (hf : f.IsIntegral)

include hf

/-- An integral ring homomorphism cannot increase Krull dimension. -/
theorem ringKrullDim_le : ringKrullDim B ≤ ringKrullDim A := by
  algebraize [f]
  exact Algebra.IsIntegral.ringKrullDim_le

/-- An injective integral ring homomorphism preserves Krull dimension. -/
theorem ringKrullDim_eq_of_injective
    (hinj : Function.Injective f) : ringKrullDim A = ringKrullDim B := by
  algebraize [f]
  exact Algebra.IsIntegral.ringKrullDim_eq_of_injective hinj

/-- A generalization of `RingHom.IsIntegral.ringKrullDim_eq_of_injective`.
For an integral extension `f : A →+* B`, the Krull dimension of `B`
is equal to the Krull dimension of `A ⧸ RingHom.ker f`. -/
theorem ringKrullDim_quotient_ker_eq :
    ringKrullDim (A ⧸ RingHom.ker f) = ringKrullDim B := by
  algebraize [f]
  exact Algebra.IsIntegral.ringKrullDim_quotient_ker_eq

end RingHom.IsIntegral
