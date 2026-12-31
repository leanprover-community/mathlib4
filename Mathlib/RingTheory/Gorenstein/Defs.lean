/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Definition of Gorenstein rings

In this file, we define the notion of a Gorenstein (local) ring. A Noetherian local ring `R` is a
Gorenstein local ring if `R`, as a module over itself, has finite injective dimension. A Noetherian
ring `R` is Gorenstein if its localization at every prime ideal is a Gorenstein local ring.

## Main definitions
* `IsGorensteinLocalRing`: A Noetherian local ring `R` such that `R` has finite injective dimension
  as an `R`-module.
* `IsGorensteinRing`: A Noetherian ring whose localization at every prime is a Gorenstein local
  ring.
## References
* {cite "brunsHerzog1998"}[W. Bruns, J. Herzog, Cohen–Macaulay rings]
-/

public section

universe v u

variable (R : Type u) [CommRing R]

open CategoryTheory

/-- A Noetherian local ring `R` is Gorenstein if `R` itself, viewed as an `R`-module,
has finite injective dimension. -/
class IsGorensteinLocalRing : Prop extends IsLocalRing R, IsNoetherianRing R where
  injectiveDimension_ne_top : injectiveDimension (ModuleCat.of R R) ≠ ⊤

lemma isGorensteinLocalRing_iff [IsLocalRing R] [IsNoetherianRing R] :
    IsGorensteinLocalRing R ↔ injectiveDimension (ModuleCat.of R R) ≠ ⊤ :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

variable {R} in
attribute [local instance] RingHomInvPair.of_ringEquiv in
lemma IsGorensteinLocalRing.of_ringEquiv {R' : Type v} [CommRing R'] (e : R ≃+* R')
    [IsGorensteinLocalRing R] : IsGorensteinLocalRing R' := by
  let eR : (ModuleCat.of R R) ≃ₛₗ[RingHomClass.toRingHom e] (ModuleCat.of R' R') :=
    e.toSemilinearEquiv
  have : IsLocalRing R' := e.isLocalRing
  have := isNoetherianRing_of_ringEquiv _ e
  rw [isGorensteinLocalRing_iff, ← ModuleCat.injectiveDimension_eq_of_semiLinearEquiv e eR]
  exact IsGorensteinLocalRing.injectiveDimension_ne_top

variable {R} in
lemma IsGorensteinLocalRing.iff_of_ringEquiv {R' : Type v} [CommRing R'] (e : R ≃+* R') :
    IsGorensteinLocalRing R ↔ IsGorensteinLocalRing R' :=
  ⟨fun _ ↦ IsGorensteinLocalRing.of_ringEquiv e, fun _ ↦ IsGorensteinLocalRing.of_ringEquiv e.symm⟩

/-- A Noetherian ring is Gorenstein if its localization at every prime is
`IsGorensteinLocalRing`. -/
class IsGorensteinRing : Prop extends IsNoetherianRing R where
  isGorensteinLocalRing_localization (p : Ideal R) [p.IsPrime] :
    IsGorensteinLocalRing (Localization.AtPrime p)

attribute [instance low] IsGorensteinRing.isGorensteinLocalRing_localization

lemma isGorensteinRing_iff [IsNoetherianRing R] : IsGorensteinRing R ↔
    ∀ (p : Ideal R) [p.IsPrime], IsGorensteinLocalRing (Localization.AtPrime p) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

lemma isGorensteinRing_iff_forall_primeSpectrum [IsNoetherianRing R] : IsGorensteinRing R ↔
    ∀ p : PrimeSpectrum R, IsGorensteinLocalRing (Localization.AtPrime p.asIdeal) :=
  ⟨fun ⟨h⟩ ↦ fun p ↦ h p.asIdeal, fun h ↦ ⟨fun p hp ↦ h ⟨p, hp⟩⟩⟩

variable {R} in
lemma IsGorensteinRing.of_ringEquiv {R' : Type v} [CommRing R']
    (e : R ≃+* R') [IsGorensteinRing R] : IsGorensteinRing R' := by
  have := isNoetherianRing_of_ringEquiv _ e
  apply (isGorensteinRing_iff R').mpr (fun p' hp' ↦ ?_)
  exact IsGorensteinLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (p'.comap (RingHomClass.toRingHom e)))
      (Localization.AtPrime p') e (e.map_primeCompl_comap_eq p'))

variable {R} in
lemma IsGorensteinRing.iff_of_ringEquiv {R' : Type v} [CommRing R']
    (e : R ≃+* R') : IsGorensteinRing R ↔ IsGorensteinRing R' :=
  ⟨fun _ ↦ IsGorensteinRing.of_ringEquiv e, fun _ ↦ IsGorensteinRing.of_ringEquiv e.symm⟩

lemma IsGorensteinLocalRing.of_isGorensteinRing_of_isLocalRing [IsLocalRing R]
    [IsGorensteinRing R] : IsGorensteinLocalRing R := by
  let e : R ≃ₐ[R] Localization.AtPrime (IsLocalRing.maximalIdeal R) :=
    IsLocalization.atUnits R (IsLocalRing.maximalIdeal R).primeCompl
      (fun x ↦ by simp [IsUnit.mem_submonoid_iff])
  exact IsGorensteinLocalRing.of_ringEquiv e.toRingEquiv.symm
