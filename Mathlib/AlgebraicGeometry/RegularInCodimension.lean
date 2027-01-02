/-
Copyright (c) 2026 Raphael Douglas Giles. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Douglas Giles
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Serre's condition `(Rₙ)`

A scheme `X` satisfies Serre's condition `(Rₙ)`, spelled `IsRegularInCodimensionLE n X`, if every
local ring of `X` of dimension at most `n` is regular. The dimension of the local ring at `x` is the
codimension of the closure of `x`, which is `Order.coheight x` (see
`AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`), so this says exactly that `X` is regular in
codimension `≤ n`.

## Main definitions

* `AlgebraicGeometry.IsRegularInCodimensionLE`: Serre's condition `(Rₙ)`.

## Main results

* `AlgebraicGeometry.IsRegularInCodimensionLE.isDiscreteValuationRing_stalk`: on a scheme satisfying
  `(R₁)`, the local ring at a point of codimension one is a discrete valuation ring, provided that
  local ring is a domain. This holds automatically on an integral scheme.

## TODO

Once Mathlib knows that a regular local ring is a domain (mathlib4#28683), the `IsDomain`
assumption on `IsRegularInCodimensionLE.isDiscreteValuationRing_stalk` becomes redundant and should
be removed, so that the result applies to every scheme satisfying `(R₁)` rather than only to
integral ones.

Add the relevant notion for rings and show the statement that this notion corresponds to this
definition.

## References

* [Alexander Grothendieck, *Éléments de géométrie algébrique IV, Seconde partie*,
  EGA IV 5.8.2][ega-iv-2]
-/

@[expose] public section

universe u

open Order CategoryTheory

namespace AlgebraicGeometry.Scheme

/--
Serre's condition `(Rₙ)`: a scheme is regular in codimension `≤ n` if all of its local rings of
dimension at most `n` are regular local rings.

This condition is normally only considered for locally Noetherian schemes. Note that
`IsRegularLocalRing` already requires the local rings in question to be Noetherian, so no such
assumption appears here.
-/
@[mk_iff, stacks 033Q "(1)"]
class IsRegularInCodimensionLE (n : ℕ) (X : Scheme.{u}) : Prop where
  isRegularLocalRing_stalk_of_coheight_le (x : X) (hx : coheight x ≤ n) :
    IsRegularLocalRing (X.presheaf.stalk x)

variable {n : ℕ} {X : Scheme.{u}}

/--
An equivalent form of `IsRegularInCodimensionLE`, using `ringKrullDim` instead of `Order.coheight`.
-/
lemma isRegularInCodimensionLE_iff_ringKrullDim :
    IsRegularInCodimensionLE n X ↔
      ∀ x, ringKrullDim (X.presheaf.stalk x) ≤ n → IsRegularLocalRing (X.presheaf.stalk x) := by
  rw [isRegularInCodimensionLE_iff]
  refine forall_congr' fun x ↦ ?_
  rw [ringKrullDim_stalk_eq_coheight]
  norm_cast

lemma isRegularInCodimensionLE_iff_ringKrullDimLE :
    IsRegularInCodimensionLE n X ↔
      ∀ x, Ring.KrullDimLE n (X.presheaf.stalk x) → IsRegularLocalRing (X.presheaf.stalk x) := by
  simp [isRegularInCodimensionLE_iff_ringKrullDim, Ring.krullDimLE_iff]

lemma isRegularLocalRing_stalk (x : X) [Ring.KrullDimLE n (X.presheaf.stalk x)]
    [IsRegularInCodimensionLE n X] : IsRegularLocalRing (X.presheaf.stalk x) :=
  isRegularInCodimensionLE_iff_ringKrullDim.mp ‹_› x Order.KrullDimLE.krullDim_le

lemma IsRegularInCodimensionLE.anti {m n : ℕ} (h : m ≤ n) (X : Scheme.{u})
    [IsRegularInCodimensionLE n X] : IsRegularInCodimensionLE m X where
  isRegularLocalRing_stalk_of_coheight_le x hx :=
    isRegularLocalRing_stalk_of_coheight_le x <| hx.trans (Nat.cast_le.mpr h)

/-
TODO: Remove the `IsDomain (X.presheaf.stalk x)` hypothesis once Mathlib knows that regular local
rings are domains.
-/
lemma IsRegularInCodimensionLE.isDiscreteValuationRing_stalk [IsRegularInCodimensionLE 1 X] {x : X}
    [IsDomain (X.presheaf.stalk x)] (hx : coheight x = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have hreg := isRegularLocalRing_stalk_of_coheight_le (n := 1) x hx.le
  rw [← IsLocalRing.finrank_CotangentSpace_eq_one_iff]
  have hdim : ringKrullDim (X.presheaf.stalk x) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight x, hx]
    norm_num
  have := (IsRegularLocalRing.iff_finrank_cotangentSpace (X.presheaf.stalk x)).mp hreg
  rw [hdim] at this
  exact_mod_cast this

lemma IsRegularInCodimensionLE.of_isOpenImmersion {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    [IsRegularInCodimensionLE n X] : IsRegularInCodimensionLE n Y where
  isRegularLocalRing_stalk_of_coheight_le y hy :=
    have := isRegularLocalRing_stalk_of_coheight_le (n := n) (f y)
      (by rwa [coheight_eq_of_isOpenImmersion f])
    .of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv

instance : ObjectProperty.IsLocal (IsRegularInCodimensionLE n) Scheme.zariskiPrecoverage where
  of_iso e _ := .of_isOpenImmersion e.inv
  component hR _ f hf _ :=
    have : IsOpenImmersion f := hR.2 hf
    .of_isOpenImmersion f
  of_presieve {X R} hR h := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨Y, g, hg, y, rfl⟩ := Scheme.JointlySurjective.exists_eq R hR x
    have : IsOpenImmersion g := hR.2 hg
    have := (h hg).isRegularLocalRing_stalk_of_coheight_le y
      (by rwa [← coheight_eq_of_isOpenImmersion g])
    exact .of_ringEquiv (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv.symm

end AlgebraicGeometry.Scheme
