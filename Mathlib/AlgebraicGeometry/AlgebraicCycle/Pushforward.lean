module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Pullback
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Proper Pushforward (Norm) and Projection Formula for Dedekind Domains

For a finite extension of number fields `K ⊆ L` with rings of integers `R = 𝓞 K` and `S = 𝓞 L`
(or more generally, Dedekind domains `R → S` with `S` finite and torsion-free over `R`),
the relative ideal norm `Ideal.spanNorm R : Ideal S →* Ideal R` descends to
`classGroupNorm : ClassGroup S →* ClassGroup R` and induces the covariant Chow pushforward
`weilChowGroupPushforward : WeilChowGroup S →+ WeilChowGroup R`.

The projection formula `Ideal.relNorm_algebraMap` (`relNorm R (I.map (algebraMap R S)) = I ^ finrank R S`)
yields:
`weilChowGroupPushforward (weilChowGroupPullback (algebraMap R S) hf x) = (Module.finrank R S : ℤ) • x`.

Scope: codimension one throughout. Pullback is defined for injective ring homomorphisms
of Dedekind domains, where torsion-freeness gives flatness. Pushforward is defined for
finite extensions only. Nothing here covers `CHⁱ` for `i > 1`.
-/

@[expose] public section

namespace PMP3

open IsDedekindDomain

section Pushforward

variable {R S : Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
  [IsIntegrallyClosed R]

/-- Relative ideal norm `Ideal.spanNorm R` on nonzero ideals, as a monoid hom
`nonZeroDivisors (Ideal S) →* nonZeroDivisors (Ideal R)`. -/
noncomputable def idealNormHom (R : Type*) {S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.Free R S] :
    nonZeroDivisors (Ideal S) →* nonZeroDivisors (Ideal R) where
  toFun I := ⟨Ideal.spanNorm R I.1, mem_nonZeroDivisors_of_ne_zero (by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.spanNorm_eq_bot_iff]
    exact nonZeroDivisors.ne_zero I.2)⟩
  map_one' := by
    ext1
    simpa [Submonoid.coe_one, Ideal.one_eq_top] using Ideal.spanNorm_top (S := S) R
  map_mul' I J := by
    ext1
    exact Ideal.spanNorm_mul (R := R) I.1 J.1

/-- Well-definedness of `idealNormHom` on `ClassGroup S`: if `ClassGroup.mk0 I = ClassGroup.mk0 J`,
then `ClassGroup.mk0 (idealNormHom R I) = ClassGroup.mk0 (idealNormHom R J)`.
Proved by clearing denominators on the fractional principal ideal witnessing `I = J · (a)`. -/
lemma classGroupNorm_wellDefined (I J : nonZeroDivisors (Ideal S))
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (idealNormHom R I) = ClassGroup.mk0 (idealNormHom R J) := by
  have h1 : ClassGroup.mk0 I * (ClassGroup.mk0 J)⁻¹ = 1 := mul_inv_eq_one.mpr h
  rw [← ClassGroup.mk_mk0 (FractionRing S) I, ← ClassGroup.mk_mk0 (FractionRing S) J,
    ← map_inv, ← map_mul, ClassGroup.mk_eq_one_iff] at h1
  obtain ⟨a, ha⟩ := h1
  have ha_ne : a ≠ 0 := by
    intro h0
    apply (FractionalIdeal.mk0 (FractionRing S) I * (FractionalIdeal.mk0 (FractionRing S) J)⁻¹).ne_zero
    ext x
    have hx : x ∈ (FractionalIdeal.mk0 (FractionRing S) I *
        (FractionalIdeal.mk0 (FractionRing S) J)⁻¹).1 ↔ x ∈ Submodule.span S {a} :=
      SetLike.ext_iff.mp ha x
    simpa [h0] using hx
  obtain ⟨⟨n, d⟩, had⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) a
  dsimp only at had
  have hn_ne : n ≠ 0 := by
    intro h0
    apply ha_ne
    rw [← had, h0, IsLocalization.mk'_zero]
  have hid : Ideal.span {d.1} * I.1 = Ideal.span {n} * J.1 := by
    apply FractionalIdeal.coeIdeal_injective (K := FractionRing S)
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    have hmul : (FractionalIdeal.mk0 (FractionRing S) I).1 =
        FractionalIdeal.spanSingleton (nonZeroDivisors S) a *
          (FractionalIdeal.mk0 (FractionRing S) J).1 := by
      have h' : (FractionalIdeal.mk0 (FractionRing S) I *
          (FractionalIdeal.mk0 (FractionRing S) J)⁻¹).1 =
          FractionalIdeal.spanSingleton (nonZeroDivisors S) a := by
        ext x; exact SetLike.ext_iff.mp ha x
      calc (FractionalIdeal.mk0 (FractionRing S) I).1
          = ((FractionalIdeal.mk0 (FractionRing S) I *
              (FractionalIdeal.mk0 (FractionRing S) J)⁻¹) *
              FractionalIdeal.mk0 (FractionRing S) J).1 := by
            rw [inv_mul_cancel_right]
        _ = (FractionalIdeal.mk0 (FractionRing S) I *
              (FractionalIdeal.mk0 (FractionRing S) J)⁻¹).1 *
              (FractionalIdeal.mk0 (FractionRing S) J).1 := rfl
        _ = FractionalIdeal.spanSingleton (nonZeroDivisors S) a *
              (FractionalIdeal.mk0 (FractionRing S) J).1 := by rw [h']
    simp only [FractionalIdeal.coe_mk0] at hmul
    rw [hmul, ← mul_assoc]
    congr 1
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton, ← had,
      IsLocalization.mul_mk'_eq_mk'_of_mul]
    simp [mul_comm]
  have hnorm : Ideal.span {Algebra.intNorm R S d.1} * Ideal.spanNorm R I.1 =
      Ideal.span {Algebra.intNorm R S n} * Ideal.spanNorm R J.1 := by
    rw [← Ideal.spanNorm_singleton (R := R), ← Ideal.spanNorm_singleton (R := R),
      ← Ideal.spanNorm_mul (R := R), ← Ideal.spanNorm_mul (R := R), hid]
  have hnd_ne : Ideal.span {Algebra.intNorm R S d.1} ≠ ⊥ := by
    rw [← Ideal.spanNorm_singleton (R := R), ne_eq, Ideal.spanNorm_eq_bot_iff]
    exact Ideal.span_singleton_eq_bot.not.mpr (nonZeroDivisors.ne_zero d.2)
  have hnn_ne : Ideal.span {Algebra.intNorm R S n} ≠ ⊥ := by
    rw [← Ideal.spanNorm_singleton (R := R), ne_eq, Ideal.spanNorm_eq_bot_iff]
    exact Ideal.span_singleton_eq_bot.not.mpr hn_ne
  have hmk : ClassGroup.mk0 ⟨Ideal.span {Algebra.intNorm R S d.1},
        mem_nonZeroDivisors_of_ne_zero hnd_ne⟩ *
      ClassGroup.mk0 (idealNormHom R I) =
      ClassGroup.mk0 ⟨Ideal.span {Algebra.intNorm R S n},
        mem_nonZeroDivisors_of_ne_zero hnn_ne⟩ *
      ClassGroup.mk0 (idealNormHom R J) := by
    rw [← map_mul, ← map_mul]
    congr 1; ext1; exact hnorm
  have h1d : ClassGroup.mk0 ⟨Ideal.span {Algebra.intNorm R S d.1},
      mem_nonZeroDivisors_of_ne_zero hnd_ne⟩ = 1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨_, rfl⟩⟩
  have h1n : ClassGroup.mk0 ⟨Ideal.span {Algebra.intNorm R S n},
      mem_nonZeroDivisors_of_ne_zero hnn_ne⟩ = 1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨_, rfl⟩⟩
  simpa [h1d, h1n] using hmk

/-- The norm map `ClassGroup S →* ClassGroup R` induced by `Ideal.spanNorm R`. -/
noncomputable def classGroupNorm (R : Type*) {S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.Free R S] :
    ClassGroup S →* ClassGroup R where
  toFun x := ClassGroup.mk0 (idealNormHom R (Classical.choose (ClassGroup.mk0_surjective x)))
  map_one' := by
    let I := Classical.choose (ClassGroup.mk0_surjective (1 : ClassGroup S))
    have h : ClassGroup.mk0 I = ClassGroup.mk0 1 :=
      (Classical.choose_spec (ClassGroup.mk0_surjective (1 : ClassGroup S))).trans
        (map_one ClassGroup.mk0).symm
    exact (classGroupNorm_wellDefined I 1 h).trans (by
      rw [map_one (idealNormHom R), map_one ClassGroup.mk0])
  map_mul' x y := by
    let Ix := Classical.choose (ClassGroup.mk0_surjective x)
    let Iy := Classical.choose (ClassGroup.mk0_surjective y)
    let Ixy := Classical.choose (ClassGroup.mk0_surjective (x * y))
    have hx := Classical.choose_spec (ClassGroup.mk0_surjective x)
    have hy := Classical.choose_spec (ClassGroup.mk0_surjective y)
    have hxy := Classical.choose_spec (ClassGroup.mk0_surjective (x * y))
    have h : ClassGroup.mk0 Ixy = ClassGroup.mk0 (Ix * Iy) := by
      rw [hxy, map_mul, hx, hy]
    exact (classGroupNorm_wellDefined Ixy (Ix * Iy) h).trans (by
      rw [map_mul (idealNormHom R), map_mul ClassGroup.mk0])

/-- Compatibility of `classGroupNorm` with `ClassGroup.mk0` on nonzero integral ideals. -/
lemma classGroupNorm_mk0 (I : nonZeroDivisors (Ideal S)) :
    classGroupNorm R (ClassGroup.mk0 I) = ClassGroup.mk0 (idealNormHom R I) :=
  classGroupNorm_wellDefined _ I (Classical.choose_spec (ClassGroup.mk0_surjective (ClassGroup.mk0 I)))

/-- Proper pushforward `WeilChowGroup S →+ WeilChowGroup R` induced by `classGroupNorm R`. -/
noncomputable def weilChowGroupPushforward (R : Type*) {S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.Free R S] :
    WeilChowGroup S →+ WeilChowGroup R :=
  (weilChowGroupEquivClassGroup R).symm.toAddMonoidHom.comp
    ((MonoidHom.toAdditive (classGroupNorm R)).comp
      (weilChowGroupEquivClassGroup S).toAddMonoidHom)

/-- Projection formula: `weilChowGroupPushforward ∘ weilChowGroupPullback` on `WeilChowGroup R`
is multiplication by `Module.finrank R S` (`[L : K]`). -/
theorem weilChowGroupPushforward_comp_pullback
    (hf : Function.Injective (algebraMap R S)) (x : WeilChowGroup R) :
    weilChowGroupPushforward R (weilChowGroupPullback (algebraMap R S) hf x) =
      (Module.finrank R S : ℤ) • x := by
  apply (weilChowGroupEquivClassGroup R).injective
  dsimp only [weilChowGroupPushforward]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, map_zsmul,
    weilChowGroupEquivClassGroup_pullback (algebraMap R S) hf x]
  -- Reduce to `x = (weilChowGroupEquivClassGroup R).symm (Additive.ofMul (ClassGroup.mk0 I))`
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Additive.toMul (weilChowGroupEquivClassGroup R x))
  have hI' : weilChowGroupEquivClassGroup R x = Additive.ofMul (ClassGroup.mk0 I) := by
    rw [hI]; rfl
  rw [hI', toMul_ofMul, ClassGroup.map_mk0]
  change Additive.ofMul (classGroupNorm R (ClassGroup.mk0 _)) = _
  rw [classGroupNorm_mk0, natCast_zsmul, ← ofMul_pow]
  congr 1
  rw [← map_pow]
  congr 1
  ext1
  exact Ideal.relNorm_algebraMap S I.1

end Pushforward

end PMP3
