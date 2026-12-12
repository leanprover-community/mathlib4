/-
Copyright (c) 2026 Kirill Kondrashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kirill Kondrashov, Oliver Nash
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Wedge pairing on exterior powers

Given a trivialisation of the top exterior power, the wedge pairing in complementary degrees
is a scalar-valued bilinear map. We construct this here and prove that it is a perfect pairing.

## Main definitions and statements

 * `exteriorPower.wedge`: the bilinear map `∧^k × ∧^l → ∧^(k + l)`
 * `exteriorPower.wedgePairing`: the bilinear map `∧^k × ∧^l → R` when `k + l` = top degree
 * `exteriorPower.instIsPerfPairWedgePairing`: the proof that `exteriorPower.wedgePairing` is
   perfect.
 * `exteriorPower.wedgePairing_comm`: graded commutativity of `wedgePairing`.
-/

public noncomputable section

open Function Module Set

namespace exteriorPower

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (k l : ℕ)

/-- The wedge product as an operation on exterior powers. -/
abbrev wedge :
    ⋀[R]^k M →ₗ[R] ⋀[R]^l M →ₗ[R] ⋀[R]^(k + l) M :=
  DirectSum.gMulLHom R <| fun d ↦ ⋀[R]^d M

variable {R M k l} (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M)

/-- The wedge product in complementary degrees as a scalar-valued bilinear map (for a choice of
trivialisation of the top exterior power). -/
abbrev wedgePairing :
    ⋀[R]^k M →ₗ[R] ⋀[R]^l M →ₗ[R] R :=
  (wedge R M k l).compr₂ (hkl ▸ vol)

/-- An auxiliary lemma for `exteriorPower.wedgePairing_eq_apply_topVector_smul`. -/
private lemma apply_eqRec {N : Type*} [AddCommGroup N] [Module R N]
    (h : k = l) (f : ⋀[R]^l M →ₗ[R] N)
    {x : ⋀[R]^k M} {y : ⋀[R]^l M} (hxy : (x : ExteriorAlgebra R M) = y) :
    (h ▸ f) x = f y := by
  subst h
  exact congrArg f (Subtype.ext hxy)

private lemma apply_eqRec_equiv {N : Type*} [AddCommGroup N] [Module R N] {a b n : ℕ}
    (ha : a = n) (hb : b = n) (f : ⋀[R]^n M →ₗ[R] N)
    {x : ⋀[R]^a M} {y : ⋀[R]^b M} (hxy : (x : ExteriorAlgebra R M) = y) :
    (ha ▸ f) x = (hb ▸ f) y := by
  subst ha hb
  exact congrArg f (Subtype.ext hxy)

/-- Graded commutativity of the wedge pairing in complementary degrees. -/
lemma wedgePairing_comm (hlk : l + k = finrank R M) (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    wedgePairing vol hlk y x = (-1 : R) ^ (k * l) * wedgePairing vol hkl x y := by
  have hmul : (y : ExteriorAlgebra R M) * x =
      ((-1 : ℤˣ) ^ (k * l)) • ((x : ExteriorAlgebra R M) * y) := by
    have hx : x.val ∈ ⋀[R]^k M := x.property
    have hy : y.val ∈ ⋀[R]^l M := y.property
    rw [← (Submodule.ext_iff.mp (ExteriorAlgebra.ιMulti_span_fixedDegree R _))] at hx hy
    refine Submodule.span_induction₂ (p := fun a b _ _ ↦
      b * a = ((-1 : ℤˣ) ^ (k * l)) • (a * b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R v u
    · simp
    · simp
    · intro x₁ x₂ y _ _ _ h₁ h₂
      rw [mul_add, add_mul, h₁, h₂, smul_add]
    · intro x y₁ y₂ _ _ _ h₁ h₂
      rw [add_mul, mul_add, h₁, h₂, smul_add]
    · intro r x y _ _ h
      rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]
    · intro r x y _ _ h
      rw [smul_mul_assoc, mul_smul_comm, h, smul_comm]
  have hcoe : (wedge R M l k y x : ExteriorAlgebra R M) =
      ((((-1 : ℤˣ) ^ (k * l)) • wedge R M k l x y : ⋀[R]^(k + l) M) : ExteriorAlgebra R M) := by
    simp [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, hmul]
  simp only [wedgePairing, LinearMap.compr₂_apply]
  rw [apply_eqRec_equiv hlk hkl (vol : ⋀[R]^(finrank R M) M →ₗ[R] R) hcoe, map_zsmul_unit]
  simp [Units.smul_def, zsmul_eq_mul]

section Basis

variable {ι : Type*} [LinearOrder ι] (b : Basis ι R M)

lemma wedge_apply_of_not_disjoint
    {I : powersetCard ι k} {J : powersetCard ι l} (h : ¬ Disjoint I.val J.val) :
    wedge R M k l (b.exteriorPower k I) (b.exteriorPower l J) = 0 := by
  ext
  simp_rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, ← ExteriorAlgebra.basis_eq_coe_basis,
    ZeroMemClass.coe_zero, ExteriorAlgebra.basis_mul_of_not_disjoint b I J h]

variable [Fintype ι]

lemma wedge_apply_of_disjoint (hkl : k + l = Fintype.card ι)
    {I : powersetCard ι k} {J : powersetCard ι l} (h : Disjoint I.val J.val) :
    wedge R M k l (b.exteriorPower k I) (b.exteriorPower l J) =
      powersetCard.sign I • b.ExteriorAlgebra (I.val ∪ J.val) := by
  simp_rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, ← ExteriorAlgebra.basis_eq_coe_basis,
    ExteriorAlgebra.basis_mul_of_disjoint b I J h, powersetCard.coe_disjUnion,
      Finset.disjUnion_eq_union, powersetCard.sign_eq_permOfDisjoint_sign hkl I J h]

variable [Nontrivial R]

/-- The wedge product of all the elements of the basis `b`, in increasing order. -/
def _root_.Module.Basis.topVector : ⋀[R]^(finrank R M) M :=
  b.exteriorPower (finrank R M) ⟨Finset.univ, by simp [finrank_eq_card_basis b]⟩

@[simp]
lemma _root_.Module.Basis.coe_topVector :
    (b.topVector : ExteriorAlgebra R M) = b.ExteriorAlgebra .univ :=
  (ExteriorAlgebra.basis_eq_coe_basis b ⟨Finset.univ, by simp [finrank_eq_card_basis b]⟩).symm

@[simp]
lemma _root_.Module.Basis.topVector_eq_exteriorPower (s : powersetCard ι (finrank R M)) :
    b.exteriorPower (finrank R M) s = b.topVector := by
  have : (s : Finset ι) = .univ := Finset.eq_univ_of_card _ <| by simp [finrank_eq_card_basis b]
  simp_rw [Module.Basis.topVector, ← this]

lemma isUnit_apply_topVector : IsUnit (vol b.topVector) := by
  have : Unique (powersetCard ι (finrank R M)) :=
    { default := ⟨Finset.univ, by simp [finrank_eq_card_basis b]⟩
      uniq s := Subtype.ext <| Finset.eq_univ_of_card _ <| by simp [finrank_eq_card_basis b] }
  obtain ⟨x, hx⟩ := vol.surjective 1
  suffices ((b.exteriorPower (finrank R M)).repr x default) * vol b.topVector = 1 from
    IsUnit.of_mul_eq_one_right _ this
  suffices (b.exteriorPower (finrank R M)).repr x default • b.topVector = x by
    rw [← smul_eq_mul, ← map_smul, ← hx, this]
  simpa using (b.exteriorPower _).sum_repr x

lemma wedgePairing_basis_exteriorPower (I : powersetCard ι k) (J : powersetCard ι l) :
    wedgePairing vol hkl (b.exteriorPower k I) (b.exteriorPower l J) =
      powersetCard.sign I • vol b.topVector • if Disjoint I.val J.val then 1 else 0 := by
  have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
  by_cases hdisjoint : Disjoint I.val J.val
  · have hIJ : (I : Finset ι) ∪ (J : Finset ι) = Finset.univ :=
      Finset.eq_univ_of_card _ <| by simp [hdisjoint, hkl']
    have : (wedge R M k l (b.exteriorPower k I) (b.exteriorPower l J) : ExteriorAlgebra R M) =
        (powersetCard.sign I • b.topVector : ⋀[R]^(finrank R M) M) := by
      rw [wedge_apply_of_disjoint b hkl' hdisjoint, hIJ, SetLike.val_smul_of_tower, b.coe_topVector]
    simp_rw [wedgePairing, LinearMap.compr₂_apply, apply_eqRec hkl _ this, map_zsmul_unit,
      LinearEquiv.coe_toLinearMap, hdisjoint, reduceIte, smul_eq_mul, mul_one]
  · rw [wedgePairing, LinearMap.compr₂_apply, wedge_apply_of_not_disjoint b hdisjoint, map_zero]
    simp [hdisjoint]

lemma wedgePairing_eq_apply_topVector_smul :
    haveI hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
    letI bk : Basis (powersetCard ι k) R (⋀[R]^k M) := b.exteriorPower k
    letI bl : Basis (powersetCard ι k) R (Dual R (⋀[R]^l M)) :=
      (b.exteriorPower l).dualBasis.reindex (powersetCard.compl hkl') |>.groupSMul powersetCard.sign
    wedgePairing vol hkl = vol b.topVector • (bk.repr.trans bl.repr.symm) := by
  have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
  refine (b.exteriorPower k).ext fun I ↦ (b.exteriorPower l).ext fun J ↦ ?_
  simp [-Basis.coe_dualBasis, -coe_basis, Basis.groupSMul_apply, Basis.dualBasis_apply_self,
    Equiv.eq_symm_apply, eq_comm (b := I), powersetCard.disjoint_iff_eq_compl hkl',
    wedgePairing_basis_exteriorPower vol hkl b I J]

end Basis

instance instIsPerfPairWedgePairing [Module.Finite R M] [Module.Free R M] :
    (wedgePairing vol hkl).IsPerfPair := by
  nontriviality R
  suffices Bijective (wedgePairing vol hkl) from
    LinearMap.IsPerfPair.of_bijective (wedgePairing vol hkl) this
  let ι := Module.Free.ChooseBasisIndex R M
  let b : Basis ι R M := Module.Free.chooseBasis R M
  have : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [wedgePairing_eq_apply_topVector_smul vol hkl b]
  let e : Dual R (⋀[R]^l M) ≃ₗ[R] Dual R (⋀[R]^l M) :=
    .smulOfUnit (isUnit_apply_topVector vol b).unit
  exact (LinearEquiv.trans _ e).bijective

end exteriorPower
