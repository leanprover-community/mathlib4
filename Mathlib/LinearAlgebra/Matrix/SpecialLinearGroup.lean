/-
Copyright (c) 2020 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen, Wen Yang, Nicola Falciola
-/
module

public import Mathlib.Data.Fintype.Parity
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The Special Linear group $SL(n, R)$

This file defines the elements of the Special Linear group `SpecialLinearGroup n R`, consisting
of all square `R`-matrices with determinant `1` on the fintype `n` by `n`.  In addition, we define
the group structure on `SpecialLinearGroup n R` and the embedding into the general linear group
`GeneralLinearGroup R (n → R)`.

## Main definitions

* `Matrix.SpecialLinearGroup` is the type of matrices with determinant 1
* `Matrix.SpecialLinearGroup.group` gives the group structure (under multiplication)
* `Matrix.SpecialLinearGroup.toGL` is the embedding `SLₙ(R) → GLₙ(R)`

## Notation

For `m : ℕ`, we introduce the notation `SL(m,R)` for the special linear group on the fintype
`n = Fin m`, in the scope `MatrixGroups`.

## Implementation notes

The inverse operation in the `SpecialLinearGroup` is defined to be the adjugate
matrix, so that `SpecialLinearGroup n R` has a group structure for all `CommRing R`.

We define the elements of `SpecialLinearGroup` to be matrices, since we need to
compute their determinant. This is in contrast with `GeneralLinearGroup R M`,
which consists of invertible `R`-linear maps on `M`.

We provide `Matrix.SpecialLinearGroup.hasCoeToFun` for convenience, but do not state any
lemmas about it, and use `Matrix.SpecialLinearGroup.coeFn_eq_coe` to eliminate it `⇑` in favor
of a regular `↑` coercion.

## References

* https://en.wikipedia.org/wiki/Special_linear_group

## Tags

matrix group, group, matrix inverse
-/

@[expose] public section

namespace Matrix

universe u v

open LinearMap

section

variable (n : Type u) [DecidableEq n] [Fintype n] (R : Type v) [CommRing R]

/-- `SpecialLinearGroup n R` is the group of `n` by `n` `R`-matrices with determinant equal to 1.
-/
def SpecialLinearGroup :=
  { A : Matrix n n R // A.det = 1 }

end

@[inherit_doc]
scoped[MatrixGroups] notation "SL(" n ", " R ")" => Matrix.SpecialLinearGroup (Fin n) R

namespace SpecialLinearGroup

variable {n : Type u} [DecidableEq n] [Fintype n] {R : Type v} [CommRing R]

/-- If `R` and `n` have decidable equality then so does `SL(n, R)`. -/
instance [DecidableEq R] : DecidableEq (SpecialLinearGroup n R) := Subtype.instDecidableEq

instance hasCoeToMatrix : Coe (SpecialLinearGroup n R) (Matrix n n R) :=
  ⟨fun A => A.val⟩

/-- In this file, Lean often has a hard time working out the values of `n` and `R` for an expression
like `det ↑A`. Rather than writing `(A : Matrix n n R)` everywhere in this file which is annoyingly
verbose, or `A.val` which is not the simp-normal form for subtypes, we create a local notation
`↑ₘA`. This notation references the local `n` and `R` variables, so is not valid as a global
notation. -/
local notation:1024 "↑ₘ" A:1024 => ((A : SpecialLinearGroup n R) : Matrix n n R)

section CoeFnInstance

/-- This instance is here for convenience, but is literally the same as the coercion from
`hasCoeToMatrix`. -/
instance instCoeFun : CoeFun (SpecialLinearGroup n R) fun _ => n → n → R where coe A := ↑ₘA

end CoeFnInstance

theorem ext_iff (A B : SpecialLinearGroup n R) : A = B ↔ ∀ i j, A i j = B i j :=
  Subtype.ext_iff.trans Matrix.ext_iff.symm

@[ext]
theorem ext (A B : SpecialLinearGroup n R) : (∀ i j, A i j = B i j) → A = B :=
  (SpecialLinearGroup.ext_iff A B).mpr

instance subsingleton_of_subsingleton [Subsingleton n] : Subsingleton (SpecialLinearGroup n R) := by
  refine ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  ext i j
  rcases isEmpty_or_nonempty n with hn | hn; · exfalso; exact IsEmpty.false i
  rw [det_eq_elem_of_subsingleton _ i] at hA hB
  simp only [Subsingleton.elim j i, hA, hB]

instance hasInv : Inv (SpecialLinearGroup n R) :=
  ⟨fun A => ⟨adjugate A, by rw [det_adjugate, A.prop, one_pow]⟩⟩

instance hasMul : Mul (SpecialLinearGroup n R) :=
  ⟨fun A B => ⟨A * B, by rw [det_mul, A.prop, B.prop, one_mul]⟩⟩

instance hasOne : One (SpecialLinearGroup n R) :=
  ⟨⟨1, det_one⟩⟩

instance : Pow (SpecialLinearGroup n R) ℕ where
  pow x n := ⟨x ^ n, (det_pow _ _).trans <| x.prop.symm ▸ one_pow _⟩

instance : Inhabited (SpecialLinearGroup n R) :=
  ⟨1⟩

instance [Fintype R] [DecidableEq R] : Fintype (SpecialLinearGroup n R) := Subtype.fintype _
instance [Finite R] : Finite (SpecialLinearGroup n R) := Subtype.finite

/-- The transpose of a matrix in `SL(n, R)` -/
def transpose (A : SpecialLinearGroup n R) : SpecialLinearGroup n R :=
  ⟨A.val.transpose, A.val.det_transpose ▸ A.property⟩

@[inherit_doc]
scoped postfix:1024 "ᵀ" => SpecialLinearGroup.transpose

section CoeLemmas

variable (A B : SpecialLinearGroup n R)

/-- Make a `A : SpecialLinearGroup n R` from `A : Matrix n n R ` such that `det A = 1`.

Use this definition instead of `(⟨A, h⟩ : SpecialLinearGroup n R)`. -/
protected def mk (A : Matrix n n R) (h : det A = 1) : SpecialLinearGroup n R := ⟨A, h⟩

@[simp]
theorem coe_mk {A : Matrix n n R} (h : det A = 1) : SpecialLinearGroup.mk A h = A :=
  rfl

@[simp]
theorem mk_inj {A B : Matrix n n R} (hA : det A = 1) (hB : det B = 1) :
    SpecialLinearGroup.mk A hA = .mk B hB ↔ A = B :=
  Subtype.mk_eq_mk

@[simp]
theorem coe_inv : ↑ₘ(A⁻¹) = adjugate A :=
  rfl

@[simp]
theorem coe_mul : ↑ₘ(A * B) = ↑ₘA * ↑ₘB :=
  rfl

@[simp]
theorem coe_one : (1 : SpecialLinearGroup n R) = (1 : Matrix n n R) :=
  rfl

@[simp]
theorem det_coe : det ↑ₘA = 1 :=
  A.property

@[simp]
theorem mk_coe : .mk A A.det_coe = A := rfl

@[simp]
theorem coe_pow (m : ℕ) : ↑ₘ(A ^ m) = ↑ₘA ^ m :=
  rfl

@[simp]
lemma coe_transpose (A : SpecialLinearGroup n R) : ↑ₘAᵀ = (↑ₘA)ᵀ :=
  rfl

theorem det_ne_zero [Nontrivial R] (g : SpecialLinearGroup n R) : det ↑ₘg ≠ 0 := by
  rw [g.det_coe]
  simp

theorem row_ne_zero [Nontrivial R] (g : SpecialLinearGroup n R) (i : n) : g i ≠ 0 := fun h =>
  g.det_ne_zero <| det_eq_zero_of_row_eq_zero i <| by simp [h]

end CoeLemmas

instance monoid : Monoid (SpecialLinearGroup n R) :=
  Function.Injective.monoid _ Subtype.coe_injective coe_one coe_mul coe_pow

instance : Group (SpecialLinearGroup n R) :=
  { SpecialLinearGroup.monoid, SpecialLinearGroup.hasInv with
    inv_mul_cancel := fun A => by
      ext1
      simp [adjugate_mul] }

/-- A version of `Matrix.mulVecLin A` that produces linear equivalences. -/
def toLin' : SpecialLinearGroup n R →* (n → R) ≃ₗ[R] n → R where
  toFun A := Matrix.toLin'OfInv (M := ↑ₘA⁻¹) (M' := ↑ₘA)
    (by rw [← coe_mul, inv_mul_cancel, coe_one]) (by rw [← coe_mul, mul_inv_cancel, coe_one])
  map_one' := LinearEquiv.toLinearMap_injective Matrix.mulVecLin_one
  map_mul' A B := LinearEquiv.toLinearMap_injective <| Matrix.mulVecLin_mul ↑ₘA ↑ₘB

theorem toLin'_apply (A : SpecialLinearGroup n R) (v : n → R) :
    SpecialLinearGroup.toLin' A v = ↑ₘA *ᵥ v :=
  rfl

theorem toLin'_to_linearMap (A : SpecialLinearGroup n R) :
    ↑(SpecialLinearGroup.toLin' A) = (↑ₘA).mulVecLin :=
  rfl

theorem toLin'_symm_apply (A : SpecialLinearGroup n R) (v : n → R) :
    A.toLin'.symm v = ↑ₘA⁻¹ *ᵥ v :=
  rfl

theorem toLin'_symm_to_linearMap (A : SpecialLinearGroup n R) :
    ↑A.toLin'.symm = (↑ₘA⁻¹).mulVecLin :=
  rfl

theorem toLin'_injective :
    Function.Injective ↑(toLin' : SpecialLinearGroup n R →* (n → R) ≃ₗ[R] n → R) := fun _ _ h =>
  Subtype.coe_injective <| Matrix.mulVecLin_injective <|
    LinearEquiv.toLinearMap_injective.eq_iff.mpr h

variable {S T : Type*} [CommRing S] [CommRing T]

/-- A ring homomorphism from `R` to `S` induces a group homomorphism from
`SpecialLinearGroup n R` to `SpecialLinearGroup n S`. -/
@[simps!]
def map (f : R →+* S) : SpecialLinearGroup n R →* SpecialLinearGroup n S where
  toFun g := .mk (f.mapMatrix ↑ₘg)
    (by rw [← f.map_det]; simp [g.prop])
  map_one' := Subtype.ext f.mapMatrix.map_one
  map_mul' x y := Subtype.ext <| f.mapMatrix.map_mul ↑ₘx ↑ₘy

@[simp] lemma map_comp_map (f : R →+* S) (g : S →+* T) :
    (map (n := n) g).comp (map f) = map (g.comp f) := rfl

@[simp] lemma map_id : map (.id R) = .id (SpecialLinearGroup n R) := rfl

section Equiv

variable (n) (e : R ≃+* S) (g : S ≃+* T)

/-- The equivalence between `SL n R` and `SL n S` given by `f : R ≃+* S`. -/
def mapEquiv : SpecialLinearGroup n R ≃* SpecialLinearGroup n S where
  toFun := map e
  invFun := map e.symm
  left_inv A := by ext; simp
  right_inv A := by ext; simp
  map_mul' := map_mul _

@[simp] lemma coe_mapEquiv_apply (a : SpecialLinearGroup n R) :
    (mapEquiv n e a : Matrix n n S) = e.mapMatrix (a : Matrix n n R) := rfl

@[simp] lemma mapEquiv_refl : mapEquiv n (.refl R) = .refl (SpecialLinearGroup n R) := rfl

@[simp] lemma symm_mapEquiv :
    (mapEquiv n e).symm = mapEquiv n e.symm := rfl

@[simp] lemma mapEquiv_trans_mapEquiv :
    .trans (mapEquiv n e) (mapEquiv n g) = mapEquiv n (e.trans g) := rfl

@[simp] lemma toMonoidHom_mapEquiv :
    (mapEquiv n e : SpecialLinearGroup n R →* SpecialLinearGroup n S) = map e := rfl

end Equiv

section Reindex

variable (R) {m o : Type*} [DecidableEq m] [Fintype m] [DecidableEq o] [Fintype o]

/-- The equivalence between `SL m R` and `SL n R` given by an equivalence `e : m ≃ n`. -/
@[simps! apply_coe]
def reindex (e : m ≃ n) : SpecialLinearGroup m R ≃* SpecialLinearGroup n R where
  toEquiv := (Matrix.reindex e e).subtypeEquiv fun _ ↦ by rw [det_reindex_self]
  map_mul' A B := Subtype.ext (map_mul (reindexRingEquiv ..) A.val B.val)

@[simp]
theorem symm_reindex (e : m ≃ n) :
    (reindex R e).symm = reindex R e.symm :=
  rfl

@[simp]
theorem reindex_trans_reindex (e : m ≃ n) (e' : n ≃ o) :
    .trans (reindex R e) (reindex R e') = reindex R (.trans e e') :=
  rfl

@[simp]
theorem reindex_refl : reindex R (.refl n) = .refl (SpecialLinearGroup n R) :=
  rfl

theorem reindex_map (e : m ≃ n) (f : R →+* S) (A : SpecialLinearGroup m R) :
    reindex S e (map f A) = map f (reindex R e A) :=
  rfl

theorem reindex_comp_map (e : m ≃ n) (f : R →+* S) :
    (reindex S e : SpecialLinearGroup m S →* SpecialLinearGroup n S).comp (map f) =
      (map f).comp (reindex R e) :=
  rfl

theorem reindex_trans_mapEquiv (e : m ≃ n) (f : R ≃+* S) :
    (reindex R e).trans (mapEquiv n f) = (mapEquiv m f).trans (reindex S e) :=
  rfl

end Reindex

section Prod

variable (n R S)

/-- The equivalence between `SL n (R × S)` and `SL n R × SL n S`. -/
@[simps! apply symm_apply]
def prodEquiv :
    SpecialLinearGroup n (R × S) ≃* SpecialLinearGroup n R × SpecialLinearGroup n S where
  __ := (map (RingHom.fst R S)).prod (map (RingHom.snd R S))
  invFun A := ⟨(Matrix.prodRingEquiv n R S).symm ⟨A.fst, A.snd⟩, by
    rw [det_prodRingEquiv_symm, A.fst.property, A.snd.property, Prod.mk_one_one]⟩

end Prod

section Pi

variable (n) {ι : Type*} (R : ι → Type*) [Π i, CommRing (R i)]

/-- The monoid equivalence between `SL n` of a product of rings,
and the product of the `SL n` of each ring. -/
@[simps!]
def piEquiv : SpecialLinearGroup n (Π i, R i) ≃* Π i, SpecialLinearGroup n (R i) where
  toFun A i := map (Pi.evalRingHom R i) A
  invFun A := ⟨of fun a b i ↦ A i a b, funext fun i ↦
    (RingHom.map_det (Pi.evalRingHom R i) (of fun a b i ↦ A i a b)).trans (A i).det_coe⟩
  map_mul' A B := by ext; simp

end Pi

section center

open Subgroup

@[simp]
theorem center_eq_bot_of_subsingleton [Subsingleton n] :
    center (SpecialLinearGroup n R) = ⊥ :=
  eq_bot_iff.mpr fun x _ ↦ by rw [mem_bot, Subsingleton.elim x 1]

theorem scalar_eq_self_of_mem_center
    {A : SpecialLinearGroup n R} (hA : A ∈ center (SpecialLinearGroup n R)) (i : n) :
    scalar n (A i i) = A := by
  obtain ⟨r : R, hr : scalar n r = A⟩ := mem_range_scalar_of_commute_transvectionStruct fun t ↦
    Subtype.ext_iff.mp <| Subgroup.mem_center_iff.mp hA ⟨t.toMatrix, by simp⟩
  simp [← congr($hr i i), ← hr]

theorem scalar_eq_coe_self_center
    (A : center (SpecialLinearGroup n R)) (i : n) :
    scalar n ((A : Matrix n n R) i i) = A :=
  scalar_eq_self_of_mem_center A.property i

/-- The center of a special linear group of degree `n` is the subgroup of scalar matrices, for which
the scalars are the `n`-th roots of unity. -/
theorem mem_center_iff {A : SpecialLinearGroup n R} :
    A ∈ center (SpecialLinearGroup n R) ↔ ∃ (r : R), r ^ (Fintype.card n) = 1 ∧ scalar n r = A := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩; · exact ⟨by aesop, by simp [Subsingleton.elim A 1]⟩
  refine ⟨fun h ↦ ⟨A i i, ?_, ?_⟩, fun ⟨r, _, hr⟩ ↦ Subgroup.mem_center_iff.mpr fun B ↦ ?_⟩
  · have : det ((scalar n) (A i i)) = 1 := (scalar_eq_self_of_mem_center h i).symm ▸ A.property
    simpa using! this
  · exact scalar_eq_self_of_mem_center h i
  · suffices ↑ₘ(B * A) = ↑ₘ(A * B) from Subtype.val_injective this
    simpa only [coe_mul, ← hr] using! (scalar_commute (n := n) r (Commute.all r) B).symm

/-- An equivalence of groups, from the center of the special linear group to the roots of unity. -/
@[simps]
def center_equiv_rootsOfUnity' (i : n) :
    center (SpecialLinearGroup n R) ≃* rootsOfUnity (Fintype.card n) R where
  toFun A :=
    haveI : Nonempty n := ⟨i⟩
    rootsOfUnity.mkOfPowEq (↑ₘA i i) <| by
      obtain ⟨r, hr, hr'⟩ := mem_center_iff.mp A.property
      replace hr' : A.val i i = r := by simp only [← hr', scalar_apply, diagonal_apply_eq]
      simp only [hr', hr]
  invFun a := ⟨⟨a • (1 : Matrix n n R), by aesop⟩,
    Subgroup.mem_center_iff.mpr fun _ ↦ Subtype.val_injective <|
      ((coe_mul ..).trans (by simp)).trans (coe_mul ..).symm⟩
  left_inv A := by
    refine Subtype.ext <| Subtype.ext ?_
    obtain ⟨r, _, hr⟩ := mem_center_iff.mp A.property
    simpa [← hr, Submonoid.smul_def, Units.smul_def] using! smul_one_eq_diagonal r
  right_inv a := by
    obtain ⟨⟨a, _⟩, ha⟩ := a
    ext
    simp
  map_mul' A B := by
    dsimp
    ext
    simp only [rootsOfUnity.val_mkOfPowEq_coe, Subgroup.coe_mul, Units.val_mul]
    rw [← scalar_eq_coe_self_center A i, ← scalar_eq_coe_self_center B i]
    simp

open scoped Classical in
/-- An equivalence of groups, from the center of the special linear group to the roots of unity.

See also `center_equiv_rootsOfUnity'`. -/
noncomputable def center_equiv_rootsOfUnity :
    center (SpecialLinearGroup n R) ≃* rootsOfUnity (max (Fintype.card n) 1) R :=
  (isEmpty_or_nonempty n).by_cases
  (fun hn ↦ by
    rw [center_eq_bot_of_subsingleton, Fintype.card_eq_zero, max_eq_right_of_lt zero_lt_one,
      rootsOfUnity_one]
    exact MulEquiv.ofUnique)
  (fun _ ↦
    (max_eq_left (NeZero.one_le : 1 ≤ Fintype.card n)).symm ▸
      center_equiv_rootsOfUnity' (Classical.arbitrary n))

theorem eq_scalar_center_equiv_rootsOfUnity
    (A : center (SpecialLinearGroup n R)) :
    A = scalar n ((Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity A : Rˣ) : R) := by
  unfold center_equiv_rootsOfUnity Or.by_cases
  split_ifs with h
  · subsingleton
  dsimp only
  generalize_proofs _ eq
  generalize max (Fintype.card n) 1 = c at eq
  subst eq
  rw [center_equiv_rootsOfUnity'_apply, rootsOfUnity.val_mkOfPowEq_coe,
    scalar_eq_coe_self_center]

end center

section cast

/-- Coercion of SL `n` `ℤ` to SL `n` `R` for a commutative ring `R`. -/
instance : Coe (SpecialLinearGroup n ℤ) (SpecialLinearGroup n R) :=
  ⟨fun x => map (Int.castRingHom R) x⟩

theorem coe_matrix_coe (g : SpecialLinearGroup n ℤ) :
    ↑(g : SpecialLinearGroup n R) = (↑g : Matrix n n ℤ).map (Int.castRingHom R) :=
  rfl

lemma map_intCast_injective [CharZero R] :
    Function.Injective ((↑) : SpecialLinearGroup n ℤ → SpecialLinearGroup n R) := fun g h ↦ by
  simp [ext_iff]

@[simp]
lemma map_intCast_inj [CharZero R] {x y : SpecialLinearGroup n ℤ} :
    (x : SpecialLinearGroup n R) = y ↔ x = y :=
  map_intCast_injective.eq_iff

end cast

section Neg

variable [Fact (Even (Fintype.card n))]

/-- Formal operation of negation on special linear group on even cardinality `n` given by negating
each element. -/
instance instNeg : Neg (SpecialLinearGroup n R) :=
  ⟨fun g => ⟨-g, by
    simpa [(@Fact.out <| Even <| Fintype.card n).neg_one_pow, g.det_coe]
      using det_smul (↑ₘg) (-1)⟩⟩

@[simp]
theorem coe_neg (g : SpecialLinearGroup n R) : ↑(-g) = -(g : Matrix n n R) :=
  rfl

instance : HasDistribNeg (SpecialLinearGroup n R) :=
  Function.Injective.hasDistribNeg _ Subtype.coe_injective coe_neg coe_mul

@[simp]
theorem coe_int_neg (g : SpecialLinearGroup n ℤ) : ↑(-g) = (-↑g : SpecialLinearGroup n R) :=
  Subtype.ext <| (@RingHom.mapMatrix n _ _ _ _ _ _ (Int.castRingHom R)).map_neg ↑g

end Neg

section SpecialCases

open scoped MatrixGroups

theorem SL2_inv_expl_det (A : SL(2, R)) :
    det !![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0] = 1 := by
  simpa [-det_coe, det_fin_two, mul_comm] using A.property

theorem SL2_inv_expl (A : SL(2, R)) :
    A⁻¹ = .mk !![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0] (SL2_inv_expl_det A) := by
  ext
  simp [adjugate_fin_two]

protected theorem eta_fin_two (g : SL(2, R)) :
    g = .mk !![g 0 0, g 0 1; g 1 0, g 1 1] (by simp [← Matrix.eta_fin_two]) :=
  Subtype.ext (Matrix.eta_fin_two g.val)

theorem fin_two_induction (P : SL(2, R) → Prop)
    (h : ∀ (a b c d : R) (hdet : a * d - b * c = 1),
    P (.mk !![a, b; c, d] (by rwa [det_fin_two_of]))) (g : SL(2, R)) : P g := by
  rw [SpecialLinearGroup.eta_fin_two g]
  exact h _ _ _ _ ((det_fin_two _).symm.trans g.property)

theorem fin_two_exists_eq_mk_of_apply_zero_one_eq_zero {R : Type*} [Field R] (g : SL(2, R))
    (hg : g 1 0 = 0) :
    ∃ (a b : R) (h : a ≠ 0), g = .mk !![a, b; 0, a⁻¹] (by simp [h]) := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with | h a b c d h_det =>
  replace hg : c = 0 := by simpa using hg
  have had : a * d = 1 := by rwa [hg, mul_zero, sub_zero] at h_det
  refine ⟨a, b, left_ne_zero_of_mul_eq_one had, ?_⟩
  simp_rw [eq_inv_of_mul_eq_one_right had, hg]

lemma isCoprime_row (A : SL(2, R)) (i : Fin 2) : IsCoprime (A i 0) (A i 1) := by
  refine match i with
    | 0 => ⟨A 1 1, -(A 1 0), ?_⟩
    | 1 => ⟨-(A 0 1), A 0 0, ?_⟩
  all_goals
    simp_rw [det_coe A ▸ det_fin_two A.val]
    ring

lemma isCoprime_col (A : SL(2, R)) (j : Fin 2) : IsCoprime (A 0 j) (A 1 j) := by
  refine match j with
    | 0 => ⟨A 1 1, -(A 0 1), ?_⟩
    | 1 => ⟨-(A 1 0), A 0 0, ?_⟩
  all_goals
    simp_rw [det_coe A ▸ det_fin_two A.val]
    ring

end SpecialCases

end SpecialLinearGroup

end Matrix

namespace IsCoprime

open Matrix SpecialLinearGroup

open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-- Given any pair of coprime elements of `R`, there exists a matrix in `SL(2, R)` having those
entries as its left or right column. -/
lemma exists_SL2_col {a b : R} (hab : IsCoprime a b) (j : Fin 2) :
    ∃ g : SL(2, R), g 0 j = a ∧ g 1 j = b := by
  obtain ⟨u, v, h⟩ := hab
  refine match j with
    | 0 => ⟨⟨!![a, -v; b, u], ?_⟩, rfl, rfl⟩
    | 1 => ⟨⟨!![v, a; -u, b], ?_⟩, rfl, rfl⟩
  all_goals
    rw [Matrix.det_fin_two_of, ← h]
    ring

/-- Given any pair of coprime elements of `R`, there exists a matrix in `SL(2, R)` having those
entries as its top or bottom row. -/
lemma exists_SL2_row {a b : R} (hab : IsCoprime a b) (i : Fin 2) :
    ∃ g : SL(2, R), g i 0 = a ∧ g i 1 = b := by
  obtain ⟨u, v, h⟩ := hab
  refine match i with
    | 0 => ⟨⟨!![a, b; -v, u], ?_⟩, rfl, rfl⟩
    | 1 => ⟨⟨!![v, -u; a, b], ?_⟩, rfl, rfl⟩
  all_goals
    rw [Matrix.det_fin_two_of, ← h]
    ring

/-- A vector with coprime entries, right-multiplied by a matrix in `SL(2, R)`, has
coprime entries. -/
lemma vecMulSL {v : Fin 2 → R} (hab : IsCoprime (v 0) (v 1)) (A : SL(2, R)) :
    IsCoprime ((v ᵥ* A.val) 0) ((v ᵥ* A.val) 1) := by
  obtain ⟨g, hg⟩ := hab.exists_SL2_row 0
  have : v = g 0 := funext fun t ↦ by { fin_cases t <;> tauto }
  simpa only [this] using! isCoprime_row (g * A) 0

/-- A vector with coprime entries, left-multiplied by a matrix in `SL(2, R)`, has
coprime entries. -/
lemma mulVecSL {v : Fin 2 → R} (hab : IsCoprime (v 0) (v 1)) (A : SL(2, R)) :
    IsCoprime ((A.val *ᵥ v) 0) ((A.val *ᵥ v) 1) := by
  simpa only [← vecMul_transpose] using! hab.vecMulSL A.transpose

end IsCoprime

namespace Matrix

section Action

variable {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι] [Fintype ι]

instance : DistribMulAction (Matrix.SpecialLinearGroup ι F) (ι → F) where
  smul m v := m.val • v
  smul_zero _ := smul_zero (M := Matrix ι ι F) _
  smul_add _ := smul_add (M := Matrix ι ι F) _
  one_smul _ := one_smul (M := Matrix ι ι F) _
  mul_smul _ _ _ := SemigroupAction.mul_smul (α := Matrix ι ι F) _ _ _

instance : SMulCommClass (Matrix.SpecialLinearGroup ι F) F (ι → F) where
  smul_comm m k v := show m.val • k • v = k • m.val • v from smul_comm _ _ _

protected lemma SpecialLinearGroup.smul_def
    (m : Matrix.SpecialLinearGroup ι F) (v : ι → F) :
    m • v = m.val • v := rfl

end Action

section transvection

variable {ι F : Type*} [DecidableEq ι] [Fintype ι] [CommRing F]

/-- The transvection `1 + b · E_{i,j}` (the identity plus `b` in position `(i, j)`)
as an element of `SL ι F`, when `i ≠ j`. -/
def SpecialLinearGroup.transvection {i j : ι} (hij : i ≠ j) (b : F) :
    Matrix.SpecialLinearGroup ι F :=
  ⟨Matrix.transvection i j b, Matrix.det_transvection_of_ne i j hij b⟩

namespace SpecialLinearGroup

lemma transvection_coe {i j : ι} (hij : i ≠ j) (b : F) :
    (transvection hij b) = (1 : Matrix ι ι F) + single i j b := rfl

@[simp]
lemma transvection_coeff_zero {i j : ι} (hij : i ≠ j) :
    transvection hij (0 : F) = 1 := by ext; simp [transvection_coe]

/-- The transvection `transvection i j hij b` acts on `e_i = Pi.single i 1` as the identity. -/
lemma transvection_smul_single_fst {i j : ι} (hij : i ≠ j) (b : F) :
    (transvection hij b) • (Pi.single i 1 : ι → F) = Pi.single i 1 := by
  simp [SpecialLinearGroup.smul_def, -mulVec_single, transvection_coe,
    add_mulVec, single_mulVec_eq, hij]

@[deprecated transvection_smul_single_fst +typeChanged (since := "2026-06-22")]
lemma transvection_mulVec_single_self {i j : ι} (hij : i ≠ j) (b : F) :
    (transvection hij b).val *ᵥ (Pi.single i (1 : F)) = Pi.single i 1 := by
  rw [transvection_coe]
  simp [-mulVec_single, add_mulVec, single_mulVec_eq, hij]

/-- The transvection `transvection i j hij b` acts on `e_j = Pi.single j 1` by adding `b·e_i`. -/
lemma transvection_smul_single_snd {i j : ι} (hij : i ≠ j) (b : F) :
    (transvection hij b) • (Pi.single j 1 : ι → F) = Pi.single j 1 + b • Pi.single i 1 := by
  simp [SpecialLinearGroup.smul_def, transvection_coe, -mulVec_single,
    add_mulVec, single_mulVec_eq]

@[deprecated transvection_smul_single_snd +typeChanged (since := "2026-06-22")]
lemma transvection_mulVec_single_other {i j : ι} (hij : i ≠ j) (b : F) :
    (transvection hij b).val *ᵥ (Pi.single j (1 : F)) = Pi.single j 1 + b • Pi.single i 1 := by
  rw [transvection_coe]
  simp [-mulVec_single, add_mulVec, single_mulVec_eq]

/-- The transvection `transvection hij b` fixes `e_k = Pi.single k 1` whenever `k ≠ j`. -/
lemma transvection_smul_single_of_ne {i j : ι} (hij : i ≠ j) (b : F) {k : ι} (hk : k ≠ j) :
    (transvection hij b) • (Pi.single k 1 : ι → F) = Pi.single k 1 := by
  simp [SpecialLinearGroup.smul_def, -mulVec_single, transvection_coe,
    add_mulVec, single_mulVec_eq, hk.symm]

/-- Inverse of a transvection: `transvection i j hij b * transvection i j hij (-b) = 1`. -/
lemma transvection_mul_neg {i j : ι} (hij : i ≠ j) (b : F) :
    transvection hij b * transvection hij (-b) = 1 := Subtype.ext <| by
  simp [transvection_coe, mul_add, add_mul,
    single_mul_single_of_ne _ _ _ _ hij.symm, ← single_neg]

lemma transvection_inv {i j : ι} (hij : i ≠ j) (b : F) :
    (transvection hij b)⁻¹ = transvection hij (-b) :=
  inv_eq_of_mul_eq_one_left (by rw [← transvection_mul_neg hij (-b), neg_neg])

lemma transvection_add {i j : ι} (hij : i ≠ j) (b₁ b₂ : F) :
    transvection hij (b₁ + b₂) = transvection hij b₁ * transvection hij b₂ :=
  Subtype.ext <| by simp [transvection_coe, mul_add, add_mul,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_add, add_assoc]

lemma transvection_mem_center_iff {i j : ι} (hij : i ≠ j) (b : F) :
    transvection hij b ∈ Subgroup.center (SpecialLinearGroup ι F) ↔ b = 0 := by
  refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨r, _, hr⟩ := mem_center_iff.1 h
    simpa [transvection_coe, hij] using congr($hr i j).symm
  · simp only [hb, mem_center_iff, scalar_apply, transvection_coe, single_zero,
      add_zero, diagonal_eq_one]
    exact ⟨1, one_pow _, rfl⟩

open scoped commutatorElement in
lemma commutator_transvection_transvection {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (a b : F) : ⁅transvection hik a, transvection hkj b⁆ = transvection hij (a * b) := by
  rw [commutatorElement_def, transvection_inv, transvection_inv]
  refine Subtype.ext ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, transvection_coe, mul_add, add_mul, one_mul,
    mul_one, ← single_neg, mul_neg, neg_mul, add_zero, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hik.symm,
    single_mul_single_of_ne _ _ _ _ hkj.symm]
  abel

end SpecialLinearGroup

namespace TransvectionStruct

/-- Any transvection structure can be converted to a special linear matrix. -/
def toSpecialLinearGroup (t : TransvectionStruct ι F) :
    SpecialLinearGroup ι F :=
  SpecialLinearGroup.transvection t.hij t.c

lemma toSpecialLinearGroup_def (t : TransvectionStruct ι F) :
    t.toSpecialLinearGroup = SpecialLinearGroup.transvection t.hij t.c := rfl

@[simp]
lemma toSpecialLinearGroup_coe (t : TransvectionStruct ι F) :
    (t.toSpecialLinearGroup : Matrix ι ι F) = t.toMatrix := rfl

@[simp]
lemma toSpecialLinearGroup_mk {i j : ι} (hij : i ≠ j) (c : F) :
    (TransvectionStruct.mk i j hij c).toSpecialLinearGroup =
      SpecialLinearGroup.transvection hij c := rfl

end TransvectionStruct

end transvection

section SL2

variable {F : Type*} [Field F]

open scoped MatrixGroups

namespace SpecialLinearGroup

/-- An element in SLₙ(F) induced by a diagonal matrix `1` on any other entries and `a`, `a⁻¹` on
  positions `i` and `j` respectively where `i ≠ j`. -/
noncomputable def diag2n {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) (a : F)
    (ha : a ≠ 0) : SpecialLinearGroup ι F :=
  .mk (diagonal (fun k ↦ if k = i then a else if k = j then a⁻¹ else 1)) (by
    simp [Finset.prod_ite, hij.symm, Finset.card_eq_one (s := {x : ι | x = i}).2 ⟨i, by grind⟩,
      mul_inv_cancel₀ ha])

lemma diag2n_coe {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) (a : F)
    (ha : a ≠ 0) : ↑(diag2n hij a ha) = diagonal (fun k ↦
      if k = i then a else if k = j then a⁻¹ else 1) := rfl

/-- An element in SL₂(F) induced by a diagonal matrix with `a`, `a⁻¹` on
  positions `0` and `1` respectively. -/
noncomputable abbrev diag2 (a : F) (ha : a ≠ 0) : SL(2, F) :=
  diag2n zero_ne_one a ha

lemma diag2_def {a : F} (ha : a ≠ 0) : diag2 a ha = diag2n zero_ne_one a ha := rfl

lemma diag2_coe (a : F) (ha : a ≠ 0) :
    (diag2 a ha).val = diagonal (fun i ↦ match i with | 0 => a|1 => a⁻¹) := by simp [diag2n_coe]

lemma diag2_coe' {a : F} (ha : a ≠ 0) :
    (diag2 a ha).val = !![a, 0; 0, a⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2n_coe]

lemma diag2_smul_single_i₁ {a : F} (ha : a ≠ 0) :
    diag2 a ha • (Pi.single 0 1 : Fin 2 → F) = a • Pi.single 0 (1 : F) := by
  ext k; fin_cases k <;> simp [Matrix.SpecialLinearGroup.smul_def, diag2_coe]

lemma diag2_smul_single_i₂ {a : F} (ha : a ≠ 0) :
    diag2 a ha • (Pi.single 1 1 : Fin 2 → F) = a⁻¹ • Pi.single 1 (1 : F) := by
  ext k; fin_cases k <;> simp [Matrix.SpecialLinearGroup.smul_def, diag2_coe]

lemma diag2_mul_inv (a : F) (ha : a ≠ 0) :
    diag2 a ha * diag2 a⁻¹ (inv_ne_zero ha) = 1 := Subtype.ext <| by
  simp [diag2_coe, funext_iff, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

lemma diag2_inv (a : F) (ha : a ≠ 0) :
    (diag2 a ha)⁻¹ = diag2 a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  exact diag2_mul_inv a ha

section elemDiag

/-! ### The Whitehead identity for an elementary diagonal

For distinct indices `i j : ι` and a nonzero scalar `α : F`, the elementary diagonal
`diag2n hij α` is a product of six transvections:
`diag_{ij}(α) = U(α) · L(-α⁻¹) · U(α) · U(-1) · L(1) · U(-1)`,
where `U(b) := 1 + b · E_{i,j}` and `L(b) := 1 + b · E_{j,i}`. This is the general-index
counterpart of `Matrix.diag2_decompose`. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The explicit element of `SL ι F` realising the elementary diagonal `diag2n hij α`
as a Whitehead-style product of six transvections. -/
abbrev elemDiagSL {i j : ι} (hij : i ≠ j) (α : F) : SpecialLinearGroup ι F :=
  transvection hij α
    * transvection hij.symm (-α⁻¹)
    * transvection hij α
    * transvection hij (-1)
    * transvection hij.symm 1
    * transvection hij (-1)

/-- Unfold the action of `elemDiagSL hij α` on a vector as the six-fold composition. -/
lemma elemDiagSL_smul {i j : ι} (hij : i ≠ j) (α : F) (v : ι → F) :
    elemDiagSL hij α • v =
      transvection hij α •
        (transvection hij.symm (-α⁻¹) •
          (transvection hij α •
            (transvection hij (-1 : F) •
              (transvection hij.symm (1 : F) •
                (transvection hij (-1 : F) • v))))) := by
  simp only [mul_smul]

/-- `elemDiagSL hij α` acts as multiplication by `α` on `e_i`. -/
lemma elemDiagSL_smul_single_fst {i j : ι} (hij : i ≠ j) (α : F) (hα : α ≠ 0) :
    elemDiagSL hij α • (Pi.single i 1 : ι → F) = α • Pi.single i 1 := by
  simp only [elemDiagSL_smul, transvection_smul_single_fst, transvection_smul_single_snd,
    smul_add, smul_comm (M := SpecialLinearGroup ι F) (N := F)]
  match_scalars <;> simp [inv_mul_cancel₀ hα, mul_inv_cancel₀ hα]

/-- `elemDiagSL hij α` acts as multiplication by `α⁻¹` on `e_j`. -/
lemma elemDiagSL_smul_single_snd {i j : ι} (hij : i ≠ j) (α : F) (hα : α ≠ 0) :
    elemDiagSL hij α • (Pi.single j 1 : ι → F) = α⁻¹ • Pi.single j 1 := by
  simp only [elemDiagSL_smul, transvection_smul_single_fst, transvection_smul_single_snd,
    smul_add, smul_comm (M := SpecialLinearGroup ι F) (N := F)]
  match_scalars <;> simp [inv_mul_cancel₀ hα, mul_inv_cancel₀ hα]

/-- `elemDiagSL hij α` fixes `e_k` whenever `k ∉ {i, j}`. -/
lemma elemDiagSL_smul_single_of_ne {i j : ι} (hij : i ≠ j) (α : F) {k : ι} (hki : k ≠ i)
    (hkj : k ≠ j) : elemDiagSL hij α • (Pi.single k 1 : ι → F) = Pi.single k 1 := by
  simp only [elemDiagSL_smul, transvection_smul_single_of_ne _ _ hki,
    transvection_smul_single_of_ne _ _ hkj]

/-- The Whitehead decomposition: the elementary diagonal `diag2n` is the product of the six
transvections `elemDiagSL`. -/
lemma diag2n_eq_elemDiagSL {i j : ι} (hij : i ≠ j) (α : F) (hα : α ≠ 0) :
    diag2n hij α hα = elemDiagSL hij α := by
  refine Subtype.ext (ext_of_mulVec_single fun k ↦ ?_)
  rw [diag2n_coe, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul',
    ← smul_eq_mulVec, ← SpecialLinearGroup.smul_def]
  rcases eq_or_ne k i with rfl | hki
  · rw [elemDiagSL_smul_single_fst hij α hα, ite_eq_left rfl]
  rcases eq_or_ne k j with rfl | hkj
  · rw [elemDiagSL_smul_single_snd hij α hα, ite_eq_right hij.symm, ite_eq_left rfl]
  · rw [elemDiagSL_smul_single_of_ne hij α hki hkj, ite_eq_right hki, ite_eq_right hkj, one_smul]

end elemDiag

section induction

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- the coercion to `Matrix ι ι R` as a monoid homomorphism -/
def coeMonoidHom : SpecialLinearGroup ι R →* Matrix ι ι R where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coeMonoidHom_apply (g : SpecialLinearGroup ι R) : coeMonoidHom g = (g : Matrix ι ι R) := rfl

lemma coeMonoidHom_injective : Function.Injective (coeMonoidHom : SpecialLinearGroup ι R → _) :=
  Subtype.val_injective

private lemma diag_decompose (i₀ : ι) (D : ι → F) (hD : det (diagonal D) = 1) :
    Finset.prod {i | i ≠ i₀} (fun i k ↦ if k = i then D i else
      if k = i₀ then (D i)⁻¹ else 1 : ι → ι → F) = D := by
  rw [det_diagonal, show Finset.univ = insert i₀ ({i | i ≠ i₀} : Finset ι) by grind,
    Finset.prod_insert (by grind), mul_eq_one_iff_eq_inv₀ (by grind),
    ← Finset.prod_inv_distrib] at hD
  ext x
  by_cases hx : x = i₀
  · simpa [hx, hD, -Finset.prod_inv_distrib] using Finset.prod_congr rfl (by grind)
  · simp [hx]

lemma diagonal_neZero (D : ι → F) (hD : det (diagonal D) = 1) (j : ι) :
    D j ≠ 0 := fun h ↦ by
  rw [det_diagonal, show Finset.univ = insert j ({i | i ≠ j} : Finset ι) by grind,
    Finset.prod_insert (by grind), h, zero_mul] at hD
  exact zero_ne_one hD

lemma diag_commute (i₀ : ι) (D : ι → F) (hD : det (diagonal D) = 1) :
    (({i | i ≠ i₀} : Finset ι) : Set ι).Pairwise (Function.onFun Commute fun i ↦
      if hi : i ≠ i₀ then diag2n hi (D i) (diagonal_neZero D hD i) else 1) := by
  intro _ hi1 _ hi2 _
  rw [Finset.mem_coe, Finset.mem_filter_univ] at hi1 hi2
  ext
  simp [hi1, hi2, diag2n_coe, diagonal_mul_diagonal, mul_comm,
    -diagonal_mul, -mul_diagonal]

lemma diag_eq_diag2n_prod (i₀ : ι) (D : ι → F) (hD : det (diagonal D) = 1) :
    .mk (diagonal D) hD = Finset.noncommProd {i : ι | i ≠ i₀} (fun i ↦ if hi : i ≠ i₀ then
      diag2n hi (D i) (diagonal_neZero D hD i) else 1) (diag_commute i₀ D hD) := by
  set g : ι → ι → F := fun i k ↦ if k = i then D i else if k = i₀ then (D i)⁻¹ else 1 with hg_def
  apply coeMonoidHom_injective
  rw [Finset.map_noncommProd]
  simp only [coeMonoidHom_apply, coe_mk, ne_eq, apply_dite]
  rw [Finset.noncommProd_congr (s₂ := {i | i ≠ i₀}) rfl (fun i hi ↦
      (dite_eq_left (Finset.mem_filter.1 hi).2 : _ = (diag2n (Finset.mem_filter.1 hi).2 _ _).val))]
  convert_to! _ = Finset.noncommProd {i | i ≠ i₀} (fun x ↦ diagonal (g x)) _
  simp_rw [← diagonalRingHom_apply]
  rw [← Finset.map_noncommProd _ _ (fun _ _ _ _ _ ↦ Commute.all _ _), Finset.noncommProd_eq_prod,
    diag_decompose i₀ D hD]

/-- The `SpecialLinearGroup` analogue of
  `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`:
  every element of `SL(ι, F)` is a product of transvections,
  a diagonal matrix of determinant `1`, and transvections. -/
theorem exists_list_transvec_mul_diagonal_mul_list_transvec (M : SpecialLinearGroup ι F) :
    ∃ (L L' : List (TransvectionStruct ι F)) (D : ι → F) (hD : det (diagonal D) = 1),
      M = (L.map TransvectionStruct.toSpecialLinearGroup).prod *
        .mk (diagonal D) hD * (L'.map TransvectionStruct.toSpecialLinearGroup).prod := by
  obtain ⟨L, L', D, hM⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M.val
  refine ⟨L, L', D, by simpa [hM] using M.property, Subtype.ext <| ?_⟩
  simp_rw [coe_mul, ← coeMonoidHom_apply, map_list_prod]
  simp [Function.comp_def, hM]

theorem diagonal_transvection_induction' [Nontrivial ι] (P : SpecialLinearGroup ι F → Prop)
    (M : SpecialLinearGroup ι F)
    (hdiag : ∀ (i j : ι) (hij : i ≠ j) {c : F} (hc : c ≠ 0), P (diag2n hij c hc))
    (htransvec : ∀ (i j : ι) (hij : i ≠ j) (a : F), P (transvection hij a))
    (hmul : ∀ A B, P A → P B → P (A * B)) : P M := by
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
  have hP1 : P 1 := transvection_coeff_zero (F := F) hij₀ ▸ htransvec i₀ j₀ hij₀ 0
  have hdiagonal (D : ι → F) (hD : det (diagonal D) = 1) : P (.mk (diagonal D) hD) := by
    rw [diag_eq_diag2n_prod i₀ D hD]
    refine Finset.noncommProd_induction _ _ _ P hmul hP1 fun i hi => ?_
    simp [(Finset.mem_filter.1 hi).2, hdiag]
  have hlist (L : List (TransvectionStruct ι F)) :
      P (L.map TransvectionStruct.toSpecialLinearGroup).prod := by
    induction L with
    | nil => simpa using hP1
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons, t.toSpecialLinearGroup_def]
      exact hmul _ _ (htransvec t.i t.j t.hij t.c) ih
  obtain ⟨L, L', D, hD, hM⟩ := exists_list_transvec_mul_diagonal_mul_list_transvec M
  exact hM ▸ hmul _ _ (hmul _ _ (hlist L) (hdiagonal D hD)) (hlist L')

end induction

end SpecialLinearGroup

open Matrix.SpecialLinearGroup
open scoped commutatorElement

lemma commutator_diag2_transvection (a : F) (ha : a ≠ 0) (b c : F)
    (hc : c = b * (a ^ 2 - 1)) : ⁅diag2 a ha, SpecialLinearGroup.transvection zero_ne_one b⁆ =
    (SpecialLinearGroup.transvection zero_ne_one c : SL(2, F)) := by
  rw [commutatorElement_def, diag2_inv a ha, SpecialLinearGroup.transvection_inv zero_ne_one b]
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  <;> simp [hc, SpecialLinearGroup.transvection_coe, diag2_coe, mul_add, add_mul,
    mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, mul_comm a b, mul_assoc b a a, ← pow_two,
    mul_sub_one, ← sub_eq_add_neg]

/-- For any `c : F`, given `a ≠ 0` and `a² ≠ 1`, the transvection `transvection i₁ i₂ hij c` is
a commutator in `SL ι F`, hence lies in `commutator (SL ι F)`. -/
lemma transvection_mem_commutator₀ {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) (c : F) :
    SpecialLinearGroup.transvection zero_ne_one c ∈ commutator SL(2, F) := by
  rw [← commutator_diag2_transvection a ha (c / (a ^ 2 - 1)) c
    (div_mul_cancel₀ c (sub_ne_zero_of_ne hasq)).symm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma transvection_mem_commutator₁ {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) (c : F) :
    SpecialLinearGroup.transvection one_ne_zero c ∈ commutator SL(2, F) := by
  have (b c' : F) (hc : c' = b * (a ^ 2 - 1)) :
      ⁅diag2 a⁻¹ (inv_ne_zero ha), SpecialLinearGroup.transvection one_ne_zero b⁆ =
      (SpecialLinearGroup.transvection one_ne_zero c' : SL(2, F)) := by
    rw [commutatorElement_def, diag2_inv a⁻¹ (inv_ne_zero ha),
      SpecialLinearGroup.transvection_inv one_ne_zero b]
    refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
    simp [hc, SpecialLinearGroup.transvection_coe, diag2_coe, inv_inv, mul_add, add_mul,
      mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, mul_comm a b, mul_assoc b a a, ← pow_two,
      mul_sub_one, ← sub_eq_add_neg]
  rw [← this (c / (a ^ 2 - 1)) c (div_mul_cancel₀ c (sub_ne_zero_of_ne hasq)).symm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma transvection_mem_commutator {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) {i j : Fin 2} (h : i ≠ j)
    (c : F) : SpecialLinearGroup.transvection h c ∈ commutator SL(2, F) := by
  fin_cases i
  · obtain rfl : j = 1 := by fin_cases j <;> tauto
    exact transvection_mem_commutator₀ ha hasq c
  · obtain rfl : j = 0 := by fin_cases j <;> tauto
    exact transvection_mem_commutator₁ ha hasq c

lemma diag2_decompose (a : F) (ha : a ≠ 0) :
    diag2 a ha = SpecialLinearGroup.transvection zero_ne_one a *
      SpecialLinearGroup.transvection one_ne_zero (- a⁻¹) *
      SpecialLinearGroup.transvection zero_ne_one a *
      SpecialLinearGroup.transvection zero_ne_one (-1) *
      SpecialLinearGroup.transvection one_ne_zero 1 *
      SpecialLinearGroup.transvection zero_ne_one (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [diag2_coe', transvection_coe, mul_add, add_mul, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

theorem SL2.transvection_induction (P : SL(2, F) → Prop)
    (htransvec : ∀ (i j : Fin 2) (h : i ≠ j) c, P (SpecialLinearGroup.transvection h c))
    (hmul : ∀ A B, P A → P B → P (A * B)) (A : SL(2, F)) : P A := by
  refine diagonal_transvection_induction' P _ (fun i j hij c hc ↦ ?_) htransvec hmul
  fin_cases i
  · obtain rfl : j = 1 := by fin_cases j <;> tauto
    change P (diag2 c hc)
    rw [diag2_decompose c hc]
    refine hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ ?_ ?_) ?_) ?_) ?_) ?_
    all_goals exact htransvec _ _ _ _
  · obtain rfl : j = 0 := by fin_cases j <;> tauto
    rw [show diag2n hij c hc = diag2 c⁻¹ (inv_ne_zero hc) by
      ext; simp [diag2n_coe, diagonal_apply]; grind, diag2_decompose c⁻¹ (inv_ne_zero hc)]
    refine hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ ?_ ?_) ?_) ?_) ?_) ?_
    all_goals exact htransvec _ _ _ _

lemma SL2.commutator_eq_top {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    commutator SL(2, F) = ⊤ :=
  le_antisymm le_top (fun A _ ↦ SL2.transvection_induction _
    (fun _ _ ↦ transvection_mem_commutator ha hasq) (fun _ _ ↦ mul_mem) A)

end SL2

end Matrix

namespace ModularGroup

open scoped MatrixGroups

open Matrix Matrix.SpecialLinearGroup

/-- The matrix `S = [[0, -1], [1, 0]]` as an element of `SL(2, ℤ)`.

This element acts naturally on the Euclidean plane as a rotation about the origin by `π / 2`.

This element also acts naturally on the hyperbolic plane as rotation about `i` by `π`. It
represents the Möbius transformation `z ↦ -1/z` and is an involutive elliptic isometry. -/
def S : SL(2, ℤ) := .mk !![0, -1; 1, 0] (by simp [det_fin_two_of])

/-- The matrix `T = [[1, 1], [0, 1]]` as an element of `SL(2, ℤ)`. -/
def T : SL(2, ℤ) := .mk !![1, 1; 0, 1] (by simp [det_fin_two_of])

@[simp]
theorem coe_S : ↑S = !![0, -1; 1, 0] :=
  rfl

lemma S_inv : S⁻¹ = -S := by decide

@[simp]
theorem coe_T : ↑T = (!![1, 1; 0, 1] : Matrix _ _ ℤ) :=
  rfl

theorem coe_T_inv : ↑(T⁻¹) = !![1, -1; 0, 1] := by simp [adjugate_fin_two]

theorem coe_T_zpow (n : ℤ) : (T ^ n : SL(2, ℤ)) = !![1, n; 0, 1] := by
  induction n with
  | zero => rw [zpow_zero, coe_one, Matrix.one_fin_two]
  | succ n h =>
    simp_rw [zpow_add, zpow_one, coe_mul, h, coe_T, Matrix.mul_fin_two]
    grind only
  | pred n h =>
    simp_rw [zpow_sub, zpow_one, coe_mul, h, coe_T_inv, Matrix.mul_fin_two]
    grind only

@[simp]
theorem T_pow_mul_apply_one (n : ℤ) (g : SL(2, ℤ)) : (T ^ n * g) 1 = g 1 := by
  ext j
  simp [coe_T_zpow, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

@[simp]
theorem T_mul_apply_one (g : SL(2, ℤ)) : (T * g) 1 = g 1 :=
  T_pow_mul_apply_one 1 _

@[simp]
theorem T_inv_mul_apply_one (g : SL(2, ℤ)) : (T⁻¹ * g) 1 = g 1 := by
  simpa using T_pow_mul_apply_one (-1) g

lemma S_mul_S_eq : S * S = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma T_S_rel : S • S • S • T • S • T • S = T⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end ModularGroup
