/-
Copyright (c) 2021 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# The General Linear group $GL(n, R)$

This file defines the elements of the General Linear group `Matrix.GeneralLinearGroup n R`,
consisting of all invertible `n` by `n` `R`-matrices.

## Main definitions

* `Matrix.GeneralLinearGroup` is the type of matrices over R which are units in the matrix ring.
* `Matrix.GLPos` gives the subgroup of matrices with
  positive determinant (over a linear ordered ring).

## Tags

matrix group, group, matrix inverse
-/

@[expose] public section

namespace Matrix

universe u v

open Matrix

open LinearMap

/-- `GL n R` is the group of `n` by `n` `R`-matrices with unit determinant.
Defined as a subtype of matrices -/
abbrev GeneralLinearGroup (n : Type u) (R : Type v) [DecidableEq n] [Fintype n] [Semiring R] :
    Type _ :=
  (Matrix n n R)ˣ

@[inherit_doc] notation "GL" => GeneralLinearGroup

namespace GeneralLinearGroup

variable {n : Type u} [DecidableEq n] [Fintype n] {R : Type v}

variable (n) in
/-- Scalar matrix as an element of `GL n R`. -/
def scalar [Semiring R] : Rˣ →* GL n R :=
  Units.map (Matrix.scalar n).toMonoidHom

section CoeFnInstance

instance instCoeFun [Semiring R] : CoeFun (GL n R) fun _ => n → n → R where
  coe A := (A : Matrix n n R)

@[simp]
lemma coe_scalar [Semiring R] (u : Rˣ) : ↑(scalar n u) = Matrix.scalar n u.val := rfl

end CoeFnInstance

/-- Coordinatewise units embed in the general linear group as diagonal matrices. -/
protected def diagonal [Semiring R] : (n → Rˣ) →* GL n R :=
  (Units.map (Matrix.diagonalRingHom n R).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

@[simp]
lemma coe_diagonal_apply [Semiring R] (u : n → Rˣ) :
    (GeneralLinearGroup.diagonal u : Matrix n n R) = Matrix.diagonal fun i ↦ (u i : R) :=
  rfl

@[simp]
lemma coe_diagonal_apply_apply [Semiring R] (u : n → Rˣ) (i j : n) :
    (GeneralLinearGroup.diagonal u i j : R) = if i = j then (u i : R) else 0 := rfl

lemma diagonal_injective [Semiring R] :
    Function.Injective (GeneralLinearGroup.diagonal : (n → Rˣ) → GL n R) := by
  intro u v h
  ext i
  simpa using congr($h i i)

@[simp]
lemma diagonal_inj [Semiring R] {u v : n → Rˣ} :
    GeneralLinearGroup.diagonal u = GeneralLinearGroup.diagonal v ↔ u = v :=
  diagonal_injective.eq_iff

variable [CommRing R]

section DistribMulAction

variable {m : Type*}

instance : SMul (GL n R) (Matrix n m R) where
  smul g A := (g : Matrix n n R) * A

@[simp] lemma smul_def (g : GL n R) (A : Matrix n m R) : g • A = (g : Matrix n n R) * A := rfl

instance {m : Type*} : DistribMulAction (GL n R) (Matrix n m R) where
  smul g A := (g : Matrix n n R) * A
  mul_smul g g' A := by simp [Matrix.mul_assoc]
  one_smul A := by simp
  smul_zero g := by simp
  smul_add := by simp [Matrix.mul_add]

end DistribMulAction

lemma scalar_commute (u : Rˣ) (A : GL n R) : scalar n u * A = A * scalar n u := by
  ext : 1
  rw [Units.val_mul, Units.val_mul, coe_scalar, Matrix.scalar_comm _ (Commute.all _)]

/-- The determinant of a unit matrix is itself a unit. -/
@[simps]
def det : GL n R →* Rˣ where
  toFun A :=
    { val := (↑A : Matrix n n R).det
      inv := (↑A⁻¹ : Matrix n n R).det
      val_inv := by rw [← det_mul, A.mul_inv, det_one]
      inv_val := by rw [← det_mul, A.inv_mul, det_one] }
  map_one' := Units.ext det_one
  map_mul' _ _ := Units.ext <| det_mul _ _

lemma det_ne_zero [Nontrivial R] (g : GL n R) : g.val.det ≠ 0 :=
  g.det.ne_zero

@[simp]
theorem det_scalar (u : Rˣ) : det (scalar n u) = u ^ Fintype.card n := by
  ext
  simp

lemma det_surjective [Nonempty n] : Function.Surjective (det : GL n R → Rˣ) := fun r ↦ by
  obtain ⟨i⟩ := ‹Nonempty n›
  refine ⟨⟨diagonal fun j ↦ if j = i then r else 1, diagonal fun j ↦ if j = i then r⁻¹.val else 1,
    ?_, ?_⟩, by simp [det]⟩
  <;> simp only [diagonal_mul_diagonal, mul_ite, ite_mul, Units.mul_inv, one_mul, mul_one,
      diagonal_eq_one]
  <;> funext j <;> split_ifs <;> simp

/-- The groups `GL n R` (notation for `Matrix.GeneralLinearGroup n R`) and
`LinearMap.GeneralLinearGroup R (n → R)` are multiplicatively equivalent -/
def toLin : GL n R ≃* LinearMap.GeneralLinearGroup R (n → R) :=
  Units.mapEquiv toLinAlgEquiv'.toMulEquiv

/-- The isomorphism from `GL n R` to the general linear group of a module
associated with a basis. -/
noncomputable def toLin'
    {V : Type*} [AddCommGroup V] [Module R V] (b : Module.Basis n R V) :
    GL n R ≃* LinearMap.GeneralLinearGroup R V :=
  toLin.trans <| LinearMap.GeneralLinearGroup.congrLinearEquiv b.equivFun.symm

lemma toLin'_apply {V : Type*} [AddCommGroup V] [Module R V]
    (b : Module.Basis n R V) (M : GL n R) (v : V) :
    (toLin' b M).toLinearEquiv v = Fintype.linearCombination R ⇑b (↑M *ᵥ (b.repr v)) := by
  simp [toLin', toLin, Fintype.linearCombination_apply, MulEquiv.trans_apply]

/-- Given a matrix with invertible determinant, we get an element of `GL n R`. -/
@[simps! val]
def mk' (A : Matrix n n R) (_ : Invertible (Matrix.det A)) : GL n R :=
  unitOfDetInvertible A

/-- Given a matrix with unit determinant, we get an element of `GL n R`. -/
@[simps! val]
noncomputable def mk'' (A : Matrix n n R) (h : IsUnit (Matrix.det A)) : GL n R :=
  nonsingInvUnit A h

/-- Given a matrix with non-zero determinant over a field, we get an element of `GL n K`. -/
@[simps! val]
def mkOfDetNeZero {K : Type*} [Field K] (A : Matrix n n K) (h : Matrix.det A ≠ 0) : GL n K :=
  mk' A (invertibleOfNonzero h)

theorem ext_iff (A B : GL n R) : A = B ↔ ∀ i j, (A : Matrix n n R) i j = (B : Matrix n n R) i j :=
  Units.ext_iff.trans Matrix.ext_iff.symm

/-- Not marked `@[ext]` as the `ext` tactic already solves this. -/
theorem ext ⦃A B : GL n R⦄ (h : ∀ i j, (A : Matrix n n R) i j = (B : Matrix n n R) i j) : A = B :=
  Units.ext <| Matrix.ext h

section CoeLemmas

variable (A B : GL n R)

theorem coe_mul : ↑(A * B) = (↑A : Matrix n n R) * (↑B : Matrix n n R) :=
  rfl

theorem coe_one : ↑(1 : GL n R) = (1 : Matrix n n R) :=
  rfl

theorem coe_inv : ↑A⁻¹ = (↑A : Matrix n n R)⁻¹ :=
  letI := A.invertible
  invOf_eq_nonsing_inv (↑A : Matrix n n R)

@[simp]
theorem coe_toLin : (toLin A : (n → R) →ₗ[R] n → R) = Matrix.mulVecLin A :=
  rfl

theorem toLin_apply (v : n → R) : (toLin A : _ → n → R) v = Matrix.mulVecLin A v :=
  rfl

end CoeLemmas

variable {S T : Type*} [CommRing S] [CommRing T]

/-- A ring homomorphism ``f : R →+* S`` induces a homomorphism ``GLₙ(f) : GLₙ(R) →* GLₙ(S)``. -/
@[simps! apply_val]
def map (f : R →+* S) : GL n R →* GL n S := Units.map (RingHom.mapMatrix f).toMonoidHom

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (GL n R) :=
  rfl

@[simp]
protected lemma map_apply (f : R →+* S) (i j : n) (g : GL n R) : map f g i j = f (g i j) := by
  rfl

@[simp]
theorem map_comp (f : T →+* R) (g : R →+* S) :
    map (g.comp f) = (map g).comp (map (n := n) f) :=
  rfl

@[simp]
theorem map_comp_apply (f : T →+* R) (g : R →+* S) (x : GL n T) :
    (map g).comp (map f) x = map g (map f x) :=
  rfl

section Equiv

variable (n) (f : R ≃+* S) (g : S ≃+* T)

/-- The equivalence between `GL n R` and `GL n S` given by `f : R ≃+* S`. -/
def mapEquiv : GL n R ≃* GL n S :=
  Units.mapEquiv f.mapMatrix.toMulEquiv

@[simp] lemma coe_mapEquiv_apply (a : GL n R) :
    (mapEquiv n f a : Matrix n n S) = f.mapMatrix (a : Matrix n n R) := rfl

@[simp] lemma mapEquiv_refl : mapEquiv n (.refl R) = .refl (GL n R) := rfl

@[simp] lemma symm_mapEquiv :
    (mapEquiv n f).symm = mapEquiv n f.symm := rfl

@[simp] lemma mapEquiv_trans_mapEquiv :
    .trans (mapEquiv n f) (mapEquiv n g) = mapEquiv n (f.trans g) := rfl

@[simp] lemma toMonoidHom_mapEquiv :
    (mapEquiv n f : GL n R →* GL n S) = map (f : R →+* S) := rfl

end Equiv

section Transpose

variable (n)

/-- The equivalence between `GL n R` and `(GL n R)ᵐᵒᵖ`. -/
def transposeMulEquiv : GL n R ≃* (GL n R)ᵐᵒᵖ :=
  (Units.mapEquiv (Matrix.transposeRingEquiv n R).toMulEquiv).trans Units.opEquiv

@[simp] lemma coe_unop_transposeMulEquiv (a : GL n R) :
    ((transposeMulEquiv n a).unop : Matrix n n R) = aᵀ := rfl

open MulOpposite in
@[simp] lemma transposeMulEquiv_symm_apply_op (a : GL n R) :
    (transposeMulEquiv n).symm (op a) = (transposeMulEquiv n a).unop := rfl

end Transpose

section ULift

universe w

variable (n) (R)

/-- The equivalence between `GL n (ULift R)` and `GL n R`. -/
def uliftMulEquiv : GL n (ULift.{w} R) ≃* GL n R :=
  mapEquiv n ULift.ringEquiv

@[simp] lemma uliftMulEquiv_apply (a : GL n (ULift.{w} R)) :
    uliftMulEquiv n R a = a.map ULift.ringEquiv.toRingHom := rfl

@[simp] lemma uliftMulEquiv_symm (a : GL n R) :
    (uliftMulEquiv n R).symm a  =
      a.map ULift.ringEquiv.symm.toRingHom := rfl

end ULift

section Reindex

variable (R) {m o : Type*} [DecidableEq m] [Fintype m] [DecidableEq o] [Fintype o]

/-- The equivalence between `GL m R` and `GL n R` given by an equivalence `e : m ≃ n`. -/
@[simps! apply]
def reindex (e : m ≃ n) : GL m R ≃* GL n R := Units.mapEquiv (Matrix.reindexRingEquiv R e)

@[simp]
theorem symm_reindex (e : m ≃ n) :
    (reindex R e).symm = reindex R e.symm :=
  rfl

@[simp]
theorem reindex_trans_reindex (e : m ≃ n) (e' : n ≃ o) :
    .trans (reindex R e) (reindex R e') = reindex R (.trans e e') :=
  rfl

@[simp]
theorem reindex_refl : reindex R (.refl n) = .refl (GL n R) := rfl

theorem reindex_map (e : m ≃ n) (f : R →+* S) (a : GL m R) :
    reindex S e (map f a) = map f (reindex R e a) :=
  rfl

theorem reindex_comp_map (e : m ≃ n) (f : R →+* S) :
    (reindex S e : GL m S →* GL n S).comp (map f) = (map f).comp (reindex R e) :=
  rfl

theorem reindex_trans_mapEquiv (e : m ≃ n) (f : R ≃+* S) :
    (reindex R e).trans (mapEquiv n f) = (mapEquiv m f).trans (reindex S e) :=
  rfl

end Reindex

section Prod

variable (n R S)

/-- The equivalence between `GL n (R × S)` and `GL n R × GL n S`. -/
@[simps! apply_fst_val apply_snd_val]
def prodEquiv : GL n (R × S) ≃* GL n R × GL n S :=
    (Units.mapEquiv (Matrix.prodRingEquiv n R S)).trans MulEquiv.prodUnits

@[simp]
lemma val_prodEquiv_symm_apply (g : GL n R × GL n S) :
    ((prodEquiv n R S).symm g : Matrix n n (R × S)) =
      (prodRingEquiv n R S).symm (g.fst, g.snd) := rfl

lemma prodEquiv_apply (g : GL n (R × S)) :
    prodEquiv n R S g = (map (RingHom.fst R S) g, map (RingHom.snd R S) g) := rfl

end Prod

section Pi

variable {ι : Type*} (R : ι → Type*)

/-- The monoid equivalence between `GL n` of a product of rings,
and the product of the `GL n` of each ring. -/
@[simps! apply symm_apply]
def piEquiv [Π i, CommRing (R i)] : GL n (Π i, R i) ≃* Π i, GL n (R i) :=
  (Units.mapEquiv piRingEquiv.toMulEquiv).trans MulEquiv.piUnits

end Pi

variable (f : R →+* S)

@[simp]
protected lemma map_one : map f (1 : GL n R) = 1 := by
  simp only [map_one]

protected lemma map_mul (g h : GL n R) : map f (g * h) = map f g * map f h := by
  simp only [map_mul]

protected lemma map_inv (g : GL n R) : map f g⁻¹ = (map f g)⁻¹ := by
  simp only [map_inv]

protected lemma map_det (g : GL n R) : Matrix.GeneralLinearGroup.det (map f g) =
    Units.map f (Matrix.GeneralLinearGroup.det g) := by
  ext
  simp only [map,
    Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map, MonoidHom.coe_ofClass]
  exact Eq.symm (RingHom.map_det f g.val)

lemma map_mul_map_inv (g : GL n R) : map f g * map f g⁻¹ = 1 := by
  simp only [map_inv, mul_inv_cancel]

lemma map_inv_mul_map (g : GL n R) : map f g⁻¹ * map f g = 1 := by
  simp only [map_inv, inv_mul_cancel]

@[simp]
lemma coe_map_mul_map_inv (g : GL n R) : g.val.map f * g.val⁻¹.map f = 1 := by
  rw [← Matrix.map_mul]
  simp only [isUnits_det_units, mul_nonsing_inv, map_zero, map_one, Matrix.map_one]

@[simp]
lemma coe_map_inv_mul_map (g : GL n R) : g.val⁻¹.map f * g.val.map f = 1 := by
  rw [← Matrix.map_mul]
  simp only [isUnits_det_units, nonsing_inv_mul, map_zero, map_one, Matrix.map_one]

lemma map_scalar (u : Rˣ) : map f (scalar n u) = scalar n (Units.map f u) := by
  ext
  simp [Matrix.diagonal_apply]
  split <;> simp

section IsLocalHom

variable (f : R →+* S) [IsLocalHom f]

theorem map_surjective (hf : Function.Surjective f) :
    Function.Surjective (GeneralLinearGroup.map f : GL n R → GL n S) :=
  IsLocalRing.surjective_units_map_of_local_ringHom _ hf.comp_left.comp_left inferInstance

/-- For a local ring hom `f : R →+* S`, the kernel of `GL n R →* GL n S` is in bijection with the
matrices with entries in `RingHom.ker f`, via `g ↦ g - 1`. -/
@[simps]
noncomputable def kerMapEquivMatrixKer :
    (map (n := n) f).ker ≃ Matrix n n (RingHom.ker f) where
  toFun g := .of fun i j ↦ ⟨(g.1 - 1 : Matrix n n R) i j, by
   simpa [RingHom.mem_ker, sub_eq_zero, Matrix.one_apply]
      using Matrix.ext_iff.mpr (Units.ext_iff.mp (MonoidHom.mem_ker.mp g.2)) i j⟩
  invFun A :=
    have hA : (1 + A.map (↑) : Matrix n n R).map f = 1 := by
      ext i j; simp [Matrix.one_apply, apply_ite f, RingHom.mem_ker.mp (A i j).2]
    ⟨mk'' _ <| (isUnit_map_iff f _).mp <| by simp [RingHom.map_det, hA], Units.ext hA⟩
  left_inv g := by ext; simp
  right_inv A := by ext; simp

end IsLocalHom

section kronecker
variable {R m : Type*} [CommSemiring R] [Fintype m] [DecidableEq m]

open scoped Kronecker

/-- The invertible kronecker matrix of invertible matrices. -/
protected def kronecker (x : GL n R) (y : GL m R) : GL (n × m) R where
  val := x ⊗ₖ y
  inv := ↑x⁻¹ ⊗ₖ ↑y⁻¹
  val_inv := by simp only [← mul_kronecker_mul, Units.mul_inv, one_kronecker_one]
  inv_val := by simp only [← mul_kronecker_mul, Units.inv_mul, one_kronecker_one]

theorem _root_.Matrix.IsUnit.kronecker {x : Matrix n n R} {y : Matrix m m R}
    (hx : IsUnit x) (hy : IsUnit y) : IsUnit (x ⊗ₖ y) :=
  GeneralLinearGroup.kronecker hx.unit hy.unit |>.isUnit

end kronecker

end GeneralLinearGroup

namespace SpecialLinearGroup

variable {n : Type u} [DecidableEq n] [Fintype n] {R : Type v} [CommRing R]
  {S : Type*} [CommRing S] [Algebra R S]

/-- `toGL` is the map from the special linear group to the general linear group. -/
def toGL : Matrix.SpecialLinearGroup n R →* Matrix.GeneralLinearGroup n R where
  toFun A := ⟨↑A, ↑A⁻¹, congr_arg (·.val) (mul_inv_cancel A), congr_arg (·.val) (inv_mul_cancel A)⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

instance hasCoeToGeneralLinearGroup : Coe (SpecialLinearGroup n R) (GL n R) :=
  ⟨toGL⟩

lemma toGL_injective :
    Function.Injective (toGL : SpecialLinearGroup n R → GL n R) := fun g g' ↦ by
  simpa [toGL] using! fun h _ ↦ Subtype.ext h

@[simp]
lemma toGL_inj (g g' : SpecialLinearGroup n R) :
    (g : GeneralLinearGroup n R) = g' ↔ g = g' :=
  toGL_injective.eq_iff

@[simp]
theorem coeToGL_det (g : SpecialLinearGroup n R) :
    Matrix.GeneralLinearGroup.det (g : GL n R) = 1 :=
  Units.ext g.prop

@[simp]
lemma coe_GL_coe_matrix (g : SpecialLinearGroup n R) : ((toGL g) : Matrix n n R) = g := rfl

lemma range_toGL_eq_ker_det :
    (toGL : SpecialLinearGroup n R →* GL n R).range = GeneralLinearGroup.det.ker := by
  ext A
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  refine ⟨fun ⟨g, hg⟩ ↦ by simp [← hg], fun hA ↦ ⟨⟨A, ?_⟩, by ext; rfl⟩⟩
  rw [← GeneralLinearGroup.val_det_apply, hA, Units.val_one]

/-- `Matrix.SpecialLinearGroup` is isomorphic to `GeneralLinearGroup.det.ker`. -/
@[simps]
def toGLKerEquiv : SpecialLinearGroup n R ≃* (GeneralLinearGroup.det : GL n R →* Rˣ).ker where
  toFun g := ⟨toGL g, coeToGL_det g⟩
  invFun A := ⟨A.val.val, by simpa using congrArg Units.val A.property⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

variable (S) in
/-- `mapGL` is the map from the special linear group over `R` to the general linear group over
`S`, where `S` is an `R`-algebra. -/
def mapGL : Matrix.SpecialLinearGroup n R →* Matrix.GeneralLinearGroup n S :=
  toGL.comp (map (algebraMap R S))

@[simp]
lemma mapGL_inj [FaithfulSMul R S] (g g' : SpecialLinearGroup n R) :
    mapGL S g = mapGL S g' ↔ g = g' := by
  simp [mapGL, ext_iff]

lemma mapGL_injective [FaithfulSMul R S] :
    Function.Injective (mapGL (R := R) (n := n) S) :=
  fun a b ↦ by simp

@[simp]
lemma mapGL_coe_matrix (g : SpecialLinearGroup n R) :
    ((mapGL S g) : Matrix n n S) = g.map (algebraMap R S) :=
  rfl

@[simp]
lemma map_mapGL {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (g : SpecialLinearGroup n R) :
    (mapGL S g).map (algebraMap S T) = mapGL T g := by
  ext
  simp [IsScalarTower.algebraMap_apply R S T]

@[simp]
lemma det_mapGL (g : SpecialLinearGroup n R) : (mapGL S g).det = 1 := by
  simp [mapGL]

end SpecialLinearGroup

section

variable {n : Type u} {R : Type v} [DecidableEq n] [Fintype n]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

section

variable (n R)

/-- This is the subgroup of `nxn` matrices with entries over a
linear ordered ring and positive determinant. -/
def GLPos : Subgroup (GL n R) :=
  (Units.posSubgroup R).comap GeneralLinearGroup.det

@[inherit_doc] scoped[MatrixGroups] notation "GL(" n ", " R ")" "⁺" => GLPos (Fin n) R

end

@[simp]
theorem mem_glpos (A : GL n R) : A ∈ GLPos n R ↔ 0 < (Matrix.GeneralLinearGroup.det A : R) :=
  Iff.rfl

theorem GLPos.det_ne_zero (A : GLPos n R) : ((A : GL n R) : Matrix n n R).det ≠ 0 :=
  ne_of_gt A.prop

end

section Neg

variable {n : Type u} {R : Type v} [DecidableEq n] [Fintype n]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fact (Even (Fintype.card n))]

/-- Formal operation of negation on general linear group on even cardinality `n` given by negating
each element. -/
instance : Neg (GLPos n R) :=
  ⟨fun g =>
    ⟨-g, by
      rw [mem_glpos, GeneralLinearGroup.val_det_apply, Units.val_neg, det_neg,
        (Fact.out (p := Even <| Fintype.card n)).neg_one_pow, one_mul]
      exact g.prop⟩⟩

@[simp]
theorem GLPos.coe_neg_GL (g : GLPos n R) : ↑(-g) = -(g : GL n R) :=
  rfl

theorem GLPos.coe_neg (g : GLPos n R) : (↑(-g) : GL n R) = -((g : GL n R) : Matrix n n R) :=
  rfl

theorem GLPos.coe_neg_apply (g : GLPos n R) (i j : n) :
    ((↑(-g) : GL n R) : Matrix n n R) i j = -((g : GL n R) : Matrix n n R) i j :=
  rfl

instance : HasDistribNeg (GLPos n R) :=
  Subtype.coe_injective.hasDistribNeg _ GLPos.coe_neg_GL (GLPos n R).coe_mul

end Neg

namespace SpecialLinearGroup

variable {n : Type u} [DecidableEq n] [Fintype n]
  {R : Type v} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `Matrix.SpecialLinearGroup n R` embeds into `GL_pos n R` -/
def toGLPos : SpecialLinearGroup n R →* GLPos n R where
  toFun A := ⟨(A : GL n R), show 0 < (↑A : Matrix n n R).det from A.prop.symm ▸ zero_lt_one⟩
  map_one' := Subtype.ext <| Units.ext rfl
  map_mul' _ _ := Subtype.ext <| Units.ext rfl

instance : Coe (SpecialLinearGroup n R) (GLPos n R) :=
  ⟨toGLPos⟩

theorem toGLPos_injective : Function.Injective (toGLPos : SpecialLinearGroup n R → GLPos n R) :=
  -- Porting note: had to rewrite this to hint the correct types to Lean
  -- (It can't find the coercion GLPos n R → Matrix n n R)
  Function.Injective.of_comp
    (f := fun (A : GLPos n R) ↦ ((A : GL n R) : Matrix n n R))
    Subtype.coe_injective

/-- Coercing a `Matrix.SpecialLinearGroup` via `GL_pos` and `GL` is the same as coercing straight to
a matrix. -/
@[simp]
theorem coe_GLPos_coe_GL_coe_matrix (g : SpecialLinearGroup n R) :
    (↑(↑(↑g : GLPos n R) : GL n R) : Matrix n n R) = ↑g :=
  rfl

@[simp]
theorem coe_to_GLPos_to_GL_det (g : SpecialLinearGroup n R) :
    Matrix.GeneralLinearGroup.det ((g : GLPos n R) : GL n R) = 1 :=
  Units.ext g.prop

variable [Fact (Even (Fintype.card n))]

@[norm_cast]
theorem coe_GLPos_neg (g : SpecialLinearGroup n R) : ↑(-g) = -(↑g : GLPos n R) :=
  Subtype.ext <| Units.ext rfl

end SpecialLinearGroup

end Matrix
