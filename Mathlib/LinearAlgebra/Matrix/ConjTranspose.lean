/-
Copyright (c) 2018 Ellen Arlt. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ellen Arlt, Blair Shi, Sean Leather, Mario Carneiro, Johan Commelin, Lu-Ming Zhang
-/
module

public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Data.Matrix.Basis

/-!
# Matrices over star rings.

## Notation

The scope `Matrix` gives the following notation:

* `ᴴ` for `Matrix.conjTranspose`
-/

@[expose] public section

universe u u' v w

variable {l m n o : Type*}
variable {R : Type*} {α : Type v} {β : Type w}

namespace Matrix

/-- The conjugate transpose of a matrix defined in term of `star`.

This is available in bundled forms as:

* `Matrix.conjTransposeAddEquiv`
* `Matrix.conjTransposeLinearEquiv`
* `Matrix.conjTransposeRingEquiv`
* `Matrix.conjTransposeAlgEquiv`
-/
def conjTranspose [Star α] (M : Matrix m n α) : Matrix n m α :=
  M.transpose.map star

@[inherit_doc]
scoped postfix:1024 "ᴴ" => Matrix.conjTranspose

@[simp]
lemma conjTranspose_single [DecidableEq n] [DecidableEq m] [AddMonoid α]
    [Star α] [StarAddMonoid α] (i : m) (j : n) (a : α) : (single i j a)ᴴ = single j i (star a) := by
  change (single i j a).transpose.map starAddEquiv = single j i (star a)
  simp

section Diagonal

variable [DecidableEq n]

@[simp]
theorem diagonal_conjTranspose [AddMonoid α] [Star α] [StarAddMonoid α] (v : n → α) :
    (diagonal v)ᴴ = diagonal (star v) := by
  rw [conjTranspose, diagonal_transpose, diagonal_map (star_zero _)]
  rfl

theorem map_diagonal_star [AddMonoid α] [Star α] [StarAddMonoid α] (x : n → α) :
    (diagonal x).map star = diagonal (star x) := diagonal_map (star_zero _)

end Diagonal

section Diag

@[simp]
theorem diag_conjTranspose [Star α] (A : Matrix n n α) :
    diag Aᴴ = star (diag A) :=
  rfl

@[simp] theorem diag_map_star [Star α] (A : Matrix n n α) : diag (A.map star) = star (diag A) := rfl

end Diag

section DotProduct

variable [Fintype m] [Fintype n]

section StarRing

variable [NonUnitalSemiring α] [Star α] [StarRing α] (v w : m → α)

theorem star_dotProduct_star : star v ⬝ᵥ star w = star (w ⬝ᵥ v) := by simp [dotProduct]

theorem star_dotProduct : star v ⬝ᵥ w = star (star w ⬝ᵥ v) := by simp [dotProduct]

theorem dotProduct_star : v ⬝ᵥ star w = star (w ⬝ᵥ star v) := by simp [dotProduct]

end StarRing

end DotProduct

section NonUnitalSemiring

variable [NonUnitalSemiring α]

theorem star_mulVec [Fintype n] [Star α] [StarRing α] (M : Matrix m n α) (v : n → α) :
    star (M *ᵥ v) = star v ᵥ* Mᴴ :=
  funext fun _ => (star_dotProduct_star _ _).symm

theorem star_vecMul [Fintype m] [Star α] [StarRing α] (M : Matrix m n α) (v : m → α) :
    star (v ᵥ* M) = Mᴴ *ᵥ star v :=
  funext fun _ => (star_dotProduct_star _ _).symm

theorem mulVec_conjTranspose [Fintype m] [Star α] [StarRing α] (A : Matrix m n α) (x : m → α) :
    Aᴴ *ᵥ x = star (star x ᵥ* A) :=
  funext fun _ => star_dotProduct _ _

theorem vecMul_conjTranspose [Fintype n] [Star α] [StarRing α] (A : Matrix m n α) (x : n → α) :
    x ᵥ* Aᴴ = star (A *ᵥ star x) :=
  funext fun _ => dotProduct_star _ _

end NonUnitalSemiring

@[simp]
theorem conjTranspose_vecMulVec [Mul α] [Star α] [StarMul α] (w : m → α) (v : n → α) :
    (vecMulVec w v)ᴴ = vecMulVec (star v) (star w) :=
  ext fun _ _ => star_mul _ _

@[simp] theorem map_vecMulVec_star [Mul α] [Star α] [StarMul α] (w : m → α)
    (v : n → α) : (vecMulVec w v).map star = (vecMulVec (star v) (star w))ᵀ := by
  rw [← conjTranspose_vecMulVec]; rfl

section ConjTranspose

/-- Tell `simp` what the entries are in a conjugate transposed matrix.

  Compare with `mul_apply`, `diagonal_apply_eq`, etc.
-/
@[simp]
theorem conjTranspose_apply [Star α] (M : Matrix m n α) (i j) :
    M.conjTranspose j i = star (M i j) :=
  rfl

@[simp]
theorem conjTranspose_conjTranspose [Star α] [InvolutiveStar α] (M : Matrix m n α) : Mᴴᴴ = M :=
  Matrix.ext <| by simp

variable (n α) in
theorem conjTranspose_involutive [Star α] [InvolutiveStar α] :
    (conjTranspose : Matrix n n α → Matrix n n α).Involutive :=
  conjTranspose_conjTranspose

theorem conjTranspose_transpose [Star α] (M : Matrix m n α) :
    Mᴴᵀ = M.map star :=
  rfl

theorem transpose_conjTranspose [Star α] (M : Matrix m n α) :
    Mᵀᴴ = M.map star :=
  rfl

theorem conjTranspose_transpose_eq_transpose_conjTranspose [Star α] (M : Matrix m n α) :
    Mᵀᴴ = Mᴴᵀ :=
  rfl

theorem conjTranspose_injective [Star α] [InvolutiveStar α] :
    Function.Injective (conjTranspose : Matrix m n α → Matrix n m α) :=
  (map_injective star_injective).comp transpose_injective

@[simp] theorem conjTranspose_inj [Star α] [InvolutiveStar α] {A B : Matrix m n α} :
    Aᴴ = Bᴴ ↔ A = B :=
  conjTranspose_injective.eq_iff

@[simp]
theorem conjTranspose_eq_diagonal [DecidableEq n] [AddMonoid α] [Star α] [StarAddMonoid α]
    {M : Matrix n n α} {v : n → α} :
    Mᴴ = diagonal v ↔ M = diagonal (star v) :=
  (conjTranspose_involutive n α).eq_iff.trans <| by rw [diagonal_conjTranspose]

@[simp] theorem map_star_eq_diagonal [DecidableEq n] [AddMonoid α] [Star α] [StarAddMonoid α]
    {M : Matrix n n α} {v : n → α} : M.map star = diagonal v ↔ M = diagonal (star v) :=
  map_involutive star_involutive |>.eq_iff.trans <| by rw [map_diagonal_star]

@[simp]
theorem conjTranspose_zero [AddMonoid α] [Star α] [StarAddMonoid α] : (0 : Matrix m n α)ᴴ = 0 :=
  Matrix.ext <| by simp

@[simp]
theorem conjTranspose_eq_zero [AddMonoid α] [Star α] [StarAddMonoid α] {M : Matrix m n α} :
    Mᴴ = 0 ↔ M = 0 := by
  rw [← conjTranspose_inj (A := M), conjTranspose_zero]

@[simp] theorem map_star_eq_zero [AddMonoid α] [Star α] [StarAddMonoid α] {M : Matrix m n α} :
    M.map star = 0 ↔ M = 0 := by simp [← ext_iff]

@[simp]
theorem conjTranspose_one [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α] :
    (1 : Matrix n n α)ᴴ = 1 := by
  simp [conjTranspose]

@[simp]
theorem conjTranspose_eq_one [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α]
    {M : Matrix n n α} : Mᴴ = 1 ↔ M = 1 :=
  (conjTranspose_involutive n α).eq_iff.trans <| by rw [conjTranspose_one]

@[simp] theorem map_star_eq_one [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α]
    {M : Matrix n n α} : M.map star = 1 ↔ M = 1 :=
  map_involutive star_involutive |>.eq_iff.trans <| by simp

@[simp]
theorem conjTranspose_natCast [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α] (d : ℕ) :
    (d : Matrix n n α)ᴴ = d := by
  simp [conjTranspose, Matrix.map_natCast, diagonal_natCast]

@[simp]
theorem map_natCast_star [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α] (d : ℕ) :
    (d : Matrix n n α).map star = d := by simp [Matrix.map_natCast, diagonal_natCast]

@[simp]
theorem conjTranspose_eq_natCast [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α]
    {M : Matrix n n α} {d : ℕ} :
    Mᴴ = d ↔ M = d :=
  (conjTranspose_involutive n α).eq_iff.trans <| by rw [conjTranspose_natCast]

@[simp] theorem map_star_eq_natCast [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α]
    {M : Matrix n n α} {d : ℕ} : M.map star = d ↔ M = d :=
  (map_involutive star_involutive).eq_iff.trans <| by rw [map_natCast_star]

@[simp]
theorem conjTranspose_ofNat [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α] (d : ℕ)
    [d.AtLeastTwo] : (ofNat(d) : Matrix n n α)ᴴ = OfNat.ofNat d :=
  conjTranspose_natCast _

@[simp] theorem map_ofNat_star [DecidableEq n] [NonAssocSemiring α] [Star α] [StarRing α] (d : ℕ)
    [d.AtLeastTwo] : (ofNat(d) : Matrix n n α).map star = OfNat.ofNat d := map_natCast_star _

@[simp]
theorem conjTranspose_eq_ofNat [DecidableEq n] [Semiring α] [Star α] [StarRing α] {M : Matrix n n α}
    {d : ℕ} [d.AtLeastTwo] : Mᴴ = ofNat(d) ↔ M = OfNat.ofNat d :=
  conjTranspose_eq_natCast

@[simp] theorem map_star_eq_ofNat [DecidableEq n] [Semiring α] [Star α] [StarRing α]
    {M : Matrix n n α} {d : ℕ} [d.AtLeastTwo] :
    M.map star = ofNat(d) ↔ M = OfNat.ofNat d := map_star_eq_natCast

@[simp]
theorem conjTranspose_intCast [DecidableEq n] [Ring α] [Star α] [StarRing α] (d : ℤ) :
    (d : Matrix n n α)ᴴ = d := by
  simp [conjTranspose, Matrix.map_intCast, diagonal_intCast]

@[simp] theorem map_intCast_star [DecidableEq n] [Ring α] [Star α] [StarRing α] (d : ℤ) :
    (d : Matrix n n α).map star = d := by simp [Matrix.map_intCast, diagonal_intCast]

@[simp]
theorem conjTranspose_eq_intCast [DecidableEq n] [Ring α] [Star α] [StarRing α] {M : Matrix n n α}
    {d : ℤ} : Mᴴ = d ↔ M = d :=
  (conjTranspose_involutive n α).eq_iff.trans <|
    by rw [conjTranspose_intCast]

@[simp] theorem map_star_eq_intCast [DecidableEq n] [Ring α] [Star α] [StarRing α]
    {M : Matrix n n α} {d : ℤ} : M.map star = d ↔ M = d :=
  (map_involutive star_involutive).eq_iff.trans <| by rw [map_intCast_star]

@[simp]
theorem conjTranspose_add [AddMonoid α] [Star α] [StarAddMonoid α] (M N : Matrix m n α) :
    (M + N)ᴴ = Mᴴ + Nᴴ :=
  Matrix.ext <| by simp

@[simp]
theorem conjTranspose_sub [AddGroup α] [Star α] [StarAddMonoid α] (M N : Matrix m n α) :
    (M - N)ᴴ = Mᴴ - Nᴴ :=
  Matrix.ext <| by simp

/-- Note that `StarModule` is quite a strong requirement; as such we also provide the following
variants which this lemma would not apply to:

* `Matrix.conjTranspose_smul_non_comm`
* `Matrix.conjTranspose_nsmul`
* `Matrix.conjTranspose_zsmul`
* `Matrix.conjTranspose_natCast_smul`
* `Matrix.conjTranspose_intCast_smul`
* `Matrix.conjTranspose_inv_natCast_smul`
* `Matrix.conjTranspose_inv_intCast_smul`
* `Matrix.conjTranspose_ratCast_smul`
-/
@[simp]
theorem conjTranspose_smul [Star R] [Star α] [SMul R α] [StarModule R α] (c : R)
    (M : Matrix m n α) : (c • M)ᴴ = star c • Mᴴ :=
  Matrix.ext fun _ _ => star_smul _ _

@[simp]
theorem conjTranspose_smul_non_comm [Star R] [Star α] [SMul R α] [SMul Rᵐᵒᵖ α] (c : R)
    (M : Matrix m n α) (h : ∀ (r : R) (a : α), star (r • a) = MulOpposite.op (star r) • star a) :
    (c • M)ᴴ = MulOpposite.op (star c) • Mᴴ :=
  Matrix.ext <| by simp [h]

theorem conjTranspose_smul_self [Mul α] [Star α] [StarMul α] (c : α) (M : Matrix m n α) :
    (c • M)ᴴ = MulOpposite.op (star c) • Mᴴ :=
  conjTranspose_smul_non_comm c M star_mul

theorem conjTranspose_nsmul [AddMonoid α] [Star α] [StarAddMonoid α] (c : ℕ) (M : Matrix m n α) :
    (c • M)ᴴ = c • Mᴴ := by
  simp

theorem conjTranspose_zsmul [AddGroup α] [Star α] [StarAddMonoid α] (c : ℤ) (M : Matrix m n α) :
    (c • M)ᴴ = c • Mᴴ := by
  simp

@[simp]
theorem conjTranspose_natCast_smul [Semiring R] [AddCommMonoid α] [Star α] [StarAddMonoid α]
    [Module R α] (c : ℕ) (M : Matrix m n α) : ((c : R) • M)ᴴ = (c : R) • Mᴴ :=
  Matrix.ext <| by simp

@[simp]
theorem conjTranspose_ofNat_smul [Semiring R] [AddCommMonoid α] [Star α] [StarAddMonoid α]
    [Module R α] (c : ℕ) [c.AtLeastTwo] (M : Matrix m n α) :
    ((ofNat(c) : R) • M)ᴴ = (OfNat.ofNat c : R) • Mᴴ :=
  conjTranspose_natCast_smul c M

@[simp]
theorem conjTranspose_intCast_smul [Ring R] [AddCommGroup α] [Star α] [StarAddMonoid α] [Module R α]
    (c : ℤ) (M : Matrix m n α) : ((c : R) • M)ᴴ = (c : R) • Mᴴ :=
  Matrix.ext <| by simp

@[simp]
theorem conjTranspose_inv_natCast_smul [DivisionSemiring R] [AddCommMonoid α] [Star α]
    [StarAddMonoid α] [Module R α] (c : ℕ) (M : Matrix m n α) : ((c : R)⁻¹ • M)ᴴ = (c : R)⁻¹ • Mᴴ :=
  Matrix.ext <| by simp

@[simp]
theorem conjTranspose_inv_ofNat_smul [DivisionSemiring R] [AddCommMonoid α] [Star α]
    [StarAddMonoid α] [Module R α] (c : ℕ) [c.AtLeastTwo] (M : Matrix m n α) :
    ((ofNat(c) : R)⁻¹ • M)ᴴ = (OfNat.ofNat c : R)⁻¹ • Mᴴ :=
  conjTranspose_inv_natCast_smul c M

@[simp]
theorem conjTranspose_inv_intCast_smul [DivisionRing R] [AddCommGroup α] [Star α] [StarAddMonoid α]
    [Module R α] (c : ℤ) (M : Matrix m n α) : ((c : R)⁻¹ • M)ᴴ = (c : R)⁻¹ • Mᴴ :=
  Matrix.ext <| by simp

@[simp]
theorem conjTranspose_ratCast_smul [DivisionRing R] [AddCommGroup α] [Star α] [StarAddMonoid α]
    [Module R α] (c : ℚ) (M : Matrix m n α) : ((c : R) • M)ᴴ = (c : R) • Mᴴ :=
  Matrix.ext <| by simp

theorem conjTranspose_rat_smul [AddCommGroup α] [Star α] [StarAddMonoid α] [Module ℚ α] (c : ℚ)
    (M : Matrix m n α) : (c • M)ᴴ = c • Mᴴ :=
  Matrix.ext <| by simp

@[simp]
theorem conjTranspose_mul [Fintype n] [NonUnitalNonAssocSemiring α] [Star α] [StarRing α]
    (M : Matrix m n α) (N : Matrix n l α) : (M * N)ᴴ = Nᴴ * Mᴴ :=
  Matrix.ext <| by simp [Matrix.mul_apply]

@[simp]
theorem conjTranspose_neg [AddGroup α] [Star α] [StarAddMonoid α] (M : Matrix m n α) :
    (-M)ᴴ = -Mᴴ :=
  Matrix.ext <| by simp

theorem conjTranspose_map [Star α] [Star β] {A : Matrix m n α} (f : α → β)
    (hf : Function.Semiconj f star star) : Aᴴ.map f = (A.map f)ᴴ :=
  Matrix.ext fun _ _ => hf _

/-- When `star x = x` on the coefficients (such as the real numbers) `conjTranspose` and `transpose`
are the same operation. -/
theorem conjTranspose_eq_transpose_of_trivial [Star α] [TrivialStar α] (A : Matrix m n α) :
    Aᴴ = Aᵀ := Matrix.ext fun _ _ => star_trivial _

variable (m n α)

/-- `Matrix.conjTranspose` as an `AddEquiv` -/
@[simps apply]
def conjTransposeAddEquiv [AddMonoid α] [Star α] [StarAddMonoid α] :
    Matrix m n α ≃+ Matrix n m α where
  toFun := conjTranspose
  invFun := conjTranspose
  left_inv := conjTranspose_conjTranspose
  right_inv := conjTranspose_conjTranspose
  map_add' := conjTranspose_add

@[simp]
theorem conjTransposeAddEquiv_symm [AddMonoid α] [Star α] [StarAddMonoid α] :
    (conjTransposeAddEquiv m n α).symm = conjTransposeAddEquiv n m α :=
  rfl

variable {m n α}

theorem conjTranspose_list_sum [AddMonoid α] [Star α] [StarAddMonoid α] (l : List (Matrix m n α)) :
    l.sumᴴ = (l.map conjTranspose).sum :=
  map_list_sum (conjTransposeAddEquiv m n α) l

theorem conjTranspose_multiset_sum [AddCommMonoid α] [Star α] [StarAddMonoid α]
    (s : Multiset (Matrix m n α)) : s.sumᴴ = (s.map conjTranspose).sum :=
  (conjTransposeAddEquiv m n α).toAddMonoidHom.map_multiset_sum s

theorem conjTranspose_sum [AddCommMonoid α] [Star α] [StarAddMonoid α] {ι : Type*} (s : Finset ι)
    (M : ι → Matrix m n α) : (∑ i ∈ s, M i)ᴴ = ∑ i ∈ s, (M i)ᴴ :=
  map_sum (conjTransposeAddEquiv m n α) _ s

variable (m n R α)

/-- `Matrix.conjTranspose` as a `LinearMap` -/
@[simps apply]
def conjTransposeLinearEquiv [CommSemiring R] [Star R] [StarRing R] [AddCommMonoid α] [Star α]
    [StarAddMonoid α] [Module R α] [StarModule R α] : Matrix m n α ≃ₗ⋆[R] Matrix n m α where
  __ := conjTransposeAddEquiv m n α
  map_smul' := conjTranspose_smul

@[simp]
theorem conjTransposeLinearEquiv_symm [CommSemiring R] [Star R] [StarRing R] [AddCommMonoid α]
    [Star α] [StarAddMonoid α] [Module R α] [StarModule R α] :
    (conjTransposeLinearEquiv m n R α).symm = conjTransposeLinearEquiv n m R α :=
  rfl

end ConjTranspose

section Star

/-- When `α` has a star operation, square matrices `Matrix n n α` have a star
operation equal to `Matrix.conjTranspose`. -/
instance [Star α] : Star (Matrix n n α) where star := conjTranspose

theorem star_eq_conjTranspose [Star α] (M : Matrix m m α) : star M = Mᴴ :=
  rfl

@[simp]
theorem star_apply [Star α] (M : Matrix n n α) (i j) : (star M) i j = star (M j i) :=
  rfl

instance [Star α] [InvolutiveStar α] : InvolutiveStar (Matrix n n α) where
  star_involutive := conjTranspose_conjTranspose

/-- When `α` is a \*-additive monoid, `Matrix.star` is also a \*-additive monoid. -/
instance [AddMonoid α] [Star α] [StarAddMonoid α] : StarAddMonoid (Matrix n n α) where
  star_add := conjTranspose_add

instance [Star α] [Star β] [SMul α β] [StarModule α β] : StarModule α (Matrix n n β) where
  star_smul := conjTranspose_smul

/-- When `α` is a \*-(semi)ring, `Matrix.star` is also a \*-(semi)ring. -/
instance [Fintype n] [NonUnitalNonAssocSemiring α] [Star α] [StarRing α] :
    StarRing (Matrix n n α) where
  star_add := conjTranspose_add
  star_mul := conjTranspose_mul

end Star

@[simp]
theorem conjTranspose_submatrix [Star α] (A : Matrix m n α) (r : l → m)
    (c : o → n) : (A.submatrix r c)ᴴ = Aᴴ.submatrix c r :=
  ext fun _ _ => rfl

theorem conjTranspose_reindex [Star α] (eₘ : m ≃ l) (eₙ : n ≃ o) (M : Matrix m n α) :
    (reindex eₘ eₙ M)ᴴ = reindex eₙ eₘ Mᴴ :=
  rfl

variable (m α) in
/-- `Matrix.conjTranspose` as a `StarRingEquiv` to the opposite ring -/
@[simps!]
def conjTransposeRingEquiv [NonUnitalNonAssocSemiring α] [Star α] [StarRing α] [Fintype m] :
    Matrix m m α ≃⋆+* (Matrix m m α)ᵐᵒᵖ where
  __ := (conjTransposeAddEquiv m m α).trans MulOpposite.opAddEquiv
  map_mul' M N := (congrArg MulOpposite.op <| conjTranspose_mul M N).trans <| MulOpposite.op_mul ..
  map_star' _ := rfl

@[simp]
theorem conjTranspose_pow [Semiring α] [Star α] [StarRing α] [Fintype m] [DecidableEq m]
    (M : Matrix m m α) (k : ℕ) : (M ^ k)ᴴ = Mᴴ ^ k :=
  MulOpposite.op_injective <| map_pow (conjTransposeRingEquiv m α) M k

theorem conjTranspose_list_prod [Semiring α] [Star α] [StarRing α] [Fintype m] [DecidableEq m]
    (l : List (Matrix m m α)) : l.prodᴴ = (l.map conjTranspose).reverse.prod :=
  (conjTransposeRingEquiv m α).unop_map_list_prod l

variable (n α) in
/-- `Matrix.conjTranspose` as a `StarAlgEquiv` to the opposite ring -/
@[simps!]
def conjTransposeAlgEquiv [Fintype n] [Star R] [TrivialStar R] [NonUnitalNonAssocSemiring α]
    [Star α] [StarRing α] [SMul R α] [StarModule R α] : Matrix n n α ≃⋆ₐ[R] (Matrix n n α)ᵐᵒᵖ where
  __ := conjTransposeRingEquiv n α
  map_smul' r M := by simp

end Matrix
