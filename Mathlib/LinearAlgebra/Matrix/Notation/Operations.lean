/-
Copyright (c) 2026 Paul Lezeau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Lezeau
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.LinearAlgebra.Matrix.Array

meta import Mathlib.Data.Fin.VecNotation

/-!
# Operations on array-backed matrix literals

This file provides simplification lemmas that keep structural and pointwise operations on
`Matrix.ofArray` values array-backed. In particular, they allow `simp` to evaluate these
operations directly on `!![...]` literals without converting them to nested vector notation.

Matrix multiplication is deliberately excluded: eagerly expanding it is liable to produce large
expressions. Use a dedicated normalization tactic or a dimension-specific theorem instead. We do
however provide lemmas evaluating a single entry of a product with an array-backed factor.

The simproc `Matrix.ofVecConsToOfArray` rewrites matrices written as `Matrix.of ![![…], …]` to
`!![…]` literals, so that lemmas about `!![…]` literals apply to them after `simp`.
-/

public section

namespace Matrix

variable {α β γ : Type*} {m n l o : ℕ}

/-- A version of `Array.ofFn` which `simp` unfolds into an array literal when `n` is a numeral.
Operations on array-backed matrices are stated using it, so that `simp` evaluates them on matrix
literals. -/
def literalArrayOfFn : (n : ℕ) → (Fin n → α) → Array α
  | 0, _ => #[]
  | n + 1, f => (literalArrayOfFn n fun i => f i.castSucc).push (f (Fin.last n))

/-! The unfolding lemmas for the array-valued definitions in this file are deliberately not proved
by `rfl`. `simp` uses `rfl` lemmas to rewrite inside dependent arguments without updating the proofs
that depend on them. Here, that would leave the size proof of `Matrix.ofArray` well-typed only up to
unfolding a definition, which blocks further simplification. -/

@[simp]
theorem literalArrayOfFn_zero (f : Fin 0 → α) : literalArrayOfFn 0 f = #[] := by
  rw [literalArrayOfFn]

@[simp]
theorem literalArrayOfFn_succ (f : Fin (n + 1) → α) :
    literalArrayOfFn (n + 1) f =
      (literalArrayOfFn n fun i => f i.castSucc).push (f (Fin.last n)) := by
  rw [literalArrayOfFn]

@[simp]
theorem literalArrayOfFn_size (f : Fin n → α) : (literalArrayOfFn n f).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [literalArrayOfFn, ih]

theorem literalArrayOfFn_eq (f : Fin n → α) : literalArrayOfFn n f = Array.ofFn f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [literalArrayOfFn, ih, Array.ofFn_succ]
    exact congr_arg _ (congr_arg f (Fin.ext rfl))

/-- Two arrays of the prescribed size define the same matrix exactly when they are equal. -/
@[simp]
theorem ofArray_inj (A B : Array α) (hA : A.size = m * n) (hB : B.size = m * n) :
    ofArray A hA = ofArray B hB ↔ A = B := by
  constructor
  · intro h
    apply Array.ext (hA.trans hB.symm)
    intro k hkA hkB
    let k' : Fin (m * n) := ⟨k, by simpa only [hA] using hkA⟩
    have hk := congr_fun (congr_fun h k'.divNat) k'.modNat
    simpa only [ofArray_apply, Fin.getElem_fin, Fin.coe_mkDivMod,
      Fin.mkDivMod_divNat_modNat] using hk
  · exact fun h => h ▸ rfl

/-- The row-major array obtained by transposing an array-backed matrix. -/
def transposeArray (A : Array α) (hA : A.size = m * n) : Array α :=
  literalArrayOfFn (n * m) fun k => A[Fin.mkDivMod k.modNat k.divNat]

@[simp]
theorem transposeArray_def (A : Array α) (hA : A.size = m * n) :
    transposeArray A hA = literalArrayOfFn (n * m) fun k => A[Fin.mkDivMod k.modNat k.divNat] := by
  rw [transposeArray]

theorem transposeArray_size (A : Array α) (hA : A.size = m * n) :
    (transposeArray A hA).size = n * m :=
  literalArrayOfFn_size _

/-- Transposing an array-backed matrix produces an array-backed matrix. -/
@[simp]
theorem transpose_ofArray (A : Array α) (hA : A.size = m * n) :
    (ofArray A hA)ᵀ = ofArray (transposeArray A hA) (transposeArray_size A hA) := by
  ext i j
  simp [transposeArray, literalArrayOfFn_eq, -Fin.coe_mkDivMod]

/-- Mapping a function over an array-backed matrix maps it over the underlying array. -/
@[simp]
theorem map_ofArray (f : α → β) (A : Array α) (hA : A.size = m * n) :
    (ofArray A hA).map f =
      ofArray (A.map f) (by simpa only [Array.size_map] using hA) := by
  ext i j
  simp

/-- Negating an array-backed matrix negates each element of its underlying array. -/
@[simp]
theorem neg_ofArray [Neg α] (A : Array α) (hA : A.size = m * n) :
    -ofArray A hA =
      ofArray (A.map (-·)) (by simpa only [Array.size_map] using hA) := by
  ext i j
  simp

/-- Scalar multiplication of an array-backed matrix acts on its underlying array. -/
@[simp]
theorem smul_ofArray [SMul β α] (r : β) (A : Array α) (hA : A.size = m * n) :
    r • ofArray A hA =
      ofArray (A.map (r • ·)) (by simpa only [Array.size_map] using hA) := by
  ext i j
  simp

/-- Adding array-backed matrices combines their underlying arrays pointwise. -/
@[simp]
theorem add_ofArray [Add α] (A B : Array α) (hA : A.size = m * n) (hB : B.size = m * n) :
    ofArray A hA + ofArray B hB =
      ofArray (A.zipWith (· + ·) B)
        (by simp only [Array.size_zipWith, hA, hB, min_self]) := by
  ext i j
  simp

/-- Subtracting array-backed matrices combines their underlying arrays pointwise. -/
@[simp]
theorem sub_ofArray [Sub α] (A B : Array α) (hA : A.size = m * n) (hB : B.size = m * n) :
    ofArray A hA - ofArray B hB =
      ofArray (A.zipWith (· - ·) B)
        (by simp only [Array.size_zipWith, hA, hB, min_self]) := by
  ext i j
  simp

/-- The row-major array obtained by taking a submatrix of an array-backed matrix. -/
def submatrixArray (A : Array α) (hA : A.size = m * n) (r : Fin l → Fin m)
    (c : Fin o → Fin n) : Array α :=
  literalArrayOfFn (l * o) fun k => A[Fin.mkDivMod (r k.divNat) (c k.modNat)]

@[simp]
theorem submatrixArray_def (A : Array α) (hA : A.size = m * n) (r : Fin l → Fin m)
    (c : Fin o → Fin n) :
    submatrixArray A hA r c =
      literalArrayOfFn (l * o) fun k => A[Fin.mkDivMod (r k.divNat) (c k.modNat)] := by
  rw [submatrixArray]

theorem submatrixArray_size (A : Array α) (hA : A.size = m * n) (r : Fin l → Fin m)
    (c : Fin o → Fin n) : (submatrixArray A hA r c).size = l * o :=
  literalArrayOfFn_size _

/-- A submatrix of an array-backed matrix is array-backed.

This has a raised priority so that it applies before `Matrix.submatrix_cons_row`, which would
otherwise rewrite submatrices such as `!![a, b; c, d].submatrix ![1, 0] ![0]` into vector
notation. -/
@[simp 1100]
theorem submatrix_ofArray (A : Array α) (hA : A.size = m * n) (r : Fin l → Fin m)
    (c : Fin o → Fin n) :
    (ofArray A hA).submatrix r c =
      ofArray (submatrixArray A hA r c) (submatrixArray_size A hA r c) := by
  ext i j
  simp [submatrixArray, literalArrayOfFn_eq, -Fin.coe_mkDivMod]

/-- A version of `f` which `simp` unfolds into vector notation `![f 0, f 1, ...]` when `n` is a
numeral. -/
def literalFinVec : (n : ℕ) → (Fin n → α) → Fin n → α
  | 0, _ => ![]
  | n + 1, f => vecCons (f 0) (literalFinVec n fun i => f i.succ)

@[simp]
theorem literalFinVec_zero (f : Fin 0 → α) : literalFinVec 0 f = ![] := by
  rw [literalFinVec]

@[simp]
theorem literalFinVec_succ (f : Fin (n + 1) → α) :
    literalFinVec (n + 1) f = vecCons (f 0) (literalFinVec n fun i => f i.succ) := by
  rw [literalFinVec]

theorem literalFinVec_eq (f : Fin n → α) : literalFinVec n f = f := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    ext i
    refine i.cases ?_ fun i => ?_
    · rfl
    · simpa [literalFinVec] using congr_fun (ih (fun i => f i.succ)) i

/-- The product of an array-backed matrix and a vector, which `simp` evaluates to vector notation
when `m` is a numeral. -/
@[simp]
theorem mulVec_ofArray [NonUnitalNonAssocSemiring α] (A : Array α) (hA : A.size = m * n)
    (v : Fin n → α) :
    ofArray A hA *ᵥ v = literalFinVec m fun i => ∑ j, A[Fin.mkDivMod i j] * v j := by
  ext i
  simp [literalFinVec_eq, mulVec, dotProduct]

/-- The product of a vector and an array-backed matrix, which `simp` evaluates to vector notation
when `n` is a numeral. -/
@[simp]
theorem vecMul_ofArray [NonUnitalNonAssocSemiring α] (v : Fin m → α) (A : Array α)
    (hA : A.size = m * n) :
    v ᵥ* ofArray A hA = literalFinVec n fun j => ∑ i, v i * A[Fin.mkDivMod i j] := by
  ext j
  simp [literalFinVec_eq, vecMul, dotProduct]

@[simp]
theorem ofArray_mul_apply {o : Type*} [Mul α] [AddCommMonoid α] (A : Array α)
    (hA : A.size = m * n) (B : Matrix (Fin n) o α) (i : Fin m) (j : o) :
    (ofArray A hA * B) i j = ∑ k, A[Fin.mkDivMod i k] * B k j := by
  rw [Matrix.mul_apply]
  simp

@[simp]
theorem mul_ofArray_apply {l : Type*} [Mul α] [AddCommMonoid α]
    (B : Matrix l (Fin m) α) (A : Array α) (hA : A.size = m * n) (i : l) (j : Fin n) :
    (B * ofArray A hA) i j = ∑ k, B i k * A[Fin.mkDivMod k j] := by
  rw [Matrix.mul_apply]
  simp

/-- The array-backed matrix of `arr` is the eta expansion of the matrix with entries
`arr[Fin.mkDivMod i j]`. For a literal `arr`, the kernel can compute the right-hand side to a
`Matrix.of ![![…], …]` literal, without unfolding `Matrix.ofArray`. -/
theorem ofArray_eq_etaExpand (arr : Array α) (h : arr.size = m * n) :
    ofArray arr h = etaExpand (of fun i j => arr[Fin.mkDivMod i j]) := by
  rw [etaExpand_eq]
  ext i j
  simp

open Lean Meta Qq in
/-- Rewrite `Matrix.of ![![a₁₁, …, a₁ₙ], …, ![aₘ₁, …, aₘₙ]]` to `!![a₁₁, …, a₁ₙ; …; aₘ₁, …, aₘₙ]`,
for numerals `m` and `n` with `m > 0`.

A matrix with a row `r` which is not a literal is left alone: writing `r` as `r 0, …, r (n - 1)`
would turn its entries `r j`, for a variable `j`, into terms which `simp` cannot simplify. -/
simproc ofVecConsToOfArray (Matrix.of _) := fun e => do
  let_expr DFunLike.coe _ _ _ _ _ v := e | return .continue
  let_expr Matrix finM finN R := ← inferType e | return .continue
  let_expr Fin mE := finM | return .continue
  let_expr Fin nE := finN | return .continue
  -- The dimensions may be `Nat.succ` expressions, as in the type of `![a, b]`.
  let some m ← (evalNat mE).run | return .continue
  let some n ← (evalNat nE).run | return .continue
  let (mE, nE) := (mkNatLit m, mkNatLit n)
  let (rows, _, _) ← matchVecConsPrefix mE v
  unless 0 < m && rows.length == m do return .continue
  let mut entries : Array Expr := #[]
  for row in rows do
    let (es, _, _) ← matchVecConsPrefix nE row
    unless es.length == n do return .continue
    entries := entries ++ es.toArray
  let u ← getDecLevel R
  let arr ← mkArrayLit R entries.toList
  let ofArr := mkAppN (mkConst ``Matrix.ofArray [u]) #[R, mE, nE, arr]
  -- The size proof is `Eq.refl (m * n)`, as for `array_lit_size_eq%`: the kernel checks it.
  let hType := (← inferType ofArr).bindingDomain!
  let_expr Eq _ _ mn := hType | return .continue
  let h ← mkExpectedTypeHint (← mkEqRefl mn) hType
  let ofArrH := mkApp ofArr h
  -- The proof goes through the explicit literal `L = of ![![a₁₁, …], …]`, so that the kernel only
  -- ever compares a computed eta expansion with `L`.
  have α : Q(Type u) := R
  let elems := entries
  let rowsL : Q(Fin $m → Fin $n → $α) :=
    PiFin.mkLiteralQ (u := u) (n := m) (α := q(Fin $n → $α)) fun i =>
      PiFin.mkLiteralQ (u := u) (α := α) (n := n) fun j => (elems[i.val * n + j.val]! : Q($α))
  let L : Q(Matrix (Fin $m) (Fin $n) $α) := q(Matrix.of $rowsL)
  -- `e = L`: the kernel computes `etaExpand e`.
  let pf₁ ← mkExpectedTypeHint (← mkEqSymm (← mkAppM ``Matrix.etaExpand_eq #[e])) (← mkEq e L)
  -- `L = ofArray arr h`: the kernel computes the right-hand side of `ofArray_eq_etaExpand`.
  let pf₂ ← mkExpectedTypeHint
    (← mkEqSymm (mkAppN (mkConst ``ofArray_eq_etaExpand [u]) #[R, mE, nE, arr, h]))
    (← mkEq L ofArrH)
  return .visit { expr := ofArrH, proof? := ← mkEqTrans pf₁ pf₂ }

end Matrix
