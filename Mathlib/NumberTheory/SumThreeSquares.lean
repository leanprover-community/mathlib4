/-
Copyright (c) 2026 David Thomas McAll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Thomas McAll
-/
module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Legendre's three-square theorem

The main result in this file is `Nat.sum_three_squares_iff`: a natural number is a sum of three
squares if and only if it is not of the form `4 ^ a * (8 * k + 7)`.

## Implementation notes

The proof follows Chapter 1 of Nathanson, *Additive Number Theory: The Classical Bases*:

* a positive definite integral binary form of determinant one takes only sums of two squares,
  and a positive definite integral ternary form of determinant one takes only sums of three
  squares (Theorems 1.2 and 1.3). For ternary forms the least nonzero value `m` is attained at
  a primitive vector, which is moved to the first basis vector; completing the square leaves a
  binary form of determinant `m`, whose least value is at most `2 * √(m / 3)`, and this forces
  `m = 1`;
* if `x ^ 2 + d = y * (d * n - 1)` with `d > 0` and `n ≥ 2`, the ternary form with matrix
  `!![y, x, 1; x, d * n - 1, 0; 1, 0, n]` is positive definite of determinant one and takes the
  value `n` (Lemma 1.7);
* for `n ≡ 2 (mod 4)` and for `n ≡ 1, 3, 5 (mod 8)`, Dirichlet's theorem on primes in arithmetic
  progressions and quadratic reciprocity for the Jacobi symbol give such `x, y, d`
  (Lemmas 1.8 and 1.9).

The forms and matrices are written out coefficient by coefficient (`BForm`, `TForm`, `Mat3`),
which keeps every algebraic identity within reach of `ring` and `linear_combination`.

## References

* [M. B. Nathanson, *Additive Number Theory: The Classical Bases*][Nathanson1996]
-/

public section

namespace Nat.SumThreeSquares

/-- The binary form `a x² + 2 b x y + c y²`. -/
@[ext] structure BForm where
  /-- The coefficient of `x²`. -/
  a : ℤ
  /-- Half the coefficient of `x y`. -/
  b : ℤ
  /-- The coefficient of `y²`. -/
  c : ℤ

namespace BForm

variable (f : BForm)

/-- Value of the form at `(x, y)`. -/
def eval (x y : ℤ) : ℤ := f.a * x ^ 2 + 2 * f.b * x * y + f.c * y ^ 2

/-- Determinant `a c - b²`. -/
def det : ℤ := f.a * f.c - f.b ^ 2

/-- Positive definiteness. -/
def PosDef : Prop := ∀ x y : ℤ, (x, y) ≠ (0, 0) → 0 < f.eval x y

/-- The form obtained by the substitution `(x, y) ↦ (p x + q y, r x + s y)`. -/
def subst (p q r s : ℤ) : BForm where
  a := f.eval p r
  b := f.a * p * q + f.b * (p * s + q * r) + f.c * r * s
  c := f.eval q s

@[simp] lemma eval_subst (p q r s x y : ℤ) :
    (f.subst p q r s).eval x y = f.eval (p * x + q * y) (r * x + s * y) := by
  simp only [subst, eval]; ring

lemma det_subst (p q r s : ℤ) : (f.subst p q r s).det = f.det * (p * s - q * r) ^ 2 := by
  simp only [subst, det, eval]; ring

lemma PosDef.subst {f : BForm} (hf : f.PosDef) {p q r s : ℤ} (h : p * s - q * r = 1) :
    (f.subst p q r s).PosDef := by
  intro x y hxy
  rw [eval_subst]
  apply hf
  intro h0
  simp only [Prod.mk.injEq] at h0
  apply hxy
  simp only [Prod.mk.injEq]
  constructor
  · linear_combination s * h0.1 - q * h0.2 - x * h
  · linear_combination p * h0.2 - r * h0.1 - y * h

lemma PosDef.a_pos {f : BForm} (hf : f.PosDef) : 0 < f.a := by
  simpa [eval] using hf 1 0 (by simp)

lemma PosDef.c_pos {f : BForm} (hf : f.PosDef) : 0 < f.c := by
  simpa [eval] using hf 0 1 (by simp)

lemma subst_subst (p q r s p' q' r' s' : ℤ) :
    (f.subst p q r s).subst p' q' r' s' =
      f.subst (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  ext <;> simp only [subst, eval] <;> ring

lemma subst_one : f.subst 1 0 0 1 = f := by
  ext <;> simp [subst, eval]

lemma det_eq_of_subst {g : BForm} {p q r s : ℤ} (hg : f.subst p q r s = g)
    (h : p * s - q * r = 1) : g.det = f.det := by
  rw [← hg, det_subst, h]; ring

/-- Every positive definite binary form of determinant one is equivalent to `x² + y²`. -/
theorem exists_subst_eq_one_of_det_eq_one :
    ∀ (n : ℕ) (f : BForm), f.a.toNat = n → f.PosDef → f.det = 1 →
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧ f.subst p q r s = ⟨1, 0, 1⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn hf hdet
  have ha := hf.a_pos
  -- shift `b` into `[-a/2, a/2]`
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * |f.b + f.a * t| ≤ f.a := by
    refine ⟨-(f.b / f.a) - (if 2 * (f.b % f.a) ≤ f.a then 0 else 1), ?_⟩
    have h1 := Int.emod_add_mul_ediv f.b f.a
    have h2 := Int.emod_nonneg f.b ha.ne'
    have h3 := Int.emod_lt_of_pos f.b ha
    split_ifs with hc
    · have e : f.b + f.a * (-(f.b / f.a) - 0) = f.b % f.a := by linarith
      rw [e, abs_of_nonneg h2]; linarith
    · have e : f.b + f.a * (-(f.b / f.a) - 1) = f.b % f.a - f.a := by linarith
      rw [e, abs_of_neg (by linarith)]; linarith
  set g := f.subst 1 t 0 1 with hg
  have hgpos : g.PosDef := hf.subst (by ring)
  have hgdet : g.det = 1 := by rw [det_eq_of_subst f hg.symm (by ring), hdet]
  have hga : g.a = f.a := by simp [hg, subst, eval]
  have hgb : g.b = f.b + f.a * t := by simp [hg, subst]; ring
  by_cases hac : g.a ≤ g.c
  · -- reduced: then `g = x² + y²`
    have hb2 : 4 * g.b ^ 2 ≤ g.a ^ 2 := by
      have : (2 * |g.b|) ^ 2 ≤ g.a ^ 2 := by
        apply pow_le_pow_left₀ (by positivity); rw [hgb, hga]; exact ht
      nlinarith [sq_abs g.b]
    have hd : g.a * g.c - g.b ^ 2 = 1 := hgdet
    have hga1 : g.a = 1 := by nlinarith [hgpos.a_pos]
    have hgb0 : g.b = 0 := by nlinarith [sq_nonneg g.b]
    have hgc1 : g.c = 1 := by rw [hga1, hgb0] at hd; linarith
    refine ⟨1, t, 0, 1, by ring, ?_⟩
    rw [← hg]; ext <;> simp [hga1, hgb0, hgc1]
  · -- swap the variables: the new leading coefficient is smaller
    push Not at hac
    set g' := g.subst 0 (-1) 1 0 with hg'
    have hg'pos : g'.PosDef := hgpos.subst (by ring)
    have hg'det : g'.det = 1 := by rw [det_eq_of_subst g hg'.symm (by ring), hgdet]
    have hg'a : g'.a = g.c := by simp [hg', subst, eval]
    have hlt : g'.a.toNat < n := by
      rw [← hn, hg'a]; have := hgpos.c_pos; omega
    obtain ⟨p, q, r, s, hdet', heq⟩ := ih _ hlt g' rfl hg'pos hg'det
    refine ⟨1 * (0 * p + -1 * r) + t * (1 * p + 0 * r),
      1 * (0 * q + -1 * s) + t * (1 * q + 0 * s),
      0 * (0 * p + -1 * r) + 1 * (1 * p + 0 * r),
      0 * (0 * q + -1 * s) + 1 * (1 * q + 0 * s), ?_, ?_⟩
    · linear_combination hdet'
    · rw [← heq, hg', hg, subst_subst, subst_subst]

/-- A positive definite binary form of determinant one takes only sums of two squares. -/
theorem eval_eq_sq_add_sq {f : BForm} (hf : f.PosDef) (hdet : f.det = 1) (x y : ℤ) :
    ∃ u v : ℤ, f.eval x y = u ^ 2 + v ^ 2 := by
  obtain ⟨p, q, r, s, h, hfs⟩ := exists_subst_eq_one_of_det_eq_one _ f rfl hf hdet
  refine ⟨s * x - q * y, -r * x + p * y, ?_⟩
  have := congrArg (fun g : BForm => g.eval (s * x - q * y) (-r * x + p * y)) hfs
  simp only [eval_subst] at this
  have e1 : p * (s * x - q * y) + q * (-r * x + p * y) = x := by linear_combination x * h
  have e2 : r * (s * x - q * y) + s * (-r * x + p * y) = y := by linear_combination y * h
  rw [e1, e2] at this
  rw [this]; simp [eval]

/-- Every positive definite binary form is equivalent to a reduced one, with `|2b| ≤ a ≤ c`. -/
theorem exists_reduced :
    ∀ (n : ℕ) (f : BForm), f.a.toNat = n → f.PosDef →
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 2 * |(f.subst p q r s).b| ≤ (f.subst p q r s).a ∧
        (f.subst p q r s).a ≤ (f.subst p q r s).c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn hf
  have ha := hf.a_pos
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * |f.b + f.a * t| ≤ f.a := by
    refine ⟨-(f.b / f.a) - (if 2 * (f.b % f.a) ≤ f.a then 0 else 1), ?_⟩
    have h1 := Int.emod_add_mul_ediv f.b f.a
    have h2 := Int.emod_nonneg f.b ha.ne'
    have h3 := Int.emod_lt_of_pos f.b ha
    split_ifs with hc
    · have e : f.b + f.a * (-(f.b / f.a) - 0) = f.b % f.a := by linarith
      rw [e, abs_of_nonneg h2]; linarith
    · have e : f.b + f.a * (-(f.b / f.a) - 1) = f.b % f.a - f.a := by linarith
      rw [e, abs_of_neg (by linarith)]; linarith
  set g := f.subst 1 t 0 1 with hg
  have hgpos : g.PosDef := hf.subst (by ring)
  have hga : g.a = f.a := by simp [hg, subst, eval]
  have hgb : g.b = f.b + f.a * t := by simp [hg, subst]; ring
  by_cases hac : g.a ≤ g.c
  · exact ⟨1, t, 0, 1, by ring, by rw [← hg, hgb, hga]; exact ht, by rw [← hg]; exact hac⟩
  · push Not at hac
    set g' := g.subst 0 (-1) 1 0 with hg'
    have hg'pos : g'.PosDef := hgpos.subst (by ring)
    have hg'a : g'.a = g.c := by simp [hg', subst, eval]
    have hlt : g'.a.toNat < n := by
      rw [← hn, hg'a]; have := hgpos.c_pos; omega
    obtain ⟨p, q, r, s, hdet', h1, h2⟩ := ih _ hlt g' rfl hg'pos
    have e : g'.subst p q r s = f.subst (1 * (0 * p + -1 * r) + t * (1 * p + 0 * r))
        (1 * (0 * q + -1 * s) + t * (1 * q + 0 * s)) (0 * (0 * p + -1 * r) + 1 * (1 * p + 0 * r))
        (0 * (0 * q + -1 * s) + 1 * (1 * q + 0 * s)) := by
      rw [hg', hg, subst_subst, subst_subst]
    rw [e] at h1 h2
    exact ⟨_, _, _, _, by linear_combination hdet', h1, h2⟩

/-- A positive definite binary form `f` takes a value `v > 0` with `3 v² ≤ 4 det f`. -/
theorem exists_small_value {f : BForm} (hf : f.PosDef) :
    ∃ x y : ℤ, (x, y) ≠ (0, 0) ∧ 3 * f.eval x y ^ 2 ≤ 4 * f.det := by
  obtain ⟨p, q, r, s, h, hb, hac⟩ := exists_reduced _ f rfl hf
  set g := f.subst p q r s with hg
  refine ⟨p, r, ?_, ?_⟩
  · intro h0; simp only [Prod.mk.injEq] at h0; rw [h0.1, h0.2] at h; simp at h
  · have hga : g.a = f.eval p r := by simp [hg, subst]
    have hgd : g.det = f.det := det_eq_of_subst f hg.symm h
    rw [← hga, ← hgd]
    have : (2 * |g.b|) ^ 2 ≤ g.a ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    have hpos : 0 < g.a := (hf.subst h).a_pos
    simp only [det]
    nlinarith [sq_abs g.b]

end BForm

end Nat.SumThreeSquares

namespace Nat.SumThreeSquares

/-- An integer `3 × 3` matrix, entry `mij` in row `i`, column `j`. -/
@[ext] structure Mat3 where
  /-- The entry in row 1, column 1. -/
  m11 : ℤ
  /-- The entry in row 1, column 2. -/
  m12 : ℤ
  /-- The entry in row 1, column 3. -/
  m13 : ℤ
  /-- The entry in row 2, column 1. -/
  m21 : ℤ
  /-- The entry in row 2, column 2. -/
  m22 : ℤ
  /-- The entry in row 2, column 3. -/
  m23 : ℤ
  /-- The entry in row 3, column 1. -/
  m31 : ℤ
  /-- The entry in row 3, column 2. -/
  m32 : ℤ
  /-- The entry in row 3, column 3. -/
  m33 : ℤ

namespace Mat3

variable (M : Mat3)

/-- Determinant. -/
def det : ℤ :=
  M.m11 * (M.m22 * M.m33 - M.m23 * M.m32) - M.m12 * (M.m21 * M.m33 - M.m23 * M.m31) +
    M.m13 * (M.m21 * M.m32 - M.m22 * M.m31)

/-- Product. -/
def mul (N : Mat3) : Mat3 where
  m11 := M.m11 * N.m11 + M.m12 * N.m21 + M.m13 * N.m31
  m12 := M.m11 * N.m12 + M.m12 * N.m22 + M.m13 * N.m32
  m13 := M.m11 * N.m13 + M.m12 * N.m23 + M.m13 * N.m33
  m21 := M.m21 * N.m11 + M.m22 * N.m21 + M.m23 * N.m31
  m22 := M.m21 * N.m12 + M.m22 * N.m22 + M.m23 * N.m32
  m23 := M.m21 * N.m13 + M.m22 * N.m23 + M.m23 * N.m33
  m31 := M.m31 * N.m11 + M.m32 * N.m21 + M.m33 * N.m31
  m32 := M.m31 * N.m12 + M.m32 * N.m22 + M.m33 * N.m32
  m33 := M.m31 * N.m13 + M.m32 * N.m23 + M.m33 * N.m33

lemma det_mul (N : Mat3) : (M.mul N).det = M.det * N.det := by
  simp only [det, mul]; ring

/-- First component of `M` applied to the vector `(x, y, z)`. -/
def ap1 (x y z : ℤ) : ℤ := M.m11 * x + M.m12 * y + M.m13 * z
/-- Second component of `M` applied to the vector `(x, y, z)`. -/
def ap2 (x y z : ℤ) : ℤ := M.m21 * x + M.m22 * y + M.m23 * z
/-- Third component of `M` applied to the vector `(x, y, z)`. -/
def ap3 (x y z : ℤ) : ℤ := M.m31 * x + M.m32 * y + M.m33 * z

/-- A matrix of determinant one is injective on vectors. -/
lemma eq_zero_of_ap_eq_zero {M : Mat3} (hM : M.det = 1) {x y z : ℤ}
    (h1 : M.ap1 x y z = 0) (h2 : M.ap2 x y z = 0) (h3 : M.ap3 x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [ap1, ap2, ap3, det] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (M.m22 * M.m33 - M.m23 * M.m32) * h1 - (M.m12 * M.m33 - M.m13 * M.m32) * h2 +
      (M.m12 * M.m23 - M.m13 * M.m22) * h3 - x * hM
  · linear_combination -(M.m21 * M.m33 - M.m23 * M.m31) * h1 +
      (M.m11 * M.m33 - M.m13 * M.m31) * h2 -
      (M.m11 * M.m23 - M.m13 * M.m21) * h3 - y * hM
  · linear_combination (M.m21 * M.m32 - M.m22 * M.m31) * h1 - (M.m11 * M.m32 - M.m12 * M.m31) * h2 +
      (M.m11 * M.m22 - M.m12 * M.m21) * h3 - z * hM

end Mat3

/-- The ternary form `a11 x² + a22 y² + a33 z² + 2 a12 x y + 2 a13 x z + 2 a23 y z`. -/
@[ext] structure TForm where
  /-- The coefficient of `x²`. -/
  a11 : ℤ
  /-- The coefficient of `y²`. -/
  a22 : ℤ
  /-- The coefficient of `z²`. -/
  a33 : ℤ
  /-- Half the coefficient of `x y`. -/
  a12 : ℤ
  /-- Half the coefficient of `x z`. -/
  a13 : ℤ
  /-- Half the coefficient of `y z`. -/
  a23 : ℤ

namespace TForm

variable (f : TForm)

/-- The associated symmetric bilinear form. -/
def bil (x y z x' y' z' : ℤ) : ℤ :=
  f.a11 * x * x' + f.a22 * y * y' + f.a33 * z * z' + f.a12 * (x * y' + y * x') +
    f.a13 * (x * z' + z * x') + f.a23 * (y * z' + z * y')

/-- Value of the form at `(x, y, z)`. -/
def eval (x y z : ℤ) : ℤ := f.bil x y z x y z

/-- Determinant of the coefficient matrix. -/
def det : ℤ :=
  f.a11 * (f.a22 * f.a33 - f.a23 ^ 2) - f.a12 * (f.a12 * f.a33 - f.a23 * f.a13) +
    f.a13 * (f.a12 * f.a23 - f.a22 * f.a13)

/-- Positive definiteness. -/
def PosDef : Prop := ∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → 0 < f.eval x y z

/-- The form `v ↦ f (M v)`. -/
def subst (M : Mat3) : TForm where
  a11 := f.bil M.m11 M.m21 M.m31 M.m11 M.m21 M.m31
  a22 := f.bil M.m12 M.m22 M.m32 M.m12 M.m22 M.m32
  a33 := f.bil M.m13 M.m23 M.m33 M.m13 M.m23 M.m33
  a12 := f.bil M.m11 M.m21 M.m31 M.m12 M.m22 M.m32
  a13 := f.bil M.m11 M.m21 M.m31 M.m13 M.m23 M.m33
  a23 := f.bil M.m12 M.m22 M.m32 M.m13 M.m23 M.m33

@[simp] lemma eval_subst (M : Mat3) (x y z : ℤ) :
    (f.subst M).eval x y z = f.eval (M.ap1 x y z) (M.ap2 x y z) (M.ap3 x y z) := by
  simp only [subst, eval, bil, Mat3.ap1, Mat3.ap2, Mat3.ap3]; ring

lemma det_subst (M : Mat3) : (f.subst M).det = f.det * M.det ^ 2 := by
  simp only [subst, det, bil, Mat3.det]; ring

lemma subst_subst (M N : Mat3) : (f.subst M).subst N = f.subst (M.mul N) := by
  ext <;> simp only [subst, bil, Mat3.mul] <;> ring

lemma PosDef.subst {f : TForm} (hf : f.PosDef) {M : Mat3} (hM : M.det = 1) :
    (f.subst M).PosDef := by
  intro x y z hxyz
  rw [eval_subst]
  apply hf
  intro h
  exact hxyz (Mat3.eq_zero_of_ap_eq_zero hM h.1 h.2.1 h.2.2)

lemma PosDef.a11_pos {f : TForm} (hf : f.PosDef) : 0 < f.a11 := by
  simpa [eval, bil] using hf 1 0 0 (by simp)

end TForm

/-- Every primitive vector is the first column of a matrix of determinant one. -/
lemma exists_mat3_of_gcd_eq_one {x y z : ℤ} (h : Int.gcd (Int.gcd x y) z = 1) :
    ∃ M : Mat3, M.m11 = x ∧ M.m21 = y ∧ M.m31 = z ∧ M.det = 1 := by
  by_cases ha : Int.gcd x y = 0
  · have hx : x = 0 := Int.gcd_eq_zero_iff.mp ha |>.1
    have hy : y = 0 := Int.gcd_eq_zero_iff.mp ha |>.2
    rw [ha] at h
    have hz : z ^ 2 = 1 := by
      have : z.natAbs = 1 := by simpa using h
      rcases Int.natAbs_eq z with h' | h' <;> rw [h'] <;> simp [this]
    exact ⟨⟨0, 0, -1, 0, z, 0, z, 0, 0⟩, hx.symm, hy.symm, rfl, by simp [Mat3.det]; linarith⟩
  · set a : ℤ := (Int.gcd x y : ℤ) with hadef
    obtain ⟨p, hp⟩ : (a : ℤ) ∣ x := Int.gcd_dvd_left x y
    obtain ⟨q, hq⟩ : (a : ℤ) ∣ y := Int.gcd_dvd_right x y
    have hpq : Int.gcd p q = 1 := by
      have ha0 : (0 : ℤ) < a := by rw [hadef]; exact_mod_cast Nat.pos_of_ne_zero ha
      have : Int.gcd x y = Int.gcd x y * Int.gcd p q := by
        conv_lhs => rw [hp, hq]
        rw [Int.gcd_mul_left]; simp [hadef]
      have hg : 0 < Int.gcd x y := Nat.pos_of_ne_zero ha
      nlinarith [Nat.pos_of_ne_zero ha]
    -- Bézout for `p, q` and for `a, z`
    have b1 := Int.gcd_eq_gcd_ab p q
    have b2 := Int.gcd_eq_gcd_ab a z
    have haz : Int.gcd a z = 1 := h
    rw [hpq] at b1; rw [haz] at b2
    set s := p.gcdA q; set r := -(p.gcdB q)
    set l := a.gcdA z; set k := -(a.gcdB z)
    refine ⟨⟨a * p, k * p, -r, a * q, k * q, -s, z, l, 0⟩, hp.symm, hq.symm, rfl, ?_⟩
    simp only [Mat3.det]
    push_cast at b1 b2
    linear_combination (-(a * l - z * k)) * b1 - b2

namespace Mat3

/-- The adjugate matrix. -/
def adj (M : Mat3) : Mat3 where
  m11 := M.m22 * M.m33 - M.m23 * M.m32
  m12 := -(M.m12 * M.m33 - M.m13 * M.m32)
  m13 := M.m12 * M.m23 - M.m13 * M.m22
  m21 := -(M.m21 * M.m33 - M.m23 * M.m31)
  m22 := M.m11 * M.m33 - M.m13 * M.m31
  m23 := -(M.m11 * M.m23 - M.m13 * M.m21)
  m31 := M.m21 * M.m32 - M.m22 * M.m31
  m32 := -(M.m11 * M.m32 - M.m12 * M.m31)
  m33 := M.m11 * M.m22 - M.m12 * M.m21

lemma ap_adj {M : Mat3} (hM : M.det = 1) (x y z : ℤ) :
    M.ap1 (M.adj.ap1 x y z) (M.adj.ap2 x y z) (M.adj.ap3 x y z) = x ∧
      M.ap2 (M.adj.ap1 x y z) (M.adj.ap2 x y z) (M.adj.ap3 x y z) = y ∧
      M.ap3 (M.adj.ap1 x y z) (M.adj.ap2 x y z) (M.adj.ap3 x y z) = z := by
  simp only [adj, ap1, ap2, ap3, det] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x * hM
  · linear_combination y * hM
  · linear_combination z * hM

end Mat3

namespace TForm

variable (f : TForm)

/-- Scaling a vector scales the value by the square. -/
lemma eval_smul (g x y z : ℤ) : f.eval (g * x) (g * y) (g * z) = g ^ 2 * f.eval x y z := by
  simp only [eval, bil]; ring

/-- A positive definite form attains a least value on nonzero vectors, at a primitive vector. -/
lemma exists_min {f : TForm} (hf : f.PosDef) :
    ∃ x y z : ℤ, Int.gcd (Int.gcd x y) z = 1 ∧
      ∀ x' y' z' : ℤ, ¬ (x' = 0 ∧ y' = 0 ∧ z' = 0) → f.eval x y z ≤ f.eval x' y' z' := by
  classical
  have hex : ∃ k : ℕ, ∃ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ f.eval x y z = k :=
    ⟨(f.eval 1 0 0).toNat, 1, 0, 0, by simp, by
      have := hf 1 0 0 (by simp); omega⟩
  obtain ⟨x, y, z, hne, hk⟩ := Nat.find_spec hex
  have hmin : ∀ x' y' z' : ℤ, ¬ (x' = 0 ∧ y' = 0 ∧ z' = 0) → f.eval x y z ≤ f.eval x' y' z' := by
    intro x' y' z' hne'
    have hpos := hf x' y' z' hne'
    have := Nat.find_min' hex ⟨x', y', z', hne', (Int.toNat_of_nonneg hpos.le).symm⟩
    rw [hk]; omega
  refine ⟨x, y, z, ?_, hmin⟩
  -- primitivity: dividing by the gcd would give a smaller value
  set g := Int.gcd (Int.gcd x y) z with hg
  by_contra hg1
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, Int.gcd_eq_zero_iff] at h0
    have h1 : Int.gcd x y = 0 := by exact_mod_cast h0.1
    rw [Int.gcd_eq_zero_iff] at h1
    exact hne ⟨h1.1, h1.2, h0.2⟩
  have hg2 : 2 ≤ g := by omega
  obtain ⟨x1, hx1⟩ : (g : ℤ) ∣ x := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left x y)
  obtain ⟨y1, hy1⟩ : (g : ℤ) ∣ y := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right x y)
  obtain ⟨z1, hz1⟩ : (g : ℤ) ∣ z := Int.gcd_dvd_right _ _
  have hne1 : ¬ (x1 = 0 ∧ y1 = 0 ∧ z1 = 0) := by
    rintro ⟨h1, h2, h3⟩; exact hne ⟨by simp [hx1, h1], by simp [hy1, h2], by simp [hz1, h3]⟩
  have hle := hmin x1 y1 z1 hne1
  have heq : f.eval x y z = (g : ℤ) ^ 2 * f.eval x1 y1 z1 := by
    rw [hx1, hy1, hz1, eval_smul]
  have hpos := hf x1 y1 z1 hne1
  have hg2' : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hg2 : (2 : ℤ) ≤ g)]
  nlinarith

/-- Completing the square in the first variable. -/
def rest : BForm where
  a := f.a11 * f.a22 - f.a12 ^ 2
  b := f.a11 * f.a23 - f.a12 * f.a13
  c := f.a11 * f.a33 - f.a13 ^ 2

lemma mul_eval_eq (x y z : ℤ) :
    f.a11 * f.eval x y z = (f.a11 * x + f.a12 * y + f.a13 * z) ^ 2 + f.rest.eval y z := by
  simp only [eval, bil, rest, BForm.eval]; ring

lemma rest_det : f.rest.det = f.a11 * f.det := by
  simp only [rest, BForm.det, det]; ring

lemma PosDef.rest {f : TForm} (hf : f.PosDef) : f.rest.PosDef := by
  intro y z hyz
  have ha := hf.a11_pos
  have hne : ¬ (-(f.a12 * y + f.a13 * z) = 0 ∧ f.a11 * y = 0 ∧ f.a11 * z = 0) := by
    rintro ⟨-, h2, h3⟩
    have hy : y = 0 := (Int.mul_eq_zero.mp h2).resolve_left ha.ne'
    have hz : z = 0 := (Int.mul_eq_zero.mp h3).resolve_left ha.ne'
    exact hyz (by rw [hy, hz])
  have hpos := hf _ _ _ hne
  have key := f.mul_eval_eq (-(f.a12 * y + f.a13 * z)) (f.a11 * y) (f.a11 * z)
  have e : f.rest.eval (f.a11 * y) (f.a11 * z) = f.a11 ^ 2 * f.rest.eval y z := by
    simp only [BForm.eval]; ring
  rw [e] at key
  have : 0 < f.a11 * f.eval (-(f.a12 * y + f.a13 * z)) (f.a11 * y) (f.a11 * z) := mul_pos ha hpos
  nlinarith

/-- **Theorem 1.3 of Nathanson.** A positive definite ternary form of determinant one takes only
sums of three squares. -/
theorem eval_eq_sum_three_sq {f : TForm} (hf : f.PosDef) (hdet : f.det = 1) (x y z : ℤ) :
    ∃ u v w : ℤ, f.eval x y z = u ^ 2 + v ^ 2 + w ^ 2 := by
  obtain ⟨x0, y0, z0, hprim, hmin⟩ := exists_min hf
  obtain ⟨M, h1, h2, h3, hM⟩ := exists_mat3_of_gcd_eq_one hprim
  set g := f.subst M with hg
  have hgpos : g.PosDef := hf.subst hM
  have hgdet : g.det = 1 := by rw [hg, det_subst, hdet, hM]; ring
  have hga : g.a11 = f.eval x0 y0 z0 := by
    have := f.eval_subst M 1 0 0
    simp only [Mat3.ap1, Mat3.ap2, Mat3.ap3, mul_one, mul_zero, add_zero, h1, h2, h3] at this
    rw [← this]; simp [hg, eval, subst, bil]
  -- `g` has the same minimum, attained at `(1, 0, 0)`
  have hgmin : ∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → g.a11 ≤ g.eval x y z := by
    intro x y z hne
    rw [hga, hg, eval_subst]
    apply hmin
    intro h0
    exact hne (Mat3.eq_zero_of_ap_eq_zero hM h0.1 h0.2.1 h0.2.2)
  set m := g.a11 with hm
  have hm0 : 0 < m := hgpos.a11_pos
  -- the binary form left after completing the square has determinant `m`
  have hGdet : g.rest.det = m := by rw [rest_det, hgdet]; ring
  obtain ⟨y1, z1, hyz1, hsmall⟩ := BForm.exists_small_value hgpos.rest
  rw [hGdet] at hsmall
  obtain ⟨x1, hx1⟩ : ∃ t : ℤ, 2 * |m * t + (g.a12 * y1 + g.a13 * z1)| ≤ m := by
    set c := g.a12 * y1 + g.a13 * z1
    refine ⟨-(c / m) - (if 2 * (c % m) ≤ m then 0 else 1), ?_⟩
    have e1 := Int.emod_add_mul_ediv c m
    have e2 := Int.emod_nonneg c hm0.ne'
    have e3 := Int.emod_lt_of_pos c hm0
    split_ifs with hc
    · have e : m * (-(c / m) - 0) + c = c % m := by linarith
      rw [e, abs_of_nonneg e2]; linarith
    · have e : m * (-(c / m) - 1) + c = c % m - m := by linarith
      rw [e, abs_of_neg (by linarith)]; linarith
  have hne1 : ¬ (x1 = 0 ∧ y1 = 0 ∧ z1 = 0) := by
    rintro ⟨-, h2, h3⟩; exact hyz1 (by rw [h2, h3])
  have hge := hgmin x1 y1 z1 hne1
  have key := g.mul_eval_eq x1 y1 z1
  set S := g.a11 * x1 + g.a12 * y1 + g.a13 * z1 with hS
  have hS2 : 4 * S ^ 2 ≤ m ^ 2 := by
    have : (2 * |S|) ^ 2 ≤ m ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [show S = m * x1 + (g.a12 * y1 + g.a13 * z1) by rw [hS]; ring]; exact hx1
    nlinarith [sq_abs S]
  set G1 := g.rest.eval y1 z1
  have hG1 : 3 * m ^ 2 ≤ 4 * G1 := by nlinarith
  have hm1 : m = 1 := by
    have hG1pos : 0 ≤ G1 := by nlinarith
    have : 9 * m ^ 4 ≤ 16 * G1 ^ 2 := by nlinarith
    have : 27 * m ^ 3 ≤ 64 := by nlinarith
    nlinarith
  -- now `g x y z = (x + a12 y + a13 z)² + G y z` with `G` of determinant one
  have hGdet1 : g.rest.det = 1 := by rw [hGdet, hm1]
  have hadj := Mat3.ap_adj hM x y z
  set N := M.adj
  obtain ⟨u, v, huv⟩ :=
    BForm.eval_eq_sq_add_sq hgpos.rest hGdet1 (N.ap2 x y z) (N.ap3 x y z)
  refine ⟨g.a11 * N.ap1 x y z + g.a12 * N.ap2 x y z + g.a13 * N.ap3 x y z, u, v, ?_⟩
  have hk := g.mul_eval_eq (N.ap1 x y z) (N.ap2 x y z) (N.ap3 x y z)
  rw [← hm, hm1, one_mul, huv] at hk
  have hfx : f.eval x y z = g.eval (N.ap1 x y z) (N.ap2 x y z) (N.ap3 x y z) := by
    rw [hg, eval_subst, hadj.1, hadj.2.1, hadj.2.2]
  rw [hfx, hk, ← hm, hm1]; ring

/-- Sylvester's criterion for binary forms. -/
lemma _root_.Nat.SumThreeSquares.BForm.posDef_of {f : BForm} (ha : 0 < f.a) (hd : 0 < f.det) :
    f.PosDef := by
  intro x y hxy
  have key : f.a * f.eval x y = (f.a * x + f.b * y) ^ 2 + f.det * y ^ 2 := by
    simp only [BForm.eval, BForm.det]; ring
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by rintro rfl; exact hxy (by rw [hy])
    have : 0 < f.a * f.eval x y := by
      rw [key, hy]
      have : (f.a * x + f.b * 0) ^ 2 + f.det * 0 ^ 2 = (f.a * x) ^ 2 := by ring
      rw [this]; positivity
    exact pos_of_mul_pos_right this ha.le
  · have : 0 < f.a * f.eval x y := by
      rw [key]; have := pow_pos (abs_pos.mpr hy) 2; rw [sq_abs] at this; positivity
    exact pos_of_mul_pos_right this ha.le

/-- Sylvester's criterion for ternary forms. -/
lemma posDef_of_minors {f : TForm} (h1 : 0 < f.a11) (h2 : 0 < f.a11 * f.a22 - f.a12 ^ 2)
    (h3 : 0 < f.det) : f.PosDef := by
  have hr : f.rest.PosDef := BForm.posDef_of h2 (by rw [rest_det]; positivity)
  intro x y z hxyz
  have key := f.mul_eval_eq x y z
  by_cases hyz : (y, z) = (0, 0)
  · simp only [Prod.mk.injEq] at hyz
    have hx : x ≠ 0 := fun hx => hxyz ⟨hx, hyz.1, hyz.2⟩
    have : 0 < f.a11 * f.eval x y z := by
      rw [key, hyz.1, hyz.2]
      have : (f.a11 * x + f.a12 * 0 + f.a13 * 0) ^ 2 + f.rest.eval 0 0 = (f.a11 * x) ^ 2 := by
        simp only [BForm.eval]; ring
      rw [this]; positivity
    exact pos_of_mul_pos_right this h1.le
  · have := hr y z hyz
    have : 0 < f.a11 * f.eval x y z := by rw [key]; positivity
    exact pos_of_mul_pos_right this h1.le

/-- **Lemma 1.7 of Nathanson.** If `-d` is a square modulo `d n - 1`, in the form
`x² + d = y (d n - 1)`, then `n` is a sum of three squares. -/
theorem sum_three_sq_of_sq_add_eq {n d x y : ℤ} (hn : 2 ≤ n) (hd : 0 < d)
    (h : x ^ 2 + d = y * (d * n - 1)) : ∃ u v w : ℤ, n = u ^ 2 + v ^ 2 + w ^ 2 := by
  have ha : 0 < d * n - 1 := by nlinarith
  have hy : 0 < y := by
    by_contra hy; push Not at hy
    have : y * (d * n - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy ha.le
    nlinarith [sq_nonneg x]
  let f : TForm := ⟨y, d * n - 1, n, x, 1, 0⟩
  have hdet : f.det = 1 := by simp only [f, det]; linear_combination (-n) * h
  have hf : f.PosDef := posDef_of_minors (show 0 < y from hy)
    (by simp only [f]; nlinarith) (by rw [hdet]; norm_num)
  obtain ⟨u, v, w, huvw⟩ := eval_eq_sum_three_sq hf hdet 0 0 1
  exact ⟨u, v, w, by rw [← huvw]; simp [f, eval, bil]⟩

end TForm

end Nat.SumThreeSquares

namespace Nat.SumThreeSquares

/-- If `-d` is a square modulo the prime `p`, then `x² + d = y p` for some integers `x, y`. -/
lemma exists_sq_add_eq_mul {p : ℕ} [hp : Fact p.Prime] {d : ℤ} (hd : (d : ZMod p) ≠ 0)
    (h : jacobiSym (-d) p = 1) : ∃ x y : ℤ, x ^ 2 + d = y * p := by
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have hd' : ((-d : ℤ) : ZMod p) ≠ 0 := by push_cast; exact neg_ne_zero.mpr hd
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hd').mp h
  have hdvd : (p : ℤ) ∣ (r.val : ℤ) ^ 2 + d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr]; push_cast; ring
  obtain ⟨y, hy⟩ := hdvd
  exact ⟨r.val, y, by rw [hy]; ring⟩

/-- **Lemma 1.8 of Nathanson.** Every `n ≡ 2 (mod 4)` is a sum of three squares. -/
theorem sum_three_sq_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    ∃ u v w : ℤ, (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  have hcop : (n - 1).Coprime (4 * n) := by
    have hodd : Odd (n - 1) := by rw [Nat.odd_iff]; omega
    have h4 : (n - 1).Coprime 4 := by
      simpa using Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hodd)
    have hn' : (n - 1).Coprime n := by
      have := (Nat.coprime_self_add_right (m := n - 1) (n := 1)).mpr (Nat.coprime_one_right _)
      rwa [show n - 1 + 1 = n by omega] at this
    exact Nat.Coprime.mul_right h4 hn'
  obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : 4 * n ≠ 0) hcop
  have := Fact.mk hp
  obtain ⟨j, hj⟩ : 4 * n ∣ p - (n - 1) := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  set d := 4 * j + 1 with hd
  have hpd : p + 1 = n * d := by
    have : p = (n - 1) + 4 * n * j := by omega
    rw [this, hd]; zify [(by omega : 1 ≤ n)]; ring
  have hp4 : p % 4 = 1 := by
    have : p = (n - 1) + 4 * (n * j) := by rw [← mul_assoc]; omega
    generalize n * j = t at this
    omega
  have hd4 : d % 4 = 1 := by omega
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  -- `-d` is a square modulo `p`
  have hJ : jacobiSym (-(d : ℤ)) p = 1 := by
    rw [show (-(d : ℤ)) = -1 * d by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hpodd,
      ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd]
    have : jacobiSym (p : ℤ) d = jacobiSym (-1) d := by
      apply jacobiSym.mod_left'
      have : (p : ℤ) = -1 + d * n := by
        have := congrArg (fun t : ℕ => (t : ℤ)) hpd; push_cast at this; linarith
      rw [this, Int.add_mul_emod_self_left]
    rw [this, jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd4]
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : ((p + 1 : ℕ) : ZMod p) = 0 := by
      rw [hpd]; push_cast; push_cast at h0; rw [h0, mul_zero]
    push_cast at this
    simp at this
  obtain ⟨x, y, hxy⟩ := exists_sq_add_eq_mul hd0 hJ
  apply TForm.sum_three_sq_of_sq_add_eq (n := n) (d := d) (x := x) (y := y) (by exact_mod_cast hn2)
    (by positivity)
  rw [hxy]
  congr 1
  have := congrArg (fun t : ℕ => (t : ℤ)) hpd; push_cast at this; linarith

/-- **Lemma 1.9 of Nathanson.** Every `n ≡ 1, 3, 5 (mod 8)` is a sum of three squares. -/
theorem sum_three_sq_of_mod_eight {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5) :
    ∃ u v w : ℤ, (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2 := by
  rcases Nat.lt_or_ge n 2 with hlt | hn2
  · exact ⟨1, 0, 0, by interval_cases n <;> simp_all⟩
  -- `c = 1` if `n ≡ 3 (mod 8)`, else `c = 3`; then `k = (c n - 1) / 2`
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (n % 8 = 3 ∧ c = 1) ∨ (n % 8 ≠ 3 ∧ c = 3) := by
    by_cases h : n % 8 = 3
    · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨h, rfl⟩⟩
  have hc1 : 1 ≤ c := by omega
  have hcn1 : 1 ≤ c * n := by nlinarith
  set k := (c * n - 1) / 2 with hk
  have key : (n % 8 ≠ 5 ∧ k % 4 = 1) ∨ (n % 8 = 5 ∧ c = 3 ∧ k % 4 = 3) := by
    rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> omega
  have h2k : 2 * k + 1 = c * n := by rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> omega
  have hcop : k.Coprime (4 * n) := by
    have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    have h4 : k.Coprime 4 := by
      simpa using Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hodd)
    have hkn : k.Coprime n := by
      apply Nat.Coprime.symm
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have h1 : n.gcd k ∣ c * n := Dvd.dvd.mul_left (Nat.gcd_dvd_left n k) c
      have h2 : n.gcd k ∣ 2 * k := Dvd.dvd.mul_left (Nat.gcd_dvd_right n k) 2
      have : c * n - 2 * k = 1 := by omega
      rw [← this]; exact Nat.dvd_sub h1 h2
    exact Nat.Coprime.mul_right h4 hkn
  obtain ⟨p, hpn, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (k + n) (by omega : 4 * n ≠ 0) hcop
  have := Fact.mk hp
  obtain ⟨j, hj⟩ : 4 * n ∣ p - k := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have hpk : p = k + 4 * (n * j) := by rw [← mul_assoc]; omega
  set d := 8 * j + c with hd
  have hpd : 2 * p + 1 = d * n := by
    rw [hpk, hd]; linear_combination h2k
  have hp4 : p % 4 = k % 4 := by generalize n * j = t at hpk; omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by rw [hd]; omega)
  have hd8 : d % 8 = c := by rw [hd]; omega
  -- `J(p | d) = J(-1 | d) J(2 | d)`, since `2 p ≡ -1 (mod d)`
  have hpd' : jacobiSym (p : ℤ) d = jacobiSym (-1) d * jacobiSym 2 d := by
    have hcp : Int.gcd 2 d = 1 := by
      have := Nat.coprime_two_left.mpr hdodd
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]; exact this
    have h2p : jacobiSym (2 * p) d = jacobiSym (-1) d := by
      apply jacobiSym.mod_left'
      have : (2 * p : ℤ) = -1 + d * n := by
        have := congrArg (fun t : ℕ => (t : ℤ)) hpd; push_cast at this; linarith
      rw [this, Int.add_mul_emod_self_left]
    rw [jacobiSym.mul_left] at h2p
    have hsq := jacobiSym.sq_one hcp
    calc jacobiSym (p : ℤ) d = jacobiSym 2 d ^ 2 * jacobiSym (p : ℤ) d := by rw [hsq, one_mul]
      _ = (jacobiSym 2 d * jacobiSym (p : ℤ) d) * jacobiSym 2 d := by ring
      _ = _ := by rw [h2p]
  have hJd : jacobiSym (p : ℤ) d = 1 := by
    rw [hpd', jacobiSym.at_neg_one hdodd, jacobiSym.at_two hdodd]
    have h8 : (d : ZMod 8) = (c : ZMod 8) := by
      rw [← ZMod.natCast_mod d 8, hd8]
    have h4 : (d : ZMod 4) = (c : ZMod 4) := by
      rw [← ZMod.natCast_mod d 4, show d % 4 = c % 4 by omega, ZMod.natCast_mod]
    rw [h8, h4]; rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hJ : jacobiSym (-(d : ℤ)) p = 1 := by
    rw [show (-(d : ℤ)) = -1 * d by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hpodd]
    rcases key with ⟨h5, hk1⟩ | ⟨h5, hc3, hk3⟩
    swap
    · have hp3 : p % 4 = 3 := by omega
      have hd3 : d % 4 = 3 := by omega
      rw [jacobiSym.quadratic_reciprocity_three_mod_four hd3 hp3, hJd,
        ZMod.χ₄_nat_three_mod_four hp3]; norm_num
    · have hp1 : p % 4 = 1 := by omega
      rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul,
        ← jacobiSym.quadratic_reciprocity_one_mod_four hp1 hdodd, hJd]
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 * p + 1 : ℕ) : ZMod p) = 0 := by
      rw [hpd]; push_cast; push_cast at h0; rw [h0, zero_mul]
    push_cast at this
    simp at this
  obtain ⟨x, y, hxy⟩ := exists_sq_add_eq_mul hd0 hJ
  -- make `x` odd, so that `x² + d` is even
  obtain ⟨x', y', hxy'⟩ : ∃ x' y' : ℤ, x' ^ 2 + d = y' * (2 * p) := by
    have hdo : Odd (d : ℤ) := by exact_mod_cast hdodd
    have hpo : Odd (p : ℤ) := by exact_mod_cast hpodd
    have hcop2 : IsCoprime (2 : ℤ) p := by
      rw [Int.isCoprime_iff_gcd_eq_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
        Int.gcd_natCast_natCast]
      exact Nat.coprime_two_left.mpr hpodd
    rcases Int.even_or_odd x with hx | hx
    · refine ⟨x + p, ?_⟩
      have hev : Even ((x + p) ^ 2 + d) := by
        apply Odd.add_odd _ hdo; exact (hx.add_odd hpo).pow
      obtain ⟨t, ht⟩ : (2 * p : ℤ) ∣ (x + p) ^ 2 + d := by
        have h1 : (p : ℤ) ∣ (x + p) ^ 2 + d := ⟨y + 2 * x + p, by linear_combination hxy⟩
        exact IsCoprime.mul_dvd hcop2 (even_iff_two_dvd.mp hev) h1
      exact ⟨t, by rw [ht]; ring⟩
    · have hev : Even (x ^ 2 + d) := Odd.add_odd hx.pow hdo
      obtain ⟨t, ht⟩ : (2 * p : ℤ) ∣ x ^ 2 + d := by
        exact IsCoprime.mul_dvd hcop2 (even_iff_two_dvd.mp hev) ⟨y, by rw [hxy]; ring⟩
      exact ⟨x, t, by rw [ht]; ring⟩
  apply TForm.sum_three_sq_of_sq_add_eq (n := n) (d := d) (x := x') (y := y')
    (by exact_mod_cast hn2) (by positivity)
  rw [hxy']
  congr 1
  have := congrArg (fun t : ℕ => (t : ℤ)) hpd; push_cast at this; linarith

/-- Sums of three squares, in natural numbers. -/
lemma natAbs_sum {n : ℕ} {u v w : ℤ} (h : (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2) :
    ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2 :=
  ⟨u.natAbs, v.natAbs, w.natAbs, by zify; simp only [sq_abs]; exact h⟩

/-- A number of the form `4ᵃ (8 k + 7)` is not a sum of three squares. -/
lemma not_sum_three_sq (a k : ℕ) : ¬ ∃ x y z : ℕ, 4 ^ a * (8 * k + 7) = x ^ 2 + y ^ 2 + z ^ 2 := by
  induction a generalizing k with
  | zero =>
    rintro ⟨x, y, z, h⟩
    have h8 := congrArg (· % 8) h
    simp only [pow_zero, one_mul] at h8
    have : (x ^ 2 + y ^ 2 + z ^ 2) % 8 =
        ((x % 8) ^ 2 % 8 + (y % 8) ^ 2 % 8 + (z % 8) ^ 2 % 8) % 8 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [this] at h8
    have hx := Nat.mod_lt x (by norm_num : 8 > 0)
    have hy := Nat.mod_lt y (by norm_num : 8 > 0)
    have hz := Nat.mod_lt z (by norm_num : 8 > 0)
    interval_cases (x % 8) <;> interval_cases (y % 8) <;> interval_cases (z % 8) <;> omega
  | succ a ih =>
    rintro ⟨x, y, z, h⟩
    -- the sum is divisible by `4`, so all three are even
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by rw [← h, pow_succ]; simp [Nat.mul_mod]
    have : (x ^ 2 + y ^ 2 + z ^ 2) % 4 =
        ((x % 4) ^ 2 % 4 + (y % 4) ^ 2 % 4 + (z % 4) ^ 2 % 4) % 4 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [this] at h4
    have hx : x % 2 = 0 := by
      have := Nat.mod_lt x (by norm_num : 4 > 0); have := Nat.mod_lt y (by norm_num : 4 > 0)
      have := Nat.mod_lt z (by norm_num : 4 > 0)
      interval_cases hx4 : (x % 4) <;> interval_cases (y % 4) <;> interval_cases (z % 4) <;> omega
    have hy : y % 2 = 0 := by
      have := Nat.mod_lt x (by norm_num : 4 > 0); have := Nat.mod_lt y (by norm_num : 4 > 0)
      have := Nat.mod_lt z (by norm_num : 4 > 0)
      interval_cases (x % 4) <;> interval_cases hy4 : (y % 4) <;> interval_cases (z % 4) <;> omega
    have hz : z % 2 = 0 := by
      have := Nat.mod_lt x (by norm_num : 4 > 0); have := Nat.mod_lt y (by norm_num : 4 > 0)
      have := Nat.mod_lt z (by norm_num : 4 > 0)
      interval_cases (x % 4) <;> interval_cases (y % 4) <;> interval_cases hz4 : (z % 4) <;> omega
    obtain ⟨x', rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
    obtain ⟨y', rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy
    obtain ⟨z', rfl⟩ : 2 ∣ z := Nat.dvd_of_mod_eq_zero hz
    exact ih k ⟨x', y', z', by rw [pow_succ] at h; linarith⟩

/-- **Legendre's three-square theorem.** A natural number is a sum of three squares if and only if
it is not of the form `4ᵃ (8 k + 7)`. -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2) ↔ ¬ ∃ a k : ℕ, n = 4 ^ a * (8 * k + 7) := by
  constructor
  · rintro ⟨x, y, z, h⟩ ⟨a, k, rfl⟩
    exact not_sum_three_sq a k ⟨x, y, z, h⟩
  · intro hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, 0, 0, by simp⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero h4
      have hm : ¬ ∃ a k : ℕ, m = 4 ^ a * (8 * k + 7) := by
        rintro ⟨a, k, rfl⟩; exact hn ⟨a + 1, k, by ring⟩
      obtain ⟨x, y, z, h⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by rw [h]; ring⟩
    · have h7 : n % 8 ≠ 7 := by
        intro h7; exact hn ⟨0, n / 8, by omega⟩
      by_cases h2 : n % 4 = 2
      · obtain ⟨u, v, w, h⟩ := sum_three_sq_of_mod_four_eq_two h2
        exact natAbs_sum h
      · obtain ⟨u, v, w, h⟩ := sum_three_sq_of_mod_eight (n := n) (by omega)
        exact natAbs_sum h

end Nat.SumThreeSquares

/-- **Legendre's three-square theorem**: a natural number is a sum of three squares if and only if
it is not of the form `4 ^ a * (8 * k + 7)`. -/
theorem Nat.sum_three_squares_iff {n : ℕ} :
    (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) ↔ ∀ a k : ℕ, n ≠ 4 ^ a * (8 * k + 7) := by
  rw [show (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) ↔ ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2 from
    by simp only [eq_comm], Nat.SumThreeSquares.sum_three_sq_iff]
  push Not
  rfl
