/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Data.List.DropRight
public meta import Mathlib.Data.ZMod.Basic
public meta import Qq
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Arithmetic modulo a prime and a polynomial

`mulModCheck` checks a product of polynomials modulo a prime `p` and a polynomial `f` on lists of
coefficients, by evaluating both sides of an equation over `ℕ` at one large number.
`evalMul`, `evalPow` and `proveEqX?` use it to prove products, powers and equations in `𝔽ₚ[X]/(f)`.
-/

open Polynomial

public meta section

namespace Mathlib.Tactic.PolynomialIrred

/- This section is copied from `Mathlib.Tactic.RealRootCount.SturmCertificate`, with `ℚ`
generalised to `K`.
TODO: refactor the two files to share it. -/

variable {R : Type*}

/-- The last entry of `p`, or `0` for `[]`. When it is nonzero, it is the leading coefficient of
the polynomial that `p` represents.

`coeffLead p ≠ 0 → (ofCoeffList p).leadingCoeff = coeffLead p` -/
def coeffLead [Zero R] (p : List R) : R := p.getLastD 0

/-- The coefficient list of `c • p + q`.

`ofCoeffList (coeffAddSmul c p q) = c • ofCoeffList p + ofCoeffList q` -/
def coeffAddSmul [Semiring R] (c : R) : List R → List R → List R
  | [], q => q
  | x :: p, [] => c * x :: coeffAddSmul c p []
  | x :: p, y :: q => (c * x + y) :: coeffAddSmul c p q

/-- The coefficient list of `p * q`.

`ofCoeffList (coeffMul p q) = ofCoeffList p * ofCoeffList q` -/
def coeffMul [Semiring R] (p q : List R) : List R :=
  p.foldr (fun c acc => coeffAddSmul c q (0 :: acc)) []

-- These are the classes that `ZMod p` has for every `p`, so that the tactic needs no
-- `Fact p.Prime` to compute in `ZMod p`.
variable {K : Type*} [CommRing K] [Inv K] [DecidableEq K]

/-- Compute the division of the polynomials that `p` and `q` represent, when `K` is a field.

Returns `(quot, rem)` which satisfies `p = quot * q + rem` and `rem` has lower degree than `q`.
Division by the zero polynomial is defined as: `divMod p [] = ([], p)`. -/
def divMod (p q : List K) : List K × List K := Id.run do
  let q := q.rdropWhile (· == 0)
  if q.isEmpty then return ([], p.rdropWhile (· == 0))
  let mut rem := p.rdropWhile (· == 0)
  let mut quot : List K := []
  for _ in [0:rem.length + 1 - q.length] do
    if rem.length < q.length then break
    let c := coeffLead rem * (coeffLead q)⁻¹
    let shift := List.replicate (rem.length - q.length) 0
    quot := coeffAddSmul c (shift ++ [1]) quot
    rem := (coeffAddSmul (-c) (shift ++ q) rem).rdropWhile (· == 0)
  return (quot, rem)

end Mathlib.Tactic.PolynomialIrred

end

public section

namespace Polynomial

/-! ### Polynomials over `ℕ` from their values

The coefficients of a polynomial over `ℕ` are the digits in base `b` of its value at `b` when they
are below `b`, which holds when its value at `1` is below `b`. `mulModCheck` relies on this. -/

-- TODO: move this section to a shared file.

theorem eval_ofCoeffList_eq_ofDigits (l : List ℕ) (b : ℕ) :
    (ofCoeffList l).eval b = Nat.ofDigits b l := by
  induction l <;> simp_all [ofCoeffList_cons, Nat.ofDigits_cons]

/-- The digits in base `b` of the value at `b` of a polynomial over `ℕ` with coefficients below
`b` are its coefficients. -/
theorem digits_eval {b : ℕ} {p : ℕ[X]} (hp : ∀ i, p.coeff i < b) :
    Nat.digits b (p.eval b) = p.coeffList.reverse := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  have hb : 1 < b := (Nat.one_le_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0)).trans_lt (hp _)
  conv_lhs => rw [← ofCoeffList_reverse_coeffList p, eval_ofCoeffList_eq_ofDigits]
  refine Nat.digits_ofDigits b hb _ (fun c hc ↦ ?_) fun _ ↦ by simpa using h0
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [List.getElem_eq_getD 0, ← coeff_ofCoeffList, ofCoeffList_reverse_coeffList]
  exact hp i

theorem coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : i ∈ p.support
  · simpa [eval_eq_sum, Polynomial.sum] using Finset.single_le_sum_of_canonicallyOrdered hi
  · simp [notMem_support_iff.mp hi]

/-- Polynomials over `ℕ` that agree at `b` are equal when their values at `1` are below `b`. -/
theorem eq_of_eval_eq_of_eval_one_lt {b : ℕ} {p q : ℕ[X]} (h : p.eval b = q.eval b)
    (hp : p.eval 1 < b) (hq : q.eval 1 < b) : p = q := by
  rw [← ofCoeffList_reverse_coeffList p, ← ofCoeffList_reverse_coeffList q,
    ← digits_eval fun i ↦ (coeff_le_eval_one p i).trans_lt hp,
    ← digits_eval fun i ↦ (coeff_le_eval_one q i).trans_lt hq, h]

end Polynomial

namespace Mathlib.Tactic.PolynomialIrred

/-- `mulModCheck b p f g h q r c` checks that `g * h + q * f = r + p * c` as polynomials over `ℕ`,
where `f` is reduced modulo `p`. It tests that the two sides agree at `b` and that their values at
`1` are below `b`. -/
@[expose] def mulModCheck (b p : ℕ) (f : List ℤ) (g h q r c : List ℕ) : Bool :=
  let f' := f.map fun a ↦ (a % (p : ℤ)).toNat
  Nat.ofDigits b g * Nat.ofDigits b h + Nat.ofDigits b q * Nat.ofDigits b f' ==
      Nat.ofDigits b r + p * Nat.ofDigits b c &&
    decide (g.sum * h.sum + q.sum * f'.sum < b) && decide (r.sum + p * c.sum < b)

/-- The polynomial in `𝔽ₚ[X]` with coefficients `f`. -/
noncomputable abbrev ofCoeffListZMod (p : ℕ) (f : List ℤ) : (ZMod p)[X] :=
  (ofCoeffList f).map (Int.castRingHom (ZMod p))

/-- The class of `g` in `𝔽ₚ[X]/(f)`, where `f` and `g` are lists of coefficients. -/
@[expose] noncomputable def polyMod (p : ℕ) (f : List ℤ) (g : List ℕ) :
    (ZMod p)[X] ⧸ Ideal.span {ofCoeffListZMod p f} :=
  Ideal.Quotient.mk _ ((ofCoeffList g).map (Nat.castRingHom (ZMod p)))

variable {b p : ℕ} {f : List ℤ} {g h q r c : List ℕ}

theorem polyMod_one : polyMod p f [1] = 1 := by
  simp [polyMod, ofCoeffList_cons]

theorem polyMod_X : polyMod p f [0, 1] = Ideal.Quotient.mk _ X := by
  simp [polyMod, ofCoeffList_cons]

theorem polyMod_mul_polyMod_of_mulModCheck (hp0 : p ≠ 0)
    (hc : mulModCheck b p f g h q r c = true) :
    polyMod p f g * polyMod p f h = polyMod p f r := by
  simp only [mulModCheck, Bool.and_eq_true] at hc
  have key : ofCoeffList g * ofCoeffList h +
      ofCoeffList q * ofCoeffList (f.map fun a ↦ (a % (p : ℤ)).toNat) =
        ofCoeffList r + C p * ofCoeffList c :=
    eq_of_eval_eq_of_eval_one_lt (b := b) (by simpa [eval_ofCoeffList_eq_ofDigits] using hc.1.1)
      (by simpa [eval_ofCoeffList_eq_ofDigits, Nat.ofDigits_one] using hc.1.2)
      (by simpa [eval_ofCoeffList_eq_ofDigits, Nat.ofDigits_one] using hc.2)
  have hf : (ofCoeffList (f.map fun a ↦ (a % (p : ℤ)).toNat)).map (Nat.castRingHom (ZMod p)) =
      ofCoeffListZMod p f := by
    simp [map_ofCoeffList, Function.comp_def, Int.emod_nonneg, hp0]
  simpa [polyMod, hf] using
    congrArg (fun P ↦ Ideal.Quotient.mk (Ideal.span {ofCoeffListZMod p f})
      (P.map (Nat.castRingHom (ZMod p)))) key

theorem polyMod_eq_of_mul_one_eq (hmul : polyMod p f g * polyMod p f [1] = polyMod p f r) :
    polyMod p f g = polyMod p f r := by
  rwa [polyMod_one, mul_one] at hmul

variable {M : Type*} [Monoid M] {x y z w : M} {m n : ℕ}

theorem pow_eq_of_eq_two_mul (hn : n = 2 * m) (hy : x ^ m = y) (hz : y * y = z) : x ^ n = z := by
  rw [hn, two_mul, pow_add, hy, hz]

theorem pow_eq_of_eq_two_mul_add_one (hn : n = 2 * m + 1) (hy : x ^ m = y) (hz : y * y = z)
    (hw : z * x = w) : x ^ n = w := by
  rw [hn, pow_succ, two_mul, pow_add, hy, hz, hw]

end Mathlib.Tactic.PolynomialIrred

end

public meta section

open Lean Qq

namespace Mathlib.Tactic.PolynomialIrred

/-- The inverse of `a` modulo `f` by the extended Euclidean algorithm, when they are coprime and
`K` is a field. -/
def invMod {K : Type*} [CommRing K] [Inv K] [DecidableEq K] (f a : List K) : List K := Id.run do
  let mut (r₀, r₁) := (f, a.rdropWhile (· == 0))
  let mut (t₀, t₁) : List K × List K := ([], [1])
  while !r₁.isEmpty do
    let (quot, rem) := divMod r₀ r₁
    (r₀, r₁) := (r₁, rem)
    (t₀, t₁) := (t₁, coeffAddSmul (-1) (coeffMul quot t₁) t₀)
  return coeffAddSmul (coeffLead r₀)⁻¹ t₀ []

/-- A list of coefficients as natural numbers, with a term for it. -/
structure CoeffListLit where
  /-- The coefficients, with the constant term first. -/
  coeffs : List ℕ
  /-- A term for `coeffs`. -/
  lit : Q(List ℕ)

/-- The values of the coefficients `g`, with their literal. -/
def CoeffListLit.ofZMod {p : ℕ} (g : List (ZMod p)) : CoeffListLit :=
  ⟨g.map ZMod.val, toExpr (g.map ZMod.val)⟩

/-- The coefficients of `g` modulo `p`. -/
def CoeffListLit.toZMod {p : ℕ} (g : CoeffListLit) : List (ZMod p) := g.coeffs.map Nat.cast

/- The functions below take the modulus twice. Their statements share the term `fQ` for its
integer coefficients, and their computations use the values `fp` of those coefficients modulo `p`.
Every `mulModCheck` evaluates at `b`. -/
variable {p : ℕ} (b : ℕ) (fp : List (ZMod p)) (fQ : Q(List ℤ)) (hp0 : Q($p ≠ 0))

/-- Proves `polyMod p f g * polyMod p f h = polyMod p f r`, where `quot` is the
quotient of `g * h - r` by `f` modulo `p` and the coefficients of `r` are below `p`. -/
def certifyMul (g h : CoeffListLit) (quot : List (ZMod p)) (r : CoeffListLit) :
    Q((polyMod $p $fQ $(g.lit)) * (polyMod $p $fQ $(h.lit)) =
      polyMod $p $fQ $(r.lit)) :=
  have negQuot := CoeffListLit.ofZMod (quot.map (-·))
  have c : Q(List ℕ) := toExpr <| (coeffAddSmul 1 (coeffMul g.coeffs h.coeffs)
    (coeffMul negQuot.coeffs (fp.map ZMod.val))).map (· / p)
  have hc : Q(mulModCheck $b $p $fQ $(g.lit) $(h.lit) $(negQuot.lit) $(r.lit) $c = true) :=
    reflBoolTrue
  q(polyMod_mul_polyMod_of_mulModCheck $hp0 $hc)

/-- The remainder `r` of `g * h` modulo `f`, with a proof of
`polyMod p f g * polyMod p f h = polyMod p f r`. -/
def evalMul (g h : CoeffListLit) : (r : CoeffListLit) ×
    Q((polyMod $p $fQ $(g.lit)) * (polyMod $p $fQ $(h.lit)) =
      polyMod $p $fQ $(r.lit)) :=
  let (quot, rem) := divMod (coeffMul g.toZMod h.toZMod) fp
  have r := CoeffListLit.ofZMod rem
  ⟨r, certifyMul b fp fQ hp0 g h quot r⟩

/-- The remainder `r` of `g ^ e` modulo `f` for `e ≠ 0`, with a proof of
`polyMod p f g ^ e = polyMod p f r` by repeated squaring. -/
partial def evalPow (g : CoeffListLit) (e : ℕ) :
    (r : CoeffListLit) × Q((polyMod $p $fQ $(g.lit)) ^ $e = polyMod $p $fQ $(r.lit)) :=
  match e with
  | 1 => ⟨g, q(pow_one _)⟩
  | e =>
    have e₂ : ℕ := e / 2
    let ⟨y, hy⟩ := evalPow g e₂
    let ⟨z, hz⟩ := evalMul b fp fQ hp0 y y
    if e % 2 = 0 then
      have he : Q($e = 2 * $e₂) := (q(Eq.refl $e) : Expr)
      ⟨z, q(pow_eq_of_eq_two_mul $he $hy $hz)⟩
    else
      have he : Q($e = 2 * $e₂ + 1) := (q(Eq.refl $e) : Expr)
      let ⟨w, hw⟩ := evalMul b fp fQ hp0 z g
      ⟨w, q(pow_eq_of_eq_two_mul_add_one $he $hy $hz $hw)⟩

/-- Proves that `g` is `X` in `𝔽ₚ[X]/(f)` (`none` when it is not), from the product
`g * 1 = X`. -/
def proveEqX? (g : CoeffListLit) :
    Option Q(polyMod $p $fQ $(g.lit) = polyMod $p $fQ [0, 1]) :=
  let (quot, rem) := divMod (coeffAddSmul (-1) [0, 1] g.toZMod) fp
  if rem.isEmpty then
    have hmul := certifyMul b fp fQ hp0 g ⟨[1], q([1])⟩ quot ⟨[0, 1], q([0, 1])⟩
    some q(polyMod_eq_of_mul_one_eq $hmul)
  else none

end Mathlib.Tactic.PolynomialIrred
