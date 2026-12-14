/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Data.ZMod.Basic
public meta import Qq
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.PolynomialIrred.ListPolynomial
public import Mathlib.Tactic.PolynomialIrred.ToMove

/-!
# Arithmetic modulo a prime and a polynomial

`mulModCheck` checks a product of polynomials modulo a prime `p` and a polynomial `f` on lists of
coefficients, by evaluating both sides of an equation over `ℕ` at one large number.
`evalMul`, `evalPow` and `proveEq?` use it to prove products, powers and equations in `𝔽ₚ[X]/(f)`.
-/

open Polynomial

public section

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
  have key : ofCoeffList g * ofCoeffList h +
      ofCoeffList q * ofCoeffList (f.map fun a ↦ (a % (p : ℤ)).toNat) =
        ofCoeffList r + C p * ofCoeffList c := by
    simp only [mulModCheck, Bool.and_eq_true] at hc
    refine eq_of_eval_eq_of_eval_one_lt (b := b) ?_ ?_ ?_
    · simpa [eval_ofCoeffList_eq_ofDigits] using hc.1.1
    · simpa [eval_ofCoeffList_eq_ofDigits, Nat.ofDigits_one] using hc.1.2
    · simpa [eval_ofCoeffList_eq_ofDigits, Nat.ofDigits_one] using hc.2
  have hf : (ofCoeffList (f.map fun a ↦ (a % (p : ℤ)).toNat)).map (Nat.castRingHom (ZMod p)) =
      ofCoeffListZMod p f := by
    simp [map_ofCoeffList, Function.comp_def, Int.emod_nonneg, hp0]
  simpa [polyMod, hf] using
    congr(Ideal.Quotient.mk (Ideal.span {ofCoeffListZMod p f}) (($key).map (Nat.castRingHom _)))

theorem polyMod_eq_of_mul_one_eq (hmul : polyMod p f g * polyMod p f [1] = polyMod p f r) :
    polyMod p f g = polyMod p f r := by
  rwa [polyMod_one, mul_one] at hmul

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
integer coefficients, and their computations use the values `fp` of those coefficients
modulo `p`. -/
variable {p : ℕ} (fp : List (ZMod p)) (fQ : Q(List ℤ)) (hp0 : Q($p ≠ 0))

/-- Proves `polyMod p f g * polyMod p f h = polyMod p f r`, where `quot` is the quotient of
`g * h - r` by `f` modulo `p`, the coefficients of `g`, `h` and `r` are below `p`, and `g`, `h` and
`quot` have at most as many coefficients as `f`. -/
def certifyMul (g h : CoeffListLit) (quot : List (ZMod p)) (r : CoeffListLit) :
    Q((polyMod $p $fQ $(g.lit)) * (polyMod $p $fQ $(h.lit)) =
      polyMod $p $fQ $(r.lit)) :=
  have negQuot := CoeffListLit.ofZMod (quot.map (-·))
  have c : Q(List ℕ) := toExpr <| (coeffAddSmul 1 (coeffMul g.coeffs h.coeffs)
    (coeffMul negQuot.coeffs (fp.map ZMod.val))).map (· / p)
  -- The two sides of the equation that `mulModCheck` tests below have a value at `1` below `b`
  -- (the left side is a sum of two products of polynomials with at most `fp.length` coefficients,
  -- all below `p`, and the right side equals it).
  have b : ℕ := 2 * (fp.length * p) ^ 2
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
  ⟨r, certifyMul fp fQ hp0 g h quot r⟩

/-- The remainder `r` of `g ^ e` modulo `f` for `e ≠ 0`, with a proof of
`polyMod p f g ^ e = polyMod p f r` by repeated squaring. -/
partial def evalPow (g : CoeffListLit) (e : ℕ) :
    (r : CoeffListLit) × Q((polyMod $p $fQ $(g.lit)) ^ $e = polyMod $p $fQ $(r.lit)) :=
  match e with
  | 1 => ⟨g, q(pow_one _)⟩
  | e =>
    have e₂ : ℕ := e / 2
    let ⟨y, hy⟩ := evalPow g e₂
    let ⟨z, hz⟩ := evalMul fp fQ hp0 y y
    if e % 2 = 0 then
      have he : Q($e = 2 * $e₂) := (q(Eq.refl $e) : Expr)
      ⟨z, q(pow_eq_of_eq_two_mul $he $hy $hz)⟩
    else
      have he : Q($e = 2 * $e₂ + 1) := (q(Eq.refl $e) : Expr)
      let ⟨w, hw⟩ := evalMul fp fQ hp0 z g
      ⟨w, q(pow_eq_of_eq_two_mul_add_one $he $hy $hz $hw)⟩

/-- Proves that `g` is `r` in `𝔽ₚ[X]/(f)` (`none` when it is not), from the product `g * 1 = r`,
where the coefficients of `r` are below `p`. -/
def proveEq? (g r : CoeffListLit) :
    Option Q(polyMod $p $fQ $(g.lit) = polyMod $p $fQ $(r.lit)) :=
  let (quot, rem) := divMod (coeffAddSmul (-1) r.toZMod g.toZMod) fp
  if rem.isEmpty then
    let hmul := certifyMul fp fQ hp0 g ⟨[1], q([1])⟩ quot r
    some q(polyMod_eq_of_mul_one_eq $hmul)
  else none

end Mathlib.Tactic.PolynomialIrred
