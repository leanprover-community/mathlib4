/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.Polynomial.CoeffList
public meta import Qq
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Arithmetic modulo a prime and a polynomial

The core definition is `mulModCheck` which checks a product of polynomials in `𝔽ₚ[X]` modulo a
polynomial `f` stated as lists of coefficients. This is done by evaluating both sides of an
equation over `ℕ` at one large number for efficient kernel check (compared to checking
the polynomial multiplication in the kernel which is `O(n²)`).

`evalMul` and `evalPow` use it to prove products and powers in `𝔽ₚ[X]/(f)`.
-/

open Polynomial

public section

namespace Mathlib.Tactic.PolynomialIrred

/-- `Nat.ofDigits b l` written with the eliminator directly for smaller kernel steps (around 1/4
of the kernel steps only). -/
@[expose] noncomputable def ofDigits_k (b : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun a _ v ↦ Nat.add a (Nat.mul b v)) l

theorem ofDigits_k_eq (b : ℕ) (l : List ℕ) : ofDigits_k b l = Nat.ofDigits b l := by
  induction l <;> simp_all [ofDigits_k, Nat.ofDigits_cons]

/-- `mulModCheck b p f g h q r c` checks that `g * h + q * f = r + p * c` as polynomials over `ℕ`,
by testing that the two sides agree at a large number `b`, and that their values at `1` are below
`b` (so `b` bounds all coefficients). -/
@[expose] noncomputable def mulModCheck (b p : ℕ) (f g h q r c : List ℕ) : Bool :=
  ofDigits_k b g * ofDigits_k b h + ofDigits_k b q * ofDigits_k b f ==
      ofDigits_k b r + p * ofDigits_k b c &&
    decide (ofDigits_k 1 g * ofDigits_k 1 h + ofDigits_k 1 q * ofDigits_k 1 f < b) &&
    decide (ofDigits_k 1 r + p * ofDigits_k 1 c < b)

/-- The polynomial in `𝔽ₚ[X]` with coefficients `f`. -/
noncomputable abbrev ofCoeffListZMod (p : ℕ) (f : List ℕ) : (ZMod p)[X] :=
  (ofCoeffList f).map (Nat.castRingHom (ZMod p))

/-- The class of `g` in `𝔽ₚ[X]/(f)`, where `f` and `g` are lists of coefficients. -/
@[expose] noncomputable def polyMod (p : ℕ) (f g : List ℕ) :
    (ZMod p)[X] ⧸ Ideal.span {ofCoeffListZMod p f} :=
  Ideal.Quotient.mk _ ((ofCoeffList g).map (Nat.castRingHom (ZMod p)))

variable {b p : ℕ} {f g h q r c : List ℕ}

theorem polyMod_X : polyMod p f [0, 1] = Ideal.Quotient.mk _ X := by
  simp [polyMod, ofCoeffList_cons]

theorem polyMod_mul_polyMod_of_mulModCheck (hc : mulModCheck b p f g h q r c = true) :
    polyMod p f g * polyMod p f h = polyMod p f r := by
  have key : ofCoeffList g * ofCoeffList h + ofCoeffList q * ofCoeffList f =
      ofCoeffList r + C p * ofCoeffList c := by
    simp only [mulModCheck, ofDigits_k_eq, Bool.and_eq_true] at hc
    refine eq_of_eval_eq_of_eval_one_lt (b := b) ?_ ?_ ?_
    · simpa [eval_ofCoeffList_eq_ofDigits] using hc.1.1
    · simpa [eval_ofCoeffList_eq_ofDigits, Nat.ofDigits_one] using hc.1.2
    · simpa [eval_ofCoeffList_eq_ofDigits, Nat.ofDigits_one] using hc.2
  simpa [polyMod] using
    congr(Ideal.Quotient.mk (Ideal.span {ofCoeffListZMod p f}) (($key).map (Nat.castRingHom _)))

theorem pow_eq_of_eq_two_mul {M : Type*} [Monoid M] {x y z : M} {m n : ℕ} (hn : n = 2 * m)
    (hy : x ^ m = y) (hz : y * y = z) : x ^ n = z := by
  rw [hn, two_mul, pow_add, hy, hz]

theorem pow_eq_of_eq_two_mul_add_one {M : Type*} [Monoid M] {x y z w : M} {m n : ℕ}
    (hn : n = 2 * m + 1) (hy : x ^ m = y) (hz : y * y = z) (hw : z * x = w) : x ^ n = w := by
  rw [hn, pow_succ, two_mul, pow_add, hy, hz, hw]

end Mathlib.Tactic.PolynomialIrred

end

public meta section

open Lean Qq Mathlib.Tactic.Polynomial

namespace Mathlib.Tactic.PolynomialIrred

/-- The inverse of `a` modulo `f` and the prime `p` by the extended Euclidean algorithm, when they
are coprime modulo `p`. The coefficients of `f` and `a` are below `p`. -/
def invMod (p : ℕ) (f a : List ℕ) : List ℕ := Id.run do
  let mut (r₀, r₁) := (f, a.rdropWhile (· == 0))
  let mut (t₀, t₁) : List ℕ × List ℕ := ([], [1])
  while !r₁.isEmpty do
    let (quot, rem) := divModFp p r₀ r₁
    (r₀, r₁) := (r₁, rem)
    (t₀, t₁) := (t₁, (coeffAddSmul (p - 1) (coeffMul quot t₁) t₀).map (· % p))
  return (coeffAddSmul (Nat.powMod (coeffLead r₀) (p - 2) p) t₀ []).map (· % p)

/-- A list of coefficients as natural numbers, with a term for it. -/
structure CoeffListLit where
  /-- The coefficients, with the constant term first. -/
  coeffs : List ℕ
  /-- A term for `coeffs`. -/
  lit : Q(List ℕ)

/-- The list `l` with its literal. -/
def CoeffListLit.ofList (l : List ℕ) : CoeffListLit := ⟨l, toExpr l⟩

/- The functions below take the modulus twice. Their statements share the term `fQ` for its
coefficients, and their computations use the values `fp` of those coefficients modulo `p`. -/
variable (p : ℕ) (fp : List ℕ) (fQ : Q(List ℕ))

/-- Proves `polyMod p f g * polyMod p f h = polyMod p f r`, where `gh` is the product of `g` and
`h`, `quot` is the quotient of `g * h - r` by `f` modulo `p`, the coefficients of `g`, `h` and `r`
are below `p`, and `g`, `h` and `quot` have at most as many coefficients as `f`. -/
def certifyMul (g h : Q(List ℕ)) (gh quot : List ℕ) (r : Q(List ℕ)) :
    Q((polyMod $p $fQ $g) * (polyMod $p $fQ $h) = polyMod $p $fQ $r) :=
  have negQuot := CoeffListLit.ofList (quot.map fun a ↦ (p - a) % p)
  have c : Q(List ℕ) := toExpr <| (coeffAddSmul 1 gh (coeffMul negQuot.coeffs fp)).map (· / p)
  -- The two sides of the equation that `mulModCheck` tests below have a value at `1` below `b`
  -- (the left side is a sum of two products of polynomials with at most `fp.length` coefficients,
  -- all below `p`, and the right side equals it).
  have b : ℕ := 2 * (fp.length * p) ^ 2
  have hc : Q(mulModCheck $b $p $fQ $g $h $(negQuot.lit) $r $c = true) :=
    reflBoolTrue
  q(polyMod_mul_polyMod_of_mulModCheck $hc)

/-- The remainder `r` of `g * h` modulo `f`, with a proof of
`polyMod p f g * polyMod p f h = polyMod p f r`. -/
def evalMul (g h : CoeffListLit) : (r : CoeffListLit) ×
    Q((polyMod $p $fQ $(g.lit)) * (polyMod $p $fQ $(h.lit)) =
      polyMod $p $fQ $(r.lit)) :=
  let gh := coeffMul g.coeffs h.coeffs
  let (quot, rem) := divModFp p gh fp
  have r := CoeffListLit.ofList rem
  ⟨r, certifyMul p fp fQ g.lit h.lit gh quot r.lit⟩

/-- The remainder `r` of `g ^ e` modulo `f` for `e ≠ 0`, with a proof of
`polyMod p f g ^ e = polyMod p f r` by repeated squaring. -/
partial def evalPow (g : CoeffListLit) (e : ℕ) :
    (r : CoeffListLit) × Q((polyMod $p $fQ $(g.lit)) ^ $e = polyMod $p $fQ $(r.lit)) :=
  match e with
  | 1 => ⟨g, q(pow_one _)⟩
  | e =>
    have e₂ : ℕ := e / 2
    let ⟨y, hy⟩ := evalPow g e₂
    let ⟨z, hz⟩ := evalMul p fp fQ y y
    if e % 2 = 0 then
      have he : Q($e = 2 * $e₂) := (q(Eq.refl $e) : Expr)
      ⟨z, q(pow_eq_of_eq_two_mul $he $hy $hz)⟩
    else
      have he : Q($e = 2 * $e₂ + 1) := (q(Eq.refl $e) : Expr)
      let ⟨w, hw⟩ := evalMul p fp fQ z g
      ⟨w, q(pow_eq_of_eq_two_mul_add_one $he $hy $hz $hw)⟩

end Mathlib.Tactic.PolynomialIrred
