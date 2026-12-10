/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Data.List.DropRight
public meta import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.RealRootCount.SturmCertificate
public meta import Qq
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Products of polynomials modulo a prime and a polynomial

`mulModCheck` checks a product of polynomials modulo a prime `p` and a polynomial `f` on lists of
coefficients, by evaluating both sides of an equation over `ℕ` at one large number.
`proveMul` and `provePow` use it to prove equations between products and powers in
`AdjoinRoot (f.map (Int.castRingHom (ZMod p)))`.
-/

open Polynomial

namespace Mathlib.Tactic.PolynomialIrred

/-- The polynomial with coefficients `f` reduced into `[0, p)` is `f` modulo `p`. -/
theorem map_ofCoeffList_emod_toNat {p : ℕ} (hp : p ≠ 0) (f : List ℤ) :
    (ofCoeffList (f.map fun a ↦ (a % (p : ℤ)).toNat)).map (Nat.castRingHom (ZMod p)) =
      (ofCoeffList f).map (Int.castRingHom (ZMod p)) := by
  rw [map_ofCoeffList, map_ofCoeffList, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  change ((a % (p : ℤ)).toNat : ZMod p) = (a : ZMod p)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast hp)),
    ZMod.intCast_mod]

end Mathlib.Tactic.PolynomialIrred

public section

namespace Polynomial

theorem eval_ofCoeffList (l : List ℕ) (b : ℕ) : (ofCoeffList l).eval b = Nat.ofDigits b l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ofCoeffList_cons, Nat.ofDigits_cons, ih]

/-- The digits in base `b` of the value at `b` of a polynomial over `ℕ` with coefficients below
`b` are its coefficients. -/
theorem digits_eval {b : ℕ} {p : ℕ[X]} (hp : ∀ i, p.coeff i < b) :
    Nat.digits b (p.eval b) = p.coeffList.reverse := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  have hb : 1 < b := (Nat.one_le_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0)).trans_lt (hp _)
  conv_lhs => rw [← ofCoeffList_reverse_coeffList p, eval_ofCoeffList]
  refine Nat.digits_ofDigits b hb _ (fun c hc ↦ ?_) fun hne ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [List.getElem_eq_getD 0, ← coeff_ofCoeffList, ofCoeffList_reverse_coeffList]
    exact hp i
  · rw [List.getLast_reverse, head_coeffList]
    exact leadingCoeff_ne_zero.mpr h0

theorem coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : i ∈ p.support
  · simpa [eval_eq_sum, Polynomial.sum] using
      Finset.single_le_sum (f := p.coeff) (fun _ _ ↦ Nat.zero_le _) hi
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

/-- The class of the polynomial with coefficients `g` modulo `p` and the polynomial with
coefficients `f`. -/
noncomputable def adjoinRootMk (p : ℕ) (f : List ℤ) (g : List ℕ) :
    AdjoinRoot ((ofCoeffList f).map (Int.castRingHom (ZMod p))) :=
  AdjoinRoot.mk _ ((ofCoeffList g).map (Nat.castRingHom (ZMod p)))

variable {b p : ℕ} {f : List ℤ} {g h q r c u : List ℕ}

theorem adjoinRootMk_one (p : ℕ) (f : List ℤ) : adjoinRootMk p f [1] = 1 := by
  simp [adjoinRootMk, ofCoeffList_cons]

theorem adjoinRootMk_X (p : ℕ) (f : List ℤ) : adjoinRootMk p f [0, 1] = AdjoinRoot.root _ := by
  simp [adjoinRootMk, ofCoeffList_cons]

theorem adjoinRootMk_mul_of_mulModCheck (hp : p ≠ 0)
    (hc : mulModCheck b p f g h q r c = true) :
    adjoinRootMk p f g * adjoinRootMk p f h = adjoinRootMk p f r := by
  simp only [mulModCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have key : ofCoeffList g * ofCoeffList h +
      ofCoeffList q * ofCoeffList (f.map fun a ↦ (a % (p : ℤ)).toNat) =
        ofCoeffList r + C p * ofCoeffList c :=
    eq_of_eval_eq_of_eval_one_lt (b := b) (by simpa [eval_ofCoeffList] using hc.1.1)
      (by simpa [eval_ofCoeffList, Nat.ofDigits_one] using hc.1.2)
      (by simpa [eval_ofCoeffList, Nat.ofDigits_one] using hc.2)
  simpa [adjoinRootMk, map_ofCoeffList_emod_toNat hp] using
    congrArg (fun P ↦ AdjoinRoot.mk ((ofCoeffList f).map (Int.castRingHom (ZMod p)))
      (P.map (Nat.castRingHom (ZMod p)))) key

theorem isUnit_adjoinRootMk_sub_of_mul_eq
    (hmul : adjoinRootMk p f u * adjoinRootMk p f g = adjoinRootMk p f (1 :: u)) :
    IsUnit (adjoinRootMk p f g - adjoinRootMk p f [0, 1]) := by
  refine .of_mul_eq_one_right (adjoinRootMk p f u) ?_
  rw [mul_sub, hmul]
  simp [adjoinRootMk, ofCoeffList_cons, mul_comm]

-- TODO: find a better home for `coeffGcd` and `isPrimitive_ofCoeffList`.

/-- The gcd of the coefficients `f`. -/
@[expose] def coeffGcd (f : List ℤ) : ℕ := f.foldr (fun a d ↦ Int.gcd a d) 0

theorem isPrimitive_ofCoeffList (h : coeffGcd f = 1) : (ofCoeffList f).IsPrimitive := by
  intro k hk
  have hmem (a : ℤ) (ha : a ∈ f) : k ∣ a := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simpa [coeff_ofCoeffList, hi] using (C_dvd_iff_dvd_coeff k _).mp hk i
  have key (l : List ℤ) (hl : ∀ a ∈ l, k ∣ a) : k ∣ (coeffGcd l : ℤ) := by
    induction l with
    | nil => simp [coeffGcd]
    | cons a l ih => exact Int.dvd_coe_gcd (hl a (by simp)) (ih fun b hb ↦ hl b (by simp [hb]))
  exact isUnit_of_dvd_one (by simpa [h] using key f hmem)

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
open Mathlib.Tactic.RealRootCount (coeffAddSmul coeffLead coeffMul)

namespace Mathlib.Tactic.PolynomialIrred

section CommRing

variable {K : Type*} [CommRing K] [Inv K] [DecidableEq K]

-- TODO: share `divMod` with `Mathlib.Tactic.RealRootCount`.

/-- Compute the division of the polynomials that `p` and `q` represent, over a field `K`.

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

/-- The inverse of `a` modulo `f` by the extended Euclidean algorithm, when they are coprime and
`K` is a field. -/
def invMod (f a : List K) : List K := Id.run do
  let mut (r₀, r₁) := (f, a.rdropWhile (· == 0))
  let mut (t₀, t₁) : List K × List K := ([], [1])
  for _ in [0:f.length] do
    let (q, r) := divMod r₀ r₁
    if r.isEmpty then break
    (r₀, r₁) := (r₁, r)
    (t₀, t₁) := (t₁, coeffAddSmul (-1) (coeffMul q t₁) t₀)
  return coeffAddSmul (coeffLead r₁)⁻¹ t₁ []

end CommRing

/-- A list of coefficients as natural numbers, with a term for it. -/
structure CoeffListLit where
  /-- The coefficients, with the constant term first. -/
  vals : List ℕ
  /-- A term for `vals`. -/
  lit : Q(List ℕ)

/-- The values of the coefficients `g`, with their literal. -/
def CoeffListLit.ofCoeffs {p : ℕ} (g : List (ZMod p)) : CoeffListLit :=
  ⟨g.map ZMod.val, toExpr (g.map ZMod.val)⟩

/-- The coefficients of `g` modulo `p`. -/
def CoeffListLit.coeffs {p : ℕ} (g : CoeffListLit) : List (ZMod p) := g.vals.map Nat.cast

variable {p : ℕ} (b : ℕ) (f : List (ZMod p)) (fQ : Q(List ℤ)) (hp : Q($p ≠ 0))

/-- Proves `adjoinRootMk p f g * adjoinRootMk p f h = adjoinRootMk p f r`, where `quot` is the
quotient of `g * h - r` by `f` modulo `p` and the coefficients of `r` are below `p`. -/
def certifyMul (g h : CoeffListLit) (quot : List (ZMod p)) (r : CoeffListLit) :
    Q((adjoinRootMk $p $fQ $(g.lit)) * (adjoinRootMk $p $fQ $(h.lit)) =
      adjoinRootMk $p $fQ $(r.lit)) :=
  have negQuot := CoeffListLit.ofCoeffs (quot.map (-·))
  have c : Q(List ℕ) := toExpr <|
    (coeffAddSmul 1 (coeffMul g.vals h.vals) (coeffMul negQuot.vals (f.map ZMod.val))).map (· / p)
  have hc : Q(mulModCheck $b $p $fQ $(g.lit) $(h.lit) $(negQuot.lit) $(r.lit) $c = true) :=
    reflBoolTrue
  q(adjoinRootMk_mul_of_mulModCheck $hp $hc)

/-- The remainder `r` of `g * h` modulo `f`, with a proof of
`adjoinRootMk p f g * adjoinRootMk p f h = adjoinRootMk p f r`. -/
def proveMul (g h : CoeffListLit) : (r : CoeffListLit) ×
    Q((adjoinRootMk $p $fQ $(g.lit)) * (adjoinRootMk $p $fQ $(h.lit)) =
      adjoinRootMk $p $fQ $(r.lit)) :=
  let (quot, rem) := divMod (coeffMul g.coeffs h.coeffs) f
  have r := CoeffListLit.ofCoeffs rem
  ⟨r, certifyMul b f fQ hp g h quot r⟩

/-- The remainder `r` of `g ^ e` modulo `f` for `e ≠ 0`, with a proof of
`adjoinRootMk p f g ^ e = adjoinRootMk p f r` by repeated squaring. -/
partial def provePow (g : CoeffListLit) (e : ℕ) :
    (r : CoeffListLit) × Q((adjoinRootMk $p $fQ $(g.lit)) ^ $e = adjoinRootMk $p $fQ $(r.lit)) :=
  match e with
  | 1 => ⟨g, q(pow_one _)⟩
  | e =>
    have e₂ : ℕ := e / 2
    let ⟨y, hy⟩ := provePow g e₂
    let ⟨z, hz⟩ := proveMul b f fQ hp y y
    if e % 2 = 0 then
      have he : Q($e = 2 * $e₂) := (q(Eq.refl $e) : Expr)
      ⟨z, q(pow_eq_of_eq_two_mul $he $hy $hz)⟩
    else
      have he : Q($e = 2 * $e₂ + 1) := (q(Eq.refl $e) : Expr)
      let ⟨w, hw⟩ := proveMul b f fQ hp z g
      ⟨w, q(pow_eq_of_eq_two_mul_add_one $he $hy $hz $hw)⟩

/-- Proves that `g - X` is a unit modulo `p` and `f` (`none` when it is not), from its inverse
`u` and the product `u * g = 1 + X * u`. -/
def proveIsUnitSubX? (g : CoeffListLit) :
    Option Q(IsUnit (adjoinRootMk $p $fQ $(g.lit) - adjoinRootMk $p $fQ [0, 1])) :=
  let d : List (ZMod p) := coeffAddSmul (-1) [0, 1] g.coeffs
  have u := CoeffListLit.ofCoeffs (invMod f d)
  let (quot, rem) := divMod (coeffMul u.coeffs d) f
  if rem == [1] then
    have hmul := certifyMul b f fQ hp u g quot ⟨1 :: u.vals, q(1 :: $(u.lit))⟩
    some q(isUnit_adjoinRootMk_sub_of_mul_eq $hmul)
  else none

/-- Proves that `g` is `X` modulo `p` and `f` (`none` when it is not), as the product
`g * 1 = X`. -/
def proveEqX? (g : CoeffListLit) :
    Option Q((adjoinRootMk $p $fQ $(g.lit)) * (adjoinRootMk $p $fQ [1]) =
      adjoinRootMk $p $fQ [0, 1]) :=
  let (quot, rem) := divMod (coeffAddSmul (-1) [0, 1] g.coeffs) f
  if rem.isEmpty then some (certifyMul b f fQ hp g ⟨[1], q([1])⟩ quot ⟨[0, 1], q([0, 1])⟩)
  else none

end Mathlib.Tactic.PolynomialIrred
