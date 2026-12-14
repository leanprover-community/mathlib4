/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.PolynomialIrred.PolyMod
public meta import Mathlib.Util.Qq
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.PolynomialIrred.PolyMod
public import Mathlib.Tactic.Primality

import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.Content

/-!
# Rabin certificates for the irreducibility of integer polynomials

A primitive `f : ℤ[X]` of degree `n` is irreducible if Rabin's test shows it irreducible modulo a
prime `p` that does not divide its leading coefficient.

The two conditions of the rabin tests are checked by evaluating `X ^ p ^ n - X` in `𝔽ₚ[X]/(f)` and
checking coprime to `X ^ p ^ m - X` modulo `p` for every proper divisor `m` of `n`.
`proveRabin` proves these facts for one `m` after another, each power `X ^ p ^ (m + 1)` from the
one before it, and `RabinInvariant.irreducible` concludes.
-/

open Polynomial

public section

namespace Mathlib.Tactic.PolynomialIrred

/-- The gcd of the coefficients `f`. -/
@[expose] def coeffGcd (f : List ℤ) : ℕ := f.foldr (fun a d ↦ Int.gcd a d) 0

private theorem isPrimitive_ofCoeffList {f : List ℤ} (h : coeffGcd f = 1) :
    (ofCoeffList f).IsPrimitive := by
  intro k hk
  have hmem (a : ℤ) (ha : a ∈ f) : k ∣ a := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simpa [hi] using (C_dvd_iff_dvd_coeff k _).mp hk i
  have key (l : List ℤ) (hl : ∀ a ∈ l, k ∣ a) : k ∣ (coeffGcd l : ℤ) := by
    induction l <;> simp_all [coeffGcd, Int.dvd_coe_gcd_iff]
  exact isUnit_of_dvd_one (by simpa [h] using key f hmem)

theorem isCoprime_X_pow_sub_X_of_mul_eq {p n : ℕ} {f : List ℤ} {g u : List ℕ}
    (hg : polyMod p f [0, 1] ^ n = polyMod p f g)
    (hmul : polyMod p f u * polyMod p f g = polyMod p f (1 :: u)) :
    IsCoprime (ofCoeffListZMod p f) (X ^ n - X) := by
  let v : (ZMod p)[X] := (ofCoeffList u).map (Nat.castRingHom (ZMod p))
  obtain ⟨c, hc⟩ : ofCoeffListZMod p f ∣ v * (X ^ n - X) - 1 := by
    rw [← hg] at hmul
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp_all [v, polyMod, ofCoeffList_cons, mul_sub, mul_comm]
  refine ⟨-c, v, ?_⟩
  rw [neg_mul, mul_comm c, ← hc, neg_sub, sub_add_cancel]

/-- The invariant of the Rabin check loop after `m` rounds, for `f` of degree `n`.
`pow_eq` states that `X ^ p ^ m` is `g` in `𝔽ₚ[X]/(f)`.
`isCoprime` states that `X ^ p ^ j - X` is coprime to `f` in `𝔽ₚ[X]` for every divisor `j < m`
of `n`. -/
structure RabinInvariant (p : ℕ) (f : List ℤ) (n m : ℕ) (g : List ℕ) : Prop where
  pow_eq : polyMod p f [0, 1] ^ p ^ m = polyMod p f g
  isCoprime : ∀ j < m, j ∣ n → IsCoprime (ofCoeffListZMod p f) (X ^ p ^ j - X)

variable {p n m : ℕ} {f : List ℤ} {g g' : List ℕ}

theorem RabinInvariant.zero : RabinInvariant p f n 0 [0, 1] :=
  ⟨by rw [pow_zero, pow_one], fun _ hj ↦ by cases hj⟩

theorem RabinInvariant.add_one (hm : RabinInvariant p f n m g)
    (hg : polyMod p f g ^ p = polyMod p f g')
    (hc : m ∣ n → IsCoprime (ofCoeffListZMod p f) (X ^ p ^ m - X)) :
    RabinInvariant p f n (m + 1) g' := by
  refine ⟨by rw [pow_succ, pow_mul, hm.pow_eq, hg], fun j hj hjn ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact hm.isCoprime j hj hjn
  · exact hc hjn

theorem RabinInvariant.irreducible (h : RabinInvariant p f n n g) (hp : p.Prime)
    (hprim : coeffGcd f = 1) (hlc : (f.getD n 0).natAbs % p ≠ 0)
    (hn : f.length = n + 1) (hn0 : n ≠ 0) (hg : polyMod p f g = polyMod p f [0, 1]) :
    Irreducible (ofCoeffList f) := by
  have := Fact.mk hp
  have hnat : (ofCoeffList f).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ fun h0 ↦ hlc (by simp_all)
    exact natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by lia)]
  have hlead : Int.castRingHom (ZMod p) (ofCoeffList f).leadingCoeff ≠ 0 := by
    rwa [leadingCoeff, hnat, coeff_ofCoeffList, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero]
  refine (isPrimitive_ofCoeffList hprim).irreducible_of_irreducible_map_of_leadingCoeff_ne_zero
    hlead ?_
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime, Nat.card_zmod,
    natDegree_map_of_leadingCoeff_ne_zero _ hlead, hnat]
  refine ⟨Nat.pos_of_ne_zero hn0, ?_, fun m hm hmn ↦
    h.isCoprime m ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm).lt_of_ne hmn) hm⟩
  rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, map_pow, ← polyMod_X, h.pow_eq, hg, sub_self]

end Mathlib.Tactic.PolynomialIrred

end

public meta section

open Lean Meta Qq
open Mathlib.Tactic.RealRootCount (coeffAddSmul coeffMul)

namespace Mathlib.Tactic.PolynomialIrred

/-- Proves that `f` and `X ^ e - X` are coprime in `𝔽ₚ[X]` (`none` when they are not), where `hg`
proves that `X ^ e` is `g` in `𝔽ₚ[X]/(f)`. The witness is the inverse `u` of `g - X`, with the
product `u * g = 1 + X * u`. -/
def proveIsCoprime? {p : ℕ} (b : ℕ) (fp : List (ZMod p)) (fQ : Q(List ℤ)) (hp0 : Q($p ≠ 0))
    (g : CoeffListLit) {e : Q(ℕ)} (hg : Q(polyMod $p $fQ [0, 1] ^ $e = polyMod $p $fQ $(g.lit))) :
    Option Q(IsCoprime (ofCoeffListZMod $p $fQ) (X ^ $e - X)) :=
  let d : List (ZMod p) := coeffAddSmul (-1) [0, 1] g.toZMod
  have u := CoeffListLit.ofZMod (invMod fp d)
  let (quot, rem) := divMod (coeffMul u.toZMod d) fp
  if rem == [1] then
    have hmul := certifyMul b fp fQ hp0 u g quot ⟨1 :: u.coeffs, q(1 :: $(u.lit))⟩
    some q(isCoprime_X_pow_sub_X_of_mul_eq $hg $hmul)
  else none

/-- The state of Rabin's test modulo `p` on the polynomial with coefficients `fQ` and degree `n`. -/
structure RabinState (p : ℕ) (fQ : Q(List ℤ)) (n : ℕ) where
  /-- The number of rounds done. -/
  m : ℕ
  /-- The coefficients of `X ^ p ^ m` in `𝔽ₚ[X]/(fQ)`. -/
  g : CoeffListLit
  /-- The proof of the invariant. -/
  proof : Q(RabinInvariant $p $fQ $n $m $(g.lit))

/-- The state before the first round. -/
def RabinState.init (p : ℕ) (fQ : Q(List ℤ)) (n : ℕ) : RabinState p fQ n :=
  ⟨0, ⟨[0, 1], q([0, 1])⟩, q(.zero)⟩

/-- The state after one more round (`none` when `m` divides `n` and `X ^ p ^ m - X` is not coprime
to the polynomial, which is then not irreducible modulo `p`). -/
def RabinState.next? {p : ℕ} {fQ : Q(List ℤ)} {n : ℕ} (s : RabinState p fQ n) (b : ℕ)
    (fp : List (ZMod p)) (hp0 : Q($p ≠ 0)) : MetaM (Option (RabinState p fQ n)) := do
  let ⟨m, g, hm⟩ := s
  let hc : Q($m ∣ $n → IsCoprime (ofCoeffListZMod $p $fQ) (X ^ $p ^ $m - X)) ←
    if m ∣ n then
      let some h := proveIsCoprime? b fp fQ hp0 g q(($hm).pow_eq) | return none
      pure q(fun _ ↦ $h)
    else
      let hd ← mkDecideProofQ q(¬ $m ∣ $n)
      pure q(fun hmn ↦ absurd hmn $hd)
  let ⟨g', hg⟩ := evalPow b fp fQ hp0 g p
  return some ⟨m + 1, g', q(($hm).add_one $hg $hc)⟩

/-- Proves `Irreducible (ofCoeffList f)` by Rabin's test modulo `p`, for a list `f` of at least two
coefficients with a proof `hprim` that it is primitive. It returns the reason when `p` gives no
certificate, and throws when `p` is not prime. -/
def proveRabin (p : ℕ) (f : List ℤ) (hprim : Q(coeffGcd $f = 1)) :
    MetaM (Except MessageData Q(Irreducible (ofCoeffList $f))) := do
  let hp : Q(Nat.Prime $p) ← (Primality.provePrime p).run' {}
  if (f.getLastD 0).natAbs % p == 0 then
    return .error m!"{p} divides the leading coefficient of the polynomial"
  let notIrreducible := m!"the polynomial is not irreducible modulo {p}"
  -- One term for `f`, shared by every statement below (each `$f` would build its own copy).
  have fQ : Q(List ℤ) := toExpr f
  have hprim : Q(coeffGcd $fQ = 1) := hprim
  let fp : List (ZMod p) := f.map Int.cast
  have n : ℕ := f.length - 1
  -- The two sides of every equation that `mulModCheck` tests below have a value at `1` below `b`
  -- (the left side is a sum of two products of polynomials with at most `f.length` coefficients,
  -- all below `p`, and the right side equals it).
  have b : ℕ := 2 * (f.length * p) ^ 2
  have hp0 : Q($p ≠ 0) := q(($hp).ne_zero)
  let mut s := RabinState.init p fQ n
  while s.m < n do
    let some s' ← s.next? b fp hp0 | return .error notIrreducible
    s := s'
  let ⟨_, g, h⟩ := s
  have h : Q(RabinInvariant $p $fQ $n $n $(g.lit)) := h
  let some hg := proveEqX? b fp fQ hp0 g | return .error notIrreducible
  let hlc ← mkDecideProofQ q((List.getD $fQ $n 0).natAbs % $p ≠ 0)
  have hn : Q(List.length $fQ = $n + 1) := (q(Eq.refl ($n + 1)) : Expr)
  let hn0 ← mkDecideProofQ q($n ≠ 0)
  have pf : Q(Irreducible (ofCoeffList $f)) :=
    (q(($h).irreducible $hp $hprim $hlc $hn $hn0 $hg) : Expr)
  return .ok pf

end Mathlib.Tactic.PolynomialIrred
