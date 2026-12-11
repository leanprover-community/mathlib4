/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.PolynomialIrred.AdjoinRoot
public meta import Mathlib.Util.Qq
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Tactic.PolynomialIrred.AdjoinRoot
public import Mathlib.Tactic.Primality

import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Extension

/-!
# Rabin certificates for the irreducibility of integer polynomials

A primitive `f : ℤ[X]` of degree `n` is irreducible if Rabin's test shows it irreducible modulo a
prime `p` that does not divide its leading coefficient, by checking that `f` divides
`X ^ p ^ n - X` and is coprime to `X ^ p ^ m - X` modulo `p` for every proper divisor `m` of `n`.
`proveRabin` proves these facts for one `m` after another, each power `X ^ p ^ (m + 1)` from the
one before it, and `RabinInvariant.irreducible` concludes.
-/

open Polynomial

public section

namespace Mathlib.Tactic.PolynomialIrred

variable {p n m : ℕ} {f : List ℤ} {g g' : List ℕ}

/-- Modulo `p` and `f`, the power `X ^ p ^ m` is `g` and `X ^ p ^ j - X` is a unit for every
divisor `j < m` of `n`. -/
structure RabinInvariant (p : ℕ) (f : List ℤ) (n m : ℕ) (g : List ℕ) : Prop where
  pow_eq : adjoinRootMk p f [0, 1] ^ p ^ m = adjoinRootMk p f g
  isUnit ⦃j : ℕ⦄ (hj : j < m) (hjn : j ∣ n) :
    IsUnit (adjoinRootMk p f [0, 1] ^ p ^ j - adjoinRootMk p f [0, 1])

theorem RabinInvariant.zero (p : ℕ) (f : List ℤ) (n : ℕ) : RabinInvariant p f n 0 [0, 1] :=
  ⟨by rw [pow_zero, pow_one], fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

theorem RabinInvariant.add_one (hm : RabinInvariant p f n m g)
    (hg : adjoinRootMk p f g ^ p = adjoinRootMk p f g')
    (hu : m ∣ n → IsUnit (adjoinRootMk p f g - adjoinRootMk p f [0, 1])) :
    RabinInvariant p f n (m + 1) g' := by
  refine ⟨by rw [pow_succ, pow_mul, hm.pow_eq, hg], fun j hj hjn ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact hm.isUnit hj hjn
  · exact hm.pow_eq ▸ hu hjn

/-- The gcd of the coefficients `f`. -/
@[expose] def coeffGcd (f : List ℤ) : ℕ := f.foldr (fun a d ↦ Int.gcd a d) 0

theorem isPrimitive_ofCoeffList (h : coeffGcd f = 1) : (ofCoeffList f).IsPrimitive := by
  intro k hk
  have hmem (a : ℤ) (ha : a ∈ f) : k ∣ a := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simpa [hi] using (C_dvd_iff_dvd_coeff k _).mp hk i
  have key (l : List ℤ) (hl : ∀ a ∈ l, k ∣ a) : k ∣ (coeffGcd l : ℤ) := by
    induction l <;> simp_all [coeffGcd, Int.dvd_coe_gcd_iff]
  exact isUnit_of_dvd_one (by simpa [h] using key f hmem)

theorem RabinInvariant.irreducible (h : RabinInvariant p f n n g) (hp : p.Prime)
    (hprim : coeffGcd f = 1) (hlc : (f.getD n 0).natAbs % p ≠ 0)
    (hn : f.length = n + 1) (hn0 : n ≠ 0) (hg : adjoinRootMk p f g = adjoinRootMk p f [0, 1]) :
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
  refine ⟨Nat.pos_of_ne_zero hn0, ?_, fun m hm hmn ↦ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, ← adjoinRootMk_X, h.pow_eq,
      hg, sub_self]
  · obtain ⟨u, hu⟩ :=
      (h.isUnit ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm).lt_of_ne hmn) hm).exists_left_inv
    induction u using AdjoinRoot.induction_on with | ih a
    obtain ⟨c, hc⟩ : (ofCoeffList f).map (Int.castRingHom (ZMod p)) ∣ a * (X ^ p ^ m - X) - 1 :=
      AdjoinRoot.mk_eq_zero.mp (by simpa [adjoinRootMk_X, sub_eq_zero] using hu)
    refine ⟨-c, a, ?_⟩
    rw [neg_mul, mul_comm c, ← hc, neg_sub, sub_add_cancel]

end Mathlib.Tactic.PolynomialIrred

end

public meta section

open Lean Meta Qq

namespace Mathlib.Tactic.PolynomialIrred

/-- The state of Rabin's test modulo `p` on the polynomial with coefficients `fQ` and degree `n`. -/
structure RabinState (p : ℕ) (fQ : Q(List ℤ)) (n : ℕ) where
  /-- The number of rounds done. -/
  m : ℕ
  /-- The coefficients of `X ^ p ^ m` modulo `p` and `fQ`. -/
  g : CoeffListLit
  /-- The proof of the invariant. -/
  proof : Q(RabinInvariant $p $fQ $n $m $(g.lit))

/-- The state before the first round. -/
def RabinState.init (p : ℕ) (fQ : Q(List ℤ)) (n : ℕ) : RabinState p fQ n :=
  ⟨0, ⟨[0, 1], q([0, 1])⟩, q(.zero _ _ _)⟩

/-- The state after one more round (`none` when `m` divides `n` and `X ^ p ^ m - X` is not a
unit, in which case the polynomial is not irreducible modulo `p`). -/
def RabinState.next? {p : ℕ} {fQ : Q(List ℤ)} {n : ℕ} (s : RabinState p fQ n) (b : ℕ)
    (f : List (ZMod p)) (hp : Q($p ≠ 0)) : MetaM (Option (RabinState p fQ n)) := do
  let ⟨m, g, hm⟩ := s
  -- TODO: a polynomial that is reducible modulo `p` makes `X ^ p ^ m - X` a non-unit for some
  -- `0 < m ≤ n / 2`, which need not divide `n`. Testing every such `m` would let a search reject
  -- `p` after a few rounds, but a `p` that works would pay for tests that its certificate does
  -- not use.
  let hu : Q($m ∣ $n → IsUnit (adjoinRootMk $p $fQ $(g.lit) - adjoinRootMk $p $fQ [0, 1])) ←
    if m ∣ n then
      let some hu := proveIsUnitSubX? b f fQ hp g | return none
      pure q(fun _ ↦ $hu)
    else
      let hd ← mkDecideProofQ q(¬ $m ∣ $n)
      pure q(fun hmn ↦ absurd hmn $hd)
  let ⟨g', hg⟩ := provePow b f fQ hp g p
  return some ⟨m + 1, g', q(($hm).add_one $hg $hu)⟩

/-- Proves `Irreducible (ofCoeffList l)` by Rabin's test modulo `p`, for a list `l` of at least two
coefficients with a proof `hprim` that it is primitive. It returns the reason when `p` gives no
certificate, and throws when `p` is not prime. -/
def proveRabin (p : ℕ) (l : List ℤ) (hprim : Q(coeffGcd $l = 1)) :
    MetaM (Except MessageData Q(Irreducible (ofCoeffList $l))) := do
  let hp : Q(Nat.Prime $p) ← (Primality.provePrime p).run' {}
  if (l.getLastD 0).natAbs % p == 0 then
    return .error m!"{p} divides the leading coefficient of the polynomial"
  let notIrreducible := m!"the polynomial is not irreducible modulo {p}"
  -- One term for `l`, shared by every statement below (each `$l` would build its own copy).
  have lQ : Q(List ℤ) := toExpr l
  have hprim : Q(coeffGcd $lQ = 1) := hprim
  let f : List (ZMod p) := l.map Int.cast
  have n : ℕ := l.length - 1
  -- The two sides of every equation that `mulModCheck` tests below have a value at `1` below `b`
  -- (the left side is a sum of two products of polynomials with at most `l.length` coefficients,
  -- all below `p`, and the right side equals it).
  have b : ℕ := 2 * (l.length * p) ^ 2
  have hp0 : Q($p ≠ 0) := q(($hp).ne_zero)
  let mut s := RabinState.init p lQ n
  for _ in 0...n do
    let some s' ← s.next? b f hp0 | return .error notIrreducible
    s := s'
  let ⟨_, g, h⟩ := s
  -- After `n` rounds the state is at `m = n`.
  have h : Q(RabinInvariant $p $lQ $n $n $(g.lit)) := h
  let some hg := proveEqX? b f lQ hp0 g | return .error notIrreducible
  let hlc ← mkDecideProofQ q((List.getD $lQ $n 0).natAbs % $p ≠ 0)
  have hn : Q(List.length $lQ = $n + 1) := (q(Eq.refl ($n + 1)) : Expr)
  let hn0 ← mkDecideProofQ q($n ≠ 0)
  have pf : Q(Irreducible (ofCoeffList $l)) :=
    (q(($h).irreducible $hp $hprim $hlc $hn $hn0 $hg) : Expr)
  return .ok pf

end Mathlib.Tactic.PolynomialIrred
