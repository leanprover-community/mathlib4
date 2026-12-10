/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.PolynomialIrred.MulMod
public meta import Mathlib.Util.Qq
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.PolynomialIrred.MulMod
public import Mathlib.Tactic.Primality

import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension

/-!
# Rabin certificates for the irreducibility of integer polynomials

A primitive `f : ℤ[X]` of degree `n` is irreducible if Rabin's test shows it irreducible modulo a
prime `p` that does not divide its leading coefficient, by checking that `f` divides
`X ^ p ^ n - X` and is coprime to `X ^ p ^ m - X` modulo `p` for every proper divisor `m` of `n`.
`proveRabin` proves these facts for one `m` after another, each power `X ^ p ^ (m + 1)` from the
one before it, and `RabinHelper.irreducible` concludes.
-/

open Polynomial

namespace Mathlib.Tactic.PolynomialIrred

/-- The polynomial with coefficients `f` is primitive when the gcd of `f` is `1`. -/
theorem isPrimitive_ofCoeffList {f : List ℤ} (h : f.foldr (fun a d ↦ Int.gcd a d) 0 = 1) :
    (ofCoeffList f).IsPrimitive := by
  intro r hr
  have hmem (a : ℤ) (ha : a ∈ f) : r ∣ a := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := (C_dvd_iff_dvd_coeff r _).mp hr i
    rwa [coeff_ofCoeffList, List.getD_eq_getElem _ _ hi] at this
  have key (l : List ℤ) (hl : ∀ a ∈ l, r ∣ a) :
      r ∣ ((l.foldr (fun a d ↦ Int.gcd a d) 0 : ℕ) : ℤ) := by
    induction l with
    | nil => simp
    | cons a l ih => exact Int.dvd_coe_gcd (hl a (by simp)) (ih fun b hb ↦ hl b (by simp [hb]))
  exact isUnit_of_dvd_one (by simpa [h] using key f hmem)

end Mathlib.Tactic.PolynomialIrred

public section

namespace Mathlib.Tactic.PolynomialIrred

variable {p n m : ℕ} {f : List ℤ} {g g' : List ℕ}

/-- Modulo `p` and `f`, the power `X ^ p ^ m` is `g` and `X ^ p ^ j - X` is a unit for every
divisor `j < m` of `n`. -/
structure RabinHelper (p : ℕ) (f : List ℤ) (n m : ℕ) (g : List ℕ) : Prop where
  pow_eq : adjoinRootMk p f [0, 1] ^ p ^ m = adjoinRootMk p f g
  isUnit ⦃j : ℕ⦄ (hj : j < m) (hjn : j ∣ n) :
    IsUnit (adjoinRootMk p f [0, 1] ^ p ^ j - adjoinRootMk p f [0, 1])

theorem RabinHelper.zero (p : ℕ) (f : List ℤ) (n : ℕ) : RabinHelper p f n 0 [0, 1] :=
  ⟨by rw [pow_zero, pow_one], fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

theorem RabinHelper.add_one (hm : RabinHelper p f n m g)
    (hg : adjoinRootMk p f g ^ p = adjoinRootMk p f g')
    (hu : m ∣ n → IsUnit (adjoinRootMk p f g - adjoinRootMk p f [0, 1])) :
    RabinHelper p f n (m + 1) g' := by
  refine ⟨by rw [pow_succ, pow_mul, hm.pow_eq, hg], fun j hj hjn ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact hm.isUnit hj hjn
  · exact hm.pow_eq ▸ hu hjn

theorem RabinHelper.irreducible (h : RabinHelper p f n n g) (hp : p.Prime)
    (hprim : f.foldr (fun a d ↦ Int.gcd a d) 0 = 1) (hlc : (f.getD n 0).natAbs % p ≠ 0)
    (hn : f.length = n + 1) (hn0 : n ≠ 0)
    (hg : adjoinRootMk p f g * adjoinRootMk p f [1] = adjoinRootMk p f [0, 1]) :
    Irreducible (ofCoeffList f) := by
  have := Fact.mk hp
  have hc : Int.castRingHom (ZMod p) ((ofCoeffList f).coeff n) ≠ 0 := by
    rwa [coeff_ofCoeffList, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd,
      Nat.dvd_iff_mod_eq_zero]
  have hnat : (ofCoeffList f).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ fun h0 ↦ hc (by rw [h0, map_zero])
    exact natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by lia)]
  have hφ : Int.castRingHom (ZMod p) (ofCoeffList f).leadingCoeff ≠ 0 := by rwa [leadingCoeff, hnat]
  have hdeg : ((ofCoeffList f).map (Int.castRingHom (ZMod p))).natDegree = n := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hφ, hnat]
  refine (isPrimitive_ofCoeffList hprim).irreducible_of_irreducible_map_of_leadingCoeff_ne_zero
    hφ ?_
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime, Nat.card_zmod, hdeg]
  refine ⟨Nat.pos_of_ne_zero hn0, ?_, fun m hm hmn ↦ ?_⟩
  · rw [adjoinRootMk_one, mul_one] at hg
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, ← adjoinRootMk_X, h.pow_eq,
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
open Mathlib.Tactic.RealRootCount (coeffAddSmul coeffMul)

namespace Mathlib.Tactic.PolynomialIrred

/-- Proves `RabinHelper p f n n g'` for some `g'`, from the proof `hm` of
`RabinHelper p f n m g` (`none` when some `X ^ p ^ j - X` is not a unit, in which case the
polynomial is not irreducible modulo `p`). -/
partial def proveRabinHelper {p : ℕ} [Fact p.Prime] (b : ℕ) (f : List (ZMod p)) (fQ : Q(List ℤ))
    (hp : Q($p ≠ 0)) (n m : ℕ) (g : CoeffListLit) (hm : Q(RabinHelper $p $fQ $n $m $(g.lit))) :
    MetaM (Option ((g : CoeffListLit) × Q(RabinHelper $p $fQ $n $n $(g.lit)))) := do
  if m = n then
    have hm : Q(RabinHelper $p $fQ $n $n $(g.lit)) := hm
    return some ⟨g, hm⟩
  let hu : Q($m ∣ $n → IsUnit (adjoinRootMk $p $fQ $(g.lit) - adjoinRootMk $p $fQ [0, 1])) ←
    if m ∣ n then
      let d : List (ZMod p) := coeffAddSmul (-1) [0, 1] g.coeffs
      have u := CoeffListLit.ofCoeffs (invMod f d)
      let (quot, rem) := divMod (coeffMul u.coeffs d) f
      unless rem == [1] do return none
      have hmul := certifyMul b f fQ hp u g quot ⟨1 :: u.vals, q(1 :: $(u.lit))⟩
      pure q(fun _ ↦ isUnit_adjoinRootMk_sub_of_mul_eq $hmul)
    else
      let hd ← mkDecideProofQ q(¬ $m ∣ $n)
      pure q(fun hmn ↦ absurd hmn $hd)
  let ⟨g', hg⟩ := provePow b f fQ hp g p
  proveRabinHelper b f fQ hp n (m + 1) g' q(($hm).add_one $hg $hu)

/-- Proves `Irreducible (ofCoeffList l)` by Rabin's test modulo the prime `p` (`none` when `p`
divides the leading coefficient or the polynomial is not irreducible modulo `p`). -/
def proveRabin (p : ℕ) (l : List ℤ) : MetaM (Option Q(Irreducible (ofCoeffList $l))) := do
  if hprime : p.Prime then
    have := Fact.mk hprime
    let hp : Q(Nat.Prime $p) ← (Primality.provePrime p).run' {}
    unless 2 ≤ l.length do throwError "the polynomial is constant"
    unless l.foldr (fun a d ↦ Int.gcd a d) 0 == 1 do throwError "the polynomial is not primitive"
    if (l.getLastD 0).natAbs % p == 0 then return none
    -- One term for `l`, shared by every statement below (each `$l` would build its own copy).
    have lQ : Q(List ℤ) := toExpr l
    let f : List (ZMod p) := l.map Int.cast
    have n : ℕ := l.length - 1
    -- Both sides of every product checked below have a value at `1` below `b`.
    have b : ℕ := 2 * (l.length * p) ^ 2
    have hp0 : Q($p ≠ 0) := q(($hp).ne_zero)
    let some ⟨g, h⟩ ← proveRabinHelper b f lQ hp0 n 0 ⟨[0, 1], q([0, 1])⟩ q(.zero _ _ _) |
      return none
    let (quot, rem) := divMod (coeffAddSmul (-1) [0, 1] g.coeffs) f
    unless rem.isEmpty do return none
    have hg := certifyMul b f lQ hp0 g ⟨[1], q([1])⟩ quot ⟨[0, 1], q([0, 1])⟩
    have hprim : Q(List.foldr (fun a d ↦ Int.gcd a d) 0 $lQ = 1) := (q(Eq.refl 1) : Expr)
    let hlc ← mkDecideProofQ q((List.getD $lQ $n 0).natAbs % $p ≠ 0)
    have hn : Q(List.length $lQ = $n + 1) := (q(Eq.refl ($n + 1)) : Expr)
    let hn0 ← mkDecideProofQ q($n ≠ 0)
    have pf : Q(Irreducible (ofCoeffList $l)) :=
      (q(($h).irreducible $hp $hprim $hlc $hn $hn0 $hg) : Expr)
    return some pf
  else throwError "{p} is not prime"

end Mathlib.Tactic.PolynomialIrred
