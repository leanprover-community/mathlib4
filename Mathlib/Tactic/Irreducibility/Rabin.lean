/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.Irreducibility.MulMod
public meta import Mathlib.Util.Qq
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Irreducibility.MulMod

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension

/-!
# Rabin certificates for the irreducibility of integer polynomials

A monic `f : ℤ[X]` of degree `n` is irreducible if Rabin's test shows it irreducible modulo a prime
`p`, by checking that `f` divides `X ^ p ^ n - X` and is coprime to `X ^ p ^ m - X` modulo `p` for
every proper divisor `m` of `n`. `proveRabin` proves these facts for one `m` after another, each
power `X ^ p ^ (m + 1)` from the one before it, and `RabinHelper.irreducible` concludes.
-/

open Polynomial

namespace Mathlib.Tactic.Irreducibility

section ofCoeffList

-- TODO: these lemmas are copied from #46276. Remove the copies and share its lemmas once it lands.

variable {R : Type*} [Semiring R] {l : List R}

theorem coeff_ofCoeffList_length_sub_one (l : List R) :
    (ofCoeffList l).coeff (l.length - 1) = l.getLastD 0 := by
  simp only [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?]

theorem natDegree_ofCoeffList (h : l.getLastD 0 ≠ 0) :
    (ofCoeffList l).natDegree = l.length - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by lia)]
  · rwa [coeff_ofCoeffList_length_sub_one]

theorem leadingCoeff_ofCoeffList (h : l.getLastD 0 ≠ 0) :
    (ofCoeffList l).leadingCoeff = l.getLastD 0 := by
  rw [leadingCoeff, natDegree_ofCoeffList h, coeff_ofCoeffList_length_sub_one]

end ofCoeffList

end Mathlib.Tactic.Irreducibility

public section

namespace Mathlib.Tactic.Irreducibility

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
    (hf : f.getLast? = some 1) (hn : f.length = n + 1) (hn0 : n ≠ 0)
    (hg : adjoinRootMk p f g * adjoinRootMk p f [1] = adjoinRootMk p f [0, 1]) :
    Irreducible (ofCoeffList f) := by
  have := Fact.mk hp
  have hlast : f.getLastD 0 = 1 := by rw [List.getLastD_eq_getLast?, hf, Option.getD_some]
  have hmonic : (ofCoeffList f).Monic := by
    rw [Monic, leadingCoeff_ofCoeffList (by rw [hlast]; exact one_ne_zero), hlast]
  have hdeg : ((ofCoeffList f).map (Int.castRingHom (ZMod p))).natDegree = n := by
    rw [hmonic.natDegree_map, natDegree_ofCoeffList (by rw [hlast]; exact one_ne_zero), hn,
      Nat.add_sub_cancel]
  rw [adjoinRootMk_one, mul_one] at hg
  refine hmonic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _
    (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime.mpr
      ⟨hdeg ▸ Nat.pos_of_ne_zero hn0, ?_, fun m hm hmn ↦ ?_⟩)
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, Nat.card_zmod, hdeg,
      ← adjoinRootMk_X, h.pow_eq, hg, sub_self]
  · rw [hdeg] at hm hmn
    obtain ⟨u, hu⟩ :=
      (h.isUnit ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm).lt_of_ne hmn) hm).exists_left_inv
    induction u using AdjoinRoot.induction_on with | ih a
    rw [Nat.card_zmod]
    obtain ⟨c, hc⟩ : (ofCoeffList f).map (Int.castRingHom (ZMod p)) ∣ a * (X ^ p ^ m - X) - 1 :=
      AdjoinRoot.mk_eq_zero.mp (by simpa [adjoinRootMk_X, sub_eq_zero] using hu)
    refine ⟨-c, a, ?_⟩
    rw [neg_mul, mul_comm c, ← hc, neg_sub, sub_add_cancel]

end Mathlib.Tactic.Irreducibility

end

public meta section

open Lean Meta Qq
open Mathlib.Tactic.RealRootCount (coeffAddSmul coeffMul)

namespace Mathlib.Tactic.Irreducibility

section

variable {p : ℕ} [Fact p.Prime] (b : ℕ) (f : List (ZMod p)) (fQ : Q(List ℤ))
  (hp : Q($p ≠ 0))

/-- Proves `RabinHelper p f n n g'` for some `g'`, from the proof `hm` of
`RabinHelper p f n m g`. -/
partial def proveRabinHelper (n m : ℕ) (g : CoeffListLit)
    (hm : Q(RabinHelper $p $fQ $n $m $(g.lit))) :
    MetaM ((g : CoeffListLit) × Q(RabinHelper $p $fQ $n $n $(g.lit))) := do
  if m = n then
    have hm : Q(RabinHelper $p $fQ $n $n $(g.lit)) := hm
    return ⟨g, hm⟩
  let hu : Q($m ∣ $n → IsUnit (adjoinRootMk $p $fQ $(g.lit) - adjoinRootMk $p $fQ [0, 1])) ←
    if m ∣ n then
      let d : CoeffListLit := ⟨coeffSubMod p g.vals [0, 1], q(coeffSubMod $p $(g.lit) [0, 1])⟩
      have u := CoeffListLit.ofCoeffs (invMod f d.coeffs)
      let (quot, rem) := divMod (coeffMul u.coeffs d.coeffs) f
      unless rem == [1] do throwError "the polynomial is not irreducible modulo {p}"
      have hmul := certifyMul b f fQ hp u d (.ofCoeffs (quot.map (-·))) ⟨[1], q([1])⟩
      pure q(fun _ ↦ isUnit_adjoinRootMk_sub_of_mul_eq $hp $hmul)
    else
      let hd ← mkDecideProofQ q(¬ $m ∣ $n)
      pure q(fun hmn ↦ absurd hmn $hd)
  let ⟨g', hg⟩ := provePow b f fQ hp g p
  proveRabinHelper n (m + 1) g' q(($hm).add_one $hg $hu)

end

/-- Proves `Irreducible (ofCoeffList l)` by Rabin's test modulo the prime `p`, where `lQ` is the
literal of `l`. -/
def proveRabin (p : ℕ) [Fact p.Prime] (hp : Q(Nat.Prime $p)) (l : List ℤ) (lQ : Q(List ℤ)) :
    MetaM Q(Irreducible (ofCoeffList $lQ)) := do
  unless l.getLast? == some 1 do throwError "the polynomial is not monic"
  unless 2 ≤ l.length do throwError "the polynomial is constant"
  let f : List (ZMod p) := l.map Int.cast
  have n : ℕ := l.length - 1
  -- Both sides of every product checked below have a value at `1` below `b`.
  have b : ℕ := 2 * (l.length * p) ^ 2
  have hp0 : Q($p ≠ 0) := q(($hp).ne_zero)
  let ⟨g, h⟩ ← proveRabinHelper b f lQ hp0 n 0 ⟨[0, 1], q([0, 1])⟩ q(.zero _ _ _)
  let (quot, rem) := divMod (coeffAddSmul (-1) [0, 1] g.coeffs) f
  unless rem.isEmpty do throwError "the polynomial is not irreducible modulo {p}"
  have hg :=
    certifyMul b f lQ hp0 g ⟨[1], q([1])⟩ (.ofCoeffs (quot.map (-·))) ⟨[0, 1], q([0, 1])⟩
  have hf : Q(List.getLast? $lQ = some 1) := (q(Eq.refl (some (1 : ℤ))) : Expr)
  have hn : Q(List.length $lQ = $n + 1) := (q(Eq.refl ($n + 1)) : Expr)
  let hn0 ← mkDecideProofQ q($n ≠ 0)
  return q(($h).irreducible $hp $hf $hn $hn0 $hg)

end Mathlib.Tactic.Irreducibility
