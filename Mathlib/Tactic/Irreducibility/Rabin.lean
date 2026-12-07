/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Qq
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.RealRootCount.SturmCertificate

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension

/-!
# Rabin certificates for the irreducibility of integer polynomials

A monic `f : ℤ[X]` of degree `n` is irreducible if Rabin's test shows it irreducible modulo a prime
`p`, by checking that `f` divides `X ^ p ^ n - X` and is coprime to `X ^ p ^ m - X` modulo `p` for
every proper divisor `m` of `n`. `rabinCheck` runs the test on coefficient lists, given an inverse
that witnesses the coprimality, and `irreducible_of_rabinCheck` proves it sound.
-/

open Polynomial
open Mathlib.Tactic.RealRootCount (coeffAddSmul coeffLead coeffMul)

public section

namespace Mathlib.Tactic.Irreducibility

namespace Rabin

/-! ### Arithmetic modulo a monic polynomial on coefficient lists

`fInit` is the coefficient list of a monic polynomial without its leading coefficient `1`. -/

variable {R : Type*} [CommRing R]

/-- `reduceStep fInit l` is `l` modulo the monic polynomial with coefficient list `fInit ++ [1]`,
when `l` has at most one more coefficient than `fInit`. -/
@[expose] def reduceStep (fInit l : List R) : List R :=
  if l.length ≤ fInit.length then l else coeffAddSmul (-coeffLead l) fInit l.dropLast

/-- `reduce fInit g` is `g` modulo the monic polynomial with coefficient list `fInit ++ [1]`, by
Horner's rule from the leading coefficient of `g`. -/
@[expose] def reduce (fInit g : List R) : List R :=
  g.foldr (fun c r ↦ reduceStep fInit (c :: r)) []

/-- `mulMod fInit g h` is `g * h` modulo the monic polynomial with coefficient list
`fInit ++ [1]`. -/
@[expose] def mulMod (fInit g h : List R) : List R := reduce fInit (coeffMul g h)

/-- `powMod fInit g e` is `g ^ e` modulo the monic polynomial with coefficient list `fInit ++ [1]`,
by repeated squaring. -/
@[expose] def powMod (fInit g : List R) (e : ℕ) : List R :=
  if e = 0 then [1]
  else
    let r := powMod fInit g (e / 2)
    let r2 := mulMod fInit r r
    if e % 2 = 1 then mulMod fInit r2 g else r2

/-- `linearCombination cs rows acc` is `acc` plus the sum of the `rows` weighted by `cs`. -/
@[expose] def linearCombination (cs : List R) (rows : List (List R)) (acc : List R) : List R :=
  match cs, rows with
  | c :: cs, r :: rs => linearCombination cs rs (coeffAddSmul c r acc)
  | _, _ => acc

/-- `frobeniusMatrix p fInit` lists `X ^ (p * j)` modulo the monic polynomial of degree `n` with
coefficient list `fInit ++ [1]`, for `j < n`. These images of the basis under the Frobenius map
`g ↦ g ^ p` are computed once, so that every later `p`-th power is a linear combination of them. -/
@[expose] def frobeniusMatrix (p : ℕ) (fInit : List R) : List (List R) :=
  List.iterate (mulMod fInit · (powMod fInit (reduce fInit [0, 1]) p)) [1] fInit.length

/-- `powAndProd p fInit` is `X ^ p ^ n` and the product of `X ^ p ^ m - X` over the proper divisors
`m` of `n`, modulo the monic polynomial of degree `n` with coefficient list `fInit ++ [1]`. -/
@[expose] def powAndProd (p : ℕ) (fInit : List R) : List R × List R :=
  go (frobeniusMatrix p fInit) 0 fInit.length (reduce fInit [0, 1]) [1]
where
  /-- `go M m k g prod` applies `g ↦ linearCombination g M []` `k` times to `g = X ^ p ^ m`, and
  multiplies `prod` by `X ^ p ^ j - X` for each `j` from `m` to `m + k - 1` that divides `n`. -/
  go (M : List (List R)) (m k : ℕ) (g prod : List R) : List R × List R :=
    match k with
    | 0 => (g, prod)
    | i + 1 => go M (m + 1) i (linearCombination g M [])
        (if m ∣ fInit.length then mulMod fInit prod (coeffAddSmul (-1) (reduce fInit [0, 1]) g)
          else prod)

end Rabin

open Rabin in
/-- `rabinCheck p l b` checks that `ofCoeffList l` is monic of positive degree `n` and passes
Rabin's test modulo `p`, with `b` inverting the product of `X ^ p ^ m - X` over the proper divisors
`m` of `n` modulo `p` and `ofCoeffList l`. -/
@[expose] def rabinCheck (p : ℕ) (l : List ℤ) (b : List ℕ) : Bool :=
  let fInit := l.dropLast.map (Int.cast : ℤ → ZMod p)
  l.getLast? == some 1 &&
    (coeffAddSmul (-1) (reduce fInit [0, 1]) (powAndProd p fInit).1).all (· == 0) &&
    (coeffAddSmul (-1) [1] (mulMod fInit (b.map Nat.cast) (powAndProd p fInit).2)).all (· == 0)

open Rabin in
/-- The `b` that `rabinCheck p l b` takes, computed as the `(p ^ n - 2)`-th power of the product it
must invert. It is that inverse when `ofCoeffList l` is irreducible modulo `p`. -/
def rabinInverse (p : ℕ) (l : List ℤ) : List ℕ :=
  let fInit := l.dropLast.map (Int.cast : ℤ → ZMod p)
  (powMod fInit (powAndProd p fInit).2 (p ^ fInit.length - 2)).map ZMod.val

end Mathlib.Tactic.Irreducibility

end

namespace Mathlib.Tactic.Irreducibility

namespace Rabin

-- TODO: remove `ofCoeffList_coeffAddSmul` and `ofCoeffList_coeffMul` once #46276 lands.
theorem ofCoeffList_coeffAddSmul {R : Type*} [CommSemiring R] (c : R) (p q : List R) :
    ofCoeffList (coeffAddSmul c p q) = C c * ofCoeffList p + ofCoeffList q := by
  induction p generalizing q with
  | nil => rw [coeffAddSmul, ofCoeffList_nil, mul_zero, zero_add]
  | cons x p ih =>
    cases q with
    | nil =>
      rw [coeffAddSmul, ofCoeffList_cons, ih, ofCoeffList_cons, ofCoeffList_nil, C_mul]
      ring
    | cons y q =>
      rw [coeffAddSmul, ofCoeffList_cons, ih, ofCoeffList_cons, ofCoeffList_cons, C_add, C_mul]
      ring

theorem ofCoeffList_coeffMul {R : Type*} [CommSemiring R] (p q : List R) :
    ofCoeffList (coeffMul p q) = ofCoeffList p * ofCoeffList q := by
  induction p with
  | nil => rw [coeffMul, List.foldr_nil, ofCoeffList_nil, zero_mul]
  | cons c p ih =>
    calc ofCoeffList (coeffMul (c :: p) q)
      _ = ofCoeffList (coeffAddSmul c q (0 :: coeffMul p q)) := rfl
      _ = C c * ofCoeffList q + X * (ofCoeffList p * ofCoeffList q) := by
        rw [ofCoeffList_coeffAddSmul, ofCoeffList_zero_cons, ih]
      _ = ofCoeffList (c :: p) * ofCoeffList q := by rw [ofCoeffList_cons, add_mul, mul_assoc]

theorem length_coeffAddSmul {R : Type*} [Semiring R] (c : R) (p q : List R) :
    (coeffAddSmul c p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [coeffAddSmul]
  | cons x p ih => cases q <;> simp [coeffAddSmul, ih]

section CommRing

variable {R : Type*} [CommRing R] {fInit : List R}

theorem length_reduce_le (g : List R) : (reduce fInit g).length ≤ fInit.length := by
  induction g with
  | nil => simp [reduce]
  | cons c g ih =>
    change (reduceStep fInit (c :: reduce fInit g)).length ≤ _
    unfold reduceStep
    split_ifs with h
    · exact h
    · simp only [length_coeffAddSmul, List.length_dropLast, List.length_cons]
      lia

theorem reduce_nil (g : List R) : reduce [] g = [] := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    change reduceStep [] (c :: reduce [] g) = []
    rw [ih]
    rfl

theorem length_linearCombination_le {cs : List R} {rows : List (List R)} {acc : List R} {k : ℕ}
    (hrows : ∀ r ∈ rows, r.length ≤ k) (hacc : acc.length ≤ k) :
    (linearCombination cs rows acc).length ≤ k := by
  induction cs generalizing rows acc with
  | nil => simpa [linearCombination]
  | cons c cs ih =>
    cases rows with
    | nil => simpa [linearCombination]
    | cons r rs =>
      rw [List.forall_mem_cons] at hrows
      exact ih hrows.2 (by rw [length_coeffAddSmul]; exact max_le hrows.1 hacc)

theorem length_le_of_mem_frobeniusMatrix {p : ℕ} (hn : fInit.length ≠ 0) {r : List R}
    (hr : r ∈ frobeniusMatrix p fInit) : r.length ≤ fInit.length := by
  obtain ⟨i, -, rfl⟩ := List.mem_iterate.mp hr
  cases i with
  | zero => simpa using Nat.one_le_iff_ne_zero.mpr hn
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact length_reduce_le _

variable {A : Type*} [CommRing A] [Algebra R A] {α : A}

theorem aeval_linearCombination_iterate {f : List R → List R} {y : A}
    (hf : ∀ r, aeval α (ofCoeffList (f r)) = aeval α (ofCoeffList r) * y)
    (cs : List R) {k : ℕ} (hk : cs.length ≤ k) (r acc : List R) :
    aeval α (ofCoeffList (linearCombination cs (List.iterate f r k) acc)) =
      aeval α (ofCoeffList acc) + aeval α (ofCoeffList r) * aeval y (ofCoeffList cs) := by
  induction cs generalizing k r acc with
  | nil => simp [linearCombination]
  | cons c cs ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt (by simpa using hk))
    rw [zero_add, List.iterate, linearCombination,
      ih (by simpa using hk), hf, ofCoeffList_coeffAddSmul]
    simp only [map_add, map_mul, aeval_C, ofCoeffList_cons, aeval_X]
    ring

variable (hα : aeval α (ofCoeffList (fInit ++ [1])) = 0)
include hα

theorem aeval_reduce (g : List R) :
    aeval α (ofCoeffList (reduce fInit g)) = aeval α (ofCoeffList g) := by
  have hn : α ^ fInit.length = -aeval α (ofCoeffList fInit) := by
    rw [ofCoeffList_append, map_add, map_mul] at hα
    simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, map_one, mul_one, map_pow,
      aeval_X] at hα
    exact eq_neg_of_add_eq_zero_right hα
  induction g with
  | nil => rfl
  | cons c g ih =>
    change aeval α (ofCoeffList (reduceStep fInit (c :: reduce fInit g))) = _
    have hlen := length_reduce_le (fInit := fInit) g
    have hc : aeval α (ofCoeffList (c :: g)) = aeval α (ofCoeffList (c :: reduce fInit g)) := by
      simp only [ofCoeffList_cons, map_add, map_mul, ih]
    rw [hc]
    unfold reduceStep
    split_ifs with h
    · rfl
    · have hl : (c :: reduce fInit g).dropLast.length = fInit.length := by
        simp only [List.length_cons] at h
        simp only [List.length_dropLast, List.length_cons]
        lia
      have hne : c :: reduce fInit g ≠ [] := List.cons_ne_nil _ _
      generalize c :: reduce fInit g = l at hl hne ⊢
      conv_rhs => rw [← List.dropLast_concat_getLast hne]
      rw [ofCoeffList_coeffAddSmul, ofCoeffList_append, hl, coeffLead, List.getLastD_eq_getLast?,
        List.getLast?_eq_some_getLast hne]
      simp only [map_add, map_mul, map_neg, aeval_C, ofCoeffList_cons, ofCoeffList_nil, hn,
        Option.getD_some, mul_zero, add_zero, map_pow, aeval_X]
      ring

theorem aeval_mulMod (g h : List R) :
    aeval α (ofCoeffList (mulMod fInit g h)) =
      aeval α (ofCoeffList g) * aeval α (ofCoeffList h) := by
  rw [mulMod, aeval_reduce hα, ofCoeffList_coeffMul, map_mul]

theorem aeval_powMod (g : List R) (e : ℕ) :
    aeval α (ofCoeffList (powMod fInit g e)) = aeval α (ofCoeffList g) ^ e := by
  fun_induction powMod fInit g e with
  | case1 => simp [ofCoeffList_cons]
  | case2 e he r r2 hodd ih =>
    rw [aeval_mulMod hα, aeval_mulMod hα, ih, ← pow_add, ← pow_succ]
    congr 1
    lia
  | case3 e he r r2 heven ih =>
    rw [aeval_mulMod hα, ih, ← pow_add]
    congr 1
    lia

theorem aeval_reduce_X : aeval α (ofCoeffList (reduce fInit [0, 1])) = α := by
  simp [aeval_reduce hα, ofCoeffList_cons]

end CommRing

section ZMod

variable {p : ℕ} [Fact p.Prime] {fInit : List (ZMod p)} {A : Type*} [CommRing A]
  [Algebra (ZMod p) A] {α : A} (hα : aeval α (ofCoeffList (fInit ++ [1])) = 0)
include hα

theorem aeval_frobenius {g : List (ZMod p)} (hg : g.length ≤ fInit.length) :
    aeval α (ofCoeffList (linearCombination g (frobeniusMatrix p fInit) [])) =
      aeval α (ofCoeffList g) ^ p := by
  rw [frobeniusMatrix, aeval_linearCombination_iterate (y := α ^ p)
    (fun r ↦ by rw [aeval_mulMod hα, aeval_powMod hα, aeval_reduce_X hα]) g hg]
  simp [ofCoeffList_cons, ← expand_aeval, ZMod.expand_card]

theorem aeval_powAndProd_go (hn : fInit.length ≠ 0) (k : ℕ) {m : ℕ} {g prod : List (ZMod p)}
    (hg : g.length ≤ fInit.length) (hgv : aeval α (ofCoeffList g) = α ^ p ^ m) :
    aeval α (ofCoeffList (powAndProd.go fInit (frobeniusMatrix p fInit) m k g prod).1) =
        α ^ p ^ (m + k) ∧
      aeval α (ofCoeffList (powAndProd.go fInit (frobeniusMatrix p fInit) m k g prod).2) =
        aeval α (ofCoeffList prod) *
          ∏ j ∈ Finset.Ico m (m + k) with j ∣ fInit.length, (α ^ p ^ j - α) := by
  induction k generalizing m g prod with
  | zero => simp [powAndProd.go, hgv]
  | succ k ih =>
    have hg' : aeval α (ofCoeffList (linearCombination g (frobeniusMatrix p fInit) [])) =
        α ^ p ^ (m + 1) := by
      rw [aeval_frobenius hα hg, hgv, ← pow_mul, ← pow_succ]
    have hprod : aeval α (ofCoeffList (if m ∣ fInit.length then
        mulMod fInit prod (coeffAddSmul (-1) (reduce fInit [0, 1]) g) else prod)) =
        aeval α (ofCoeffList prod) * if m ∣ fInit.length then α ^ p ^ m - α else 1 := by
      split_ifs
      · rw [aeval_mulMod hα, ofCoeffList_coeffAddSmul, map_add, map_mul, aeval_reduce_X hα, hgv]
        simp
        ring
      · rw [mul_one]
    obtain ⟨h₁, h₂⟩ := ih (m := m + 1) (prod := if m ∣ fInit.length then
      mulMod fInit prod (coeffAddSmul (-1) (reduce fInit [0, 1]) g) else prod)
      (length_linearCombination_le (fun r hr ↦ length_le_of_mem_frobeniusMatrix hn hr) (by simp))
      hg'
    have hsplit : ∏ j ∈ Finset.Ico m (m + 1 + k) with j ∣ fInit.length, (α ^ p ^ j - α) =
        (if m ∣ fInit.length then α ^ p ^ m - α else 1) *
          ∏ j ∈ Finset.Ico (m + 1) (m + 1 + k) with j ∣ fInit.length, (α ^ p ^ j - α) := by
      rw [Finset.prod_filter, Finset.prod_filter,
        Finset.prod_eq_prod_Ico_succ_bot (by lia : m < m + 1 + k)]
    have hmk : m + (k + 1) = m + 1 + k := by lia
    rw [hmk, hsplit, ← mul_assoc, ← hprod]
    exact ⟨h₁, h₂⟩

end ZMod

end Rabin

open Rabin in
public theorem irreducible_of_rabinCheck {p : ℕ} (hp : p.Prime) {l : List ℤ} {b : List ℕ}
    (h : rabinCheck p l b = true) : Irreducible (ofCoeffList l) := by
  have := Fact.mk hp
  simp only [rabinCheck, powAndProd, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hlast, hpow⟩, hb⟩ := h
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  simp only [List.dropLast_concat] at hpow hb
  set fInit := l.map (Int.cast : ℤ → ZMod p)
  have hmonic : (ofCoeffList (l ++ [1])).Monic := by simp [Monic, leadingCoeff_ofCoeffList]
  set f := (ofCoeffList (l ++ [1])).map (Int.castRingHom (ZMod p))
  set α := AdjoinRoot.root f
  have hα : aeval α (ofCoeffList (fInit ++ [1])) = 0 := by
    have hf : f = ofCoeffList (fInit ++ [1]) := by simp [f, fInit, map_ofCoeffList]
    rw [AdjoinRoot.aeval_eq, ← hf, AdjoinRoot.mk_self]
  have hn : fInit.length ≠ 0 := by
    intro h0
    rw [List.length_eq_zero_iff.mp h0, mulMod, reduce_nil] at hb
    simp [coeffAddSmul] at hb
  have hdeg : f.natDegree = fInit.length := by
    simp [f, fInit, hmonic.natDegree_map, natDegree_ofCoeffList]
  obtain ⟨hX, hprod⟩ := aeval_powAndProd_go hα hn fInit.length (m := 0) (prod := [1])
    (length_reduce_le _) (by rw [aeval_reduce_X hα, pow_zero, pow_one])
  simp only [zero_add] at hX hprod
  have hXp : α ^ p ^ fInit.length = α := by
    have h0 := congrArg (aeval α) (ofCoeffList_eq_zero hpow)
    rw [ofCoeffList_coeffAddSmul, map_add, map_mul, aeval_C, aeval_reduce_X hα, hX, map_zero,
      map_neg, map_one] at h0
    linear_combination h0
  have hunit : IsUnit (∏ j ∈ fInit.length.properDivisors, (α ^ p ^ j - α)) := by
    rw [← Nat.filter_dvd_eq_properDivisors hn, Finset.range_eq_Ico]
    have h0 := congrArg (aeval α) (ofCoeffList_eq_zero hb)
    rw [ofCoeffList_coeffAddSmul, map_add, map_mul, aeval_C, aeval_mulMod hα, hprod, map_zero,
      map_neg, map_one] at h0
    simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, map_one, one_mul] at h0
    exact .of_mul_eq_one_right (aeval α (ofCoeffList (b.map Nat.cast))) (by linear_combination h0)
  refine hmonic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _
    (irreducible_of_root_pow_card_pow_eq_root_of_isUnit (hdeg ▸ Nat.pos_of_ne_zero hn) ?_
      fun m hm hmn ↦ ?_)
  · rw [Nat.card_zmod, hdeg, hXp]
  · rw [hdeg] at hm hmn
    rw [Nat.card_zmod]
    refine isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j ↦ α ^ p ^ j - α) ?_) hunit
    simpa [hm] using (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm).lt_of_ne hmn

end Mathlib.Tactic.Irreducibility

public meta section

open Lean Qq

namespace Mathlib.Tactic.Irreducibility

/-- Proves `Irreducible (ofCoeffList l)` from a proof that `p` is prime and the inverse `b`
passing `rabinCheck p l b`. -/
def certifyRabin (p : ℕ) (hp : Q(Nat.Prime $p)) (l : Q(List ℤ)) (b : List ℕ) :
    Q(Irreducible (Polynomial.ofCoeffList $l)) :=
  have h : Q(rabinCheck $p $l $b = true) := reflBoolTrue
  q(irreducible_of_rabinCheck $hp $h)

end Mathlib.Tactic.Irreducibility
