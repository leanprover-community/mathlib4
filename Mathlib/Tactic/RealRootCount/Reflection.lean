/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman
-/
module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.RealRootCount.SturmCertificate

import Mathlib.Analysis.Polynomial.Sturm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# `realRootCount?` and `realRootCountIoo?` compute the number of distinct real roots of a polynomial

This file proves that when `realRootCount?` computes a number from a
`Mathlib.Tactic.RealRootCount.SturmCertificate`, it is the number of distinct real roots of the
certificate's polynomial. Similarly it is proved that when `realRootCountIoo?` computes a number, it
is the number of those roots in the given open interval.

## Main results

- `ncard_rootSet_of_realRootCount?`: If `realRootCount? d = some n` and `d` is a `SturmCertificate`
  of a multiple `k • f` of a polynomial `f` then `f` has `n` distinct real roots.
- `card_aroots_Ioo_of_realRootCountIoo?`: If `realRootCountIoo? d an ad bn bd = some n` and `d` is a
  `SturmCertificate` of a multiple `k • f` of a polynomial `f` then `f` has `n` distinct real roots
  in the open interval from `an / ad` to `bn / bd`.

## Implementation notes

A `SturmCertificate` whose steps pass `SturmStep.check` defines the Sturm sequence of the
certificate's polynomial and its derivative up to a positive factor in each entry. A positive factor
does not change the sign of an entry, so Sturm's theorem
(`Polynomial.card_roots_univ_eq_sturmSignVariations_sub` and
`Polynomial.card_roots_Ioo_eq_sturmSignVariations_sub`) applies to the certificate's sequence.
-/

open Polynomial SignType Mathlib.Tactic.Polynomial
open scoped Finset

namespace Mathlib.Tactic.RealRootCount

variable {p q : List ℤ} {steps : List (SturmStep ℤ)} {entries : List (List ℤ)}

/-- The real polynomial that `p` represents. -/
noncomputable def toReal (p : List ℤ) : ℝ[X] := (ofCoeffList p).map (Int.castRingHom ℝ)

theorem toReal_ne_zero (h : coeffLead p ≠ 0) : toReal p ≠ 0 := by
  simp only [toReal, Polynomial.map_ne_zero_iff, RingHom.injective_int]
  exact leadingCoeff_ne_zero.mp (by rwa [leadingCoeff_ofCoeffList h])

theorem C_mul_toReal_ne_zero {x : ℝ} (hx : 0 < x) (h : coeffLead p ≠ 0) : C x * toReal p ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hx.ne') (toReal_ne_zero h)

theorem natDegree_toReal (h : coeffLead p ≠ 0) : (toReal p).natDegree = p.length - 1 := by
  simp only [toReal, natDegree_map_eq_of_injective, RingHom.injective_int, natDegree_ofCoeffList h]

theorem leadingCoeff_toReal (h : coeffLead p ≠ 0) : (toReal p).leadingCoeff = coeffLead p := by
  simp only [toReal, leadingCoeff_map_of_injective, RingHom.injective_int,
    leadingCoeff_ofCoeffList h, eq_intCast, coeffLead]

theorem degree_toReal_lt_degree (hlen : p.length < q.length) (h : coeffLead q ≠ 0) :
    (toReal p).degree < (toReal q).degree := by
  rw [degree_eq_natDegree (toReal_ne_zero h), natDegree_toReal h, degree_lt_iff_coeff_zero]
  intro k hk
  rw [toReal, coeff_map, coeff_ofCoeffList, List.getD_eq_default _ _ (by lia), map_zero]

theorem toReal_coeffDerivative (p : List ℤ) :
    toReal (coeffDerivative p) = derivative (toReal p) := by
  simp only [toReal, derivative_map, ofCoeffList_coeffDerivative]

theorem toReal_eq_map_algebraMap (R : Type*) [CommRing R] [Algebra R ℝ] (s : List ℤ) :
    toReal s = ((ofCoeffList s).map (Int.castRingHom R)).map (algebraMap R ℝ) := by
  rw [toReal, Polynomial.map_map, RingHom.eq_intCast' ((algebraMap R ℝ).comp _)]

theorem roots_toReal {R : Type*} [CommRing R] [Algebra R ℝ] {f : R[X]} {k : ℕ} {s : List ℤ}
    (hf : k • f = (ofCoeffList s).map (Int.castRingHom R)) (hs : coeffLead s ≠ 0) :
    (toReal s).roots = f.aroots ℝ := by
  have hk : k ≠ 0 := by
    rintro rfl
    apply toReal_ne_zero hs
    rw [toReal_eq_map_algebraMap R, ← hf]
    simp
  rw [toReal_eq_map_algebraMap R, ← hf, ← coe_mapRingHom, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  exact roots_smul_of_ne_zero _ (Nat.cast_ne_zero.mpr hk)

theorem eval_toReal_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    (toReal (c :: p)).eval x = c + x * (toReal p).eval x := by
  simp [toReal, ofCoeffList_cons]

theorem cast_evalScaled (n d : ℤ) (p : List ℤ) {x : ℝ} (hx : d * x = n) :
    (d : ℝ) * evalScaled n d p = d ^ p.length * (toReal p).eval x := by
  induction p with
  | nil => simp [evalScaled, toReal]
  | cons c p ih =>
    rw [evalScaled, eval_toReal_cons, List.length_cons]
    push_cast
    calc (d : ℝ) * (c * d ^ p.length + n * evalScaled n d p)
      _ = c * d ^ (p.length + 1) + n * (d * evalScaled n d p) := by ring
      _ = c * d ^ (p.length + 1) + d * x * (d ^ p.length * (toReal p).eval x) := by rw [ih, hx]
      _ = d ^ (p.length + 1) * (c + x * (toReal p).eval x) := by ring

theorem sign_evalScaled (n : ℤ) {d : ℤ} (hd : 0 < d) (p : List ℤ) :
    sign (evalScaled n d p) = sign ((toReal p).eval ((n : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := Int.cast_pos.mpr hd
  calc sign (evalScaled n d p)
    _ = sign ((d : ℝ) * evalScaled n d p) := by simp [sign_mul, sign_pos hd']
    _ = sign ((d : ℝ) ^ p.length * (toReal p).eval ((n : ℝ) / d)) := by
      rw [cast_evalScaled n d p (mul_div_cancel₀ _ hd'.ne')]
    _ = sign ((toReal p).eval ((n : ℝ) / d)) := by simp [sign_mul, sign_pow, sign_pos hd']

theorem eval_toReal_ne_zero {n d : ℤ} (hd : 0 < d) (h : evalScaled n d p ≠ 0) :
    (toReal p).eval ((n : ℝ) / d) ≠ 0 := by
  rwa [← sign_ne_zero, ← sign_evalScaled n hd, sign_ne_zero]

theorem neg_C_mul_mod_C_mul {K : Type*} [Field K] {a c x y : K} {p q b r : K[X]}
    (ha : a ≠ 0) (hy : y ≠ 0) (h : C a * p + b * q + C c * r = 0) (hdeg : r.degree < q.degree) :
    -(C x * p) % (C y * q) = C (x * c / a) * r := by
  have key : -(C x * p) = (C (x / a / y) * b) * (C y * q) + C (x * c / a) * r := by
    have h₁ : C x = C (x / a) * C a := by rw [← C_mul, div_mul_cancel₀ _ ha]
    have h₂ : C (x / a) = C (x / a / y) * C y := by rw [← C_mul, div_mul_cancel₀ _ hy]
    have h₃ : C (x * c / a) = C (x / a) * C c := by rw [← C_mul, div_mul_eq_mul_div]
    linear_combination (-p) * h₁ - C (x / a) * h + b * q * h₂ - r * h₃
  rw [key, mul_add_mod_of_degree_lt]
  rw [degree_C_mul hy, ← smul_eq_C_mul]
  exact (degree_smul_le _ _).trans_lt hdeg

/-- `entries` represents the Sturm sequence of `u` and `v` up to positive constant factors. -/
def IsScaledSturmSeq (u v : ℝ[X]) (entries : List (List ℤ)) : Prop :=
  (sturmSeq u v).Forall₂ (fun s e ↦ coeffLead e ≠ 0 ∧ ∃ c > 0, s = C c * toReal e) entries

theorem isScaledSturmSeq_of_sturmEntries? {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : coeffLead p ≠ 0) (h : sturmEntries? p q steps = some entries) :
    IsScaledSturmSeq (C x * toReal p) (C y * toReal q) entries := by
  unfold IsScaledSturmSeq
  induction steps generalizing p q x y entries with
  | nil =>
    obtain ⟨rfl, rfl⟩ := sturmEntries?_nil.mp h
    have hq : C y * toReal [] = 0 := by simp [toReal]
    rw [hq, sturmSeq_cons (C_mul_toReal_ne_zero hx hp), sturmSeq_zero_left]
    exact .cons ⟨hp, x, hx, rfl⟩ .nil
  | cons step steps ih =>
    obtain ⟨hstep, entries, hsteps, rfl⟩ := sturmEntries?_cons.mp h
    simp only [SturmStep.check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true,
      beq_iff_eq, and_assoc, ← ofCoeffList_eq_zero_iff] at hstep
    obtain ⟨ha, hc, hq, hlen, h⟩ := hstep
    have h' : C (step.a : ℝ) * toReal p + toReal step.b * toReal q +
        C (step.c : ℝ) * toReal step.r = 0 := by
      simpa [toReal, ofCoeffList_coeffAddSmul, ofCoeffList_coeffMul, add_comm] using
        congr(($h).map (Int.castRingHom ℝ))
    have ha' : (0 : ℝ) < step.a := Int.cast_pos.mpr ha
    have hc' : (0 : ℝ) < step.c := Int.cast_pos.mpr hc
    rw [sturmSeq_cons (C_mul_toReal_ne_zero hx hp), neg_C_mul_mod_C_mul ha'.ne' hy.ne' h'
      (degree_toReal_lt_degree hlen hq)]
    exact .cons ⟨hp, x, hx, rfl⟩ (ih hy (by positivity) hq hsteps)

theorem isScaledSturmSeq_of_entries? {d : SturmCertificate ℤ} (h : d.entries? = some entries) :
    IsScaledSturmSeq (toReal d.p) (derivative (toReal d.p)) entries := by
  obtain ⟨hlead, hsteps⟩ := SturmCertificate.entries?_eq_some_iff.mp h
  simpa [toReal_coeffDerivative] using
    isScaledSturmSeq_of_sturmEntries? one_pos one_pos hlead hsteps

/-- Sign variations of the Sturm sequence can be computed from the certificate's entries. -/
theorem sturmSignVariations_eq_of_entries? {d : SturmCertificate ℤ} (h : d.entries? = some entries)
    {σ : ℝ[X] → SignType} {τ : List ℤ → ℤ}
    (hστ : ∀ c > 0, ∀ e, coeffLead e ≠ 0 → σ (C c * toReal e) = sign (τ e)) :
    sturmSignVariations (toReal d.p) (derivative (toReal d.p)) σ =
      (entries.map τ).signVariations := by
  rw [← List.signVariations_map_sign (l := entries.map τ), List.map_map]
  congrm (List.signVariations ?_ : ℤ)
  rw [← List.forall₂_eq_eq_eq]
  refine List.rel_map ?_ (isScaledSturmSeq_of_entries? h)
  rintro _ e ⟨he, c, hc, rfl⟩
  exact hστ c hc e he

theorem sturmSignVariations_atTop {d : SturmCertificate ℤ} (h : d.entries? = some entries) :
    sturmSignVariations (toReal d.p) (derivative (toReal d.p)) (sign ∘ leadingCoeff) =
      (entries.map coeffLead).signVariations :=
  sturmSignVariations_eq_of_entries? h fun c hc e he ↦ by
    simp [leadingCoeff_toReal he, sign_mul, sign_pos hc]

theorem sturmSignVariations_atBot {d : SturmCertificate ℤ} (h : d.entries? = some entries) :
    sturmSignVariations (toReal d.p) (derivative (toReal d.p))
        (fun s ↦ sign ((-1) ^ s.natDegree * s.leadingCoeff)) =
      (entries.map fun e ↦
        if e.length % 2 = 0 then -coeffLead e else coeffLead e).signVariations :=
  sturmSignVariations_eq_of_entries? h fun c hc e he ↦ by
    have hlen : e ≠ [] := by rintro rfl; exact he rfl
    have hpar : Even (e.length - 1) ↔ ¬ e.length % 2 = 0 := by grind
    simp only [natDegree_C_mul hc.ne', natDegree_toReal he, neg_one_pow_eq_ite, hpar]
    split_ifs <;> simp [leadingCoeff_toReal he, sign_mul, sign_pos hc, Left.sign_neg]

theorem sturmSignVariations_eval {d : SturmCertificate ℤ} (h : d.entries? = some entries)
    (n : ℤ) {m : ℤ} (hm : 0 < m) :
    sturmSignVariations (toReal d.p) (derivative (toReal d.p)) (sign ∘ eval ((n : ℝ) / m)) =
      (entries.map (evalScaled n m)).signVariations :=
  sturmSignVariations_eq_of_entries? h fun c hc e _ ↦ by
    simp [sign_evalScaled n hm, sign_mul, sign_pos hc]

public section

variable {R : Type*} [CommRing R] [Algebra R ℝ] {f : R[X]} {d : SturmCertificate ℤ} {k n : ℕ}
  (hf : k • f = (ofCoeffList d.p).map (Int.castRingHom R))
include hf

theorem ncard_rootSet_of_realRootCount? (h : realRootCount? d = some n) :
    (f.rootSet ℝ).ncard = n := by
  rw [realRootCount?, Option.map_eq_some_iff] at h
  obtain ⟨entries, hentries, rfl⟩ := h
  obtain ⟨hlead, -⟩ := SturmCertificate.entries?_eq_some_iff.mp hentries
  have key := card_roots_univ_eq_sturmSignVariations_sub (toReal d.p)
  rw [sturmSignVariations_atBot hentries, sturmSignVariations_atTop hentries,
    roots_toReal hf hlead] at key
  rw [rootSet_def, Set.ncard_coe_finset]
  lia

theorem card_aroots_Ioo_of_realRootCountIoo? {an ad bn bd : ℤ}
    (h : realRootCountIoo? d an ad bn bd = some n) :
    letI a : ℝ := an / ad
    letI b : ℝ := bn / bd
    #{x ∈ (f.aroots ℝ).toFinset | a < x ∧ x < b} = n := by
  simp only [realRootCountIoo?, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨had, hbd, hab, ha, hb, entries, hentries, rfl⟩ := h
  obtain ⟨hlead, -⟩ := SturmCertificate.entries?_eq_some_iff.mp hentries
  have hab' : (an : ℝ) / ad < bn / bd := by
    rw [div_lt_div_iff₀ (Int.cast_pos.mpr had) (Int.cast_pos.mpr hbd)]
    exact_mod_cast hab
  have key := card_roots_Ioo_eq_sturmSignVariations_sub hab' (eval_toReal_ne_zero had ha)
    (eval_toReal_ne_zero hbd hb)
  rw [sturmSignVariations_eval hentries an had, sturmSignVariations_eval hentries bn hbd,
    roots_toReal hf hlead] at key
  lia

end

end Mathlib.Tactic.RealRootCount
