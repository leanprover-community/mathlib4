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

- `card_rootSet_of_realRootCount?`: If `realRootCount? d = some n` and `d` is a `SturmCertificate`
  of a multiple `k * f` of a polynomial `f` then `f` has `n` distinct real roots.
- `card_aroots_Ioo_of_realRootCountIoo?`: If `realRootCountIoo? d an ad bn bd = some n` and `d` is a
  `SturmCertificate` of a multiple `k * f` of a polynomial `f` then `f` has `n` distinct real roots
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

section ofCoeffList

variable {R : Type*} [Semiring R] {l : List R}

theorem ofCoeffList_ne_zero (h : l.getLastD 0 ≠ 0) : ofCoeffList l ≠ 0 := by
  intro h1
  rw [← coeff_ofCoeffList_length_sub_one, h1] at h
  contradiction

theorem ofCoeffList_coeffDerivative (p : List R) :
    ofCoeffList (coeffDerivative p) = derivative (ofCoeffList p) := by
  ext n
  rw [coeff_derivative, coeff_ofCoeffList, coeff_ofCoeffList, coeffDerivative]
  cases p with
  | nil => simp
  | cons c p =>
    rw [List.tail_cons, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_zipIdx, List.getD_eq_getElem?_getD]
    cases p[n]? with
    | none => simp
    | some a => simp [Nat.cast_comm, add_comm]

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

theorem ofCoeffList_eq_zero (h : ∀ x ∈ l, x = 0) : ofCoeffList l = 0 := by
  induction l with
  | nil => rw [ofCoeffList_nil]
  | cons c l ih =>
    rw [List.forall_mem_cons] at h
    rw [ofCoeffList_cons, h.1, ih h.2, map_zero, mul_zero, add_zero]

public theorem map_ofCoeffList_nil {R : Type*} [Ring R] :
    (ofCoeffList ([] : List ℤ)).map (Int.castRingHom R) = 0 := by
  simp

public theorem map_ofCoeffList_cons {R : Type*} [Ring R] (c : ℤ) (p : List ℤ) :
    (ofCoeffList (c :: p)).map (Int.castRingHom R) =
      (c : R[X]) + X * (ofCoeffList p).map (Int.castRingHom R) := by
  simp [ofCoeffList_cons]

end ofCoeffList

variable {p q : List ℤ} {step : SturmStep ℤ} {steps : List (SturmStep ℤ)} {entries : List (List ℤ)}

/-- The real polynomial that `p` represents. -/
noncomputable def toReal (p : List ℤ) : ℝ[X] := (ofCoeffList p).map (Int.castRingHom ℝ)

theorem toReal_ne_zero (h : coeffLead p ≠ 0) : toReal p ≠ 0 := by
  simp only [toReal, Polynomial.map_ne_zero_iff, RingHom.injective_int]
  exact ofCoeffList_ne_zero h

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

theorem toReal_coeffAddSmul (c : ℤ) (p q : List ℤ) :
    toReal (coeffAddSmul c p q) = C (c : ℝ) * toReal p + toReal q := by
  simp [toReal, ofCoeffList_coeffAddSmul]

theorem toReal_coeffMul (p q : List ℤ) : toReal (coeffMul p q) = toReal p * toReal q := by
  simp [toReal, ofCoeffList_coeffMul]

theorem sign_neg_one_pow_mul_leadingCoeff_toReal (h : coeffLead p ≠ 0) :
    sign ((-1) ^ (toReal p).natDegree * (toReal p).leadingCoeff) =
      sign (if p.length % 2 = 0 then -coeffLead p else coeffLead p) := by
  cases p with
  | nil => exact absurd rfl h
  | cons c p =>
    simp only [natDegree_toReal h, leadingCoeff_toReal h, List.length_cons, Nat.add_sub_cancel]
    rcases Nat.even_or_odd p.length with hp | hp
    · rw [ite_eq_right (by grind), hp.neg_one_pow, one_mul, sign_intCast]
    · rw [ite_eq_left (by grind), hp.neg_one_pow, neg_one_mul, Left.sign_neg, Left.sign_neg,
        sign_intCast]

theorem toReal_eq_map_algebraMap (R : Type*) [CommRing R] [Algebra R ℝ] (s : List ℤ) :
    toReal s = ((ofCoeffList s).map (Int.castRingHom R)).map (algebraMap R ℝ) := by
  rw [toReal, Polynomial.map_map]
  congrm (ofCoeffList s).map ?_
  exact RingHom.ext_int (Int.castRingHom ℝ) ((algebraMap R ℝ).comp (Int.castRingHom R))

theorem roots_toReal {R : Type*} [CommRing R] [Algebra R ℝ] {f : R[X]} {k : ℕ} {s : List ℤ}
    (hf : (k : R[X]) * f = (ofCoeffList s).map (Int.castRingHom R)) (hs : coeffLead s ≠ 0) :
    (toReal s).roots = f.aroots ℝ := by
  have hk : k ≠ 0 := by
    rintro rfl
    apply toReal_ne_zero hs
    rw [toReal_eq_map_algebraMap R, ← hf]
    simp
  rw [toReal_eq_map_algebraMap R, ← hf, Polynomial.map_mul, Polynomial.map_natCast,
    ← C_eq_natCast]
  exact roots_C_mul _ (Nat.cast_ne_zero.mpr hk)

theorem eval_toReal_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    (toReal (c :: p)).eval x = c + x * (toReal p).eval x := by
  simp [toReal, map_ofCoeffList_cons]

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

theorem SturmStep.check_iff :
    step.check p q = true ↔ 0 < step.a ∧ 0 < step.c ∧ coeffLead q ≠ 0 ∧ step.r.length < q.length ∧
      ∀ x ∈ coeffAddSmul step.c step.r (coeffAddSmul step.a p (coeffMul step.b q)), x = 0 := by
  simp [SturmStep.check, and_assoc]

theorem SturmStep.eq_zero_of_check (h : step.check p q = true) :
    C (step.a : ℝ) * toReal p + toReal step.b * toReal q + C (step.c : ℝ) * toReal step.r = 0 := by
  obtain ⟨_, _, _, _, hz⟩ := SturmStep.check_iff.mp h
  calc C (step.a : ℝ) * toReal p + toReal step.b * toReal q + C (step.c : ℝ) * toReal step.r
    _ = toReal (coeffAddSmul step.c step.r (coeffAddSmul step.a p (coeffMul step.b q))) := by
      rw [toReal_coeffAddSmul, toReal_coeffAddSmul, toReal_coeffMul, add_comm]
    _ = 0 := by rw [toReal, ofCoeffList_eq_zero hz, Polynomial.map_zero]

theorem sturmEntries?_nil : sturmEntries? p q [] = some entries ↔ q = [] ∧ [p] = entries := by
  cases q <;> simp [sturmEntries?]

theorem sturmEntries?_cons :
    sturmEntries? p q (step :: steps) = some entries ↔
      step.check p q = true ∧
        ∃ entries', sturmEntries? q step.r steps = some entries' ∧ p :: entries' = entries := by
  simp [sturmEntries?]

theorem exists_pos_eq_C_mul_neg_mod {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a c x y : K} {b u v r : K[X]} (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : C a * (C x * u) + b * (C y * v) + C c * r = 0) (hdeg : r.degree < (C y * v).degree) :
    ∃ z > 0, r = C z * (-u % v) := by
  rw [degree_C_mul hy.ne', ← degree_C_mul hc.ne'] at hdeg
  have key : C c * r = C (a * x) * (-u % v) :=
    calc C c * r
      _ = (b * C y * v + C c * r) % v := (mul_add_mod_of_degree_lt hdeg).symm
      _ = (C (a * x) * -u) % v := by
        congrm ?_ % v
        rw [C_mul]
        linear_combination h
      _ = C (a * x) * (-u % v) := C_mul_mod ..
  refine ⟨c⁻¹ * (a * x), by positivity, mul_left_cancel₀ (C_ne_zero.mpr hc.ne') ?_⟩
  rw [key, ← mul_assoc, ← C_mul, mul_inv_cancel_left₀ hc.ne']

/-- `L` is the Sturm sequence of `u` and `v` up to positive constant factors. -/
def IsScaledSturmSeq (u v : ℝ[X]) (L : List ℝ[X]) : Prop :=
  List.Forall₂ (fun s t => ∃ c > 0, t = C c * s) (sturmSeq u v) L

theorem isScaledSturmSeq_of_sturmEntries? {u v : ℝ[X]} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : toReal p = C x * u) (hq : toReal q = C y * v) (hu : u ≠ 0)
    (h : sturmEntries? p q steps = some entries) :
    IsScaledSturmSeq u v (entries.map toReal) := by
  unfold IsScaledSturmSeq
  induction steps generalizing p q u v x y entries with
  | nil =>
    obtain ⟨rfl, rfl⟩ := sturmEntries?_nil.mp h
    obtain rfl : v = 0 := by simpa [toReal, hy.ne'] using hq.symm
    rw [sturmSeq_cons hu, sturmSeq_zero_left]
    exact .cons ⟨x, hx, hp⟩ .nil
  | cons step steps ih =>
    obtain ⟨hstep, entries, hsteps, rfl⟩ := sturmEntries?_cons.mp h
    obtain ⟨ha, hc, hlead, hlen, _⟩ := SturmStep.check_iff.mp hstep
    obtain ⟨z, hz, hr⟩ : ∃ z > 0, toReal step.r = C z * (-u % v) := by
      apply exists_pos_eq_C_mul_neg_mod (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hc) hx hy
      · simpa only [hp, hq] using SturmStep.eq_zero_of_check hstep
      · simpa only [hq] using degree_toReal_lt_degree hlen hlead
    rw [List.map_cons, sturmSeq_cons hu]
    have hv := toReal_ne_zero hlead
    rw [hq] at hv
    exact .cons ⟨x, hx, hp⟩ (ih hy hz hq hr (right_ne_zero_of_mul hv) hsteps)

theorem SturmCertificate.entries?_eq_some_iff {d : SturmCertificate ℤ} :
    d.entries? = some entries ↔
      coeffLead d.p ≠ 0 ∧ sturmEntries? d.p (coeffDerivative d.p) d.steps = some entries := by
  simp [SturmCertificate.entries?]

theorem isScaledSturmSeq_of_entries? {d : SturmCertificate ℤ} (h : d.entries? = some entries) :
    IsScaledSturmSeq (toReal d.p) (derivative (toReal d.p)) (entries.map toReal) := by
  obtain ⟨hlead, hsteps⟩ := SturmCertificate.entries?_eq_some_iff.mp h
  refine isScaledSturmSeq_of_sturmEntries? one_pos one_pos ?_ ?_ (toReal_ne_zero hlead) hsteps
  · simp
  · simp [toReal_coeffDerivative]

theorem coeffLead_ne_zero_of_sturmEntries? (hp : coeffLead p ≠ 0)
    (h : sturmEntries? p q steps = some entries) : ∀ e ∈ entries, coeffLead e ≠ 0 := by
  induction steps generalizing p q entries with
  | nil =>
    obtain ⟨_, rfl⟩ := sturmEntries?_nil.mp h
    simpa using hp
  | cons step steps ih =>
    obtain ⟨hstep, entries, hsteps, rfl⟩ := sturmEntries?_cons.mp h
    obtain ⟨_, _, hlead, _⟩ := SturmStep.check_iff.mp hstep
    rw [List.forall_mem_cons]
    exact ⟨hp, ih hlead hsteps⟩

theorem coeffLead_ne_zero_of_entries? {d : SturmCertificate ℤ} (h : d.entries? = some entries) :
    ∀ e ∈ entries, coeffLead e ≠ 0 := by
  obtain ⟨hlead, hsteps⟩ := SturmCertificate.entries?_eq_some_iff.mp h
  exact coeffLead_ne_zero_of_sturmEntries? hlead hsteps

theorem signVariations_map_coeffLead (hentries : ∀ e ∈ entries, coeffLead e ≠ 0) :
    (entries.map coeffLead).signVariations =
      ((entries.map toReal).map (sign ∘ leadingCoeff)).signVariations := by
  rw [← List.signVariations_map_sign, List.map_map, List.map_map]
  congrm List.signVariations ?_
  exact List.map_congr_left fun e he => by simp [leadingCoeff_toReal (hentries e he)]

theorem signVariations_map_neg_coeffLead (hentries : ∀ e ∈ entries, coeffLead e ≠ 0) :
    (entries.map fun e => if e.length % 2 = 0 then -coeffLead e else coeffLead e).signVariations =
      ((entries.map toReal).map fun s =>
        sign ((-1) ^ s.natDegree * s.leadingCoeff)).signVariations := by
  rw [← List.signVariations_map_sign, List.map_map, List.map_map]
  congrm List.signVariations ?_
  exact List.map_congr_left fun e he =>
    (sign_neg_one_pow_mul_leadingCoeff_toReal (hentries e he)).symm

/-- The Sturm sequence of `f` and `g` can be replaced by a scaled one when counting sign variations,
if the sign `σ` does not change when a polynomial is multiplied by a positive constant. -/
theorem sturmSignVariations_of_isScaledSturmSeq {f g : ℝ[X]} {L : List ℝ[X]}
    (h : IsScaledSturmSeq f g L) {σ : ℝ[X] → SignType} (hσ : ∀ c > 0, ∀ s, σ (C c * s) = σ s) :
    sturmSignVariations f g σ = (L.map σ).signVariations := by
  congrm (List.signVariations ?_ : ℤ)
  rw [← List.forall₂_eq_eq_eq]
  refine List.rel_map ?_ h
  rintro s _ ⟨c, hc, rfl⟩
  exact (hσ c hc s).symm

theorem sturm_R_of_isScaledSturmSeq {f : ℝ[X]} {L : List ℝ[X]}
    (h : IsScaledSturmSeq f (derivative f) L) :
    (f.roots.toFinset.card : ℤ) =
      (L.map fun s => sign ((-1) ^ s.natDegree * s.leadingCoeff)).signVariations -
        (L.map (sign ∘ leadingCoeff)).signVariations := by
  rw [card_roots_univ_eq_sturmSignVariations_sub, sturmSignVariations_of_isScaledSturmSeq h,
    sturmSignVariations_of_isScaledSturmSeq h]
  · intro c hc s
    simp [sign_mul, sign_pos hc]
  · intro c hc s
    simp [natDegree_C_mul hc.ne', sign_mul, sign_pos hc]

public theorem card_rootSet_of_realRootCount? {R : Type*} [CommRing R] [Algebra R ℝ] {f : R[X]}
    {d : SturmCertificate ℤ} {k n : ℕ} [Fintype (f.rootSet ℝ)]
    (hf : (k : R[X]) * f = (ofCoeffList d.p).map (Int.castRingHom R))
    (h : realRootCount? d = some n) :
    Fintype.card (f.rootSet ℝ) = n := by
  rw [realRootCount?, Option.map_eq_some_iff] at h
  obtain ⟨entries, hentries, rfl⟩ := h
  obtain ⟨hlead, _⟩ := SturmCertificate.entries?_eq_some_iff.mp hentries
  calc Fintype.card (f.rootSet ℝ)
    _ = (toReal d.p).roots.toFinset.card := by
      rw [roots_toReal hf hlead]
      simp [rootSet_def]
    _ = (((entries.map toReal).map fun s =>
            sign ((-1) ^ s.natDegree * s.leadingCoeff)).signVariations -
          ((entries.map toReal).map (sign ∘ leadingCoeff)).signVariations : ℤ).toNat := by
      rw [← sturm_R_of_isScaledSturmSeq (isScaledSturmSeq_of_entries? hentries), Int.toNat_natCast]
    _ = (entries.map fun e =>
            if e.length % 2 = 0 then -coeffLead e else coeffLead e).signVariations -
          (entries.map coeffLead).signVariations := by
      have hlead := coeffLead_ne_zero_of_entries? hentries
      rw [signVariations_map_neg_coeffLead hlead, signVariations_map_coeffLead hlead, Int.toNat_sub]

theorem signVariations_map_evalScaled (n : ℤ) {d : ℤ} (hd : 0 < d) (entries : List (List ℤ)) :
    (entries.map (evalScaled n d)).signVariations =
      ((entries.map toReal).map (sign ∘ eval ((n : ℝ) / d))).signVariations := by
  rw [← List.signVariations_map_sign, List.map_map, List.map_map]
  congrm List.signVariations ?_
  exact List.map_congr_left fun e _ => sign_evalScaled n hd e

theorem sturm_Ioo_of_isScaledSturmSeq {f : ℝ[X]} {L : List ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0) (h : IsScaledSturmSeq f (derivative f) L) :
    (#{x ∈ f.roots.toFinset | a < x ∧ x < b} : ℤ) =
      (L.map (sign ∘ eval a)).signVariations - (L.map (sign ∘ eval b)).signVariations := by
  rw [card_roots_Ioo_eq_sturmSignVariations_sub hab ha hb,
    sturmSignVariations_of_isScaledSturmSeq h, sturmSignVariations_of_isScaledSturmSeq h]
  all_goals
    intro c hc s
    simp [sign_mul, sign_pos hc]

public theorem card_aroots_Ioo_of_realRootCountIoo? {R : Type*} [CommRing R] [Algebra R ℝ]
    {f : R[X]} {d : SturmCertificate ℤ} {an ad bn bd : ℤ} {k n : ℕ} {a b : ℝ}
    (ha : a = an / ad) (hb : b = bn / bd)
    (hf : (k : R[X]) * f = (ofCoeffList d.p).map (Int.castRingHom R))
    (h : realRootCountIoo? d an ad bn bd = some n) :
    #{x ∈ (f.aroots ℝ).toFinset | a < x ∧ x < b} = n := by
  subst ha hb
  simp only [realRootCountIoo?, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨had, hbd, hab, ha, hb, entries, hentries, rfl⟩ := h
  obtain ⟨hlead, _⟩ := SturmCertificate.entries?_eq_some_iff.mp hentries
  have hab' : (an : ℝ) / ad < bn / bd := by
    rw [div_lt_div_iff₀ (Int.cast_pos.mpr had) (Int.cast_pos.mpr hbd)]
    exact_mod_cast hab
  rw [← roots_toReal hf hlead]
  calc #{x ∈ (toReal d.p).roots.toFinset | (an : ℝ) / ad < x ∧ x < bn / bd}
    _ = (((entries.map toReal).map (sign ∘ eval ((an : ℝ) / ad))).signVariations -
          ((entries.map toReal).map (sign ∘ eval ((bn : ℝ) / bd))).signVariations : ℤ).toNat := by
      rw [← sturm_Ioo_of_isScaledSturmSeq hab' (eval_toReal_ne_zero had ha)
        (eval_toReal_ne_zero hbd hb) (isScaledSturmSeq_of_entries? hentries), Int.toNat_natCast]
    _ = (entries.map (evalScaled an ad)).signVariations -
          (entries.map (evalScaled bn bd)).signVariations := by
      rw [signVariations_map_evalScaled an had, signVariations_map_evalScaled bn hbd,
        Int.toNat_sub]

end Mathlib.Tactic.RealRootCount
