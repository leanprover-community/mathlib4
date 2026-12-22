/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.Computability.TuringMachine.OracleTM2

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Baker–Gill–Solovay Separation (`∃ B, P^B ≠ NP^B`)

This file proves the separation half of the Baker–Gill–Solovay relativization theorem (1975) on
concrete multi-stack oracle Turing machines (`Turing.OracleTM2`): there exists an oracle
`B : List Bool → Bool` and a decision language `L : List Bool → Bool` such that
`OracleTM2.InNP B L` and `¬ OracleTM2.InP B L`.

## Main definitions

* `Turing.OracleTM2.unaryWitnessLang B`: the classic Baker–Gill–Solovay language
  `U_B = {x | ∃ w, w.length = x.length ∧ B w = true}`.

## Main theorems

* `Turing.OracleTM2.unaryWitnessLang_inNP`: for every oracle `B`, `unaryWitnessLang B ∈ NP^B`.
* `Turing.OracleTM2.exists_oracle_P_ne_NP`: staged diagonalization over an enumeration of all
  `(OracleTM2, Polynomial ℕ)` pairs constructs an oracle `B` with `unaryWitnessLang B ∉ P^B`,
  hence `∃ B L, InNP B L ∧ ¬ InP B L`.

## References

* T. Baker, J. Gill, and R. Solovay, *Relativizations of the P =? NP question*,
  SIAM J. Comput. 4 (1975), 431–442.

## Tags

Baker-Gill-Solovay, relativization, oracle separation, oracle Turing machine, P vs NP
-/

public section

namespace Turing.OracleTM2

/-- Classic Baker–Gill–Solovay unary witness language `U_B`:
`x ∈ U_B` iff there exists a bitstring `w` of the same length as `x` with `B w = true`. -/
noncomputable def unaryWitnessLang (B : List Bool → Bool) : List Bool → Bool :=
  fun x ↦ open Classical in decide (∃ w : List Bool, w.length = x.length ∧ B w = true)

section UnaryVerifier

private abbrev unaryVerifierTM : OracleTM2 where
  nK := 3
  k₀ := ⟨0, by omega⟩
  k₁ := ⟨2, by omega⟩
  nΛ := 3
  main := ⟨0, by omega⟩
  nσ := 6
  initialState := ⟨0, by omega⟩
  m := fun l ↦
    if l.val = 0 then
      .pop ⟨0, by omega⟩
        (fun _ opt ↦ match opt with | some true => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩)
        (.branch (fun v ↦ decide (v.val = 1))
          (.pop ⟨0, by omega⟩ (fun _ _ ↦ ⟨0, by omega⟩)
            (.push ⟨1, by omega⟩ (fun _ ↦ true)
              (.goto (fun _ ↦ ⟨0, by omega⟩))))
          (.goto (fun _ ↦ ⟨1, by omega⟩)))
    else if l.val = 1 then
      .query ⟨0, by omega⟩
        (fun _ ans ↦ if ans then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        (.goto (fun _ ↦ ⟨2, by omega⟩))
    else
      .pop ⟨0, by omega⟩
        (fun v opt0 ↦ match opt0 with
          | none => ⟨v.val % 2, by omega⟩
          | some _ => ⟨v.val % 2 + 2, by omega⟩)
        (.branch (fun v ↦ decide (2 ≤ v.val))
          (.pop ⟨1, by omega⟩
            (fun v opt1 ↦ match opt1 with
              | none => ⟨4, by omega⟩
              | some _ => ⟨v.val % 2, by omega⟩)
            (.branch (fun v ↦ decide (v.val = 4))
              (.push ⟨2, by omega⟩ (fun _ ↦ false) .halt)
              (.goto (fun _ ↦ ⟨2, by omega⟩))))
          (.pop ⟨1, by omega⟩
            (fun v opt1 ↦ match opt1 with
              | none => ⟨v.val % 2, by omega⟩
              | some _ => ⟨4, by omega⟩)
            (.branch (fun v ↦ decide (v.val = 4))
              (.push ⟨2, by omega⟩ (fun _ ↦ false) .halt)
              (.push ⟨2, by omega⟩ (fun v ↦ decide (v.val = 1)) .halt))))

private def uvStk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
  fun k ↦ if k.val = 0 then s0 else if k.val = 1 then s1 else s2

private def uvCfg (l : Fin 3) (v : Fin 6) (s0 s1 s2 : List Bool) : Cfg 3 3 6 :=
  ⟨some l, v, uvStk s0 s1 s2⟩

private lemma uvParse_steps (B : List Bool → Bool) (x w acc : List Bool) (v : Fin 6) :
    (flip bind (unaryVerifierTM.step B))^[x.length + 1]
      (some (uvCfg ⟨0, by omega⟩ v (doubleBits x ++ false :: w) acc [])) =
      some (uvCfg ⟨1, by omega⟩ ⟨0, by omega⟩ w (List.replicate x.length true ++ acc) []) := by
  induction x generalizing acc v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, doubleBits]
    · simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, doubleBits]
    · funext k; fin_cases k <;>
        simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, doubleBits, Function.update]
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : unaryVerifierTM.step B
        (uvCfg ⟨0, by omega⟩ v (doubleBits (b :: rest) ++ false :: w) acc []) =
        some (uvCfg ⟨0, by omega⟩ ⟨0, by omega⟩ (doubleBits rest ++ false :: w)
          (true :: acc) []) := by
      change some _ = some _
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, doubleBits]
      · simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, doubleBits]
      · funext k; fin_cases k <;>
          simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, doubleBits, Function.update]
    change (flip bind (unaryVerifierTM.step B))^[rest.length + 1]
      (unaryVerifierTM.step B
        (uvCfg ⟨0, by omega⟩ v (doubleBits (b :: rest) ++ false :: w) acc [])) = _
    rw [hstep]
    have hrep : List.replicate (rest.length + 1) true ++ acc =
        List.replicate rest.length true ++ (true :: acc) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    exact ih (true :: acc) ⟨0, by omega⟩

private lemma uvCmp_steps (B : List Bool → Bool) (ans : Bool) (s0 s1 : List Bool) :
    ∃ s ≤ s0.length + 1, ∃ c,
      (flip bind (unaryVerifierTM.step B))^[s]
        (some (uvCfg ⟨2, by omega⟩ (if ans then ⟨1, by omega⟩ else ⟨0, by omega⟩) s0 s1 [])) =
        some c ∧
      c.l = none ∧
      (c.stk (2 : Fin 3)).head? = some (decide (s0.length = s1.length) && ans) := by
  induction s0 generalizing s1 with
  | nil =>
    cases s1 with
    | nil =>
      refine ⟨1, by omega,
        (unaryVerifierTM.m (2 : Fin 3)).stepAux B
          (if ans then (1 : Fin 6) else (0 : Fin 6)) (uvStk [] [] []), ?_, ?_, ?_⟩
      · rw [Function.iterate_one]; rfl
      · cases ans <;> simp [unaryVerifierTM, uvStk, Stmt.stepAux]
      · cases ans <;> simp [unaryVerifierTM, uvStk, Stmt.stepAux, Function.update]
    | cons y ys =>
      refine ⟨1, by omega,
        (unaryVerifierTM.m (2 : Fin 3)).stepAux B
          (if ans then (1 : Fin 6) else (0 : Fin 6)) (uvStk [] (y :: ys) []), ?_, ?_, ?_⟩
      · rw [Function.iterate_one]; rfl
      · cases ans <;> simp [unaryVerifierTM, uvStk, Stmt.stepAux]
      · cases ans <;> simp [unaryVerifierTM, uvStk, Stmt.stepAux, Function.update]
  | cons a r0 ih =>
    cases s1 with
    | nil =>
      refine ⟨1, by omega,
        (unaryVerifierTM.m (2 : Fin 3)).stepAux B
          (if ans then (1 : Fin 6) else (0 : Fin 6)) (uvStk (a :: r0) [] []), ?_, ?_, ?_⟩
      · rw [Function.iterate_one]; rfl
      · cases ans <;> simp [unaryVerifierTM, uvStk, Stmt.stepAux]
      · cases ans <;> simp [unaryVerifierTM, uvStk, Stmt.stepAux, Function.update]
    | cons y r1 =>
      rcases ih r1 with ⟨s', hs', c, hrun, hcl, hhead⟩
      refine ⟨s' + 1, by simp; omega, c, ?_, hcl, ?_⟩
      · rw [Function.iterate_succ_apply]
        have hstep : unaryVerifierTM.step B
            (uvCfg ⟨2, by omega⟩ (if ans then ⟨1, by omega⟩ else ⟨0, by omega⟩)
              (a :: r0) (y :: r1) []) =
            some (uvCfg ⟨2, by omega⟩ (if ans then ⟨1, by omega⟩ else ⟨0, by omega⟩)
              r0 r1 []) := by
          change some _ = some _
          congr 1
          refine cfg_ext ?_ ?_ ?_
          · cases ans <;> simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux]
          · cases ans <;> simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux]
          · funext k; fin_cases k <;> cases ans <;>
              simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, Function.update]
        change (flip bind (unaryVerifierTM.step B))^[s']
          (unaryVerifierTM.step B
            (uvCfg ⟨2, by omega⟩ (if ans then ⟨1, by omega⟩ else ⟨0, by omega⟩)
              (a :: r0) (y :: r1) [])) = some c
        rw [hstep]
        exact hrun
      · simpa using hhead

end UnaryVerifier

/-- For every oracle `B`, `unaryWitnessLang B ∈ InNP B`. -/
theorem unaryWitnessLang_inNP (B : List Bool → Bool) :
    InNP B (unaryWitnessLang B) := by
  refine ⟨Polynomial.X, Polynomial.X + Polynomial.C 3, unaryVerifierTM,
    fun pair ↦ decide (pair.2.length = pair.1.length) && B pair.2, ?_, ?_⟩
  · intro x w
    have hinit : unaryVerifierTM.initCfg (encBitPair (x, w)) =
        uvCfg ⟨0, by omega⟩ ⟨0, by omega⟩ (doubleBits x ++ false :: w) [] [] := by
      refine cfg_ext rfl rfl ?_
      funext k; fin_cases k <;> simp [unaryVerifierTM, initCfg, uvCfg, uvStk, encBitPair]
    have hqstep : unaryVerifierTM.step B
        (uvCfg ⟨1, by omega⟩ ⟨0, by omega⟩ w (List.replicate x.length true ++ []) []) =
        some (uvCfg ⟨2, by omega⟩ (if B w then ⟨1, by omega⟩ else ⟨0, by omega⟩)
          w (List.replicate x.length true) []) := by
      change some _ = some _
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux]
      · cases hBw : B w <;> simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux, hBw]
      · funext k; fin_cases k <;> simp [unaryVerifierTM, uvCfg, uvStk, Stmt.stepAux]
    rcases uvCmp_steps B (B w) w (List.replicate x.length true) with
      ⟨s_cmp, hs_cmp, c, hcmp, hcl, hhead⟩
    refine ⟨s_cmp + (1 + (x.length + 1)), ?_, c, ?_, hcl, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, encBitPair_length]
      omega
    · rw [hinit, Function.iterate_add_apply, Function.iterate_add_apply, uvParse_steps]
      rw [Function.iterate_one]
      change (flip bind (unaryVerifierTM.step B))^[s_cmp]
        (unaryVerifierTM.step B
          (uvCfg ⟨1, by omega⟩ ⟨0, by omega⟩ w (List.replicate x.length true ++ []) [])) = some c
      rw [hqstep]
      exact hcmp
    · simpa [unaryVerifierTM] using hhead
  · intro x
    classical
    simp only [unaryWitnessLang, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hlen, hBw⟩
      exact ⟨w, by simp [hlen], hlen, hBw⟩
    · rintro ⟨w, _, hlen, hBw⟩
      exact ⟨w, hlen, hBw⟩

section Diagonalization

private lemma countable_nat_polynomial : Countable (Polynomial ℕ) := by
  let enc : Polynomial ℕ → List ℕ :=
    fun p ↦ List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val
  have hinj : Function.Injective enc := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [enc] using this
    have hdeg : p.natDegree = q.natDegree := Nat.succ.inj hlen
    ext i
    by_cases hi : i < p.natDegree + 1
    · have hi' : i < q.natDegree + 1 := by omega
      have hget := congrArg (fun l ↦ l[i]?) h
      dsimp only [enc] at hget
      simp only [List.getElem?_ofFn, hi, hi', ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    · have hp0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hinj.countable

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have hk_sq : k ^ 2 ≤ 2 ^ k := ih hk
      have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin _
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hk_sq
        _ = 2 ^ (k + 1) := by rw [pow_succ']
    · have hk3 : k = 3 := by omega
      subst hk3
      decide

private lemma exists_exp_gt_poly (C : ℕ) (p : Polynomial ℕ) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ C * p.eval n < 2 ^ n := by
  let d := p.natDegree
  let S := ∑ i ∈ Finset.range (d + 1), p.coeff i
  let K := C * S
  let m := max 4 (max (d + K + 1) bound)
  let n := 2 ^ m
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmdK : d + K + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmb : bound ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbound : bound < n := lt_of_le_of_lt hmb Nat.lt_two_pow_self
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hpeval : p.eval n ≤ S * n ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i
          ≤ ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ d := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hi')
      _ = S * n ^ d := by rw [Finset.sum_mul]
  have hCS : C * p.eval n ≤ K * n ^ d := by
    calc C * p.eval n ≤ C * (S * n ^ d) := Nat.mul_le_mul_left C hpeval
      _ = K * n ^ d := by simp only [K]; ring
  have hKlt : K < 2 ^ K := Nat.lt_two_pow_self
  have hnd_pos : 0 < n ^ d := Nat.pow_pos (by omega)
  have hexp_le : K + m * d ≤ 2 ^ m := by
    have h1 : K + m * d ≤ m * (d + 1) := by
      have : K ≤ m := by omega
      nlinarith
    have h2 : m * (d + 1) ≤ m ^ 2 := by
      have : d + 1 ≤ m := by omega
      nlinarith
    exact le_trans (le_trans h1 h2) (sq_le_two_pow hm4)
  have hlt : K * n ^ d < 2 ^ n := by
    calc K * n ^ d < 2 ^ K * n ^ d := Nat.mul_lt_mul_of_pos_right hKlt hnd_pos
      _ = 2 ^ K * 2 ^ (m * d) := by simp only [n, pow_mul]
      _ = 2 ^ (K + m * d) := (pow_add 2 K (m * d)).symm
      _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) hexp_le
      _ = 2 ^ n := rfl
  exact ⟨n, hbound, lt_of_le_of_lt hCS hlt⟩

private lemma exists_bitstring_not_mem (n : ℕ) (Q : Finset (List Bool)) (hQ : Q.card < 2 ^ n) :
    ∃ w : List Bool, w.length = n ∧ w ∉ Q := by
  let allN : Finset (List Bool) := Finset.univ.image fun f : Fin n → Bool ↦ List.ofFn f
  have hinj : Function.Injective (fun f : Fin n → Bool ↦ List.ofFn f) := by
    intro f g h
    funext i
    have hget := congrArg (fun l ↦ l[i.val]?) h
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  have hcard : allN.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hlt : Q.card < allN.card := by omega
  obtain ⟨w, hw_mem, hw_notQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_image.mp hw_mem with ⟨f, _, rfl⟩
  exact ⟨List.ofFn f, List.length_ofFn, hw_notQ⟩

private noncomputable def pickFreshWitness (n : ℕ) (Q : Finset (List Bool))
    (hQ : Q.card < 2 ^ n) : List Bool :=
  Classical.choose (exists_bitstring_not_mem n Q hQ)

private lemma pickFreshWitness_len (n : ℕ) (Q : Finset (List Bool)) (hQ : Q.card < 2 ^ n) :
    (pickFreshWitness n Q hQ).length = n :=
  (Classical.choose_spec (exists_bitstring_not_mem n Q hQ)).1

private lemma pickFreshWitness_not_mem (n : ℕ) (Q : Finset (List Bool)) (hQ : Q.card < 2 ^ n) :
    pickFreshWitness n Q hQ ∉ Q :=
  (Classical.choose_spec (exists_bitstring_not_mem n Q hQ)).2

private noncomputable def pickDiagLen (M : OracleTM2) (p : Polynomial ℕ) (bound : ℕ) : ℕ :=
  Classical.choose (exists_exp_gt_poly M.maxQueries p bound)

private lemma pickDiagLen_gt (M : OracleTM2) (p : Polynomial ℕ) (bound : ℕ) :
    bound < pickDiagLen M p bound :=
  (Classical.choose_spec (exists_exp_gt_poly M.maxQueries p bound)).1

private lemma pickDiagLen_card_lt (M : OracleTM2) (p : Polynomial ℕ) (bound : ℕ)
    (O : List Bool → Bool) :
    (M.traceQueries O (M.initCfg (List.replicate (pickDiagLen M p bound) true))
      (p.eval (pickDiagLen M p bound))).card < 2 ^ pickDiagLen M p bound := by
  have h1 := M.card_traceQueries_le O (M.initCfg (List.replicate (pickDiagLen M p bound) true))
    (p.eval (pickDiagLen M p bound))
  have h2 := (Classical.choose_spec (exists_exp_gt_poly M.maxQueries p bound)).2
  rw [Nat.mul_comm] at h1
  exact lt_of_le_of_lt h1 h2

private noncomputable def bgsSepStep (M : OracleTM2) (p : Polynomial ℕ)
    (state : ℕ × Finset (List Bool)) : ℕ × Finset (List Bool) :=
  open Classical in
  let bound := state.1
  let S := state.2
  let n := pickDiagLen M p bound
  let O_cur : List Bool → Bool := fun w ↦ decide (w ∈ S)
  let t := p.eval n
  let Q := M.traceQueries O_cur (M.initCfg (List.replicate n true)) t
  let newBound := max n (Q.sup List.length)
  if ∃ s ≤ t, ∃ c,
      (flip bind (M.step O_cur))^[s] (some (M.initCfg (List.replicate n true))) = some c ∧
      c.l = none ∧
      (c.stk M.k₁).head? = some true
  then
    (newBound, S)
  else
    (newBound, insert (pickFreshWitness n Q (pickDiagLen_card_lt M p bound O_cur)) S)

private noncomputable def bgsSepStage (enum : ℕ → OracleTM2 × Polynomial ℕ) :
    ℕ → ℕ × Finset (List Bool)
  | 0 => (0, ∅)
  | e + 1 => bgsSepStep (enum e).1 (enum e).2 (bgsSepStage enum e)

private lemma bgsSepStep_bound_eq (M : OracleTM2) (p : Polynomial ℕ)
    (state : ℕ × Finset (List Bool)) :
    (bgsSepStep M p state).1 =
      max (pickDiagLen M p state.1)
        ((M.traceQueries (fun w ↦ decide (w ∈ state.2))
          (M.initCfg (List.replicate (pickDiagLen M p state.1) true))
          (p.eval (pickDiagLen M p state.1))).sup List.length) := by
  classical
  unfold bgsSepStep
  dsimp only
  split_ifs <;> rfl

private lemma bgsSepStage_bound_lt_succ (enum : ℕ → OracleTM2 × Polynomial ℕ) (e : ℕ) :
    (bgsSepStage enum e).1 < (bgsSepStage enum (e + 1)).1 := by
  change (bgsSepStage enum e).1 < (bgsSepStep (enum e).1 (enum e).2 (bgsSepStage enum e)).1
  rw [bgsSepStep_bound_eq]
  exact lt_of_lt_of_le (pickDiagLen_gt _ _ _) (le_max_left _ _)

private lemma bgsSepStage_bound_mono (enum : ℕ → OracleTM2 × Polynomial ℕ) {e₁ e₂ : ℕ}
    (h : e₁ ≤ e₂) :
    (bgsSepStage enum e₁).1 ≤ (bgsSepStage enum e₂).1 := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (bgsSepStage_bound_lt_succ enum _))

private lemma bgsSepStage_set_subset_succ (enum : ℕ → OracleTM2 × Polynomial ℕ) (e : ℕ) :
    (bgsSepStage enum e).2 ⊆ (bgsSepStage enum (e + 1)).2 := by
  classical
  change (bgsSepStage enum e).2 ⊆ (bgsSepStep (enum e).1 (enum e).2 (bgsSepStage enum e)).2
  unfold bgsSepStep
  dsimp only
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

private lemma bgsSepStage_set_mono (enum : ℕ → OracleTM2 × Polynomial ℕ) {e₁ e₂ : ℕ}
    (h : e₁ ≤ e₂) :
    (bgsSepStage enum e₁).2 ⊆ (bgsSepStage enum e₂).2 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (bgsSepStage_set_subset_succ enum _)

private lemma bgsSepStage_len_le_bound (enum : ℕ → OracleTM2 × Polynomial ℕ) (e : ℕ) :
    ∀ w ∈ (bgsSepStage enum e).2, w.length ≤ (bgsSepStage enum e).1 := by
  induction e with
  | zero =>
    intro w hw
    simp [bgsSepStage] at hw
  | succ e ih =>
    classical
    intro w hw
    have hbd := bgsSepStage_bound_lt_succ enum e
    change w ∈ (bgsSepStep (enum e).1 (enum e).2 (bgsSepStage enum e)).2 at hw
    have hbe := bgsSepStep_bound_eq (enum e).1 (enum e).2 (bgsSepStage enum e)
    change w.length ≤ (bgsSepStep (enum e).1 (enum e).2 (bgsSepStage enum e)).1
    unfold bgsSepStep at hw
    dsimp only at hw
    split_ifs at hw
    · exact le_trans (ih w hw) (le_of_lt hbd)
    · simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · rw [pickFreshWitness_len, hbe]
        exact le_max_left _ _
      · exact le_trans (ih w hw) (le_of_lt hbd)

private lemma bgsSepStage_new_mem_len_gt (enum : ℕ → OracleTM2 × Polynomial ℕ) (e : ℕ)
    {w : List Bool} (h1 : w ∈ (bgsSepStage enum (e + 1)).2)
    (h0 : w ∉ (bgsSepStage enum e).2) :
    (bgsSepStage enum e).1 < w.length := by
  classical
  change w ∈ (bgsSepStep (enum e).1 (enum e).2 (bgsSepStage enum e)).2 at h1
  unfold bgsSepStep at h1
  dsimp only at h1
  split_ifs at h1
  · exact absurd h1 h0
  · simp only [Finset.mem_insert] at h1
    rcases h1 with rfl | h1
    · rw [pickFreshWitness_len]
      exact pickDiagLen_gt _ _ _
    · exact absurd h1 h0

private lemma bgsSepStage_mem_iff_of_len_le (enum : ℕ → OracleTM2 × Polynomial ℕ)
    {e e' : ℕ} (hle : e ≤ e') {w : List Bool} (hw : w.length ≤ (bgsSepStage enum e).1) :
    w ∈ (bgsSepStage enum e').2 ↔ w ∈ (bgsSepStage enum e).2 := by
  induction hle with
  | refl => rfl
  | @step k hke ih =>
    constructor
    · intro hk1
      by_contra hnot
      have hnotk : w ∉ (bgsSepStage enum k).2 := fun hk ↦ hnot (ih.mp hk)
      have hgt := bgsSepStage_new_mem_len_gt enum k hk1 hnotk
      have hbm := bgsSepStage_bound_mono enum hke
      omega
    · intro he
      exact bgsSepStage_set_subset_succ enum k (ih.mpr he)

end Diagonalization

/-- **Baker–Gill–Solovay separation theorem (`∃ B, P^B ≠ NP^B`)**: there exists a concrete oracle
`B : List Bool → Bool` such that `unaryWitnessLang B ∈ InNP B` and `¬ InP B (unaryWitnessLang B)`.
-/
theorem exists_oracle_P_ne_NP :
    ∃ B : List Bool → Bool, ∃ L : List Bool → Bool, InNP B L ∧ ¬ InP B L := by
  classical
  have : Countable (Polynomial ℕ) := countable_nat_polynomial
  obtain ⟨enum, henum⟩ := exists_surjective_nat (OracleTM2 × Polynomial ℕ)
  let B : List Bool → Bool := fun w ↦ decide (∃ e : ℕ, w ∈ (bgsSepStage enum e).2)
  have hB_eq_stage : ∀ (e : ℕ) (w : List Bool),
      w.length ≤ (bgsSepStage enum e).1 →
      B w = decide (w ∈ (bgsSepStage enum e).2) := by
    intro e w hw
    simp only [B, decide_eq_decide]
    constructor
    · rintro ⟨e', he'⟩
      rcases le_total e e' with hle | hge
      · exact (bgsSepStage_mem_iff_of_len_le enum hle hw).mp he'
      · exact bgsSepStage_set_mono enum hge he'
    · intro he
      exact ⟨e, he⟩
  refine ⟨B, unaryWitnessLang B, unaryWitnessLang_inNP B, ?_⟩
  rintro ⟨M, p, hMp⟩
  obtain ⟨e, he⟩ := henum (M, p)
  have hMe : (enum e).1 = M := congrArg Prod.fst he
  have hpe : (enum e).2 = p := congrArg Prod.snd he
  let state := bgsSepStage enum e
  let bound := state.1
  let S := state.2
  let n := pickDiagLen M p bound
  let O_cur : List Bool → Bool := fun w ↦ decide (w ∈ S)
  let t := p.eval n
  let Q := M.traceQueries O_cur (M.initCfg (List.replicate n true)) t
  have hstage_eq : bgsSepStage enum (e + 1) = bgsSepStep M p state := by
    change bgsSepStep (enum e).1 (enum e).2 state = bgsSepStep M p state
    rw [hMe, hpe]
  have hbound1 : (bgsSepStage enum (e + 1)).1 = max n (Q.sup List.length) := by
    rw [hstage_eq]
    exact bgsSepStep_bound_eq M p state
  have hQ_agree : ∀ w ∈ Q, O_cur w = B w := by
    intro w hw
    have hwlen : w.length ≤ (bgsSepStage enum (e + 1)).1 := by
      rw [hbound1]
      exact le_trans (Finset.le_sup (f := List.length) hw) (le_max_right _ _)
    rw [hB_eq_stage (e + 1) w hwlen]
    simp only [O_cur, decide_eq_decide]
    rw [hstage_eq]
    unfold bgsSepStep
    dsimp only
    split_ifs
    · rfl
    · simp only [Finset.mem_insert]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact absurd hw (pickFreshWitness_not_mem n Q (pickDiagLen_card_lt M p bound O_cur))
        · exact h
  have htrace : ∀ s ≤ t,
      (flip bind (M.step O_cur))^[s] (some (M.initCfg (List.replicate n true))) =
      (flip bind (M.step B))^[s] (some (M.initCfg (List.replicate n true))) :=
    M.iterate_step_congr_oracle (M.initCfg (List.replicate n true)) t hQ_agree
  rcases hMp (List.replicate n true) with ⟨sB, hsB, cB, hrunB, hcBl, hheadB⟩
  have hsB' : sB ≤ t := by simpa [t] using hsB
  have hrunCur : (flip bind (M.step O_cur))^[sB] (some (M.initCfg (List.replicate n true))) =
      some cB := by
    rw [htrace sB hsB', hrunB]
  by_cases hcond : ∃ s ≤ t, ∃ c,
      (flip bind (M.step O_cur))^[s] (some (M.initCfg (List.replicate n true))) = some c ∧
      c.l = none ∧ (c.stk M.k₁).head? = some true
  · rcases hcond with ⟨s1, hs1, c1, hrun1, hc1l, hhead1⟩
    have hterm1 : M.step O_cur c1 = none := by
      cases hc : c1 with | mk l v Stk => rw [hc] at hc1l; simp only at hc1l; subst hc1l; rfl
    have htermB : M.step O_cur cB = none := by
      cases hc : cB with | mk l v Stk => rw [hc] at hcBl; simp only at hcBl; subst hcBl; rfl
    have hceq : c1 = cB :=
      (iterate_flip_bind_terminal_unique (M.step O_cur) hrun1 hterm1 hrunCur htermB).2
    rw [← hceq, hhead1] at hheadB
    have hUtrue : unaryWitnessLang B (List.replicate n true) = true :=
      (Option.some.inj hheadB).symm
    simp only [unaryWitnessLang, decide_eq_true_eq, List.length_replicate] at hUtrue
    rcases hUtrue with ⟨w, hwlen, hBw⟩
    have hw_le1 : w.length ≤ (bgsSepStage enum (e + 1)).1 := by
      rw [hbound1, hwlen]
      exact le_max_left _ _
    rw [hB_eq_stage (e + 1) w hw_le1, decide_eq_true_eq] at hBw
    have hS1 : (bgsSepStage enum (e + 1)).2 = S := by
      rw [hstage_eq]
      unfold bgsSepStep
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd ⟨s1, hs1, c1, hrun1, hc1l, hhead1⟩ h
    rw [hS1] at hBw
    have hw_le0 : w.length ≤ bound := bgsSepStage_len_le_bound enum e w hBw
    have hlt : bound < n := pickDiagLen_gt M p bound
    rw [hwlen] at hw_le0
    exact absurd hw_le0 (not_le_of_gt hlt)
  · let w_e := pickFreshWitness n Q (pickDiagLen_card_lt M p bound O_cur)
    have hw_len : w_e.length = n := pickFreshWitness_len n Q _
    have hw_in : w_e ∈ (bgsSepStage enum (e + 1)).2 := by
      rw [hstage_eq]
      unfold bgsSepStep
      dsimp only
      split_ifs with h
      · exact absurd h hcond
      · exact Finset.mem_insert_self w_e S
    have hw_le1 : w_e.length ≤ (bgsSepStage enum (e + 1)).1 := by
      rw [hbound1, hw_len]
      exact le_max_left _ _
    have hBwe : B w_e = true := by
      rw [hB_eq_stage (e + 1) w_e hw_le1, decide_eq_true_eq]
      exact hw_in
    have hUtrue : unaryWitnessLang B (List.replicate n true) = true := by
      simp only [unaryWitnessLang, decide_eq_true_eq, List.length_replicate]
      exact ⟨w_e, hw_len, hBwe⟩
    rw [hUtrue] at hheadB
    exact hcond ⟨sB, hsB', cB, hrunCur, hcBl, hheadB⟩

end Turing.OracleTM2
