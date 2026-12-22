/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Countable

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Multi-Stack Oracle Turing Machines (`OracleTM2`)

This file defines a concrete multi-stack oracle Turing machine model `Turing.OracleTM2` extending
the TM2 architecture with a single-step `query` instruction that queries an oracle
`O : List Bool → Bool` on the contents of a designated stack.

## Main definitions

* `Turing.OracleTM2.Stmt`: statement AST for a `Fin`-indexed multi-stack binary oracle machine.
* `Turing.OracleTM2.Cfg`: instantaneous machine configuration (label, state, binary stacks).
* `Turing.OracleTM2`: bundled concrete multi-stack oracle Turing machine.
* `Turing.OracleTM2.traceQueries`: exact finite set of oracle queries issued during `t` steps.
* `Turing.OracleTM2.encBitPair`: self-delimiting binary pair encoding `(x, w) ↦ doubleBits x ++
  false :: w`.
* `Turing.OracleTM2.InP`, `Turing.OracleTM2.InNP`: relativized polynomial-time complexity classes
  `P^O` and `NP^O` on concrete `OracleTM2` machines.

## Main theorems

* `Turing.OracleTM2.card_traceQueries_le`: at most `t * M.maxQueries` distinct queries are issued
  in `t` steps.
* `Turing.OracleTM2.traceQueries_len_le`: every query issued within `t` steps has length bounded
  by the initial stack bound plus `t * M.maxPush`.
* `Turing.OracleTM2.iterate_step_congr_oracle`: two oracles agreeing on all queries issued by `M`
  over `t` steps induce identical configuration traces.
* `Turing.OracleTM2.instCountable`: `Countable Turing.OracleTM2`.
* `Turing.OracleTM2.inP_subset_inNP`: constructive proof that `P^O ⊆ NP^O` for every oracle `O`.

## Tags

oracle Turing machine, relativized complexity, Baker-Gill-Solovay, TM2
-/

public section

namespace Turing

namespace OracleTM2

/-- Statements for a concrete multi-stack oracle Turing machine with `nK` binary stacks,
`nΛ` program labels, `nσ` internal states, and a single-step `query` oracle instruction. -/
inductive Stmt (nK nΛ nσ : ℕ) : Type
  /-- Push a state-dependent bit onto stack `k`, then continue with `q`. -/
  | push : Fin nK → (Fin nσ → Bool) → Stmt nK nΛ nσ → Stmt nK nΛ nσ
  /-- Pop the top of stack `k`, update the state from the popped bit, then continue with `q`. -/
  | pop : Fin nK → (Fin nσ → Option Bool → Fin nσ) → Stmt nK nΛ nσ → Stmt nK nΛ nσ
  /-- Transform the internal state by `a`, then continue with `q`. -/
  | load : (Fin nσ → Fin nσ) → Stmt nK nΛ nσ → Stmt nK nΛ nσ
  /-- Branch on a state-dependent Boolean predicate `f`. -/
  | branch : (Fin nσ → Bool) → Stmt nK nΛ nσ → Stmt nK nΛ nσ → Stmt nK nΛ nσ
  /-- Query the oracle on the full contents of stack `k` and update the state with the answer. -/
  | query : Fin nK → (Fin nσ → Bool → Fin nσ) → Stmt nK nΛ nσ → Stmt nK nΛ nσ
  /-- Jump to the label determined by `f`. -/
  | goto : (Fin nσ → Fin nΛ) → Stmt nK nΛ nσ
  /-- Halt execution. -/
  | halt : Stmt nK nΛ nσ

/-- Instantaneous configuration of an `OracleTM2`. -/
structure Cfg (nK nΛ nσ : ℕ) : Type where
  /-- Current program label, or `none` if halted. -/
  l : Option (Fin nΛ)
  /-- Current internal control state. -/
  var : Fin nσ
  /-- Binary contents of each stack. -/
  stk : Fin nK → List Bool

lemma cfg_ext {nK nΛ nσ : ℕ} {c₁ c₂ : Cfg nK nΛ nσ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : c₁.stk = c₂.stk) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only at hl hv hs
  subst hl; subst hv; subst hs
  rfl

/-- Single-statement execution semantics of `Stmt` relative to an oracle `O : List Bool → Bool`. -/
@[expose] def Stmt.stepAux {nK nΛ nσ : ℕ} (O : List Bool → Bool) :
    Stmt nK nΛ nσ → Fin nσ → (Fin nK → List Bool) → Cfg nK nΛ nσ
  | .push k f q, v, S => stepAux O q v (Function.update S k (f v :: S k))
  | .pop k f q, v, S => stepAux O q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => stepAux O q (a v) S
  | .branch f q₁ q₂, v, S => cond (f v) (stepAux O q₁ v S) (stepAux O q₂ v S)
  | .query k f q, v, S => stepAux O q (f v (O (S k))) S
  | .goto f, v, S => ⟨some (f v), v, S⟩
  | .halt, v, S => ⟨none, v, S⟩

/-- Maximum number of oracle queries executed in a single evaluation of a `Stmt`. -/
@[expose] def Stmt.queryCount {nK nΛ nσ : ℕ} : Stmt nK nΛ nσ → ℕ
  | .push _ _ q => queryCount q
  | .pop _ _ q => queryCount q
  | .load _ q => queryCount q
  | .branch _ q₁ q₂ => max (queryCount q₁) (queryCount q₂)
  | .query _ _ q => queryCount q + 1
  | .goto _ => 0
  | .halt => 0

/-- Maximum number of symbols pushed onto any stack in a single evaluation of a `Stmt`. -/
@[expose] def Stmt.pushCount {nK nΛ nσ : ℕ} : Stmt nK nΛ nσ → ℕ
  | .push _ _ q => pushCount q + 1
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .query _ _ q => pushCount q
  | .goto _ => 0
  | .halt => 0

/-- Exact finite set of oracle queries issued during one evaluation of a `Stmt`. -/
@[expose] def Stmt.queriesAux {nK nΛ nσ : ℕ} (O : List Bool → Bool) :
    Stmt nK nΛ nσ → Fin nσ → (Fin nK → List Bool) → Finset (List Bool)
  | .push k f q, v, S => queriesAux O q v (Function.update S k (f v :: S k))
  | .pop k f q, v, S => queriesAux O q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => queriesAux O q (a v) S
  | .branch f q₁ q₂, v, S => cond (f v) (queriesAux O q₁ v S) (queriesAux O q₂ v S)
  | .query k f q, v, S => insert (S k) (queriesAux O q (f v (O (S k))) S)
  | .goto _, _, _ => ∅
  | .halt, _, _ => ∅

lemma Stmt.card_queriesAux_le {nK nΛ nσ : ℕ} (O : List Bool → Bool)
    (q : Stmt nK nΛ nσ) (v : Fin nσ) (S : Fin nK → List Bool) :
    (q.queriesAux O v S).card ≤ q.queryCount := by
  induction q generalizing v S with
  | push k f q ih => exact ih v _
  | pop k f q ih => exact ih _ _
  | load a q ih => exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [queriesAux, queryCount]
    cases f v
    · exact le_trans (ih₂ v S) (le_max_right _ _)
    · exact le_trans (ih₁ v S) (le_max_left _ _)
  | query k f q ih =>
    simp only [queriesAux, queryCount]
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (ih _ S) 1)
  | goto f => simp [queriesAux, queryCount]
  | halt => simp [queriesAux, queryCount]

lemma Stmt.stepAux_len_and_queries_le {nK nΛ nσ : ℕ} (O : List Bool → Bool)
    (q : Stmt nK nΛ nσ) (v : Fin nσ) (S : Fin nK → List Bool) (B : ℕ)
    (hB : ∀ k, (S k).length ≤ B) :
    (∀ k, ((q.stepAux O v S).stk k).length ≤ B + q.pushCount) ∧
    (∀ w ∈ q.queriesAux O v S, w.length ≤ B + q.pushCount) := by
  induction q generalizing v S B with
  | push k f q ih =>
    have hB' : ∀ k', (Function.update S k (f v :: S k) k').length ≤ B + 1 := by
      intro k'
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, List.length_cons]
        exact Nat.add_le_add_right (hB k') 1
      · simp only [Function.update_of_ne hk]
        exact le_trans (hB k') (Nat.le_succ B)
    have ⟨h1, h2⟩ := ih v _ (B + 1) hB'
    refine ⟨fun k' ↦ ?_, fun w hw ↦ ?_⟩
    · have := h1 k'
      simp only [stepAux, pushCount] at this ⊢
      omega
    · have := h2 w hw
      simp only [pushCount] at this ⊢
      omega
  | pop k f q ih =>
    have hB' : ∀ k', (Function.update S k (S k).tail k').length ≤ B := by
      intro k'
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, List.length_tail]
        exact le_trans (Nat.sub_le _ 1) (hB k')
      · simp only [Function.update_of_ne hk]
        exact hB k'
    exact ih _ _ B hB'
  | load a q ih =>
    exact ih _ S B hB
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases hf : f v
    · have ⟨h1, h2⟩ := ih₂ v S B hB
      refine ⟨fun k' ↦ ?_, fun w hw ↦ ?_⟩
      · simp only [stepAux, pushCount, hf, Bool.cond_false]
        exact le_trans (h1 k') (Nat.add_le_add_left (le_max_right _ _) B)
      · simp only [queriesAux, hf, Bool.cond_false] at hw
        exact le_trans (h2 w hw) (Nat.add_le_add_left (le_max_right _ _) B)
    · have ⟨h1, h2⟩ := ih₁ v S B hB
      refine ⟨fun k' ↦ ?_, fun w hw ↦ ?_⟩
      · simp only [stepAux, pushCount, hf, Bool.cond_true]
        exact le_trans (h1 k') (Nat.add_le_add_left (le_max_left _ _) B)
      · simp only [queriesAux, hf, Bool.cond_true] at hw
        exact le_trans (h2 w hw) (Nat.add_le_add_left (le_max_left _ _) B)
  | query k f q ih =>
    have ⟨h1, h2⟩ := ih (f v (O (S k))) S B hB
    refine ⟨h1, fun w hw ↦ ?_⟩
    simp only [queriesAux, Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact le_trans (hB k) (Nat.le_add_right B _)
    · exact h2 w hw
  | goto f =>
    exact ⟨fun k ↦ by simpa [stepAux, pushCount] using hB k, fun w hw ↦ by simp [queriesAux] at hw⟩
  | halt =>
    exact ⟨fun k ↦ by simpa [stepAux, pushCount] using hB k, fun w hw ↦ by simp [queriesAux] at hw⟩

lemma Stmt.stepAux_congr_oracle {nK nΛ nσ : ℕ} {O₁ O₂ : List Bool → Bool}
    (q : Stmt nK nΛ nσ) (v : Fin nσ) (S : Fin nK → List Bool)
    (hagree : ∀ w ∈ q.queriesAux O₁ v S, O₁ w = O₂ w) :
    q.stepAux O₁ v S = q.stepAux O₂ v S := by
  induction q generalizing v S with
  | push k f q ih => exact ih v _ hagree
  | pop k f q ih => exact ih _ _ hagree
  | load a q ih => exact ih _ S hagree
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, queriesAux] at hagree ⊢
    cases hf : f v
    · simp only [hf, Bool.cond_false] at hagree ⊢
      exact ih₂ v S hagree
    · simp only [hf, Bool.cond_true] at hagree ⊢
      exact ih₁ v S hagree
  | query k f q ih =>
    simp only [queriesAux, Finset.mem_insert] at hagree
    have hhere : O₁ (S k) = O₂ (S k) := hagree (S k) (Or.inl rfl)
    simp only [stepAux, hhere]
    exact ih (f v (O₂ (S k))) S fun w hw ↦ by
      apply hagree w (Or.inr ?_)
      rwa [hhere]
  | goto f => rfl
  | halt => rfl

lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

lemma iterate_flip_bind_terminal_unique {α : Type*} (f : α → Option α)
    {a c₁ c₂ : α} {n₁ n₂ : ℕ}
    (h₁ : (flip bind f)^[n₁] (some a) = some c₁) (ht₁ : f c₁ = none)
    (h₂ : (flip bind f)^[n₂] (some a) = some c₂) (ht₂ : f c₂ = none) :
    n₁ = n₂ ∧ c₁ = c₂ := by
  have haux : ∀ {m₁ m₂ : ℕ} {x₁ x₂ : α}, m₁ ≤ m₂ →
      (flip bind f)^[m₁] (some a) = some x₁ → f x₁ = none →
      (flip bind f)^[m₂] (some a) = some x₂ → m₁ = m₂ ∧ x₁ = x₂ := by
    intro m₁ m₂ x₁ x₂ hle hm₁ htx₁ hm₂
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hm₁] at hm₂
      exact ⟨rfl, Option.some.inj hm₂⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hk, show m₁ + k + 1 = k + (1 + m₁) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, hm₁, Function.iterate_one] at hm₂
      change (flip bind f)^[k] (f x₁) = some x₂ at hm₂
      rw [htx₁, iterate_flip_bind_none] at hm₂
      exact absurd hm₂ (by simp)
  rcases le_total n₁ n₂ with hle | hge
  · exact haux hle h₁ ht₁ h₂
  · obtain ⟨hn, hc⟩ := haux hge h₂ ht₂ h₁
    exact ⟨hn.symm, hc.symm⟩

lemma nat_poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end OracleTM2

/-- Bundled concrete multi-stack oracle Turing machine (`OracleTM2`). -/
structure OracleTM2 where
  /-- Number of binary stacks. -/
  nK : ℕ
  /-- Input stack index. -/
  k₀ : Fin nK
  /-- Output stack index. -/
  k₁ : Fin nK
  /-- Number of program labels. -/
  nΛ : ℕ
  /-- Entry label. -/
  main : Fin nΛ
  /-- Number of internal states. -/
  nσ : ℕ
  /-- Initial internal state. -/
  initialState : Fin nσ
  /-- Program assigning a `Stmt` to each label. -/
  m : Fin nΛ → OracleTM2.Stmt nK nΛ nσ

namespace OracleTM2

instance instNonempty : Nonempty OracleTM2 :=
  ⟨{ nK := 1
     k₀ := ⟨0, by omega⟩
     k₁ := ⟨0, by omega⟩
     nΛ := 1
     main := ⟨0, by omega⟩
     nσ := 1
     initialState := ⟨0, by omega⟩
     m := fun _ ↦ .halt }⟩

/-- Initial configuration of an `OracleTM2` on binary input `x`. -/
@[expose] def initCfg (M : OracleTM2) (x : List Bool) : Cfg M.nK M.nΛ M.nσ where
  l := some M.main
  var := M.initialState
  stk k := if k = M.k₀ then x else []

/-- Single transition step of `M` relative to oracle `O`. -/
@[expose] def step (M : OracleTM2) (O : List Bool → Bool) :
    Cfg M.nK M.nΛ M.nσ → Option (Cfg M.nK M.nΛ M.nσ)
  | ⟨none, _, _⟩ => none
  | ⟨some l, v, S⟩ => some ((M.m l).stepAux O v S)

/-- Uniform upper bound on oracle queries per step of `M`. -/
@[expose] def maxQueries (M : OracleTM2) : ℕ :=
  Finset.univ.sup fun l ↦ (M.m l).queryCount

/-- Uniform upper bound on stack growth per step of `M`. -/
@[expose] def maxPush (M : OracleTM2) : ℕ :=
  Finset.univ.sup fun l ↦ (M.m l).pushCount

/-- Exact finite set of all oracle queries issued by `M` with oracle `O` over `t` steps from `cfg`.
-/
@[expose] def traceQueries (M : OracleTM2) (O : List Bool → Bool) :
    Cfg M.nK M.nΛ M.nσ → ℕ → Finset (List Bool)
  | _, 0 => ∅
  | cfg, t + 1 =>
      match cfg.l with
      | none => ∅
      | some l =>
          (M.m l).queriesAux O cfg.var cfg.stk ∪
            M.traceQueries O ((M.m l).stepAux O cfg.var cfg.stk) t

/-- Over `t` steps, `M` issues at most `t * M.maxQueries` distinct oracle queries. -/
lemma card_traceQueries_le (M : OracleTM2) (O : List Bool → Bool)
    (cfg : Cfg M.nK M.nΛ M.nσ) (t : ℕ) :
    (M.traceQueries O cfg t).card ≤ t * M.maxQueries := by
  induction t generalizing cfg with
  | zero => simp [traceQueries]
  | succ t ih =>
    unfold traceQueries
    cases hl : cfg.l with
    | none => simp
    | some l =>
      simp only
      have h1 : ((M.m l).queriesAux O cfg.var cfg.stk).card ≤ M.maxQueries :=
        le_trans ((M.m l).card_queriesAux_le O cfg.var cfg.stk)
          (Finset.le_sup (f := fun l ↦ (M.m l).queryCount) (Finset.mem_univ l))
      have h2 := ih ((M.m l).stepAux O cfg.var cfg.stk)
      have h3 := Finset.card_union_le ((M.m l).queriesAux O cfg.var cfg.stk)
        (M.traceQueries O ((M.m l).stepAux O cfg.var cfg.stk) t)
      have hmul : (t + 1) * M.maxQueries = M.maxQueries + t * M.maxQueries := by ring
      omega

/-- Every query issued by `M` within `t` steps has length at most `B + t * M.maxPush`
when all initial stacks have length at most `B`. -/
lemma traceQueries_len_le (M : OracleTM2) (O : List Bool → Bool)
    (cfg : Cfg M.nK M.nΛ M.nσ) (t B : ℕ)
    (hB : ∀ k, (cfg.stk k).length ≤ B) :
    ∀ w ∈ M.traceQueries O cfg t, w.length ≤ B + t * M.maxPush := by
  induction t generalizing cfg B with
  | zero =>
    intro w hw
    simp [traceQueries] at hw
  | succ t ih =>
    intro w hw
    unfold traceQueries at hw
    cases hl : cfg.l with
    | none => simp [hl] at hw
    | some l =>
      simp only [hl, Finset.mem_union] at hw
      have hpush : (M.m l).pushCount ≤ M.maxPush :=
        Finset.le_sup (f := fun l ↦ (M.m l).pushCount) (Finset.mem_univ l)
      have ⟨hstk, hq⟩ := (M.m l).stepAux_len_and_queries_le O cfg.var cfg.stk B hB
      rcases hw with hw1 | hw2
      · have := hq w hw1
        have hmul : (t + 1) * M.maxPush = M.maxPush + t * M.maxPush := by ring
        omega
      · have hB' : ∀ k, (((M.m l).stepAux O cfg.var cfg.stk).stk k).length ≤ B + M.maxPush :=
          fun k ↦ le_trans (hstk k) (Nat.add_le_add_left hpush B)
        have := ih ((M.m l).stepAux O cfg.var cfg.stk) (B + M.maxPush) hB' w hw2
        have hmul : (t + 1) * M.maxPush = M.maxPush + t * M.maxPush := by ring
        omega

/-- If two oracles agree on every query issued by `M` over `t` steps from `cfg`, then `M`
executes the exact same configuration trace under both oracles. -/
lemma iterate_step_congr_oracle (M : OracleTM2) {O₁ O₂ : List Bool → Bool}
    (cfg : Cfg M.nK M.nΛ M.nσ) (t : ℕ)
    (hagree : ∀ w ∈ M.traceQueries O₁ cfg t, O₁ w = O₂ w) :
    ∀ s ≤ t, (flip bind (M.step O₁))^[s] (some cfg) = (flip bind (M.step O₂))^[s] (some cfg) := by
  induction t generalizing cfg with
  | zero =>
    intro s hs
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    rfl
  | succ t ih =>
    intro s hs
    cases s with
    | zero => rfl
    | succ s =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      unfold traceQueries at hagree
      cases hl : cfg.l with
      | none =>
        have hnone₁ : M.step O₁ cfg = none := by
          cases cfg with | mk l v S => simp only at hl; subst hl; rfl
        have hnone₂ : M.step O₂ cfg = none := by
          cases cfg with | mk l v S => simp only at hl; subst hl; rfl
        change (flip bind (M.step O₁))^[s] (M.step O₁ cfg) =
          (flip bind (M.step O₂))^[s] (M.step O₂ cfg)
        rw [hnone₁, hnone₂, iterate_flip_bind_none, iterate_flip_bind_none]
      | some l =>
        simp only [hl, Finset.mem_union] at hagree
        have hstepEq : (M.m l).stepAux O₁ cfg.var cfg.stk =
            (M.m l).stepAux O₂ cfg.var cfg.stk :=
          (M.m l).stepAux_congr_oracle cfg.var cfg.stk fun w hw ↦ hagree w (Or.inl hw)
        have hs₁ : M.step O₁ cfg = some ((M.m l).stepAux O₁ cfg.var cfg.stk) := by
          cases cfg with | mk l' v S => simp only at hl; subst hl; rfl
        have hs₂ : M.step O₂ cfg = some ((M.m l).stepAux O₂ cfg.var cfg.stk) := by
          cases cfg with | mk l' v S => simp only at hl; subst hl; rfl
        change (flip bind (M.step O₁))^[s] (M.step O₁ cfg) =
          (flip bind (M.step O₂))^[s] (M.step O₂ cfg)
        rw [hs₁, hs₂, ← hstepEq]
        exact ih ((M.m l).stepAux O₁ cfg.var cfg.stk)
          (fun w hw ↦ hagree w (Or.inr hw)) s (Nat.le_of_succ_le_succ hs)

/-- If two oracles agree on all queries of length `≤ B`, then any `t`-step run of `M` on `x`
with `x.length + t * M.maxPush ≤ B` produces the same trace under both oracles. -/
theorem iterate_step_congr_oracle_of_len_le (M : OracleTM2) {O₁ O₂ : List Bool → Bool} {B : ℕ}
    (hagree : ∀ w : List Bool, w.length ≤ B → O₁ w = O₂ w)
    (x : List Bool) (t : ℕ) (hfit : x.length + t * M.maxPush ≤ B) :
    ∀ s ≤ t,
      (flip bind (M.step O₁))^[s] (some (M.initCfg x)) =
      (flip bind (M.step O₂))^[s] (some (M.initCfg x)) := by
  apply M.iterate_step_congr_oracle (M.initCfg x) t
  intro w hw
  have hB : ∀ k, ((M.initCfg x).stk k).length ≤ x.length := by
    intro k
    simp only [initCfg]
    split_ifs <;> simp
  exact hagree w (le_trans (M.traceQueries_len_le O₁ (M.initCfg x) t x.length hB w hw) hfit)

/-! ### Countability of `OracleTM2` -/

private def stmtDepth {nK nΛ nσ : ℕ} : Stmt nK nΛ nσ → ℕ
  | .push _ _ q => stmtDepth q + 1
  | .pop _ _ q => stmtDepth q + 1
  | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .query _ _ q => stmtDepth q + 1
  | .goto _ => 0
  | .halt => 0

private lemma finite_stmt_depth_le {nK nΛ nσ : ℕ} (d : ℕ) :
    Set.Finite {q : Stmt nK nΛ nσ | stmtDepth q ≤ d} := by
  induction d with
  | zero =>
    have hsub : {q : Stmt nK nΛ nσ | stmtDepth q ≤ 0} ⊆
        {Stmt.halt} ∪ Set.range Stmt.goto := by
      intro q hq
      cases q with
      | halt => exact Or.inl rfl
      | goto f => exact Or.inr ⟨f, rfl⟩
      | push _ _ _ | pop _ _ _ | load _ _ | branch _ _ _ | query _ _ _ =>
        simp [stmtDepth] at hq
    exact ((Set.finite_singleton _).union (Set.finite_range _)).subset hsub
  | succ d ih =>
    let _ : Finite {q : Stmt nK nΛ nσ // stmtDepth q ≤ d} := ih.to_subtype
    let S_push := Set.range
      (fun p : Fin nK × (Fin nσ → Bool) × {q : Stmt nK nΛ nσ // stmtDepth q ≤ d} ↦
        Stmt.push p.1 p.2.1 p.2.2.val)
    let S_pop := Set.range
      (fun p : Fin nK × (Fin nσ → Option Bool → Fin nσ) ×
          {q : Stmt nK nΛ nσ // stmtDepth q ≤ d} ↦
        Stmt.pop p.1 p.2.1 p.2.2.val)
    let S_load := Set.range
      (fun p : (Fin nσ → Fin nσ) × {q : Stmt nK nΛ nσ // stmtDepth q ≤ d} ↦
        Stmt.load p.1 p.2.val)
    let S_branch := Set.range
      (fun p : (Fin nσ → Bool) × {q : Stmt nK nΛ nσ // stmtDepth q ≤ d} ×
          {q : Stmt nK nΛ nσ // stmtDepth q ≤ d} ↦
        Stmt.branch p.1 p.2.1.val p.2.2.val)
    let S_query := Set.range
      (fun p : Fin nK × (Fin nσ → Bool → Fin nσ) × {q : Stmt nK nΛ nσ // stmtDepth q ≤ d} ↦
        Stmt.query p.1 p.2.1 p.2.2.val)
    have hsub : {q : Stmt nK nΛ nσ | stmtDepth q ≤ d + 1} ⊆
        {q | stmtDepth q ≤ d} ∪ S_push ∪ S_pop ∪ S_load ∪ S_branch ∪ S_query := by
      intro q hq
      cases q with
      | halt => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Nat.zero_le d)))))
      | goto _ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Nat.zero_le d)))))
      | push k f q' =>
        have hq' : stmtDepth q' ≤ d := Nat.succ_le_succ_iff.mp hq
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨k, f, ⟨q', hq'⟩⟩, rfl⟩))))
      | pop k f q' =>
        have hq' : stmtDepth q' ≤ d := Nat.succ_le_succ_iff.mp hq
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨k, f, ⟨q', hq'⟩⟩, rfl⟩)))
      | load a q' =>
        have hq' : stmtDepth q' ≤ d := Nat.succ_le_succ_iff.mp hq
        exact Or.inl (Or.inl (Or.inr ⟨⟨a, ⟨q', hq'⟩⟩, rfl⟩))
      | branch f q₁ q₂ =>
        have hmax : max (stmtDepth q₁) (stmtDepth q₂) ≤ d := Nat.succ_le_succ_iff.mp hq
        exact Or.inl (Or.inr ⟨⟨f, ⟨q₁, le_trans (le_max_left _ _) hmax⟩,
          ⟨q₂, le_trans (le_max_right _ _) hmax⟩⟩, rfl⟩)
      | query k f q' =>
        have hq' : stmtDepth q' ≤ d := Nat.succ_le_succ_iff.mp hq
        exact Or.inr ⟨⟨k, f, ⟨q', hq'⟩⟩, rfl⟩
    have hfin : ({q : Stmt nK nΛ nσ | stmtDepth q ≤ d} ∪ S_push ∪ S_pop ∪
        S_load ∪ S_branch ∪ S_query).Finite :=
      ((((ih.union (Set.finite_range _)).union (Set.finite_range _)).union
        (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)
    exact hfin.subset hsub

instance instCountableStmt (nK nΛ nσ : ℕ) : Countable (Stmt nK nΛ nσ) := by
  have huniv : (Set.univ : Set (Stmt nK nΛ nσ)).Countable := by
    have heq : (Set.univ : Set (Stmt nK nΛ nσ)) =
        ⋃ d : ℕ, {q : Stmt nK nΛ nσ | stmtDepth q ≤ d} := by
      ext q
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨stmtDepth q, le_refl _⟩
    rw [heq]
    exact Set.countable_iUnion fun d ↦ (finite_stmt_depth_le d).countable
  exact Set.countable_univ_iff.mp huniv

instance instCountable : Countable OracleTM2 := by
  let enc : OracleTM2 →
      (nK : ℕ) × (nΛ : ℕ) × (nσ : ℕ) ×
        (Fin nK × Fin nK × Fin nΛ × Fin nσ × (Fin nΛ → Stmt nK nΛ nσ)) :=
    fun M ↦ ⟨M.nK, M.nΛ, M.nσ, M.k₀, M.k₁, M.main, M.initialState, M.m⟩
  have hinj : Function.Injective enc := by
    rintro ⟨nK₁, k₀₁, k₁₁, nΛ₁, main₁, nσ₁, init₁, m₁⟩
           ⟨nK₂, k₀₂, k₁₂, nΛ₂, main₂, nσ₂, init₂, m₂⟩ h
    simp only [enc, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h⟩
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h⟩
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h⟩
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact hinj.countable

/-! ### Binary Pair Encoding and Relativized Classes `InP`, `InNP` -/

/-- Self-delimiting bit-doubling encoding: each bit `b` is prefixed by `true`. -/
@[expose] def doubleBits : List Bool → List Bool
  | [] => []
  | b :: rest => true :: b :: doubleBits rest

/-- Concrete binary pair encoding `(x, w) ↦ doubleBits x ++ false :: w`. -/
@[expose] def encBitPair (p : List Bool × List Bool) : List Bool :=
  doubleBits p.1 ++ false :: p.2

@[simp]
lemma doubleBits_length (x : List Bool) : (doubleBits x).length = 2 * x.length := by
  induction x with
  | nil => simp [doubleBits]
  | cons b rest ih => simp [doubleBits, ih]; omega

lemma doubleBits_append (x y : List Bool) :
    doubleBits (x ++ y) = doubleBits x ++ doubleBits y := by
  induction x with
  | nil => rfl
  | cons b rest ih => simp [doubleBits, ih]

@[simp]
lemma encBitPair_length (x w : List Bool) :
    (encBitPair (x, w)).length = 2 * x.length + 1 + w.length := by
  simp [encBitPair]
  omega

/-- Machine `M` with oracle `O` decides language `L` within polynomial time bound `p`. -/
@[expose] def DecidesInPoly (M : OracleTM2) (O : List Bool → Bool) (p : Polynomial ℕ)
    (L : List Bool → Bool) : Prop :=
  ∀ x : List Bool, ∃ s ≤ p.eval x.length, ∃ c,
    (flip bind (M.step O))^[s] (some (M.initCfg x)) = some c ∧
    c.l = none ∧
    (c.stk M.k₁).head? = some (L x)

/-- Relativized polynomial-time class `P^O` on concrete `OracleTM2` machines. -/
@[expose] def InP (O : List Bool → Bool) (L : List Bool → Bool) : Prop :=
  ∃ (M : OracleTM2) (p : Polynomial ℕ), DecidesInPoly M O p L

/-- Relativized nondeterministic polynomial-time class `NP^O` on concrete `OracleTM2` machines. -/
@[expose] def InNP (O : List Bool → Bool) (L : List Bool → Bool) : Prop :=
  ∃ (p_w p_v : Polynomial ℕ) (M : OracleTM2) (V : List Bool × List Bool → Bool),
    (∀ x w : List Bool, ∃ s ≤ p_v.eval (encBitPair (x, w)).length, ∃ c,
      (flip bind (M.step O))^[s] (some (M.initCfg (encBitPair (x, w)))) = some c ∧
      c.l = none ∧
      (c.stk M.k₁).head? = some (V (x, w))) ∧
    (∀ x : List Bool, L x = true ↔ ∃ w : List Bool, w.length ≤ p_w.eval x.length ∧ V (x, w) = true)

section PSubsetNP

private def liftStmt (M : OracleTM2) :
    Stmt M.nK M.nΛ M.nσ → Stmt (M.nK + 2) (M.nΛ + 2) (M.nσ + 3)
  | .push k f q =>
      .push ⟨k.val + 2, by omega⟩
        (fun v ↦ if h : 3 ≤ v.val then f ⟨v.val - 3, by omega⟩ else f M.initialState)
        (liftStmt M q)
  | .pop k f q =>
      .pop ⟨k.val + 2, by omega⟩
        (fun v opt ↦
          let s := if h : 3 ≤ v.val then f ⟨v.val - 3, by omega⟩ opt else f M.initialState opt
          ⟨s.val + 3, by omega⟩)
        (liftStmt M q)
  | .load a q =>
      .load
        (fun v ↦
          let s := if h : 3 ≤ v.val then a ⟨v.val - 3, by omega⟩ else a M.initialState
          ⟨s.val + 3, by omega⟩)
        (liftStmt M q)
  | .branch f q₁ q₂ =>
      .branch
        (fun v ↦ if h : 3 ≤ v.val then f ⟨v.val - 3, by omega⟩ else f M.initialState)
        (liftStmt M q₁) (liftStmt M q₂)
  | .query k f q =>
      .query ⟨k.val + 2, by omega⟩
        (fun v b ↦
          let s := if h : 3 ≤ v.val then f ⟨v.val - 3, by omega⟩ b else f M.initialState b
          ⟨s.val + 3, by omega⟩)
        (liftStmt M q)
  | .goto f =>
      .goto fun v ↦
        let l := if h : 3 ≤ v.val then f ⟨v.val - 3, by omega⟩ else f M.initialState
        ⟨l.val + 2, by omega⟩
  | .halt => .halt

private abbrev projTM (M : OracleTM2) : OracleTM2 where
  nK := M.nK + 2
  k₀ := ⟨0, by omega⟩
  k₁ := ⟨M.k₁.val + 2, by omega⟩
  nΛ := M.nΛ + 2
  main := ⟨0, by omega⟩
  nσ := M.nσ + 3
  initialState := ⟨M.initialState.val + 3, by omega⟩
  m := fun l ↦
    if h0 : l.val = 0 then
      .pop ⟨0, by omega⟩
        (fun _ opt ↦ match opt with | some true => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩)
        (.branch (fun v ↦ decide (v.val = 1))
          (.pop ⟨0, by omega⟩
            (fun _ opt ↦ match opt with | some true => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩)
            (.push ⟨1, by omega⟩ (fun v ↦ decide (v.val = 2))
              (.goto (fun _ ↦ ⟨0, by omega⟩))))
          (.goto (fun _ ↦ ⟨1, by omega⟩)))
    else if h1 : l.val = 1 then
      .pop ⟨1, by omega⟩
        (fun _ opt ↦ match opt with
          | none => ⟨0, by omega⟩
          | some false => ⟨1, by omega⟩
          | some true => ⟨2, by omega⟩)
        (.branch (fun v ↦ decide (v.val = 0))
          (.load (fun _ ↦ ⟨M.initialState.val + 3, by omega⟩)
            (.goto (fun _ ↦ ⟨M.main.val + 2, by omega⟩)))
          (.push ⟨M.k₀.val + 2, by omega⟩ (fun v ↦ decide (v.val = 2))
            (.goto (fun _ ↦ ⟨1, by omega⟩))))
    else
      liftStmt M (M.m ⟨l.val - 2, by omega⟩)

private def liftStk (M : OracleTM2) (s0 s1 : List Bool) (S : Fin M.nK → List Bool) :
    Fin (M.nK + 2) → List Bool :=
  fun k ↦
    if h0 : k.val = 0 then s0
    else if h1 : k.val = 1 then s1
    else S ⟨k.val - 2, by omega⟩

private def liftCfg (M : OracleTM2) (s0 s1 : List Bool) (c : Cfg M.nK M.nΛ M.nσ) :
    Cfg (M.nK + 2) (M.nΛ + 2) (M.nσ + 3) where
  l := c.l.map fun l ↦ ⟨l.val + 2, by omega⟩
  var := ⟨c.var.val + 3, by omega⟩
  stk := liftStk M s0 s1 c.stk

private lemma liftStk_update (M : OracleTM2) (s0 s1 : List Bool)
    (S : Fin M.nK → List Bool) (k : Fin M.nK) (xs : List Bool) :
    Function.update (liftStk M s0 s1 S) ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩ xs =
      liftStk M s0 s1 (Function.update S k xs) := by
  funext k'
  by_cases h0 : k'.val = 0
  · have hne : k' ≠ ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [Function.update_of_ne hne, liftStk, h0]
  · by_cases h1 : k'.val = 1
    · have hne : k' ≠ ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [Function.update_of_ne hne, liftStk, h1]
    · by_cases hk : k'.val = k.val + 2
      · have heq : k' = ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩ := Fin.ext hk
        rw [heq]
        simp [Function.update_self, liftStk]
      · have hne : k' ≠ ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩ :=
          fun h ↦ hk (congrArg Fin.val h)
        have hne2 : (⟨k'.val - 2, by have := k'.isLt; omega⟩ : Fin M.nK) ≠ k := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [Function.update_of_ne hne, Function.update_of_ne hne2, liftStk, h0, h1]

private lemma lift_stepAux (M : OracleTM2) (O : List Bool → Bool) (s0 s1 : List Bool)
    (q : Stmt M.nK M.nΛ M.nσ) (v : Fin M.nσ) (S : Fin M.nK → List Bool) :
    (liftStmt M q).stepAux O ⟨v.val + 3, by omega⟩ (liftStk M s0 s1 S) =
      liftCfg M s0 s1 (q.stepAux O v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have hv : 3 ≤ v.val + 3 := by omega
    have hstk : liftStk M s0 s1 S ⟨k.val + 2, by omega⟩ = S k := by simp [liftStk]
    simp only [liftStmt, Stmt.stepAux, hv, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hstk]
    rw [liftStk_update]
    exact ih v _
  | pop k f q ih =>
    have hv : 3 ≤ v.val + 3 := by omega
    have hstk : liftStk M s0 s1 S ⟨k.val + 2, by omega⟩ = S k := by simp [liftStk]
    simp only [liftStmt, Stmt.stepAux, hv, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hstk]
    rw [liftStk_update]
    exact ih _ _
  | load a q ih =>
    have hv : 3 ≤ v.val + 3 := by omega
    simp only [liftStmt, Stmt.stepAux, hv, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hv : 3 ≤ v.val + 3 := by omega
    simp only [liftStmt, Stmt.stepAux, hv, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | query k f q ih =>
    have hv : 3 ≤ v.val + 3 := by omega
    have hstk : liftStk M s0 s1 S ⟨k.val + 2, by omega⟩ = S k := by simp [liftStk]
    simp only [liftStmt, Stmt.stepAux, hv, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hstk]
    exact ih _ S
  | goto f =>
    have hv : 3 ≤ v.val + 3 := by omega
    simp [liftStmt, Stmt.stepAux, liftCfg, hv]
  | halt => rfl

private lemma lift_iterate (M : OracleTM2) (O : List Bool → Bool) (s0 s1 : List Bool) (n : ℕ)
    (opt : Option (Cfg M.nK M.nΛ M.nσ)) :
    (flip bind ((projTM M).step O))^[n] (opt.map (liftCfg M s0 s1)) =
      ((flip bind (M.step O))^[n] opt).map (liftCfg M s0 s1) := by
  induction n generalizing opt with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases opt with
    | none => exact ih none
    | some cfg =>
      rcases cfg with ⟨l, v, S⟩
      cases l with
      | none => exact ih none
      | some l₀ =>
        change (flip bind ((projTM M).step O))^[n]
          (some (((projTM M).m ⟨l₀.val + 2, Nat.add_lt_add_right l₀.isLt 2⟩).stepAux O
            ⟨v.val + 3, Nat.add_lt_add_right v.isLt 3⟩ (liftStk M s0 s1 S))) = _
        have hm : (projTM M).m ⟨l₀.val + 2, Nat.add_lt_add_right l₀.isLt 2⟩ =
            liftStmt M (M.m l₀) := by
          simp [projTM]
        rw [hm, lift_stepAux]
        exact ih (some ((M.m l₀).stepAux O v S))

private def projParseCfg (M : OracleTM2) (s0 s1 : List Bool) (v : Fin (M.nσ + 3)) :
    Cfg (M.nK + 2) (M.nΛ + 2) (M.nσ + 3) where
  l := some ⟨0, by omega⟩
  var := v
  stk := liftStk M s0 s1 (fun _ ↦ [])

private def projUnrevCfg (M : OracleTM2) (w s1 dst : List Bool) (v : Fin (M.nσ + 3)) :
    Cfg (M.nK + 2) (M.nΛ + 2) (M.nσ + 3) where
  l := some ⟨1, by omega⟩
  var := v
  stk := liftStk M w s1 (fun k ↦ if k = M.k₀ then dst else [])

private lemma projParse_steps (M : OracleTM2) (O : List Bool → Bool) (x w acc : List Bool)
    (v : Fin (M.nσ + 3)) :
    (flip bind ((projTM M).step O))^[x.length + 1]
      (some (projParseCfg M (doubleBits x ++ false :: w) acc v)) =
      some (projUnrevCfg M w (x.reverse ++ acc) [] ⟨0, by omega⟩) := by
  induction x generalizing acc v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [projTM, projUnrevCfg, Stmt.stepAux, doubleBits, liftStk]
    · simp [projTM, projUnrevCfg, Stmt.stepAux, doubleBits, liftStk]
    · funext k
      by_cases h0 : k.val = 0
      · have heq : k = 0 := Fin.ext h0
        rw [heq]
        simp [projTM, projUnrevCfg, Stmt.stepAux, doubleBits, liftStk]
      · have hne0 : k ≠ 0 := fun h ↦ h0 (by simp [h])
        by_cases h1 : k.val = 1
        · simp [projTM, projUnrevCfg, Stmt.stepAux, doubleBits,
            liftStk, h1, Function.update_of_ne hne0]
        · simp [projTM, projUnrevCfg, Stmt.stepAux, doubleBits,
            liftStk, h0, h1, Function.update_of_ne hne0]
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    let v' : Fin (M.nσ + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hstep : (projTM M).step O
        (projParseCfg M (doubleBits (b :: rest) ++ false :: w) acc v) =
        some (projParseCfg M (doubleBits rest ++ false :: w) (b :: acc) v') := by
      change some _ = some _
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · cases b <;>
          simp [projTM, projParseCfg, Stmt.stepAux, doubleBits, liftStk]
      · cases b <;>
          simp [projTM, projParseCfg, Stmt.stepAux, doubleBits, liftStk, v']
      · funext k
        by_cases h0 : k.val = 0
        · have heq : k = 0 := Fin.ext h0
          rw [heq]
          cases b <;>
            simp [projTM, projParseCfg, Stmt.stepAux, doubleBits, liftStk, Function.update]
        · have hne0 : k ≠ 0 := fun h ↦ h0 (by simp [h])
          by_cases h1 : k.val = 1
          · have heq : k = 1 := Fin.ext (by simpa using h1)
            rw [heq]
            cases b <;>
              simp [projTM, projParseCfg, Stmt.stepAux, doubleBits, liftStk, Function.update]
          · have hne1 : k ≠ 1 := fun h ↦ h1 (by simp [h])
            cases b <;>
              simp [projTM, projParseCfg, Stmt.stepAux, doubleBits, liftStk,
                h0, h1, Function.update_of_ne hne0, Function.update_of_ne hne1]
    change (flip bind ((projTM M).step O))^[rest.length + 1]
      ((projTM M).step O (projParseCfg M (doubleBits (b :: rest) ++ false :: w) acc v)) = _
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc) v'

private lemma projUnrev_steps (M : OracleTM2) (O : List Bool → Bool) (w ys dst : List Bool)
    (v : Fin (M.nσ + 3)) :
    (flip bind ((projTM M).step O))^[ys.length + 1]
      (some (projUnrevCfg M w ys dst v)) =
      some (liftCfg M w [] (M.initCfg (ys.reverse ++ dst))) := by
  induction ys generalizing dst v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [projTM, liftCfg, initCfg, Stmt.stepAux, liftStk]
    · simp [projTM, liftCfg, initCfg, Stmt.stepAux, liftStk]
    · funext k
      by_cases h0 : k.val = 0
      · have hne1 : k ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp [projTM, liftCfg, initCfg, Stmt.stepAux,
          liftStk, h0, Function.update_of_ne hne1]
      · by_cases h1 : k.val = 1
        · have heq : k = 1 := Fin.ext (by simpa using h1)
          rw [heq]
          simp [projTM, liftCfg, initCfg, Stmt.stepAux, liftStk]
        · have hne1 : k ≠ 1 := fun h ↦ h1 (by simp [h])
          simp [projTM, liftCfg, initCfg, Stmt.stepAux,
            liftStk, h0, h1, Function.update_of_ne hne1]
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    let v' : Fin (M.nσ + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hstep : (projTM M).step O (projUnrevCfg M w (b :: rest) dst v) =
        some (projUnrevCfg M w rest (b :: dst) v') := by
      change some _ = some _
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · cases b <;> simp [projTM, projUnrevCfg, Stmt.stepAux, liftStk]
      · cases b <;> simp [projTM, projUnrevCfg, Stmt.stepAux, liftStk, v']
      · funext k
        by_cases h0 : k.val = 0
        · have hne1 : k ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          have hne2 : k ≠ ⟨M.k₀.val + 2, Nat.add_lt_add_right M.k₀.isLt 2⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          cases b <;>
            simp [projTM, projUnrevCfg, Stmt.stepAux, liftStk, h0,
              Function.update_of_ne hne1, Function.update_of_ne hne2]
        · by_cases h1 : k.val = 1
          · have heq : k = 1 := Fin.ext (by simpa using h1)
            rw [heq]
            cases b <;> simp [projTM, projUnrevCfg, Stmt.stepAux, liftStk]
          · have hne1 : k ≠ 1 := fun h ↦ h1 (by simp [h])
            by_cases hk : k.val = M.k₀.val + 2
            · have heq : k = ⟨M.k₀.val + 2, Nat.add_lt_add_right M.k₀.isLt 2⟩ := Fin.ext hk
              rw [heq]
              cases b <;> simp [projTM, projUnrevCfg, Stmt.stepAux, liftStk]
            · have hne2 : k ≠ ⟨M.k₀.val + 2, Nat.add_lt_add_right M.k₀.isLt 2⟩ :=
                fun h ↦ hk (congrArg Fin.val h)
              have hklt : k.val < M.nK + 2 := k.isLt
              have hne3 : (⟨k.val - 2, by omega⟩ : Fin M.nK) ≠ M.k₀ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              cases b <;>
                simp [projTM, projUnrevCfg, Stmt.stepAux, liftStk, h0, h1, hne3,
                  Function.update_of_ne hne1, Function.update_of_ne hne2]
    change (flip bind ((projTM M).step O))^[rest.length + 1]
      ((projTM M).step O (projUnrevCfg M w (b :: rest) dst v)) = _
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: dst) v'

/-- Constructive inclusion `P^O ⊆ NP^O` for every oracle `O : List Bool → Bool`. -/
theorem inP_subset_inNP (O : List Bool → Bool) {L : List Bool → Bool} (h : InP O L) :
    InNP O L := by
  rcases h with ⟨M, p, hM⟩
  refine ⟨0, p + Polynomial.X + Polynomial.C 2, projTM M, fun pair ↦ L pair.1, ?_, ?_⟩
  · intro x w
    rcases hM x with ⟨s, hs, c, hrun, hcl, hhead⟩
    refine ⟨s + ((x.length + 1) + (x.length + 1)), ?_, liftCfg M w [] c, ?_, ?_, ?_⟩
    · have hmono : p.eval x.length ≤ p.eval (encBitPair (x, w)).length :=
        nat_poly_eval_mono p (by simp; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        encBitPair_length] at hmono ⊢
      omega
    · have hinit : (projTM M).initCfg (encBitPair (x, w)) =
          projParseCfg M (doubleBits x ++ false :: w) [] ⟨M.initialState.val + 3, by omega⟩ := by
        refine cfg_ext rfl rfl ?_
        funext k
        by_cases h0 : k.val = 0
        · have heq : k = 0 := Fin.ext h0
          rw [heq]
          simp [projTM, initCfg, projParseCfg, liftStk, encBitPair]
        · have hne0 : k ≠ 0 := fun h ↦ h0 (by simp [h])
          by_cases h1 : k.val = 1
          · simp [projTM, initCfg, projParseCfg, liftStk, h1, hne0]
          · simp [projTM, initCfg, projParseCfg, liftStk, h0, h1, hne0]
      rw [hinit, Function.iterate_add_apply, Function.iterate_add_apply]
      rw [projParse_steps]
      have hxlen : (x.reverse ++ []).length = x.length := by simp
      rw [← hxlen, projUnrev_steps]
      simp only [List.append_nil, List.reverse_reverse]
      change (flip bind ((projTM M).step O))^[s]
        (Option.map (liftCfg M w []) (some (M.initCfg x))) = _
      rw [lift_iterate, hrun]
      rfl
    · simp [liftCfg, hcl]
    · simp [projTM, liftCfg, liftStk, hhead]
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp, hx⟩
    · rintro ⟨_, _, hx⟩
      exact hx

end PSubsetNP

end OracleTM2

end Turing
