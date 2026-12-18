/-
Copyright (c) 2026 Brian Bernard Taylor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Bernard Taylor
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Composition of polynomial-time computable functions

This file proves that polynomial-time computability on `FinTM2` machines is closed under
composition: `Turing.TM2ComputableInPolyTime.comp`.

## Main results

- `Turing.TM2ComputableInPolyTime.comp`: if `f` and `g` are computable in polynomial time (with
  matching intermediate encodings `eb`), then `g ∘ f` is computable in polynomial time.

## Proof outline

Let `M1` compute `f` in time `p₁` and `M2` compute `g` in time `p₂`. We build one machine
`compTM e d` that runs `M1`, copies its output to the input of `M2`, and then runs `M2`.

1. **Combined machine.** The stacks are `K₁ ⊕ (K₂ ⊕ Unit)`: the stacks of `M1`, the stacks of
   `M2`, and one temporary stack `T`. The labels are `Λ₁ ⊕ (Λ₂ ⊕ Bool)`: the labels of `M1`, the
   labels of `M2`, and two transfer labels. The state is the pair of states of `M1` and `M2`
   together with one register that holds the symbol being moved.
2. **Lifting.** `lift1` (resp. `lift2`) rewrites a statement of `M1` (resp. `M2`) so that it acts
   on its own part of the combined stacks and state. The only change is in `lift1`: `halt` becomes
   a `goto` to the first transfer label.
3. **Transfer.** `tr1` pops `M1`'s output stack and pushes each symbol (translated by `e`) onto
   `T`, which reverses the list. `tr2` pops `T` and pushes onto `M2`'s input stack, which reverses
   it again. So the symbols arrive in their original order. When `T` is empty, `tr2` jumps to
   `M2.main`.
4. **Simulation lemmas.** Running the lifted program for `n` steps is the same as running `M1`
   (resp. `M2`) for `n` steps and lifting the result: `iter_lift1`, `iter_lift2`. The transfer
   loops take exactly `|xs| + 1` steps each: `tr1_run`, `tr2_run`.
5. **Gluing.** Chaining the four runs (`M1`, `tr1`, `tr2`, `M2`) gives the exact total
   `n1 + (|out1| + 1) + (|out1| + 1) + n2` steps, and the final configuration is the halting
   configuration of the combined machine (`initList_comp`, `haltList_comp`).
6. **Time bound.** The first machine's output cannot be longer than its input plus `C` times its
   running time, where `C = maxPush M1` is the largest number of pushes in one label (`iter_len`).
   Hence `|out1| ≤ N + C * p₁(N)` for inputs of length `N`, and the total is at most
   `p₁(N) + 2 * (N + C * p₁(N) + 1) + p₂(N + C * p₁(N))`, which is the polynomial `P` in the
   main proof. Monotonicity of polynomial evaluation on `ℕ` (`eval_mono_nat`) lets us use
   `p₂` at the bound `N + C * p₁(N)` instead of the exact output length.

## The default symbol `d`

The push in `tr1` and `tr2` needs a symbol of the type `M2.Γ M2.k₀` to type-check. We pass
`d : Option (M2.Γ M2.k₀)`. If the intermediate alphabet `βΓ` is nonempty, `d = some d₀` for an
explicit `d₀`. If it is empty, `d = none`, and the push is replaced by a jump. In that case there
is no symbol to pop, so that branch is never reached (`hd` in the main proof only needs
`d.isSome` once a symbol exists).

## Layout of the file

- `Generic facts`: `iter_none`, `pushes`, `stepAux_len`, `maxPush`, `iter_len`, `eval_mono_nat`.
  These give the bound on the output length and on polynomial evaluation.
- `The combined machine` (`section Machine`): the definitions `CK`, `CΓ`, `CΛ`, `Cσ`, `lift1`,
  `lift2`, `tr1`, `tr2`, `cprog`, `compTM`; the stack bookkeeping `liftS` with `liftS_upd1`,
  `liftS_upd2`, `liftS_updT`; and the simulation lemmas `stepAux_lift1`/`iter_lift1` and
  `stepAux_lift2`/`iter_lift2`.
- `Transfer phase` (`section Transfer`): `tr1_run` and `tr2_run`, the exact behaviour of the two
  transfer loops.
- `Initial and halting configurations`: `initList_comp`, `haltList_comp` and small helper facts.
- `TM2ComputableInPolyTime.comp`: the main theorem, with comments on each step.

All declarations except the main theorem are in `Turing.PolyTimeCompAux`.
-/

@[expose] public section

open Computability

namespace Turing

namespace PolyTimeCompAux

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-! ### Generic facts

Two small step-counting facts used for the time bound.

* `pushes q` is the largest number of `push` instructions on any path through a statement `q`,
  and `maxPush tm` is the largest such value over the labels of `tm`. One step of `tm` can
  therefore grow any single stack by at most `maxPush tm`; `iter_len` states that after `n` steps
  a stack has grown by at most `maxPush tm * n`.
* `eval_mono_nat` says that evaluating a polynomial over `ℕ` is monotone.
-/

/-- Once the configuration is `none` (the machine has halted), further steps stay `none`. -/
theorem iter_none {σ : Type*} (f : σ → Option σ) (n : Nat) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- Number of pushes along the longest path through a statement. `branch` takes the maximum of
its two sides, `goto` and `halt` do no push. -/
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

/-- Running one statement `q` grows the stack `k` by at most `pushes q`. Proved by induction on
`q`; only `push` on the same stack `k` can increase its length. -/
theorem stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h; simp [pushes]; omega
    · simp [pushes, Function.update_of_ne h]
  | peek k' f q ih => exact (ih _ _).trans (by simp [pushes])
  | pop k' f q ih =>
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h; simp [pushes]
    · simp [pushes, Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [pushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux]
    cases f v
    · exact (ih₂ _ _).trans (by simp [pushes])
    · exact (ih₁ _ _).trans (by simp [pushes])
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- Max pushes per step of a machine: the largest `pushes (tm.m l)` over all labels `l` (a finite
maximum, since the label type is a `Fintype`). This is the constant `C` in the time bound. -/
def maxPush (tm : FinTM2) : Nat := Finset.univ.sup fun l => pushes (tm.m l)

/-- After `n` steps from `c` to `d`, the length of stack `k` has grown by at most
`maxPush tm * n`. This bounds the output length by input length plus `maxPush tm * time`. -/
theorem iter_len (tm : FinTM2) (k : tm.K) :
    ∀ (n : Nat) (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + maxPush tm * n
  | 0, c, d, h => by
    simp only [Function.iterate_zero, id, Option.some.injEq] at h; subst h; simp
  | n + 1, c, d, h => by
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have : (flip bind tm.step) (some ⟨none, v, S⟩) = none := rfl
      rw [this, iter_none] at h; cases h
    | some l =>
      have hs : (flip bind tm.step) (some ⟨some l, v, S⟩) = some (TM2.stepAux (tm.m l) v S) := rfl
      rw [hs] at h
      have h1 := iter_len tm k n _ _ h
      have h2 := stepAux_len (tm.m l) v S k
      have h3 : pushes (tm.m l) ≤ maxPush tm :=
        Finset.le_sup (f := fun l => pushes (tm.m l)) (Finset.mem_univ l)
      simp only at h1 h2 ⊢
      rw [Nat.mul_succ]; omega

/-- Evaluation of a polynomial over `ℕ` is monotone in the argument (all coefficients are
nonnegative). Used to replace the exact output length by the bound `N + C * p₁(N)` in `p₂`. -/
theorem eval_mono_nat (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### The combined machine

Everything in this section is about the machine `compTM e d`, built from `M1`, `M2`, the symbol
translation `e` and the default symbol `d`.

* Stacks, alphabets, labels, states: `CK`, `CΓ`, `CΛ`, `Cσ`.
* Programs: `lift1`, `lift2` copy the programs of `M1` and `M2`; `tr1`, `tr2` are the two transfer
  loops; `cprog` chooses the program by label; `compTM` packages it.
* Configuration lifts: `L1` (phase 1: `M1` running or halted) and `L2` (phase 2: `M2` running).
  `stepAux_lift1/2` say that one lifted statement acts as the original statement followed by the
  lift; `iter_lift1/2` extend this to `n` steps.
* `liftS` assembles the combined stacks from `M1`'s stacks, `M2`'s stacks and `T`, and
  `liftS_upd1/2/T` say that updating one stack of the combined family is the same as updating the
  corresponding component.
-/

section Machine

variable (M1 M2 : FinTM2)

/-- Stack indices of the composed machine: the stacks of `M1`, the stacks of `M2`, and one
temporary stack `T` (the `Unit` summand). -/
abbrev CK := M1.K ⊕ (M2.K ⊕ Unit)

/-- Stack alphabets of the composed machine; the temporary stack uses the input alphabet of `M2`. -/
abbrev CΓ : CK M1 M2 → Type
  | .inl k => M1.Γ k
  | .inr (.inl k) => M2.Γ k
  | .inr (.inr _) => M2.Γ M2.k₀

/-- Labels of the composed machine: the labels of `M1`, the labels of `M2`, and two transfer
labels (`false`: move `M1`'s output to the temporary stack, `true`: move it on to `M2`'s input). -/
abbrev CΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)
/-- Internal state of the composed machine: the states of `M1` and `M2` and one symbol register
used during the transfer. -/
abbrev Cσ := M1.σ × M2.σ × Option (M2.Γ M2.k₀)

variable {M1 M2}

/-- Lift a statement of `M1` to the composed machine; `halt` becomes a jump to the first
transfer label. Stacks `.inl k` are `M1`'s, and the first component of the state is `M1`'s. -/
def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .goto fun _ => .inr (.inr false)

/-- Lift a statement of `M2` to the composed machine. Stacks `.inr (.inl k)` are `M2`'s, and the
second component of the state is `M2`'s. `halt` stays `halt`, so the composed machine halts
when `M2` does. -/
def lift2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (lift2 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (lift2 q₁) (lift2 q₂)
  | .goto f => .goto fun v => .inr (.inl (f v.2.1))
  | .halt => .halt

variable (e : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))

/-- First transfer step: pop a symbol from `M1`'s output stack, translate it with `e` and push it
onto the temporary stack; when the output stack is empty, go to the second transfer label. -/
def tr1 : TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  .pop (.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e))
    (.branch (fun v => v.2.2.isSome)
      (match d with
        | some d₀ =>
          .push (.inr (.inr ())) (fun v => v.2.2.getD d₀) (.goto fun _ => .inr (.inr false))
        | none => .goto fun _ => .inr (.inr false))
      (.goto fun _ => .inr (.inr true)))

/-- Second transfer step: pop a symbol from the temporary stack and push it onto `M2`'s input
stack; when the temporary stack is empty, start `M2`. -/
def tr2 : TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  .pop (.inr (.inr ())) (fun v o => (v.1, v.2.1, o))
    (.branch (fun v => v.2.2.isSome)
      (match d with
        | some d₀ =>
          .push (.inr (.inl M2.k₀)) (fun v => v.2.2.getD d₀) (.goto fun _ => .inr (.inr true))
        | none => .goto fun _ => .inr (.inr true))
      (.goto fun _ => .inr (.inl M2.main)))

/-- The program of the composed machine, by label: `M1`'s labels run `lift1`, `M2`'s labels run
`lift2`, and the two transfer labels run `tr1` (`false`) and `tr2` (`true`). -/
def cprog : CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .inl l => lift1 (M1.m l)
  | .inr (.inl l) => lift2 (M2.m l)
  | .inr (.inr false) => tr1 e d
  | .inr (.inr true) => tr2 d

/-- The composed machine: run `M1`, transfer its output to `M2`'s input stack, then run `M2`.
The input stack is `M1`'s `k₀` and the output stack is `M2`'s `k₁`. -/
def compTM : FinTM2 where
  K := CK M1 M2
  k₀ := .inl M1.k₀
  k₁ := .inr (.inl M2.k₁)
  Γ := CΓ M1 M2
  Λ := CΛ M1 M2
  main := .inl M1.main
  σ := Cσ M1 M2
  initialState := (M1.initialState, M2.initialState, none)
  Γk₀Fin := M1.Γk₀Fin
  m := cprog e d

/-- Configurations of the composed machine. -/
abbrev CCfg := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)

/-- The stacks of the composed machine built from stacks of `M1`, stacks of `M2` and the
temporary stack `T`. -/
def liftS (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀)) :
    ∀ k : CK M1 M2, List (CΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => T

/-! The three `liftS_upd*` lemmas are bookkeeping: updating one stack of the combined family
(`Function.update (liftS S1 S2 T) _ x`) is the same as updating the matching component first. They
are proved by cases on the stack index. -/

/-- Updating an `M1` stack of the combined family updates `S1`. -/
theorem liftS_upd1 (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀))
    (k : M1.K) (x : List (M1.Γ k)) :
    Function.update (liftS S1 S2 T) (.inl k) x = liftS (Function.update S1 k x) S2 T := by
  funext k'
  rcases k' with k' | k' | _
  · by_cases h : k' = k
    · subst h; simp [liftS]
    · rw [Function.update_of_ne (by simpa using h)]; simp [liftS, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

/-- Updating an `M2` stack of the combined family updates `S2`. -/
theorem liftS_upd2 (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀))
    (k : M2.K) (x : List (M2.Γ k)) :
    Function.update (liftS S1 S2 T) (.inr (.inl k)) x = liftS S1 (Function.update S2 k x) T := by
  funext k'
  rcases k' with k' | k' | _
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [liftS]
    · rw [Function.update_of_ne (by simpa using h)]; simp [liftS, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

/-- Updating the temporary stack replaces `T`. -/
theorem liftS_updT (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀))
    (x : List (M2.Γ M2.k₀)) :
    Function.update (liftS S1 S2 T) (.inr (.inr ())) x = liftS S1 S2 x := by
  funext k'
  rcases k' with k' | k' | ⟨⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · simp [liftS]

/-- Phase-1 configuration lift: a configuration `c` of `M1`, with `M2`'s state `v2`, the transfer
register `o`, `M2`'s stacks `S2` and the temporary stack `T`. If `M1` has halted
(`c.l = none`), the label is the first transfer label. -/
def L1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) (v2 : M2.σ) (o : Option (M2.Γ M2.k₀))
    (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀)) : CCfg (M1 := M1) (M2 := M2) :=
  ⟨some (match c.l with | none => .inr (.inr false) | some l => .inl l), (c.var, v2, o),
    liftS c.stk S2 T⟩

/-- One lifted `M1` statement acts as the original statement followed by `L1`. By induction on
the statement; the `push`/`pop` cases use `liftS_upd1`. -/
theorem stepAux_lift1 (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v1 : M1.σ) (v2 : M2.σ)
    (o : Option (M2.Γ M2.k₀))
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀)) :
    TM2.stepAux (lift1 q) (v1, v2, o) (liftS S1 S2 T) = L1 (TM2.stepAux q v1 S1) v2 o S2 T := by
  induction q generalizing v1 S1 with
  | push k f q ih => simp only [lift1, TM2.stepAux]; rw [← ih]; congr 1; exact liftS_upd1 ..
  | peek k f q ih => simp only [lift1, TM2.stepAux]; exact ih ..
  | pop k f q ih => simp only [lift1, TM2.stepAux]; rw [← ih]; congr 1; exact liftS_upd1 ..
  | load a q ih => simp only [lift1, TM2.stepAux]; exact ih ..
  | branch f q₁ q₂ ih₁ ih₂ => simp only [lift1, TM2.stepAux]; cases f v1 <;> simp [ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

/-- `n` steps of `M1` from `c` to `c'` correspond to `n` steps of the composed machine from
`L1 c ..` to `L1 c' ..`. By induction on `n`; a halted `M1` cannot take a step, so that case is
excluded by `iter_none`. -/
theorem iter_lift1 (v2 : M2.σ) (o : Option (M2.Γ M2.k₀)) (S2 : ∀ k, List (M2.Γ k))
    (T : List (M2.Γ M2.k₀)) :
    ∀ (n : Nat) (c c' : TM2.Cfg M1.Γ M1.Λ M1.σ),
      (flip bind (TM2.step M1.m))^[n] (some c) = some c' →
      (flip bind (TM2.step (cprog e d)))^[n] (some (L1 c v2 o S2 T)) = some (L1 c' v2 o S2 T)
  | 0, c, c', h => by simp only [Function.iterate_zero, id, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have : (flip bind (TM2.step M1.m)) (some ⟨none, v, S⟩) = none := rfl
      rw [this, iter_none] at h; cases h
    | some l =>
      have hs : (flip bind (TM2.step M1.m)) (some ⟨some l, v, S⟩) =
          some (TM2.stepAux (M1.m l) v S) := rfl
      rw [hs] at h
      have hc : (flip bind (TM2.step (cprog e d))) (some (L1 ⟨some l, v, S⟩ v2 o S2 T)) =
          some (L1 (TM2.stepAux (M1.m l) v S) v2 o S2 T) := by
        change some (TM2.stepAux (lift1 (M1.m l)) (v, v2, o) (liftS S S2 T)) = _
        rw [stepAux_lift1]
      rw [hc]; exact iter_lift1 v2 o S2 T n _ _ h

/-- Phase-2 configuration lift: a configuration `c` of `M2`, with `M1`'s state `v1` and stacks
`S1` and the temporary stack `T`. The transfer register is `none`. A halted `M2` gives the
label `none`, i.e. the composed machine halts. -/
def L2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) (v1 : M1.σ) (S1 : ∀ k, List (M1.Γ k)) (T : List (M2.Γ M2.k₀)) :
    CCfg (M1 := M1) (M2 := M2) :=
  ⟨c.l.map fun l => .inr (.inl l), (v1, c.var, none), liftS S1 c.stk T⟩

/-- One lifted `M2` statement acts as the original statement followed by `L2`. Same proof as
`stepAux_lift1`, with `liftS_upd2`. -/
theorem stepAux_lift2 (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v1 : M1.σ) (v2 : M2.σ)
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀)) :
    TM2.stepAux (lift2 q) (v1, v2, none) (liftS S1 S2 T) = L2 (TM2.stepAux q v2 S2) v1 S1 T := by
  induction q generalizing v2 S2 with
  | push k f q ih => simp only [lift2, TM2.stepAux]; rw [← ih]; congr 1; exact liftS_upd2 ..
  | peek k f q ih => simp only [lift2, TM2.stepAux]; exact ih ..
  | pop k f q ih => simp only [lift2, TM2.stepAux]; rw [← ih]; congr 1; exact liftS_upd2 ..
  | load a q ih => simp only [lift2, TM2.stepAux]; exact ih ..
  | branch f q₁ q₂ ih₁ ih₂ => simp only [lift2, TM2.stepAux]; cases f v2 <;> simp [ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

/-- `n` steps of `M2` correspond to `n` steps of the composed machine in phase 2. Same proof as
`iter_lift1`. -/
theorem iter_lift2 (v1 : M1.σ) (S1 : ∀ k, List (M1.Γ k)) (T : List (M2.Γ M2.k₀)) :
    ∀ (n : Nat) (c c' : TM2.Cfg M2.Γ M2.Λ M2.σ),
      (flip bind (TM2.step M2.m))^[n] (some c) = some c' →
      (flip bind (TM2.step (cprog e d)))^[n] (some (L2 c v1 S1 T)) = some (L2 c' v1 S1 T)
  | 0, c, c', h => by simp only [Function.iterate_zero, id, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have : (flip bind (TM2.step M2.m)) (some ⟨none, v, S⟩) = none := rfl
      rw [this, iter_none] at h; cases h
    | some l =>
      have hs : (flip bind (TM2.step M2.m)) (some ⟨some l, v, S⟩) =
          some (TM2.stepAux (M2.m l) v S) := rfl
      rw [hs] at h
      have hc : (flip bind (TM2.step (cprog e d))) (some (L2 ⟨some l, v, S⟩ v1 S1 T)) =
          some (L2 (TM2.stepAux (M2.m l) v S) v1 S1 T) := by
        change some (TM2.stepAux (lift2 (M2.m l)) (v1, v, none) (liftS S1 S T)) = _
        rw [stepAux_lift2]
      rw [hc]; exact iter_lift2 v1 S1 T n _ _ h

end Machine

/-! ### Transfer phase

After `M1` halts, its output `xs` is on stack `M1.k₁`. The composed machine is at the label
`.inr (.inr false)`, where it runs `tr1`.

* `tr1_run`: `|xs| + 1` steps move `xs` from `M1.k₁` to `T`, translating each symbol by `e`.
  The result on `T` is `(xs.map e).reverse ++ T`. The register `o` holds the symbol in flight.
  The last step finds `M1.k₁` empty and jumps to `.inr (.inr true)`.
* `tr2_run`: `|ys| + 1` steps move `ys` from `T` to `M2.k₀`. The result is
  `ys.reverse ++ S2 M2.k₀`. The last step finds `T` empty and jumps to `M2.main`.

Applying both gives `(xs.map e).reverse.reverse = xs.map e` on `M2`'s input stack, in the original
order. The hypothesis `hd` says that the default symbol exists whenever a symbol exists, so the
push is a real push (and not the jump used for an empty alphabet).
-/

section Transfer

variable {M1 M2 : FinTM2} (e : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))

/-- Exact behaviour of the first transfer loop: it takes `xs.length + 1` steps, moves `xs` onto `T`
(reversed, translated by `e`), empties `M1.k₁`, clears the register and jumps to the second
transfer label. By induction on `xs`: each symbol costs one step, and the final step is the test
that finds the stack empty. -/
theorem tr1_run (hd : ∀ _ : M2.Γ M2.k₀, d.isSome = true) (v1 : M1.σ) (v2 : M2.σ)
    (S2 : ∀ k, List (M2.Γ k)) :
    ∀ (xs : List (M1.Γ M1.k₁)) (S1 : ∀ k, List (M1.Γ k)) (T : List (M2.Γ M2.k₀))
      (o : Option (M2.Γ M2.k₀)), S1 M1.k₁ = xs →
      (flip bind (TM2.step (cprog e d)))^[xs.length + 1]
          (some (⟨some (.inr (.inr false)), (v1, v2, o), liftS S1 S2 T⟩ : CCfg)) =
        some ⟨some (.inr (.inr true)), (v1, v2, none),
          liftS (Function.update S1 M1.k₁ []) S2 ((xs.map e).reverse ++ T)⟩
  | [], S1, T, o, h => by
    change some (TM2.stepAux (tr1 e d) (v1, v2, o) (liftS S1 S2 T)) = _
    simp only [tr1, TM2.stepAux]
    have : liftS S1 S2 T (.inl M1.k₁) = S1 M1.k₁ := rfl
    simp only [this, h, List.head?_nil, Option.map_none, List.tail_nil, liftS_upd1]
    rfl
  | x :: xs, S1, T, o, h => by
    obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp (hd (e x))
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step (cprog e d)))
        (some (⟨some (.inr (.inr false)), (v1, v2, o), liftS S1 S2 T⟩ : CCfg)) =
        some ⟨some (.inr (.inr false)), (v1, v2, some (e x)),
          liftS (Function.update S1 M1.k₁ xs) S2 (e x :: T)⟩ := by
      change some (TM2.stepAux (tr1 e d) (v1, v2, o) (liftS S1 S2 T)) = _
      simp only [tr1, TM2.stepAux, hd₀]
      have : liftS S1 S2 T (.inl M1.k₁) = S1 M1.k₁ := rfl
      simp only [this, h, List.head?_cons, Option.map_some, List.tail_cons, liftS_upd1,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [liftS_updT]; rfl
    rw [hs, tr1_run hd v1 v2 S2 xs _ _ _ (by simp)]
    simp [Function.update_idem]

/-- Exact behaviour of the second transfer loop: it takes `ys.length + 1` steps, moves `ys` from `T`
to `M2.k₀` (reversed again), clears the register and jumps to `M2.main`. By induction on `ys`,
like `tr1_run`. -/
theorem tr2_run (hd : ∀ _ : M2.Γ M2.k₀, d.isSome = true) (v1 : M1.σ) (v2 : M2.σ)
    (S1 : ∀ k, List (M1.Γ k)) :
    ∀ (ys : List (M2.Γ M2.k₀)) (S2 : ∀ k, List (M2.Γ k)) (o : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (cprog e d)))^[ys.length + 1]
          (some (⟨some (.inr (.inr true)), (v1, v2, o), liftS S1 S2 ys⟩ : CCfg)) =
        some ⟨some (.inr (.inl M2.main)), (v1, v2, none),
          liftS S1 (Function.update S2 M2.k₀ (ys.reverse ++ S2 M2.k₀)) []⟩
  | [], S2, o => by
    change some (TM2.stepAux (tr2 d) (v1, v2, o) (liftS S1 S2 [])) = _
    simp only [tr2, TM2.stepAux]
    have : liftS S1 S2 [] (.inr (.inr ())) = [] := rfl
    simp only [this, List.head?_nil, List.tail_nil, liftS_updT, Option.isSome_none, Bool.cond_false,
      List.reverse_nil, List.nil_append, Function.update_eq_self]
  | y :: ys, S2, o => by
    obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp (hd y)
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step (cprog e d)))
        (some (⟨some (.inr (.inr true)), (v1, v2, o), liftS S1 S2 (y :: ys)⟩ : CCfg)) =
        some ⟨some (.inr (.inr true)), (v1, v2, some y),
          liftS S1 (Function.update S2 M2.k₀ (y :: S2 M2.k₀)) ys⟩ := by
      change some (TM2.stepAux (tr2 d) (v1, v2, o) (liftS S1 S2 (y :: ys))) = _
      simp only [tr2, TM2.stepAux, hd₀]
      have : liftS S1 S2 (y :: ys) (.inr (.inr ())) = y :: ys := rfl
      simp only [this, List.head?_cons, List.tail_cons, liftS_updT, Option.isSome_some,
        Bool.cond_true, Option.getD_some]
      rw [liftS_upd2]; rfl
    rw [hs, tr2_run hd v1 v2 S1 ys _ _]
    simp [Function.update_idem]

end Transfer

/-! ### Initial and halting configurations

These facts connect the initial and halting configurations of the machines to the lifts `L1` and
`L2`, so that the four runs can be glued together in the main proof.

* `initList_comp`: the initial configuration of `compTM e d` on input `l` is `L1` of the initial
  configuration of `M1` on `l`.
* `haltList_comp`: `L2` of the halting configuration of `M2` is the halting configuration of
  `compTM e d`.
* `haltList_stk_k₁`, `haltList_upd_empty`, `initList_stk_eq`: what the stacks look like in the
  halting and initial configurations (output stack holds the output, the others are empty).
* `initList_stk_len_le`: an initial configuration has no stack longer than the input.
-/

/-- The initial configuration of the composed machine is the phase-1 lift of the initial
configuration of `M1` (all other stacks empty). -/
theorem initList_comp {M1 M2 : FinTM2} (e : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))
    (l : List (M1.Γ M1.k₀)) :
    initList (compTM e d) l = L1 (initList M1 l) M2.initialState none (fun _ => []) [] := by
  simp only [initList, L1, compTM]
  congr 1
  funext k
  rcases k with k | k | _
  · by_cases h : k = M1.k₀
    · subst h; simp [liftS]; rfl
    · simp [liftS, h]
  · simp [liftS]
  · simp [liftS]

/-- The halting configuration holds the output on stack `k₁`. -/
theorem haltList_stk_k₁ (tm : FinTM2) (l : List (tm.Γ tm.k₁)) : (haltList tm l).stk tm.k₁ = l := by
  simp [haltList]

/-- After emptying the output stack, a halting configuration has all stacks empty. -/
theorem haltList_upd_empty (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    Function.update (haltList tm l).stk tm.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [haltList, h]

/-- The stacks of an initial configuration: the input on `k₀`, all other stacks empty. -/
theorem initList_stk_eq (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ l = (initList tm l).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, h]

/-- The phase-2 lift of the halting configuration of `M2` is the halting configuration of the
composed machine. -/
theorem haltList_comp {M1 M2 : FinTM2} (e : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))
    (l : List (M2.Γ M2.k₁)) :
    L2 (haltList M2 l) M1.initialState (fun _ => []) [] = haltList (compTM e d) l := by
  simp only [haltList, L2, compTM, Option.map_none]
  congr 1
  funext k
  rcases k with k | k | _
  · simp [liftS]
  · by_cases h : k = M2.k₁
    · subst h; simp [liftS]; rfl
    · simp [liftS, h]
  · simp [liftS]

/-- No stack of an initial configuration is longer than the input. -/
theorem initList_stk_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, h]

end PolyTimeCompAux

open PolyTimeCompAux

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- **Composition of polynomial-time computable functions.** If `f` is computable in polynomial
time with encodings `ea`, `eb` and `g` with encodings `eb`, `ec`, then `g ∘ f` is computable in
polynomial time with encodings `ea`, `ec`.

Proof sketch: build `compTM e d` (see the module docstring), show by the simulation and transfer
lemmas that on input `a` it reaches the halting configuration for `g (f a)` in exactly
`n1 + (|out1| + 1) + (|out1| + 1) + n2` steps, and bound this by the polynomial `P`. -/
theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  -- The two machines given by the hypotheses.
  let M1 := h1.tm
  let M2 := h2.tm
  -- `e` translates `M1`'s output alphabet to `M2`'s input alphabet. Both are encodings of the
  -- same alphabet `βΓ`, so we go through `βΓ`.
  let e : M1.Γ M1.k₁ → M2.Γ M2.k₀ := fun x => h2.inputAlphabet.invFun (h1.outputAlphabet x)
  -- The default symbol `d` (see "The default symbol `d`" in the module docstring).
  let d : Option (M2.Γ M2.k₀) :=
    if h : Nonempty βΓ then some (h2.inputAlphabet.invFun (Classical.choice h)) else none
  -- If some symbol exists, `βΓ` is nonempty, so `d` is `some _`.
  have hd : ∀ y : M2.Γ M2.k₀, d.isSome = true := fun y => by
    have hne : Nonempty βΓ := ⟨h2.inputAlphabet y⟩
    simp [d, hne]
  -- `C` bounds the growth of any stack of `M1` per step.
  let C : ℕ := maxPush M1
  -- The time bound: `p₁(N) + 2 * (N + C * p₁(N) + 1) + p₂(N + C * p₁(N))`. The three summands are
  -- phase 1, the two transfer loops, and phase 2.
  let P : Polynomial ℕ := h1.time + 2 * (Polynomial.X + (C : Polynomial ℕ) * h1.time + 1) +
    h2.time.comp (Polynomial.X + (C : Polynomial ℕ) * h1.time)
  -- The structure: the machine, the input and output alphabet maps, the bound `P`, and (below)
  -- for each input `a` the run with its step count.
  refine ⟨{ tm := compTM e d, inputAlphabet := h1.inputAlphabet,
            outputAlphabet := h2.outputAlphabet, time := P, outputsFun := fun a => ?_ }⟩
  -- Phase 1: `M1` runs for `n1 ≤ p₁(|ea a|)` steps from the initial configuration on `in1` to the
  -- halting configuration with output `out1`. Phase 2 data for `M2` on `in2` is obtained alike.
  obtain ⟨⟨n1, hn1⟩, hle1⟩ := h1.outputsFun a
  set in1 := List.map h1.inputAlphabet.invFun (ea a)
  set out1 := List.map h1.outputAlphabet.invFun (eb (f a))
  obtain ⟨⟨n2, hn2⟩, hle2⟩ := h2.outputsFun (f a)
  set in2 := List.map h2.inputAlphabet.invFun (eb (f a))
  set out2 := List.map h2.outputAlphabet.invFun (ec (g (f a)))
  have hn1' : (flip bind (TM2.step M1.m))^[n1] (some (initList M1 in1)) = some (haltList M1 out1) :=
    hn1
  have hn2' : (flip bind (TM2.step M2.m))^[n2] (some (initList M2 in2)) = some (haltList M2 out2) :=
    hn2
  -- The four runs of the composed machine, one for each phase:
  -- `p1`: `M1` lifted, `n1` steps.
  have p1 := iter_lift1 e d M2.initialState none (fun _ => []) [] n1 _ _ hn1'
  -- `p2`: first transfer loop, `|out1| + 1` steps (`out1` moves onto `T`, reversed).
  have p2 := tr1_run e d hd M1.initialState M2.initialState (fun _ => []) out1
    (haltList M1 out1).stk [] none (haltList_stk_k₁ _ _)
  -- `p3`: second transfer loop, `|out1| + 1` steps (`T` moves onto `M2`'s input stack).
  have p3 := tr2_run e d hd M1.initialState M2.initialState
    (Function.update (haltList M1 out1).stk M1.k₁ []) ((out1.map e).reverse) (fun _ => []) none
  -- Translating `M1`'s output by `e` gives exactly `M2`'s input `in2`.
  have hmap : out1.map e = in2 := by
    simp [out1, in2, e, List.map_map, Function.comp_def]
  -- `p4`: `M2` lifted, `n2` steps, to the halting configuration for `out2`.
  have p4 := iter_lift2 e d M1.initialState (Function.update (haltList M1 out1).stk M1.k₁ []) []
    n2 _ _ hn2'
  -- Glue: the end configuration of each run is the start configuration of the next one. The
  -- following equalities (`hL1`, `hmid`) rewrite the middle configurations into that form.
  have hL1 : L1 (haltList M1 out1) M2.initialState none (fun _ => []) [] =
      (⟨some (.inr (.inr false)), (M1.initialState, M2.initialState, none),
        liftS (haltList M1 out1).stk (fun _ => []) []⟩ : CCfg) := rfl
  have hmid : (⟨some (.inr (.inl M2.main)), (M1.initialState, M2.initialState, none),
        liftS (Function.update (haltList M1 out1).stk M1.k₁ [])
          (Function.update (fun _ => []) M2.k₀ ((out1.map e).reverse.reverse ++ [])) []⟩ : CCfg) =
      L2 (initList M2 in2) M1.initialState
        (Function.update (haltList M1 out1).stk M1.k₁ []) [] := by
    simp only [List.reverse_reverse, List.append_nil, hmap]
    rw [initList_stk_eq]
    rfl
  rw [hL1] at p1
  rw [List.append_nil, haltList_upd_empty] at p2
  rw [hmid, haltList_upd_empty] at p3
  rw [haltList_upd_empty, haltList_comp e d] at p4
  -- Compose the four runs (`Function.iterate_add_apply` splits the iterate at each phase).
  have hall := (Function.iterate_add_apply _ _ _ _).trans
    ((congrArg _ p1).trans ((Function.iterate_add_apply _ _ _ _).trans
      ((congrArg _ p2).trans ((Function.iterate_add_apply _ _ _ _).trans
        ((congrArg _ p3).trans p4)))))
  -- Total steps: `n2 + (|out1| + 1) + (|out1| + 1) + n1`. First goal: the run itself, from the
  -- initial configuration (`initList_comp`). Second goal: the time bound.
  refine ⟨⟨n2 + ((out1.map e).reverse.length + 1) + (out1.length + 1) + n1, ?_⟩, ?_⟩
  · change (flip bind (TM2.step (cprog e d)))^[_] (some (initList (compTM e d) in1)) = _
    rw [initList_comp]
    exact hall
  · -- time bound
    -- Step 1: `|out1| ≤ |in1| + C * n1` (`iter_len` and `initList_stk_len_le`).
    -- Step 2: `n1 ≤ p₁(N)` and `n2 ≤ p₂(|eb (f a)|) ≤ p₂(N + C * p₁(N))` (`eval_mono_nat`).
    -- Step 3: unfold `P`, evaluate each polynomial operation, and conclude with `omega`.
    have hlen1 : out1.length ≤ in1.length + C * n1 := by
      have := iter_len M1 M1.k₁ n1 _ _ hn1
      rw [haltList_stk_k₁] at this
      exact this.trans (Nat.add_le_add_right (initList_stk_len_le _ _ _) _)
    have hN : in1.length = (ea a).length := by simp [in1]
    have hB : (eb (f a)).length = out1.length := by simp [out1]
    have hn1b : n1 ≤ h1.time.eval (ea a).length := hle1
    have hn2b : n2 ≤ h2.time.eval (eb (f a)).length := hle2
    have hBle : (eb (f a)).length ≤ (ea a).length + C * h1.time.eval (ea a).length := by
      rw [hB]; refine hlen1.trans ?_; rw [hN]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hn1b) _
    -- `p₂` is monotone, so `n2` is bounded by `p₂` at the bound for `|eb (f a)|`.
    have hn2c := hn2b.trans (eval_mono_nat _ hBle)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_natCast, Polynomial.eval_comp, Polynomial.eval_ofNat, List.length_reverse,
      Nat.cast_id,
      List.length_map]
    have hout1 : out1.length ≤ (ea a).length + C * h1.time.eval (ea a).length := hB ▸ hBle
    omega

end Turing
