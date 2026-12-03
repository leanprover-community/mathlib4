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

## Implementation notes

The composed machine has stacks `K₁ ⊕ (K₂ ⊕ Unit)`. It runs the first machine lifted into the
combined stack set (its `halt` becomes a jump to the transfer code), then moves the output stack of
the first machine through a temporary stack onto the input stack of the second one (popping twice,
so the order of the symbols is kept), then runs the second machine lifted. The transfer code takes
a default symbol `d : Option (Γ₂ k₀)` that is only used to type-check the push; when the
intermediate alphabet is empty, `d = none`, the push is replaced by a jump, and it is never reached
because there is no symbol to pop.

If `C` is the largest number of pushes that a single label of the first machine can perform, then
the output of the first machine has length at most `N + C * p₁(N)` on inputs of length `N` and
`p₁(N)` steps, and the total time is bounded by
`p₁(N) + 2 * (N + C * p₁(N) + 1) + p₂(N + C * p₁(N))`.
-/

@[expose] public section

open Computability

namespace Turing

namespace PolyTimeCompAux

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

theorem iter_none {σ : Type*} (f : σ → Option σ) (n : Nat) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- Number of pushes along the longest path through a statement. -/
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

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

/-- Max pushes per step of a machine. -/
def maxPush (tm : FinTM2) : Nat := Finset.univ.sup fun l => pushes (tm.m l)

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

theorem eval_mono_nat (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### The combined machine -/

section Machine

variable (M1 M2 : FinTM2)

/-- Stack indices of the composed machine: the stacks of `M1`, the stacks of `M2`, and one
temporary stack. -/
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
transfer label. -/
def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .goto fun _ => .inr (.inr false)

/-- Lift a statement of `M2` to the composed machine. -/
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

/-- The program of the composed machine. -/
def cprog : CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .inl l => lift1 (M1.m l)
  | .inr (.inl l) => lift2 (M2.m l)
  | .inr (.inr false) => tr1 e d
  | .inr (.inr true) => tr2 d

/-- The composed machine: run `M1`, transfer its output to `M2`'s input stack, then run `M2`. -/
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

theorem liftS_updT (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀))
    (x : List (M2.Γ M2.k₀)) :
    Function.update (liftS S1 S2 T) (.inr (.inr ())) x = liftS S1 S2 x := by
  funext k'
  rcases k' with k' | k' | ⟨⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · simp [liftS]

/-- Phase-1 configuration lift (`tm1` halted ↦ transfer label). -/
def L1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) (v2 : M2.σ) (o : Option (M2.Γ M2.k₀))
    (S2 : ∀ k, List (M2.Γ k)) (T : List (M2.Γ M2.k₀)) : CCfg (M1 := M1) (M2 := M2) :=
  ⟨some (match c.l with | none => .inr (.inr false) | some l => .inl l), (c.var, v2, o),
    liftS c.stk S2 T⟩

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

/-- Phase-2 configuration lift. -/
def L2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) (v1 : M1.σ) (S1 : ∀ k, List (M1.Γ k)) (T : List (M2.Γ M2.k₀)) :
    CCfg (M1 := M1) (M2 := M2) :=
  ⟨c.l.map fun l => .inr (.inl l), (v1, c.var, none), liftS S1 c.stk T⟩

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

/-! ### Transfer phase -/

section Transfer

variable {M1 M2 : FinTM2} (e : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))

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

/-! ### Initial and halting configurations -/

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

theorem haltList_stk_k₁ (tm : FinTM2) (l : List (tm.Γ tm.k₁)) : (haltList tm l).stk tm.k₁ = l := by
  simp [haltList]

theorem haltList_upd_empty (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    Function.update (haltList tm l).stk tm.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [haltList, h]

theorem initList_stk_eq (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ l = (initList tm l).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, h]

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
polynomial time with encodings `ea`, `ec`. -/
theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  let M1 := h1.tm
  let M2 := h2.tm
  let e : M1.Γ M1.k₁ → M2.Γ M2.k₀ := fun x => h2.inputAlphabet.invFun (h1.outputAlphabet x)
  let d : Option (M2.Γ M2.k₀) :=
    if h : Nonempty βΓ then some (h2.inputAlphabet.invFun (Classical.choice h)) else none
  have hd : ∀ y : M2.Γ M2.k₀, d.isSome = true := fun y => by
    have hne : Nonempty βΓ := ⟨h2.inputAlphabet y⟩
    simp [d, hne]
  let C : ℕ := maxPush M1
  let P : Polynomial ℕ := h1.time + 2 * (Polynomial.X + (C : Polynomial ℕ) * h1.time + 1) +
    h2.time.comp (Polynomial.X + (C : Polynomial ℕ) * h1.time)
  refine ⟨{ tm := compTM e d, inputAlphabet := h1.inputAlphabet,
            outputAlphabet := h2.outputAlphabet, time := P, outputsFun := fun a => ?_ }⟩
  -- phase 1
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
  have p1 := iter_lift1 e d M2.initialState none (fun _ => []) [] n1 _ _ hn1'
  have p2 := tr1_run e d hd M1.initialState M2.initialState (fun _ => []) out1
    (haltList M1 out1).stk [] none (haltList_stk_k₁ _ _)
  have p3 := tr2_run e d hd M1.initialState M2.initialState
    (Function.update (haltList M1 out1).stk M1.k₁ []) ((out1.map e).reverse) (fun _ => []) none
  have hmap : out1.map e = in2 := by
    simp [out1, in2, e, List.map_map, Function.comp_def]
  have p4 := iter_lift2 e d M1.initialState (Function.update (haltList M1 out1).stk M1.k₁ []) []
    n2 _ _ hn2'
  -- glue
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
  have hall := (Function.iterate_add_apply _ _ _ _).trans
    ((congrArg _ p1).trans ((Function.iterate_add_apply _ _ _ _).trans
      ((congrArg _ p2).trans ((Function.iterate_add_apply _ _ _ _).trans
        ((congrArg _ p3).trans p4)))))
  refine ⟨⟨n2 + ((out1.map e).reverse.length + 1) + (out1.length + 1) + n1, ?_⟩, ?_⟩
  · change (flip bind (TM2.step (cprog e d)))^[_] (some (initList (compTM e d) in1)) = _
    rw [initList_comp]
    exact hall
  · -- time bound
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
    have hn2c := hn2b.trans (eval_mono_nat _ hBle)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_natCast, Polynomial.eval_comp, Polynomial.eval_ofNat, List.length_reverse,
      Nat.cast_id,
      List.length_map]
    have hout1 : out1.length ≤ (ea a).length + C * h1.time.eval (ea a).length := hB ▸ hBle
    omega

end Turing
