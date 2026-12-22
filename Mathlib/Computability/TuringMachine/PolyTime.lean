/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.Computability.TuringMachine.Computable

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Complexity Classes for `FinTM2`

This file defines concrete complexity classes for binary decision languages `List Bool → Bool`
directly on Mathlib's bundled multi-stack Turing machine model (`Turing.FinTM2`,
`Turing.TM2Computable`, and `Turing.TM2ComputableInPolyTime`):

* `Turing.FinTM2.InTM2`: languages decidable by a `FinTM2` in finite time.
* `Turing.FinTM2.InP`: languages decidable by a `FinTM2` in polynomial time.
* `Turing.FinTM2.InNP`: languages admitting a polynomial witness bound and a polynomial-time
  `FinTM2` verifier over `Computability.encodingProd`.

## Main theorems

* `Turing.FinTM2.inP_subset_inTM2`: every polynomial-time `FinTM2` language is `FinTM2`-decidable.
* `Turing.FinTM2.inP_subset_inNP`: constructive proof that `P ⊆ NP` on concrete `FinTM2` machines,
  via an explicit witness-ignoring wrapper machine that strips witness symbols and simulates the
  underlying polynomial-time decider.

## Tags

Turing machine, FinTM2, complexity theory, polynomial time, P, NP
-/

public section

open Computability StateTransition

namespace Turing.FinTM2

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- Direct bitstring encoding `List Bool → List Bool` from `Computability.encodingList`. -/
@[expose] def encBits : List Bool → List Bool := (Computability.encodingList Bool).encode

/-- Boolean output encoding `Bool → List Bool` (`fun b ↦ [b]`). -/
@[expose] def encBool : Bool → List Bool := Computability.encodeBool

/-- Concrete pair encoding `(List Bool × List Bool) → List (Bool ⊕ Bool)` from
`Computability.encodingProd`, with encoded length `x.length + w.length`. -/
@[expose] def encPair : List Bool × List Bool → List (Bool ⊕ Bool) :=
  (Computability.encodingProd (Computability.encodingList Bool)
    (Computability.encodingList Bool)).encode

@[simp]
lemma encBits_eq_id (x : List Bool) : encBits x = x := rfl

@[simp]
lemma encBool_eq (b : Bool) : encBool b = [b] := rfl

@[simp]
lemma encPair_eq (x w : List Bool) :
    encPair (x, w) = x.map Sum.inl ++ w.map Sum.inr := rfl

lemma encPair_length (x w : List Bool) :
    (encPair (x, w)).length = x.length + w.length := by
  simp

/-- Binary decision languages decidable by a `Turing.FinTM2` in finite time. -/
@[expose] def InTM2 (L : List Bool → Bool) : Prop :=
  Nonempty (Turing.TM2Computable encBits encBool L)

/-- Concrete `Turing.FinTM2` polynomial-time complexity class `P`. -/
@[expose] def InP (L : List Bool → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encBits encBool L)

/-- Concrete `Turing.FinTM2` nondeterministic polynomial-time complexity class `NP`:
existence of a polynomial witness bound `p` and a polynomial-time `FinTM2` verifier `V`. -/
@[expose] def InNP (L : List Bool → Bool) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encPair encBool V) ∧
    ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true

/-- Every polynomial-time `FinTM2` language is `FinTM2`-decidable. -/
theorem inP_subset_inTM2 {L : List Bool → Bool} (h : InP L) : InTM2 L :=
  h.map fun c ↦ c.toTM2ComputableInTime.toTM2Computable

section PSubsetNP

open Turing.TM2.Stmt

private lemma nat_poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma tm2_cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : Turing.TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : c₁.stk = c₂.stk) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only at hl hv hs
  subst hl; subst hv; subst hs
  rfl

@[simp]
private lemma initList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  simp [initList]

@[simp]
private lemma initList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₀)) {k : tm.K} (hk : k ≠ tm.k₀) :
    (initList tm s).stk k = [] := by
  simp [initList, hk]

@[simp]
private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

private abbrev projΓ (tm : FinTM2) : Fin 2 ⊕ tm.K → Type
  | Sum.inl 0 => Bool ⊕ Bool
  | Sum.inl 1 => Bool
  | Sum.inr k => tm.Γ k

private def projExtractσ (tm : FinTM2) : Option (Bool ⊕ Bool) ⊕ tm.σ → tm.σ
  | Sum.inr s => s
  | Sum.inl _ => tm.initialState

private def projLiftStmt (tm : FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ →
      Turing.TM2.Stmt (projΓ tm) (Fin 2 ⊕ tm.Λ) (Option (Bool ⊕ Bool) ⊕ tm.σ)
  | .push k f q =>
      .push (Sum.inr k) (fun v ↦ f (projExtractσ tm v)) (projLiftStmt tm q)
  | .peek k f q =>
      .peek (Sum.inr k) (fun v opt ↦ Sum.inr (f (projExtractσ tm v) opt)) (projLiftStmt tm q)
  | .pop k f q =>
      .pop (Sum.inr k) (fun v opt ↦ Sum.inr (f (projExtractσ tm v) opt)) (projLiftStmt tm q)
  | .load a q =>
      .load (fun v ↦ Sum.inr (a (projExtractσ tm v))) (projLiftStmt tm q)
  | .branch f q₁ q₂ =>
      .branch (fun v ↦ f (projExtractσ tm v)) (projLiftStmt tm q₁) (projLiftStmt tm q₂)
  | .goto f =>
      .goto (fun v ↦ Sum.inr (f (projExtractσ tm v)))
  | .halt =>
      .halt

/-- Wrap a `FinTM2` decider into a verifier on `encPair (x, w)` that strips `Sum.inr` witness
symbols, copies `x` onto `c.tm.k₀`, and simulates `c.tm`. -/
private def projFinTM2 (c : TM2ComputableAux Bool Bool) : FinTM2 where
  K := Fin 2 ⊕ c.tm.K
  k₀ := Sum.inl 0
  k₁ := Sum.inr c.tm.k₁
  Γ := projΓ c.tm
  Λ := Fin 2 ⊕ c.tm.Λ
  main := Sum.inl 0
  σ := Option (Bool ⊕ Bool) ⊕ c.tm.σ
  initialState := Sum.inr c.tm.initialState
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := fun l ↦
    match l with
    | Sum.inl 0 =>
        .pop (Sum.inl 0) (fun _ opt ↦ Sum.inl opt)
          (.branch
            (fun v ↦ match v with | Sum.inl (some (Sum.inl _)) => true | _ => false)
            (.push (Sum.inl 1)
              (fun v ↦ match v with | Sum.inl (some (Sum.inl b)) => b | _ => false)
              (.goto (fun _ ↦ Sum.inl 0)))
            (.branch
              (fun v ↦ match v with | Sum.inl (some (Sum.inr _)) => true | _ => false)
              (.goto (fun _ ↦ Sum.inl 0))
              (.goto (fun _ ↦ Sum.inl 1))))
    | Sum.inl 1 =>
        .pop (Sum.inl 1) (fun _ opt ↦ Sum.inl (opt.map Sum.inl))
          (.branch
            (fun v ↦ match v with | Sum.inl (some (Sum.inl _)) => true | _ => false)
            (.push (Sum.inr c.tm.k₀)
              (fun v ↦ c.inputAlphabet.symm
                (match v with | Sum.inl (some (Sum.inl b)) => b | _ => false))
              (.goto (fun _ ↦ Sum.inl 1)))
            (.load (fun _ ↦ Sum.inr c.tm.initialState)
              (.goto (fun _ ↦ Sum.inr c.tm.main))))
    | Sum.inr l' => projLiftStmt c.tm (c.tm.m l')

private def projLiftStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) :
    ∀ k', List (projΓ tm k')
  | Sum.inl 0 => []
  | Sum.inl 1 => []
  | Sum.inr k => S k

private def projLiftCfg (c : TM2ComputableAux Bool Bool) (cfg : c.tm.Cfg) :
    (projFinTM2 c).Cfg where
  l := cfg.l.map Sum.inr
  var := Sum.inr cfg.var
  stk := projLiftStk c.tm cfg.stk

private lemma projLiftStk_update (c : TM2ComputableAux Bool Bool)
    (S : ∀ k, List (c.tm.Γ k)) (k : c.tm.K) (xs : List (c.tm.Γ k)) :
    Function.update (projLiftStk c.tm S) (Sum.inr k) xs =
      projLiftStk c.tm (Function.update S k xs) := by
  funext k'
  cases k' with
  | inl i =>
    fin_cases i <;> simp [Function.update, projLiftStk]
  | inr k₂ =>
    by_cases h : k₂ = k
    · subst h
      simp [Function.update, projLiftStk]
    · have h' : (Sum.inr k₂ : Fin 2 ⊕ c.tm.K) ≠ Sum.inr k := fun heq ↦ h (Sum.inr.inj heq)
      simp [Function.update, h, h', projLiftStk]

private lemma projLift_stepAux (c : TM2ComputableAux Bool Bool)
    (q : Turing.TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (v : c.tm.σ)
    (S : ∀ k, List (c.tm.Γ k)) :
    Turing.TM2.stepAux (projLiftStmt c.tm q) (Sum.inr v) (projLiftStk c.tm S) =
      projLiftCfg c (Turing.TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [projLiftStmt, Turing.TM2.stepAux, projExtractσ, projLiftStk]
    rw [projLiftStk_update c S k (f v :: S k)]
    exact ih v _
  | peek k f q ih =>
    simp only [projLiftStmt, Turing.TM2.stepAux, projExtractσ, projLiftStk]
    exact ih _ S
  | pop k f q ih =>
    simp only [projLiftStmt, Turing.TM2.stepAux, projExtractσ, projLiftStk]
    rw [projLiftStk_update c S k (S k).tail]
    exact ih _ _
  | load a q ih =>
    simp only [projLiftStmt, Turing.TM2.stepAux, projExtractσ]
    exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [projLiftStmt, Turing.TM2.stepAux, projExtractσ]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma projLift_step (c : TM2ComputableAux Bool Bool) (cfg : c.tm.Cfg) :
    (projFinTM2 c).step (projLiftCfg c cfg) = (c.tm.step cfg).map (projLiftCfg c) := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => rfl
    | some l₀ =>
      change some (Turing.TM2.stepAux (projLiftStmt c.tm (c.tm.m l₀)) (Sum.inr v)
          (projLiftStk c.tm S)) =
        some (projLiftCfg c (Turing.TM2.stepAux (c.tm.m l₀) v S))
      exact congrArg some (projLift_stepAux c (c.tm.m l₀) v S)

private lemma projLift_iterate (c : TM2ComputableAux Bool Bool) (n : ℕ)
    (opt : Option c.tm.Cfg) :
    (flip bind (projFinTM2 c).step)^[n] (opt.map (projLiftCfg c)) =
      ((flip bind c.tm.step)^[n] opt).map (projLiftCfg c) := by
  induction n generalizing opt with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases opt with
    | none => exact ih none
    | some cfg =>
      change (flip bind (projFinTM2 c).step)^[n] ((projFinTM2 c).step (projLiftCfg c cfg)) =
        ((flip bind c.tm.step)^[n] (c.tm.step cfg)).map (projLiftCfg c)
      rw [projLift_step]
      exact ih (c.tm.step cfg)

private def projReadCfg (c : TM2ComputableAux Bool Bool)
    (xs : List (Bool ⊕ Bool)) (acc : List Bool)
    (v : Option (Bool ⊕ Bool) ⊕ c.tm.σ) : (projFinTM2 c).Cfg where
  l := some (Sum.inl 0)
  var := v
  stk
    | Sum.inl 0 => xs
    | Sum.inl 1 => acc
    | Sum.inr _ => []

private def projUnrevCfg (c : TM2ComputableAux Bool Bool)
    (ys : List Bool) (dst : List (c.tm.Γ c.tm.k₀))
    (v : Option (Bool ⊕ Bool) ⊕ c.tm.σ) : (projFinTM2 c).Cfg where
  l := some (Sum.inl 1)
  var := v
  stk
    | Sum.inl 0 => []
    | Sum.inl 1 => ys
    | Sum.inr k =>
        @dite (List (c.tm.Γ k)) (k = c.tm.k₀) (c.tm.kDecidableEq k c.tm.k₀)
          (fun h ↦ by rw [h]; exact dst) (fun _ ↦ [])

private def revLefts : List (Bool ⊕ Bool) → List Bool → List Bool
  | [], acc => acc
  | Sum.inl b :: rest, acc => revLefts rest (b :: acc)
  | Sum.inr _ :: rest, acc => revLefts rest acc

private lemma revLefts_map_inl (x : List Bool) (ys : List (Bool ⊕ Bool)) (acc : List Bool) :
    revLefts (x.map Sum.inl ++ ys) acc = revLefts ys (x.reverse ++ acc) := by
  induction x generalizing acc with
  | nil => simp
  | cons b xs ih => simp [revLefts, ih]

private lemma revLefts_map_inr (w : List Bool) (acc : List Bool) :
    revLefts (w.map Sum.inr) acc = acc := by
  induction w generalizing acc with
  | nil => rfl
  | cons b ws ih => simp [revLefts, ih]

private lemma projRead_steps (c : TM2ComputableAux Bool Bool)
    (xs : List (Bool ⊕ Bool)) (acc : List Bool)
    (v : Option (Bool ⊕ Bool) ⊕ c.tm.σ) :
    (flip bind (projFinTM2 c).step)^[xs.length + 1] (some (projReadCfg c xs acc v)) =
      some (projUnrevCfg c (revLefts xs acc) [] (Sum.inl none)) := by
  induction xs generalizing acc v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    refine tm2_cfg_ext ?_ ?_ ?_
    · simp [projFinTM2, projUnrevCfg, Turing.TM2.stepAux]
    · simp [projFinTM2, projUnrevCfg, Turing.TM2.stepAux]
    · funext k'
      cases k' with
      | inl i =>
        fin_cases i <;>
          simp [projFinTM2, projUnrevCfg, revLefts, Turing.TM2.stepAux, Function.update]
      | inr k =>
        simp only [projFinTM2, projUnrevCfg, Turing.TM2.stepAux, List.head?_nil,
          Bool.cond_false, Function.update, reduceCtorEq, ↓reduceDIte]
        split_ifs with h
        · subst h; rfl
        · rfl
  | cons a rest ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    cases a with
    | inl b =>
      have hstep : (projFinTM2 c).step (projReadCfg c (Sum.inl b :: rest) acc v) =
          some (projReadCfg c rest (b :: acc) (Sum.inl (some (Sum.inl b)))) := by
        change some _ = some _
        congr 1
        refine tm2_cfg_ext ?_ ?_ ?_
        · simp [projFinTM2, projReadCfg, Turing.TM2.stepAux]
        · simp [projFinTM2, projReadCfg, Turing.TM2.stepAux]
        · funext k'
          cases k' with
          | inl i =>
            fin_cases i <;> simp [projFinTM2, projReadCfg, Turing.TM2.stepAux, Function.update]
          | inr k =>
            simp [projFinTM2, projReadCfg, Turing.TM2.stepAux, Function.update]
      change (flip bind (projFinTM2 c).step)^[rest.length + 1]
        ((projFinTM2 c).step (projReadCfg c (Sum.inl b :: rest) acc v)) = _
      rw [hstep]
      exact ih (b :: acc) (Sum.inl (some (Sum.inl b)))
    | inr b =>
      have hstep : (projFinTM2 c).step (projReadCfg c (Sum.inr b :: rest) acc v) =
          some (projReadCfg c rest acc (Sum.inl (some (Sum.inr b)))) := by
        change some _ = some _
        congr 1
        refine tm2_cfg_ext ?_ ?_ ?_
        · simp [projFinTM2, projReadCfg, Turing.TM2.stepAux]
        · simp [projFinTM2, projReadCfg, Turing.TM2.stepAux]
        · funext k'
          cases k' with
          | inl i =>
            fin_cases i <;> simp [projFinTM2, projReadCfg, Turing.TM2.stepAux, Function.update]
          | inr k =>
            simp [projFinTM2, projReadCfg, Turing.TM2.stepAux, Function.update]
      change (flip bind (projFinTM2 c).step)^[rest.length + 1]
        ((projFinTM2 c).step (projReadCfg c (Sum.inr b :: rest) acc v)) = _
      rw [hstep]
      exact ih acc (Sum.inl (some (Sum.inr b)))

private lemma projUnrev_steps (c : TM2ComputableAux Bool Bool)
    (ys : List Bool) (dst : List (c.tm.Γ c.tm.k₀))
    (v : Option (Bool ⊕ Bool) ⊕ c.tm.σ) :
    (flip bind (projFinTM2 c).step)^[ys.length + 1] (some (projUnrevCfg c ys dst v)) =
      some (projLiftCfg c (initList c.tm (ys.reverse.map c.inputAlphabet.symm ++ dst))) := by
  induction ys generalizing dst v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    refine tm2_cfg_ext ?_ ?_ ?_
    · simp [projFinTM2, projLiftCfg, initList, Turing.TM2.stepAux]
    · simp [projFinTM2, projLiftCfg, initList, Turing.TM2.stepAux]
    · funext k'
      cases k' with
      | inl i =>
        fin_cases i <;>
          simp [projFinTM2, projLiftCfg, projLiftStk, Turing.TM2.stepAux, Function.update]
      | inr k =>
        by_cases hk : k = c.tm.k₀
        · subst hk
          simp [projFinTM2, projLiftCfg, projLiftStk, Turing.TM2.stepAux, Function.update]
        · simp [projFinTM2, projLiftCfg, projLiftStk, Turing.TM2.stepAux, Function.update, hk]
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : (projFinTM2 c).step (projUnrevCfg c (b :: rest) dst v) =
        some (projUnrevCfg c rest (c.inputAlphabet.symm b :: dst)
          (Sum.inl (some (Sum.inl b)))) := by
      change some _ = some _
      congr 1
      refine tm2_cfg_ext ?_ ?_ ?_
      · simp [projFinTM2, projUnrevCfg, Turing.TM2.stepAux]
      · simp [projFinTM2, projUnrevCfg, Turing.TM2.stepAux]
      · funext k'
        cases k' with
        | inl i =>
          fin_cases i <;> simp [projFinTM2, projUnrevCfg, Turing.TM2.stepAux, Function.update]
        | inr k =>
          by_cases hk : k = c.tm.k₀
          · subst hk
            simp [projFinTM2, projUnrevCfg, Turing.TM2.stepAux, Function.update]
          · have hk' : (Sum.inr k : Fin 2 ⊕ c.tm.K) ≠ Sum.inr c.tm.k₀ := fun h ↦ hk (Sum.inr.inj h)
            simp [projFinTM2, projUnrevCfg, Turing.TM2.stepAux, Function.update, hk, hk']
    change (flip bind (projFinTM2 c).step)^[rest.length + 1]
      ((projFinTM2 c).step (projUnrevCfg c (b :: rest) dst v)) = _
    rw [hstep]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (c.inputAlphabet.symm b :: dst) (Sum.inl (some (Sum.inl b)))

/-- Constructive proof that `P ⊆ NP` on Mathlib's concrete `FinTM2` machines. -/
theorem inP_subset_inNP {L : List Bool → Bool} (h : InP L) : InNP L := by
  rcases h with ⟨c⟩
  refine ⟨0, fun p ↦ L p.1, ⟨?_⟩, ?_⟩
  · refine
      { tm := projFinTM2 c.toTM2ComputableAux
        inputAlphabet := Equiv.refl (Bool ⊕ Bool)
        outputAlphabet := c.outputAlphabet
        time := c.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
        outputsFun := fun p ↦ ?_ }
    rcases p with ⟨x, w⟩
    have hrun := c.outputsFun x
    have hinit : initList (projFinTM2 c.toTM2ComputableAux)
        (List.map (Equiv.refl (Bool ⊕ Bool)).invFun (encPair (x, w))) =
        projReadCfg c.toTM2ComputableAux (encPair (x, w)) [] (Sum.inr c.tm.initialState) := by
      refine tm2_cfg_ext rfl rfl ?_
      funext k'
      cases k' with
      | inl i =>
        fin_cases i
        · change (initList (projFinTM2 c.toTM2ComputableAux) _).stk
            (projFinTM2 c.toTM2ComputableAux).k₀ = _
          rw [initList_stk_self]
          exact List.map_id _
        · simp [initList, projFinTM2, projReadCfg]
      | inr k =>
        simp [initList, projFinTM2, projReadCfg]
    have hhalt : projLiftCfg c.toTM2ComputableAux
        (haltList c.tm (List.map c.outputAlphabet.invFun (encBool (L x)))) =
        haltList (projFinTM2 c.toTM2ComputableAux)
          (List.map c.outputAlphabet.invFun (encBool (L x))) := by
      refine tm2_cfg_ext rfl rfl ?_
      funext k'
      cases k' with
      | inl i =>
        fin_cases i <;> simp [haltList, projFinTM2, projLiftCfg, projLiftStk]
      | inr k =>
        by_cases hk : k = c.tm.k₁
        · subst hk
          change (haltList c.tm _).stk c.tm.k₁ =
            (haltList (projFinTM2 c.toTM2ComputableAux) _).stk
              (projFinTM2 c.toTM2ComputableAux).k₁
          rw [haltList_stk_self, haltList_stk_self]
          rfl
        · have hne : (Sum.inr k : Fin 2 ⊕ c.tm.K) ≠ Sum.inr c.tm.k₁ := fun h ↦ hk (Sum.inr.inj h)
          simp [haltList, projFinTM2, projLiftCfg, projLiftStk, hk, hne]
    refine
      { steps := hrun.steps + ((x.length + 1) + ((encPair (x, w)).length + 1))
        evals_in_steps := ?_
        steps_le_m := ?_ }
    · rw [hinit, Function.iterate_add_apply, Function.iterate_add_apply]
      rw [projRead_steps]
      have hrev : revLefts (encPair (x, w)) [] = x.reverse := by
        rw [encPair_eq, revLefts_map_inl, revLefts_map_inr, List.append_nil]
      rw [hrev]
      have hxlen : x.reverse.length = x.length := List.length_reverse
      rw [← hxlen, projUnrev_steps]
      simp only [List.reverse_reverse, List.append_nil]
      change (flip bind (projFinTM2 c.toTM2ComputableAux).step)^[hrun.steps]
        (Option.map (projLiftCfg c.toTM2ComputableAux)
          (some (initList c.tm (List.map c.inputAlphabet.invFun (encBits x))))) = _
      rw [projLift_iterate, hrun.evals_in_steps]
      exact congrArg some hhalt
    · have hmono : c.time.eval x.length ≤ c.time.eval (encPair (x, w)).length :=
        nat_poly_eval_mono c.time (by simp)
      have hsteps : hrun.steps ≤ c.time.eval x.length := hrun.steps_le_m
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, encPair_length] at hmono ⊢
      omega
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp, hx⟩
    · rintro ⟨_, _, hx⟩
      exact hx

end PSubsetNP

end Turing.FinTM2
