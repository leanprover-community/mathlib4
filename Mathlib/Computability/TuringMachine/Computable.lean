/-
Copyright (c) 2020 Pim Spelier, Daan van Gent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pim Spelier, Daan van Gent
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.StackTuringMachine

/-!
# Computable functions

This file contains the definition of a Turing machine with some finiteness conditions
(bundling the definition of TM2 in `StackTuringMachine.lean`), a definition of when a TM gives
a certain output (in a certain time), and the definition of computability (in polynomial time or
any time function) of a function between two types that have an encoding (as in `Encoding.lean`).

## Main theorems

- `idComputableInPolyTime` : a TM + a proof it computes the identity on a type in polytime.
- `idComputable`           : a TM + a proof it computes the identity on a type.

## Implementation notes

To count the execution time of a Turing machine, we have decided to count the number of times the
`step` function is used. Each step executes a statement (of type `Stmt`); this is a function, and
generally contains multiple "fundamental" steps (pushing, popping, and so on).
However, as functions only contain a finite number of executions and each one is executed at most
once, this execution time is up to multiplication by a constant the amount of fundamental steps.
-/

@[expose] public section

open Computability StateTransition

namespace Turing

/-- A bundled TM2 (an equivalent of the classical Turing machine, defined starting from
the namespace `Turing.TM2` in `StackTuringMachine.lean`), with an input and output stack,
a main function, an initial state and some finiteness guarantees. -/
structure FinTM2 where
  /-- index type of stacks -/
  {K : Type} [kDecidableEq : DecidableEq K]
  /-- A TM2 machine has finitely many stacks. -/
  [kFin : Fintype K]
  /-- input resp. output stack -/
  (k₀ k₁ : K)
  /-- type of stack elements -/
  (Γ : K → Type)
  /-- type of function labels -/
  (Λ : Type)
  /-- a main function: the initial function that is executed, given by its label -/
  (main : Λ)
  /-- A TM2 machine has finitely many function labels. -/
  [ΛFin : Fintype Λ]
  /-- type of states of the machine -/
  (σ : Type)
  /-- the initial state of the machine -/
  (initialState : σ)
  /-- a TM2 machine has finitely many internal states. -/
  [σFin : Fintype σ]
  /-- Each internal stack is finite. -/
  [Γk₀Fin : Fintype (Γ k₀)]
  /-- the program itself, i.e. one function for every function label -/
  (m : Λ → Turing.TM2.Stmt Γ Λ σ)

attribute [nolint docBlame] FinTM2.kDecidableEq

namespace FinTM2

section

variable (tm : FinTM2)

instance decidableEqK : DecidableEq tm.K :=
  tm.kDecidableEq

instance inhabitedσ : Inhabited tm.σ :=
  ⟨tm.initialState⟩

/-- The type of statements (functions) corresponding to this TM. -/
def Stmt : Type :=
  Turing.TM2.Stmt tm.Γ tm.Λ tm.σ

instance inhabitedStmt : Inhabited (Stmt tm) :=
  inferInstanceAs (Inhabited (Turing.TM2.Stmt tm.Γ tm.Λ tm.σ))

/-- The type of configurations (functions) corresponding to this TM. -/
def Cfg : Type :=
  Turing.TM2.Cfg tm.Γ tm.Λ tm.σ

instance inhabitedCfg : Inhabited (Cfg tm) :=
  Turing.TM2.Cfg.inhabited _ _ _

/-- The step function corresponding to this TM. -/
@[simp]
def step : tm.Cfg → Option tm.Cfg :=
  Turing.TM2.step tm.m

end

end FinTM2

/-- The initial configuration corresponding to a list in the input alphabet. -/
def initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) : tm.Cfg where
  l := Option.some tm.main
  var := tm.initialState
  stk k :=
    @dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀) (fun h => by rw [h]; exact s)
      fun _ => []

/-- The final configuration corresponding to a list in the output alphabet. -/
def haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) : tm.Cfg where
  l := Option.none
  var := tm.initialState
  stk k :=
    @dite (List (tm.Γ k)) (k = tm.k₁) (tm.kDecidableEq k tm.k₁) (fun h => by rw [h]; exact s)
      fun _ => []

/-- A proof of tm outputting l' when given l. -/
def TM2Outputs (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : Option (List (tm.Γ tm.k₁))) :=
  EvalsTo tm.step (initList tm l) ((Option.map (haltList tm)) l')

/-- A proof of tm outputting l' when given l in at most m steps. -/
def TM2OutputsInTime (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : Option (List (tm.Γ tm.k₁)))
    (m : ℕ) :=
  EvalsToInTime tm.step (initList tm l) ((Option.map (haltList tm)) l') m

/-- The forgetful map, forgetting the upper bound on the number of steps. -/
def TM2OutputsInTime.toTM2Outputs {tm : FinTM2} {l : List (tm.Γ tm.k₀)}
    {l' : Option (List (tm.Γ tm.k₁))} {m : ℕ} (h : TM2OutputsInTime tm l l' m) :
    TM2Outputs tm l l' :=
  h.toEvalsTo

/-- A (bundled TM2) Turing machine
with input alphabet equivalent to `Γ₀` and output alphabet equivalent to `Γ₁`. -/
structure TM2ComputableAux (Γ₀ Γ₁ : Type) where
  /-- the underlying bundled TM2 -/
  tm : FinTM2
  /-- the input alphabet is equivalent to `Γ₀` -/
  inputAlphabet : tm.Γ tm.k₀ ≃ Γ₀
  /-- the output alphabet is equivalent to `Γ₁` -/
  outputAlphabet : tm.Γ tm.k₁ ≃ Γ₁

/-- A Turing machine + a proof it outputs `f`. -/
structure TM2Computable {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) extends
  TM2ComputableAux αΓ βΓ where
  /-- a proof this machine outputs `f` -/
  outputsFun :
    ∀ a,
      TM2Outputs tm (List.map inputAlphabet.invFun (ea a))
        (Option.some ((List.map outputAlphabet.invFun) (eb (f a))))

/-- A Turing machine + a time function +
a proof it outputs `f` in at most `time(input.length)` steps. -/
structure TM2ComputableInTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
  (f : α → β) extends TM2ComputableAux αΓ βΓ where
  /-- a time function -/
  time : ℕ → ℕ
  /-- proof this machine outputs `f` in at most `time(input.length)` steps -/
  outputsFun :
    ∀ a,
      TM2OutputsInTime tm (List.map inputAlphabet.invFun (ea a))
        (Option.some ((List.map outputAlphabet.invFun) (eb (f a))))
        (time (ea a).length)

/-- A Turing machine + a polynomial time function +
a proof it outputs `f` in at most `time(input.length)` steps. -/
structure TM2ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
  (f : α → β) extends TM2ComputableAux αΓ βΓ where
  /-- a polynomial time function -/
  time : Polynomial ℕ
  /-- proof that this machine outputs `f` in at most `time(input.length)` steps -/
  outputsFun :
    ∀ a,
      TM2OutputsInTime tm (List.map inputAlphabet.invFun (ea a))
        (Option.some ((List.map outputAlphabet.invFun) (eb (f a))))
        (time.eval (ea a).length)

/-- A forgetful map, forgetting the time bound on the number of steps. -/
def TM2ComputableInTime.toTM2Computable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInTime ea eb f) : TM2Computable ea eb f :=
  ⟨h.toTM2ComputableAux, fun a => TM2OutputsInTime.toTM2Outputs (h.outputsFun a)⟩

/-- A forgetful map, forgetting that the time function is polynomial. -/
def TM2ComputableInPolyTime.toTM2ComputableInTime {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (h : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInTime ea eb f :=
  ⟨h.toTM2ComputableAux, fun n => h.time.eval n, h.outputsFun⟩

open Turing.TM2.Stmt

/-- A Turing machine computing the identity on α. -/
def idComputer (αΓ : Type) [Fintype αΓ] : FinTM2 where
  K := Unit
  k₀ := ⟨⟩
  k₁ := ⟨⟩
  Γ _ := αΓ
  Λ := Unit
  main := ⟨⟩
  σ := Unit
  initialState := ⟨⟩
  m _ := halt

instance inhabitedFinTM2 : Inhabited FinTM2 :=
  ⟨idComputer Bool⟩

noncomputable section

/-- A proof that the identity map on α is computable in polytime. -/
def idComputableInPolyTime {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) :
    @TM2ComputableInPolyTime α α αΓ αΓ ea ea id where
  tm := idComputer αΓ
  inputAlphabet := Equiv.cast rfl
  outputAlphabet := Equiv.cast rfl
  time := 1
  outputsFun _ :=
    { steps := 1
      evals_in_steps := rfl
      steps_le_m := by simp only [Polynomial.eval_one, le_refl] }

instance inhabitedTM2ComputableInPolyTime :
    Inhabited (TM2ComputableInPolyTime encodeBool encodeBool id) :=
  ⟨idComputableInPolyTime encodeBool⟩

instance inhabitedTM2OutputsInTime :
    Inhabited
      (TM2OutputsInTime (idComputer Bool) (List.map (Equiv.cast rfl).invFun [false])
        (some (List.map (Equiv.cast rfl).invFun [false])) (Polynomial.eval 1 1)) :=
  ⟨(idComputableInPolyTime encodeBool).outputsFun false⟩

instance inhabitedTM2Outputs :
    Inhabited
      (TM2Outputs (idComputer Bool) (List.map (Equiv.cast rfl).invFun [false])
        (some (List.map (Equiv.cast rfl).invFun [false]))) :=
  ⟨TM2OutputsInTime.toTM2Outputs Turing.inhabitedTM2OutputsInTime.default⟩

instance inhabitedEvalsToInTime :
    Inhabited (EvalsToInTime (fun _ : Unit => some ⟨⟩) ⟨⟩ (some ⟨⟩) 0) :=
  ⟨EvalsToInTime.refl _ _⟩

instance inhabitedTM2EvalsTo : Inhabited (EvalsTo (fun _ : Unit => some ⟨⟩) ⟨⟩ (some ⟨⟩)) :=
  ⟨EvalsTo.refl _ _⟩

/-- A proof that the identity map on α is computable in time. -/
def idComputableInTime {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) :
    @TM2ComputableInTime α α αΓ αΓ ea ea id :=
  TM2ComputableInPolyTime.toTM2ComputableInTime <| idComputableInPolyTime ea

instance inhabitedTM2ComputableInTime :
    Inhabited (TM2ComputableInTime encodeBool encodeBool id) :=
  ⟨idComputableInTime encodeBool⟩

/-- A proof that the identity map on α is computable. -/
def idComputable {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) :
    @TM2Computable α α αΓ αΓ ea ea id :=
  TM2ComputableInTime.toTM2Computable <| idComputableInTime ea

instance inhabitedTM2Computable :
    Inhabited (TM2Computable encodeBool encodeBool id) :=
  ⟨idComputable encodeBool⟩

instance inhabitedTM2ComputableAux : Inhabited (TM2ComputableAux Bool Bool) :=
  ⟨(default : TM2Computable encodeBool encodeBool id).toTM2ComputableAux⟩

end

section CompPolyTime

open StateTransition

/-- A `FinTM2` bundles a `Fintype` instance for its stack index type. -/
local instance instKFinL (M : FinTM2) : Fintype M.K := M.kFin
/-- A `FinTM2` bundles a `Fintype` instance for its function label type. -/
local instance instΛFinL (M : FinTM2) : Fintype M.Λ := M.ΛFin
/-- A `FinTM2` bundles a `Fintype` instance for its internal state type. -/
local instance instσFinL (M : FinTM2) : Fintype M.σ := M.σFin
/-- A `FinTM2` bundles a `Fintype` instance for its input stack elements. -/
local instance instΓk₀FinL (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

/-! The support lemmas (stack growth bounds and iterate algebra for the composed-machine construction). -/
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact add_le_add ihp ihq
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab n)


namespace PolyTimeGen
open Computability Turing StateTransition BigOperators
/-- A `FinTM2` bundles a `Fintype` instance for its stack index type. -/
local instance instKFinG (M : FinTM2) : Fintype M.K := M.kFin
/-- A `FinTM2` bundles a `Fintype` instance for its function label type. -/
local instance instΛFinG (M : FinTM2) : Fintype M.Λ := M.ΛFin
/-- A `FinTM2` bundles a `Fintype` instance for its internal state type. -/
local instance instσFinG (M : FinTM2) : Fintype M.σ := M.σFin
/-- A `FinTM2` bundles a `Fintype` instance for its input stack elements. -/
local instance instΓk₀FinG (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private structure CompDataG (Γ : Type) [Fintype Γ] where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Γ
  inG : tmG.Γ tmG.k₀ ≃ Γ
  dflt : Γ
private abbrev CompDataG.CK {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompDataG.CΛ {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompDataG.Cσ {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : Type := Option Γ × C.tmF.σ × C.tmG.σ
private abbrev CompDataG.cΓ {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : C.CK → Type
  | Sum.inl _ => Γ
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg
private def CompDataG.liftF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
private def CompDataG.liftG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt
private def CompDataG.cStmt {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD C.dflt)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD C.dflt))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)
private abbrev CompDataG.cTM {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt
private abbrev CompDataG.mkCfg {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩
private abbrev CompDataG.initVar {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)
@[simp]
private def CompDataG.mergeF {Γ : Type} [Fintype Γ] (C : CompDataG Γ)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []
private def CompDataG.embedF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (next : C.CΛ) (v1 : Option Γ) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)
private lemma compG_stepAux_liftF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (next : C.CΛ) (v1 : Option Γ) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompDataG.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompDataG.liftF, TM2.stepAux, CompDataG.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompDataG.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompDataG.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompDataG.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl
private lemma compG_sim_tmF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (compG_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval
@[simp]
private def CompDataG.mergeG {Γ : Type} [Fintype Γ] (C : CompDataG Γ)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []
private def CompDataG.embedG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)
private lemma compG_stepAux_liftG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompDataG.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompDataG.liftG, TM2.stepAux, CompDataG.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompDataG.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompDataG.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompDataG.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl
private lemma compG_sim_tmG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (compG_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval
private lemma compG_phase0 {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (ws : List Γ)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompDataG.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompDataG.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]
private lemma compG_phase1 {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (zs : List Γ)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompDataG.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompDataG.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]
private noncomputable def midBound {α β Γα Γ : Type} {ea : α → List Γα} {eb : β → List Γ} {f : α → β}
    (Mf : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Mf.time * Polynomial.C (maxPushes Mf.tm)
private noncomputable def compPolyTime {α β γ Γα Γ Γγ : Type} {ea : α → List Γα} {eb : β → List Γ}
    {ec : γ → List Γγ} {f : α → β} {g : β → γ}
    (Mf : TM2ComputableInPolyTime ea eb f) (Mg : TM2ComputableInPolyTime eb ec g) :
    Polynomial ℕ :=
  Mf.time + Polynomial.C 2 * midBound Mf + Polynomial.C 2 + Mg.time.comp (midBound Mf)
theorem tm2CompPolyGen_time {α β γ Γα Γ Γγ : Type} [Fintype Γ]
    {ea : α → List Γα} {eb : β → List Γ} {ec : γ → List Γγ}
    {f : α → β} {g : β → γ} (hΓ : Nonempty Γ)
    (Mf : TM2ComputableInPolyTime ea eb f) (Mg : TM2ComputableInPolyTime eb ec g) :
    ∃ Mc : TM2ComputableInPolyTime ea ec (fun x => g (f x)),
      True := by
  obtain ⟨d⟩ := hΓ
  let C : CompDataG Γ := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
    dflt := d
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L : List Γα := ea x
    let Y : List Γ := eb (f x)
    let Z : List Γγ := ec (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _
        hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF
        (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompDataG.embedF, CompDataG.mkCfg, initList, CompDataG.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := compG_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompDataG.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := compG_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := compG_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompDataG.embedG, CompDataG.mkCfg, CompDataG.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompDataG.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompDataG.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompDataG.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := compG_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompDataG.embedG, CompDataG.mkCfg, haltList, CompDataG.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }, trivial⟩
theorem tm2CompPolyGen {α β γ Γα Γ Γγ : Type} [Fintype Γ]
    {ea : α → List Γα} {eb : β → List Γ} {ec : γ → List Γγ}
    {f : α → β} {g : β → γ} (hΓ : Nonempty Γ)
    (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  rcases tm2CompPolyGen_time hΓ Mf Mg with ⟨Mc, _⟩
  exact ⟨Mc⟩

end PolyTimeGen



private lemma halt_unique (tm : FinTM2) (X : Option tm.Cfg) (s t : ℕ)
    (w w' : List (tm.Γ tm.k₁))
    (hs : (flip bind tm.step)^[s] X = some (haltList tm w))
    (ht : (flip bind tm.step)^[t] X = some (haltList tm w')) (hle : s ≤ t) :
    w = w' := by
  by_cases hst : s = t
  · subst hst
    have h1 : haltList tm w = haltList tm w' := Option.some.inj (hs.symm.trans ht)
    have h2 := congrArg (fun c : tm.Cfg => c.stk tm.k₁) h1
    rw [haltList_stk_k1, haltList_stk_k1] at h2
    exact h2
  · exfalso
    have hlt : s < t := Nat.lt_of_le_of_ne hle hst
    rw [show t = (t - s) + s from by omega, Function.iterate_add_apply,
      hs] at ht
    have hstep : tm.step (haltList tm w) = none := rfl
    have hgo : flip bind tm.step (some (haltList tm w)) = none := by
      show tm.step (haltList tm w) = none
      rfl
    rw [show t - s = (t - s - 1) + 1 from by omega, Function.iterate_add_apply,
      Function.iterate_one] at ht
    rw [hgo] at ht
    rw [iterate_bind_none] at ht
    exact absurd ht (by simp)


/-- Injectivity of  along an equiv (the API lemma lives outside
this module's import closure). -/
private lemma mapEquiv_injective {α β : Type} (f : α ≃ β) :
    ∀ {l1 l2 : List α}, List.map f l1 = List.map f l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons b l2 => simp at h
  | cons a l1 ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [f.injective h.1, ih h.2]

/-- When the middle alphabet is empty, every encoding into it is the
empty list, so the second machine always reads the same (empty) input
and its output encoding is the same for every intermediate value. -/
private lemma compEmpty_const {β γ βΓ γΓ : Type} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {g : β → γ} [IsEmpty βΓ] (h2 : TM2ComputableInPolyTime eβ eγ g) :
    ∃ L : List γΓ, ∀ b : β, eγ (g b) = L := by
  have hnil : ∀ b : β, List.map h2.inputAlphabet.invFun (eβ b) = [] := by
    intro b
    cases h : eβ b with
    | nil => rfl
    | cons x _ => exact isEmptyElim x
  by_cases hβ : ∃ b : β, True
  · obtain ⟨b₀, -⟩ := hβ
    refine ⟨eγ (g b₀), fun b => ?_⟩
    obtain ⟨⟨s₀, heval₀⟩, -⟩ := h2.outputsFun b₀
    obtain ⟨⟨s, heval⟩, -⟩ := h2.outputsFun b
    rw [hnil b₀, Option.map_some] at heval₀
    rw [hnil b, Option.map_some] at heval
    rcases le_total s s₀ with hle | hle
    · have h := halt_unique h2.tm _ s s₀ _ _ heval heval₀ hle
      exact mapEquiv_injective h2.outputAlphabet.symm h
    · have h := halt_unique h2.tm _ s₀ s _ _ heval₀ heval hle
      exact mapEquiv_injective h2.outputAlphabet.symm h.symm
  · refine ⟨[], fun b => absurd ⟨b, trivial⟩ hβ⟩

/-- The empty-middle-alphabet case of composition: `eγ ∘ g` is constant,
so a drain-then-print machine computes `g ∘ f` in linear time. -/
private lemma compEmpty_machine {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ}
    {eβ : β → List βΓ} {eγ : γ → List γΓ} {f : α → β} {g : β → γ} [IsEmpty βΓ]
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  obtain ⟨L, hL⟩ := compEmpty_const (β := β) (γ := γ) (βΓ := βΓ) (γΓ := γΓ) h2
  haveI : Fintype αΓ :=
    Fintype.ofEquiv (h1.toTM2ComputableAux.tm.Γ h1.toTM2ComputableAux.tm.k₀)
      h1.toTM2ComputableAux.inputAlphabet
  -- the machine: drain the input stack, then print L and halt
  let mkStk : List αΓ → List γΓ →
      ∀ k : Bool, List (match k with | true => γΓ | false => αΓ) :=
    fun s0 s1 k => match k with | false => s0 | true => s1
  let tm : Turing.FinTM2 :=
    { K := Bool
      k₀ := false
      k₁ := true
      Γ := fun b => match b with | true => γΓ | false => αΓ
      Λ := Bool
      main := false
      σ := Option αΓ
      initialState := none
      Γk₀Fin := inferInstanceAs (Fintype αΓ)
      m := fun l =>
        match l with
        | false =>
          .pop false (fun _ o => o)
            (.branch (fun v => v.isNone)
              (.goto fun _ => true)
              (.goto fun _ => false))
        | true =>
          L.reverse.foldr (fun b q => .push true (fun _ => b) q)
            (.load (fun _ => none) .halt) }
  -- the print chain: one step
  have hchain : ∀ (r : List γΓ) (v : Option αΓ) (s0 : List αΓ) (acc : List γΓ),
      TM2.stepAux (r.foldr (fun b q => .push true (fun _ => b) q)
          (.load (fun _ => none)
            (TM2.Stmt.halt : TM2.Stmt (fun b => match b with | true => γΓ | false => αΓ)
              Bool (Option αΓ)))) v (mkStk s0 acc)
        = ⟨none, none, mkStk s0 (r.reverse ++ acc)⟩ := by
    intro r
    induction r with
    | nil =>
      intro v s0 acc
      rfl
    | cons b r ih =>
      intro v s0 acc
      have e1 : TM2.stepAux ((b :: r).foldr (fun b q => .push true (fun _ => b) q)
          (.load (fun _ => none)
            (TM2.Stmt.halt : TM2.Stmt (fun b => match b with | true => γΓ | false => αΓ)
              Bool (Option αΓ)))) v (mkStk s0 acc)
          = TM2.stepAux (r.foldr (fun b q => .push true (fun _ => b) q)
              (.load (fun _ => none)
                (TM2.Stmt.halt : TM2.Stmt (fun b => match b with | true => γΓ | false => αΓ)
                  Bool (Option αΓ)))) v
              (Function.update (mkStk s0 acc) true (b :: acc)) := rfl
      have hupd : Function.update (mkStk s0 acc) true (b :: acc) = mkStk s0 (b :: acc) := by
        funext k
        cases k <;> rfl
      rw [e1, hupd, ih, List.reverse_cons, List.append_assoc,
        List.singleton_append]
  -- drain steps
  have hstepNil : ∀ (v : Option αΓ) (acc : List γΓ),
      tm.step ⟨some false, v, mkStk [] acc⟩
        = some ⟨some true, none, mkStk [] acc⟩ := by
    intro v acc
    have hmeq : tm.m false = TM2.Stmt.pop false (fun _ o => o)
        (TM2.Stmt.branch (fun v => v.isNone)
          (TM2.Stmt.goto fun _ => true) (TM2.Stmt.goto fun _ => false)) := rfl
    have hhead : (mkStk [] acc false).head? = none := rfl
    have hupd : Function.update (mkStk [] acc) false (mkStk [] acc false).tail
        = mkStk [] acc := by
      funext k
      cases k <;> rfl
    change (some (TM2.stepAux (tm.m false) v (mkStk [] acc)) : Option tm.Cfg) = _
    rw [hmeq]
    simp only [TM2.stepAux]
    rw [hhead, hupd]
    rfl
  have hstepCons : ∀ (a : αΓ) (l : List αΓ) (v : Option αΓ) (acc : List γΓ),
      tm.step ⟨some false, v, mkStk (a :: l) acc⟩
        = some ⟨some false, some a, mkStk l acc⟩ := by
    intro a l v acc
    have hmeq : tm.m false = TM2.Stmt.pop false (fun _ o => o)
        (TM2.Stmt.branch (fun v => v.isNone)
          (TM2.Stmt.goto fun _ => true) (TM2.Stmt.goto fun _ => false)) := rfl
    have hhead : (mkStk (a :: l) acc false).head? = some a := rfl
    have hupd : Function.update (mkStk (a :: l) acc) false (mkStk (a :: l) acc false).tail
        = mkStk l acc := by
      funext k
      cases k <;> rfl
    change (some (TM2.stepAux (tm.m false) v (mkStk (a :: l) acc)) : Option tm.Cfg) = _
    rw [hmeq]
    simp only [TM2.stepAux]
    rw [hhead, hupd]
    rfl
  -- the drain iterate
  have hdrain : ∀ (l : List αΓ) (acc : List γΓ),
      (flip bind tm.step)^[l.length + 1] (some ⟨some false, none, mkStk l acc⟩)
        = some ⟨some true, none, mkStk [] acc⟩ := by
    intro l
    induction l with
    | nil =>
      intro acc
      rw [List.length_nil, zero_add, Function.iterate_one]
      exact hstepNil none acc
    | cons a l ih =>
      intro acc
      rw [List.length_cons, Function.iterate_add_apply (m := l.length + 1) (n := 1),
        Function.iterate_one]
      rw [show flip bind tm.step (some ⟨some false, none, mkStk (a :: l) acc⟩)
          = some ⟨some false, some a, mkStk l acc⟩ from by
        show tm.step ⟨some false, none, mkStk (a :: l) acc⟩ = _
        exact hstepCons a l none acc]
      exact ih acc
  -- initList / haltList transports
  have hinit : ∀ s : List αΓ,
      Turing.initList tm s = ⟨some false, none, mkStk s []⟩ := by
    intro s
    have hl : (Turing.initList tm s).l = some false := rfl
    have hv : (Turing.initList tm s).var = none := rfl
    have hs : (Turing.initList tm s).stk = mkStk s [] := by
      funext k
      cases k <;> rfl
    rw [show Turing.initList tm s
          = ⟨(Turing.initList tm s).l, (Turing.initList tm s).var, (Turing.initList tm s).stk⟩ from rfl,
      hl, hv, hs]
  have hhalt : ∀ w : List γΓ,
      Turing.haltList tm w = ⟨none, none, mkStk [] w⟩ := by
    intro w
    have hl : (Turing.haltList tm w).l = none := rfl
    have hv : (Turing.haltList tm w).var = none := rfl
    have hs : (Turing.haltList tm w).stk = mkStk [] w := by
      funext k
      cases k <;> rfl
    rw [show Turing.haltList tm w
          = ⟨(Turing.haltList tm w).l, (Turing.haltList tm w).var, (Turing.haltList tm w).stk⟩ from rfl,
      hl, hv, hs]
  -- the print step
  have hprint : ∀ (v : Option αΓ),
      tm.step ⟨some true, v, mkStk [] []⟩
        = some ⟨none, none, mkStk [] L⟩ := by
    intro v
    have hmeq : tm.m true = L.reverse.foldr (fun b q => .push true (fun _ => b) q)
        (.load (fun _ => none)
          (TM2.Stmt.halt : TM2.Stmt (fun b => match b with | true => γΓ | false => αΓ)
            Bool (Option αΓ))) := rfl
    change (some (TM2.stepAux (tm.m true) v (mkStk [] [])) : Option tm.Cfg) = _
    rw [hmeq]
    have hc := hchain L.reverse v [] []
    rw [List.reverse_reverse, List.append_nil] at hc
    exact congrArg some hc
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl αΓ
            outputAlphabet := Equiv.refl γΓ
            time := Polynomial.X + Polynomial.C 2
            outputsFun := fun a => ?_ }⟩
  show Turing.TM2OutputsInTime tm
      (List.map (Equiv.refl αΓ).invFun (eα a))
      (Option.some (List.map (Equiv.refl γΓ).invFun (eγ ((g ∘ f) a))))
      ((Polynomial.X + Polynomial.C 2).eval (eα a).length)
  have hmap : List.map (Equiv.refl αΓ).invFun (eα a) = eα a := by
    simp only [Equiv.refl, List.map_id]
  have hmap2 : List.map (Equiv.refl γΓ).invFun (eγ ((g ∘ f) a))
      = eγ ((g ∘ f) a) := by
    simp only [Equiv.refl, List.map_id]
  have hevals : (flip bind tm.step)^[(eα a).length + 2]
      (some (Turing.initList tm (List.map (Equiv.refl αΓ).invFun (eα a))))
      = Option.map (Turing.haltList tm)
          (Option.some (List.map (Equiv.refl γΓ).invFun (eγ ((g ∘ f) a)))) := by
    rw [hmap, hmap2, Function.comp_apply, hL (f a), hinit (eα a)]
    rw [(show (eα a).length + 2 = 1 + ((eα a).length + 1) from by omega),
      Function.iterate_add_apply, hdrain (eα a) [], Function.iterate_one]
    change tm.step ⟨some true, none, mkStk [] []⟩ = _
    rw [hprint none, ← hhalt L]
    rfl
  have hle : (eα a).length + 2
      ≤ (Polynomial.X + Polynomial.C 2).eval (eα a).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact ⟨⟨(eα a).length + 2, hevals⟩, hle⟩


theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  rcases Classical.em (IsEmpty βΓ) with hE | hNE
  · exact compEmpty_machine h1 h2
  · have hNE' : Nonempty βΓ := not_isEmpty_iff.mp hNE
    have hFT : Fintype βΓ :=
      Fintype.ofEquiv (h2.toTM2ComputableAux.tm.Γ h2.toTM2ComputableAux.tm.k₀)
        h2.toTM2ComputableAux.inputAlphabet
    have hn1 : Nonempty (TM2ComputableInPolyTime eα eβ f) := ⟨h1⟩
    have hn2 : Nonempty (TM2ComputableInPolyTime eβ eγ g) := ⟨h2⟩
    exact @PolyTimeGen.tm2CompPolyGen (α := α) (β := β) (γ := γ) (Γα := αΓ)
      (Γ := βΓ) (Γγ := γΓ) (ea := eα) (eb := eβ) (ec := eγ) (f := f) (g := g)
      hFT hNE' hn1 hn2

end CompPolyTime

end Turing
