module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Tactic.Translate.ToDifferentiable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Qq.MetaM

import all Init.Prelude
import all Mathlib.Tactic.Translate.Expr

open Qq Lean Meta Elab Command Mathlib Tactic Translate ToDifferentiable

/-!
# Tests for the `to_differentiable` attribute with the calculus library

Issues found so far:

- ContDiff and Differentiable have typeclass assumptions,
  so we cannot naively translate them
  (could ContDiff be weakened this way? that would suffice)
  perhaps this is less of an issue for manifolds
- e.g. contDiff_const and differentiable_const have different order of implicit args;
  would need to support reordering them!

- trying a basic version below still doesn't work (nothing is translated); not sure why!

(1) and (2) should make
`attribute [to_differentiable existing (omit := 9) Differentiable] ContDiff` work
(3) would make basic translation work; then we still need to check orders of arguments...
-/

public section

-- work in a namespace so that it doesn't matter if names clash
namespace Test

-- Artificial definition, with unnecessarily strong typeclass hypotheses which match ContDiff.
def Differentiable2 (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) : Prop := _root_.Differentiable 𝕜 f

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F}

#check Differentiable 𝕜 f

set_option trace.translate_detail true in
attribute [to_differentiable existing (omit := 9) Test.Differentiable2] ContDiff

set_option trace.translate_detail true in
@[to_differentiable bar]
lemma foo : ContDiff ℝ 2 (@id ℝ) := contDiff_id

set_option trace.translate_detail true in
-- TODO: why no translation happening here?
--@[to_differentiable foo]
lemma contDiff_sin : ContDiff ℝ 2 Real.sin := Real.contDiff_sin (n := 2)

#exit

lemma differentiable_sin : Differentiable ℝ Real.sin := sorry

attribute [to_differentiable differentiable_sin2] contDiff_sin

variable {n : Nat}

@[to_differentiable differentiable_sin']
lemma contDiff_sin' : ContDiff ℝ n Real.sin := fun _ ↦ rfl

@[to_differentiable differentiable_sin'']
lemma contDiff_sin'' : ContDiff ℝ 0 Real.sin := fun _ ↦ rfl

@[to_differentiable differentiable_sin''']
lemma contDiff_sin''' : ContDiff ℝ 0 Real.sin := fun _ ↦ rfl

@[to_differentiable]
lemma ContDiff.add [Add F] {f g : E → F} (_hf : ContDiff ℝ 2 f) (_hg : ContDiff ℝ 2 g) :
  ContDiff ℝ 2 (fun x ↦ f x + g x) := fun _ ↦ rfl

-- TODO: need to manually ask to omit the implicit argument `n`
@[to_differentiable (omit := 7)]
lemma ContDiff.add' [Add F] {f g : E → F} (_hf : ContDiff ℝ n f) (_hg : ContDiff ℝ n g) :
  ContDiff ℝ n (fun x ↦ f x + g x) := fun _ ↦ rfl

@[to_differentiable (omit := 3) differentiable_one]
lemma contDiff_one [One ℝ] : ContDiff ℝ n (fun (_ : ℝ) ↦ (1 : ℝ)) := fun _ ↦ rfl

@[to_differentiable (omit := 3) differentiable_zero]
lemma contDiff_zero [Zero ℝ] : ContDiff ℝ n (fun (_ : ℝ) ↦ (0 : ℝ)) := fun _ ↦ rfl

-- Translating a proof involving other lemmas.
@[to_differentiable bar]
lemma foo [Add ℝ] {f : ℝ → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x ↦ f x + sin x) :=
  hf.add contDiff_sin

-- Matching lemmas with a different proof.
lemma ContDiff.differentiable {f : ℝ → ℝ} (_hf : ContDiff ℝ n f) (_hn : n ≠ 0) :
    Differentiable ℝ f :=
  fun _ ↦ rfl

def cos : ℝ → ℝ := @id ℝ

lemma contDiff_cos : ContDiff ℝ n (cos : ℝ → ℝ) := fun _ ↦ rfl

lemma differentiable_cos : Differentiable ℝ (cos : ℝ → ℝ) :=
  contDiff_cos.differentiable (n := 1) (by simp)

-- TODO: need to manually specify the `n` argument to be removed!
attribute [to_differentiable existing (omit := 3) differentiable_cos] contDiff_cos

-- TODO: need to manually specify the `n` argument to be removed!
@[to_differentiable (omit := 3) bar']
lemma foo' [Add ℝ] {f : ℝ → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x ↦ f x + cos x) :=
  hf.add contDiff_cos

-- TODO: why does this not fail when I comment `differentiable_cos`?
/--
info: Test.bar'.{u_1} {ℝ : Type u_1} [Group ℝ] [Add ℝ] {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
  Differentiable ℝ fun x => f x + cos x
-/
#guard_msgs in
#check bar'

-- Translating a theorem with a hypothesis on `n`.
-- TODO: currently, we translate both `n` and the hypothesis
def aux : ℝ → ℝ := @id ℝ

@[to_differentiable differentiable_aux]
lemma contDiff_aux (_hn : n ≠ 0) : ContDiff ℝ n (aux : ℝ → ℝ) := fun _ ↦ rfl

/--
info: Test.differentiable_aux.{u_1} {ℝ : Type u_1} [Group ℝ] {n : ℕ} (_hn : n ≠ 0) : Differentiable ℝ aux
-/
#guard_msgs in
#check differentiable_aux

-- TODO: add test for a typeclass argument involving n, and translating that to 1
-- and implement that feature, most importantly!

end Test
