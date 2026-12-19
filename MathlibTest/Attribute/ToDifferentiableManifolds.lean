module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

public import Mathlib.Tactic.Translate.ToDifferentiable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import all Init.Prelude
import all Mathlib.Tactic.Translate.Expr

open Qq Lean Meta Elab Command Mathlib Tactic Translate ToDifferentiable

/-!
# Tests for the `to_differentiable` attribute with the manifold library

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

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  -- Prerequisite typeclasses to say that `M` is a manifold over the pair `(E, H)`
  {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

variable {f : M → M'}

#check ContMDiff I I' 2 f

attribute [to_differentiable existing (omit := 21) MDifferentiable] ContMDiff

open scoped Manifold

-- -- error is a bit confusing...
-- /--
-- error: `@[to_differentiable]` failed to add declaration `bar`.
--   The translated value does not have the translated type.
-- The value
--   fun {𝕜} [NontriviallyNormedField 𝕜] => contMDiff_id
-- has type
--   ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜], ContMDiff 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜) 2 id
-- but is expected to have type
--   ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜], MDifferentiable 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜) id

-- For help, see the docstring of `to_additive`, section `Troubleshooting`.
-- -/
-- #guard_msgs in
-- @[to_differentiable bar]
-- lemma foo : ContMDiff 𝓘(𝕜) 𝓘(𝕜) 2 (@id 𝕜) := contMDiff_id

attribute [to_differentiable existing (omit := 12) mdifferentiable_id] contMDiff_id

-- TODO: need to reorder argument to make this align
-- attribute [to_differentiable existing (omit := 21) mdifferentiable_const] contMDiff_const

-- different argument order, again
-- attribute [to_differentiable existing (omit := 31)] ContMDiff.comp

def foo : 𝕜 → 𝕜 := @id 𝕜

@[to_differentiable aux']
lemma aux : ContMDiff 𝓘(𝕜) 𝓘(𝕜) 2 (foo (𝕜 := 𝕜)) := contMDiff_id

-- TODO: why does the tag do nothing here?
-- @[to_differentiable differentiable_sin]
lemma contMDiff_sin : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 Real.sin := by
  sorry
  -- rw [contMDiff_iff_contDiff]
  -- apply Real.contDiff_sin (n := 2)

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
