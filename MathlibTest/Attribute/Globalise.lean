module

public meta import Mathlib.Lean.Exception
public import Mathlib.Tactic.Translate.Globalise
public import Qq.MetaM

import all Init.Prelude
import all Mathlib.Tactic.Translate.Expr

open Qq Lean Meta Elab Command Mathlib Tactic Translate

public section

-- work in a namespace so that it doesn't matter if names clash
namespace Test

section inputValidation

variable {E F : Type*}

-- Mock definitions, to avoid unnecessary imports.
def Foo (_f : E → F) (_n _m : Nat) : Prop := True

def Bar (f : E → F) : Prop := Foo f 42 42

-- Specifying an index that is too large
/-- error: index `6` is out of bounds, there are only `5` arguments -/
#guard_msgs in
attribute [globalise (omit := 6) Foo1] Foo

variable {f₀ : E → F}

-- Bogus configuration: the code doesn't typecheck, so Lean complains
/--
error: `@[globalise]` failed to add declaration `Foo2`. Nested error message:
(kernel) declaration has metavariables 'Test.Foo2'
-/
#guard_msgs in
attribute [globalise (omit := 2) Foo2] Foo

-- Specifying the same argument multiple times is just redundant (but nothing else).
attribute [globalise (omit := 4 4 4) Foo3] Foo
/-- info: Test.Foo3.{u_1, u_2} {E : Type u_1} {F : Type u_2} (_f : E → F) (_m : Nat) : Prop -/
#guard_msgs in
#check Foo3

set_option linter.translate.overwrite false

-- Removing multiple arguments is fine
attribute [globalise existing (omit := 4 5) Bar] Foo

-- Specifying an attribute multiple times again is just fine, nothing happens.
attribute [globalise existing (omit := 4 5 5 4 4 5) Bar] Foo

-- The `globalise` machinery checks that the new declaration really has the same type:
-- if there is a mismatch, there is a warning.
/--
error: `globalise` validation failed: expected
  {E : Type _} → {F : Type _} → (E → F) → Nat → Prop
but `Bar` has type
  {E : Type u_1} → {F : Type u_2} → (E → F) → Prop
-/
#guard_msgs in
attribute [globalise existing (omit := 4) Bar] Foo

-- Omission arguments are treated as if they were in sorted order.
attribute [globalise existing (omit := 5 4) Bar] Foo

-- Omitting arguments together with the dual option errors. TODO can we test this? Is fine here.

-- Specifying overlapping arguments to omit and reorder errors.
-- On first sight, this is contradictory. On second sight, this could be carefully specified,
-- but there is no use case yet. If this changes, this may be revisited.
/--
error: argument(s) [3, 4] are supposed to be both omitted and reordered: this is currently not supported.
-/
#guard_msgs in
attribute [globalise (reorder := 3 4) (omit := 3 4)] Foo

/--
error: argument(s) [2] are supposed to be both omitted and reordered: this is currently not supported.
-/
#guard_msgs in
attribute [globalise (reorder := 2 4) (omit := 2 3)] Foo

end inputValidation

variable {X Y : Type*}
-- Mock definitions, to avoid unnecessary imports.
def ContinuousAt (f : X → Y) (x : X) : Prop := f x = f x

def Continuous (f : X → Y) : Prop := ∀ x, ContinuousAt f x

def Continuous' (f : X → Y) : Prop := ∀ x, f x = f x

lemma continuous'_iff_continuousAt {f : X → Y} : Continuous f ↔ ∀ x, ContinuousAt f x := by rfl

attribute [globalise existing (omit := 4) Continuous] ContinuousAt

-- Lemmas about a concrete function.
def sin : Nat → Nat := id

-- TODO: where does the error come from?
/--
warning: `globalise` did not change the type of theorem `continuousAt_sin`. Please remove the attribute.

Note: This linter can be disabled with `set_option linter.translate.redundant false`
-/
#guard_msgs in
set_option warn.sorry false in
@[globalise foo]
lemma continuousAt_sin (n : Nat) : ContinuousAt sin n := sorry -- by rfl

-- TODO: translate proof of the generated theorem! how to do this?

-- desired theorem and proof
lemma continuous_sin : Continuous sin := fun x ↦ continuousAt_sin x

-- why does this fail? Is it because of proof translation?
-- attribute [globalise existing (omit := 1) continuous_sin] continuousAt_sin

-- variable [Add X] [Add Y]
local instance : Add (X → Y) := sorry

lemma continuousAt_add {f g : X → Y} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (f + g) x := by
  sorry /- unfold ContinuousAt
  rfl -/

lemma continuous_add {f g : X → Y} {x : X} (hf : Continuous f)
  (hg : Continuous g) : Continuous (f + g) := sorry

-- TODO: why does the name generation heuristic fail without this?
globalise_name_hint ContinuousAt Continuous

attribute [globalise existing] continuousAt_add

#exit
variable {n : Nat}

@[globalise differentiable_sin']
lemma contDiff_sin' : ContDiff R n (sin : R → R) := fun _ ↦ rfl

@[globalise differentiable_sin'']
lemma contDiff_sin'' : ContDiff R 0 (sin : R → R) := fun _ ↦ rfl

@[globalise differentiable_sin''']
lemma contDiff_sin''' : ContDiff R 0 (sin : R → R) := fun _ ↦ rfl

@[globalise]
lemma ContDiff.add [Add F] {f g : E → F} (_hf : ContDiff R 2 f) (_hg : ContDiff R 2 g) :
  ContDiff R 2 (fun x ↦ f x + g x) := fun _ ↦ rfl

-- TODO: need to manually ask to omit the implicit argument `n`
@[globalise (omit := 7)]
lemma ContDiff.add' [Add F] {f g : E → F} (_hf : ContDiff R n f) (_hg : ContDiff R n g) :
  ContDiff R n (fun x ↦ f x + g x) := fun _ ↦ rfl

@[globalise (omit := 3) differentiable_one]
lemma contDiff_one [One R] : ContDiff R n (fun (_ : R) ↦ (1 : R)) := fun _ ↦ rfl

@[globalise (omit := 3) differentiable_zero]
lemma contDiff_zero [Zero R] : ContDiff R n (fun (_ : R) ↦ (0 : R)) := fun _ ↦ rfl

-- Translating a proof involving other lemmas.
@[globalise bar]
lemma foo [Add R] {f : R → R} (hf : ContDiff R n f) : ContDiff R n (fun x ↦ f x + sin x) :=
  hf.add contDiff_sin

-- Matching lemmas with a different proof.
lemma ContDiff.differentiable {f : R → R} (_hf : ContDiff R n f) (_hn : n ≠ 0) :
    Differentiable R f :=
  fun _ ↦ rfl

def cos : R → R := @id R

lemma contDiff_cos : ContDiff R n (cos : R → R) := fun _ ↦ rfl

lemma differentiable_cos : Differentiable R (cos : R → R) :=
  contDiff_cos.differentiable (n := 1) (by simp)

-- Translating a lemma whose argument to be omitted is a literal is fine,
@[globalise existing differentiable_cos]
lemma contDiff_cos' : ContDiff R 2 (cos : R → R) := fun _ ↦ rfl

-- same as for operations involving only literals.
@[globalise existing differentiable_cos]
lemma contDiff_cos'' : ContDiff R (2 + 1) (cos : R → R) := fun _ ↦ rfl

-- but if it's neither that nor a variable there is a warning.
-- TODO: this should throw a warning
@[globalise differentiable_cos']
lemma contDiff_cos''' : ContDiff R (n + 2) (cos : R → R) := fun _ ↦ rfl

-- NB. In the "recurse into hypotheses" step, the argument to be replaced can involve a variable,
-- e.g. IsManifold I (n + 1) M becoming IsManifold I 1 M.

-- TODO: need to manually specify the `n` argument to be removed!
attribute [globalise existing (omit := 3) differentiable_cos] contDiff_cos

-- TODO: need to manually specify the `n` argument to be removed!
@[globalise (omit := 3) bar']
lemma foo' [Add R] {f : R → R} (hf : ContDiff R n f) : ContDiff R n (fun x ↦ f x + cos x) :=
  hf.add contDiff_cos

-- TODO: why does this not fail when I comment `differentiable_cos`?
/--
info: Test.bar'.{u_1} {R : Type u_1} [Group R] [Add R] {f : R → R} (hf : Differentiable R f) :
  Differentiable R fun x => f x + cos x
-/
#guard_msgs in
#check bar'

-- Translating a theorem with a hypothesis on `n`.
-- TODO: currently, we translate both `n` and the hypothesis
def aux : R → R := @id R

@[globalise differentiable_aux]
lemma contDiff_aux (_hn : n ≠ 0) : ContDiff R n (aux : R → R) := fun _ ↦ rfl

/--
info: Test.differentiable_aux.{u_1} {R : Type u_1} [Group R] {n : ℕ} (_hn : n ≠ 0) : Differentiable R aux
-/
#guard_msgs in
#check differentiable_aux

-- TODO: add test for a typeclass argument involving n, and translating that to 1
-- and implement that feature, most importantly!

end Test
