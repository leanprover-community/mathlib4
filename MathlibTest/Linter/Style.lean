module

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Order.SetNotation
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Contrapose
-- This import line is longer than a 100 characters, and used to trigger the longLine linter.
import all MathlibTest.AModuleWithAVeryLongModuleNameToTestTheLineLengthLinterXXXXXXXXXXXXXXXXXXXXXXXX

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Tests for all the style syntax linters
-/

/-! Tests for the `setOption` linter -/
section setOption
set_option linter.style.setOption true
-- These tests intentionally include `set_option ... in section`.
set_option linter.style.inSection false

-- All types of options are supported: Boolean, numeric and string-valued.
-- On the top level, i.e. as commands.

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option pp.all'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option pp.all true

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option profiler'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option profiler false

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option pp.all'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option pp.all false

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option profiler.threshold'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option profiler.threshold 50

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option trace.profiler.output'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option trace.profiler.output "foo"

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option debug.moduleNameAtTimeout'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option debug.moduleNameAtTimeout false

-- The lint does not fire on arbitrary options.
set_option autoImplicit false

-- We also cover set_option tactics.

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option pp.all'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
lemma tactic : True := by
  set_option pp.all true in
  trivial

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option pp.raw.maxDepth'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
lemma tactic2 : True := by
  set_option pp.raw.maxDepth 32 in
  trivial

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option pp.all'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
lemma tactic3 : True := by
  set_option pp.all false in
  trivial

/--
warning: Setting options starting with 'debug', 'pp', 'profiler', 'trace' is only intended
for development and not for final code. If you intend to submit this contribution to the
Mathlib project, please remove 'set_option trace.profiler.output'.

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
lemma tactic4 : True := by
  set_option trace.profiler.output "foo" in
  trivial

-- This option is not affected, hence does not throw an error.
set_option autoImplicit true in
lemma foo' : True := trivial

-- TODO: add terms for the term form

/--
warning: Unscoped option maxHeartbeats is not allowed:
Please scope this to individual declarations, as in
```
set_option maxHeartbeats in
-- comment explaining why this is necessary
example : ... := ...
```

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option maxHeartbeats 20

#guard_msgs in
set_option maxHeartbeats 20 in
section
end

/--
warning: Unscoped option synthInstance.maxHeartbeats is not allowed:
Please scope this to individual declarations, as in
```
set_option synthInstance.maxHeartbeats in
-- comment explaining why this is necessary
example : ... := ...
```

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option synthInstance.maxHeartbeats 20

#guard_msgs in
set_option synthInstance.maxHeartbeats 20 in
section
end

/--
warning: Unscoped option linter.flexible is not allowed:
Please scope this to individual declarations, as in
```
set_option linter.flexible in
-- comment explaining why this is necessary
example : ... := ...
```

Note: This linter can be disabled with `set_option linter.style.setOption false`
-/
#guard_msgs in
set_option linter.flexible false

end setOption

section cdotLinter
set_option linter.style.cdot true

-- After https://github.com/leanprover/lean4/pull/12263,
-- we need to add `instance_reducible` before we can add `instance` to `Int.add` in the tests below.
set_option allowUnsafeReducibility true in
attribute [instance_reducible] Int.add

/--
warning: Please, use `·` (typed as `\.`) instead of `.` as `cdot`.

Note: This linter can be disabled with `set_option linter.style.cdot false`
---
warning: Please, use `·` (typed as `\.`) instead of `.` as `cdot`.

Note: This linter can be disabled with `set_option linter.style.cdot false`
---
warning: Please, use `·` (typed as `\.`) instead of `.` as `cdot`.

Note: This linter can be disabled with `set_option linter.style.cdot false`
-/
#guard_msgs in
instance : Inhabited Nat where
  default := by
    . have := 0
      · have : Nat → Nat → Nat := (· + .)
        . exact 0

/--
warning: Please, use `·` (typed as `\.`) instead of `.` as `cdot`.

Note: This linter can be disabled with `set_option linter.style.cdot false`
-/
#guard_msgs in
example : Add Nat where add := (. + ·)

/--
warning: Please, use `·` (typed as `\.`) instead of `.` as `cdot`.

Note: This linter can be disabled with `set_option linter.style.cdot false`
-/
#guard_msgs in
example : Add Nat where add := (. + ·)

/--
warning: This central dot `·` is isolated; please merge it with the next line.

Note: This linter can be disabled with `set_option linter.style.cdot false`
---
warning: This central dot `·` is isolated; please merge it with the next line.

Note: This linter can be disabled with `set_option linter.style.cdot false`
---
warning: Please, use `·` (typed as `\.`) instead of `.` as `cdot`.

Note: This linter can be disabled with `set_option linter.style.cdot false`
-/
#guard_msgs in
example : Nat := by
  have : Nat := by
    ·
      -- some empty have
      have := 0
      ·

        -- another
        have := 1
        . exact 2
  exact 0

#guard_msgs in
example : True := by
  have : Nat := by
    -- This is how code should look: no error.
    · -- comment
      exact 37
  trivial

end cdotLinter
set_option linter.style.dollarSyntax true

/--
warning: Please use `<|` instead of `$` for the pipe operator.

Note: This linter can be disabled with `set_option linter.style.dollarSyntax false`
---
warning: Please use `<|` instead of `$` for the pipe operator.

Note: This linter can be disabled with `set_option linter.style.dollarSyntax false`
-/
#guard_msgs in
@[reducible]
def test (f g : Nat → Nat) : Inhabited Nat where
  default := by
    have := 0
    have : Nat := f $ g $ 0
    exact 0

section lambdaSyntaxLinter

set_option linter.style.lambdaSyntax true

/--
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
-/
#guard_msgs in
example : ℕ → ℕ := λ _ ↦ 0

/--
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
-/
#guard_msgs in
def foo : Bool := by
  let _f : ℕ → ℕ := λ _ ↦ 0
  exact true

example : ℕ → ℕ := fun n ↦ n - 1

/--
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
-/
#guard_msgs in
example : ℕ → ℕ := by exact λ n ↦ 3 * n + 1

/--
warning: declaration uses `sorry`
---
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
---
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
---
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
-/
#guard_msgs in
example : ℕ → ℕ → ℕ → ℕ := by
  have (n : ℕ) : True := trivial
  have : (Set.univ : Set ℕ) = ⋃ (i : ℕ), (Set.iUnion λ j ↦ ({0, j} : Set ℕ)) := sorry
  have : ∃ m : ℕ, ⋃ i : ℕ, (Set.univ : Set ℕ) = ∅ := sorry
  exact λ _a ↦ fun _b ↦ λ _c ↦ 0

/--
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
---
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
---
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
-/
#guard_msgs in
example : True := by
  have : 0 = 0 ∧ 0 = 0 ∧ 1 + 3 = 4 := by
    refine ⟨by trivial, by
      let _f := λ n : ℕ ↦ 0;
      have : ℕ := by
        have := λ k : ℕ ↦ -5
        exact 0
      refine ⟨by trivial, have := λ k : ℕ ↦ -5; by simp⟩
      ⟩
  trivial

-- Code such as the following would require walking the infotree instead:
-- the inner set_option is ignore (in either direction).
-- As this seems unlikely to occur by accident and its use is dubious, we don't worry about this.
/--
warning: Please use `fun` and not `λ` to define anonymous functions.
The `λ` syntax is deprecated in mathlib4.

Note: This linter can be disabled with `set_option linter.style.lambdaSyntax false`
-/
#guard_msgs in
example : ℕ → ℕ := λ _ ↦ 0

set_option linter.style.lambdaSyntax false
#guard_msgs in
example : ℕ → ℕ := λ _ ↦ 0

end lambdaSyntaxLinter

set_option linter.style.longLine true
/--
warning: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
-/
#guard_msgs in
/-!                                                                                                -/

set_option linter.style.longLine.maxLineLength 80 in
/--
warning: This line exceeds the 80 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
-/
#guard_msgs in
/-!                                                                                 -/

#guard_msgs in
-- Lines with more than 100 characters containing URLs are allowed.
/-!  http                                                                                          -/

set_option linter.style.longLine true
-- The *argument* of `#guard_msgs` is *not* exempt from the linter.
/--
warning: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
-/
#guard_msgs in                                                                            #guard true

-- However, the *doc-string* of #guard_msgs is exempt from the linter:
-- these are automatically generated, hence linting them is not helpful.
/--
info: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
-/
#guard_msgs in
#eval List.range 27

-- TODO: this used to error about the 100 character limit (mentioning string gaps),
-- restore this test!
/-- info: "                              \"                " : String -/
#guard_msgs in
#check "                              \"                \
                                                                  "

/-! Tests for the `nameCheck` linter -/
section

open Mathlib.Linter.Style.nameCheck

/- Unit tests for the `defsWithUnderscore` linter. -/
#guard isBadNameWithUnderscore `Foo == false
#guard isBadNameWithUnderscore `fooBarBaz == false
#guard isBadNameWithUnderscore `foo_bar == true
#guard isBadNameWithUnderscore `_fooFoo == true
#guard isBadNameWithUnderscore `Foo._bar == true
-- A namespace `Mathlib` in the middle does not silence the linter: we only test for a *prefix*
-- `Mathlib`, `Parser` or `Mathlib.Tactic`.
#guard isBadNameWithUnderscore `Nat.Mathlib.foo_bar == true
#guard isBadNameWithUnderscore `Parser.foo_bar == false
#guard isBadNameWithUnderscore `Parser.Attr.coassoc_simps == false
#guard isBadNameWithUnderscore `Mathlib.Tactic.foo_bar == false
#guard isBadNameWithUnderscore `AlgebraicGeometry.Scheme.IdealSheafData.Simps.coe_support == false

#guard isBadNameWithUnderscore `Mathlib.Mat._Foo == true
#guard isBadNameWithUnderscore `Mathlib.foo_ == false
#guard isBadNameWithUnderscore `«termXYZ» == false
#guard isBadNameWithUnderscore `ExteriorAlgebra.«term⋀[_]^_» == false
#guard isBadNameWithUnderscore `Nat.term_! == false
#guard isBadNameWithUnderscore `Nat.foo_bar2 == true
#guard isBadNameWithUnderscore `Nat.fooBar_2 == false
#guard isBadNameWithUnderscore `Nat.foo_bar_2 == false
-- Instance names generated by `mkInstanceNameOfType` carry the `_mathlib` project suffix,
-- and the auxiliary definitions below them keep it in a non-final component.
#guard isBadNameWithUnderscore `Mathlib.instToExprULiftOfToLevel_mathlib == false
#guard isBadNameWithUnderscore `Mathlib.instToExprULiftOfToLevel_mathlib.toExpr == false
#guard isBadNameWithUnderscore `LibraryNote.coercion_into_rings == false

end

/-! Tests for the `nameComponents` linter -/
section nameComponents

-- We do not check that e.g. nsmul corresponds to actual scalar multiplication at the moment.
public lemma foo_nsmul : 1 + 2 = 3 := rfl

-- This should error about zsmul only.
public lemma foo_nsmul_zsmul : 1 + 2 = 3 := rfl

public lemma bar_nsmul : True = (True = True) := by simp

-- This emits two errors.
public lemma bar_nsmul_zsmul : True = (False = False) := by simp

public lemma bar_zsmul : True := trivial

public lemma baz_zsmul : (2 : ℤ) + 2 = 4 := rfl

public lemma baz_zsmul_npow : (2 : ℤ) + 2 = 4 := rfl

public lemma foo_npow : True := trivial
public lemma bar_npow : (1 : ℤ) + 2 = 3 := rfl

public lemma foo_zpow : True := trivial
public lemma bar_zpow : (2 : ℕ) + 1 = 3 := by simp

@[deprecated bar_zsmul (since := "2026-12-02")]
public lemma bar_zsmul_two' : True := trivial

/--
error: -- Found 9 errors in 20 declarations (plus 0 automatically generated ones) in the current file with 15 linters

/- The `nameComponents` linter reports:
FOUND lemmas with misleading name components.
This linter can be disabled with `@[nolint nameComponents]`. -/
#check foo_nsmul_zsmul /- The lemma `foo_nsmul_zsmul`contains `zsmul` in its name, but does not involve the type `Int`. -/
#check bar_nsmul /- The lemma `bar_nsmul`contains `nsmul` in its name, but does not involve the type `Nat`. -/
#check bar_nsmul_zsmul /- The lemma `bar_nsmul_zsmul`contains `nsmul` in its name, but does not involve the type `Nat` and contains `zsmul` in its name, but does not involve the type `Int`. -/
#check bar_zsmul /- The lemma `bar_zsmul`contains `zsmul` in its name, but does not involve the type `Int`. -/
#check baz_zsmul_npow /- The lemma `baz_zsmul_npow`contains `npow` in its name, but does not involve the type `Nat`. -/
#check foo_npow /- The lemma `foo_npow`contains `npow` in its name, but does not involve the type `Nat`. -/
#check bar_npow /- The lemma `bar_npow`contains `npow` in its name, but does not involve the type `Nat`. -/
#check foo_zpow /- The lemma `foo_zpow`contains `zpow` in its name, but does not involve the type `Int`. -/
#check bar_zpow /- The lemma `bar_zpow`contains `zpow` in its name, but does not involve the type `Int`. -/
-/
#guard_msgs in
#lint

end nameComponents

/- Tests for the `openClassical` linter -/
section openClassical

set_option linter.style.openClassical true

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements
which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open Classical

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements
which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open Nat Classical Nat

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements
which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open Classical hiding choose

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements
which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open Classical hiding choose axiomOfChoice

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements
which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open Classical renaming choose -> foo, byCases -> bar

-- Only opening specific items.
/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements
which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open Classical (choose)

-- `open scoped Classical` is also linted

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements
which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open scoped Classical

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
---
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open scoped Int Classical Nat Classical

-- `open ... in` is *not* linted.
#guard_msgs in
open Classical (choose) in
def bar : Nat := 1

#guard_msgs in
open scoped Classical in
def baz : Nat := 1

-- After one `open Classical` statement, the linter does not fire on subsequent declarations.

/--
warning: please avoid 'open (scoped) Classical' statements: this can hide theorem statements which would be better stated with explicit decidability statements.
Instead, use `open Classical in` for definitions or instances, the `classical` tactic for proofs.
For theorem statements, either add missing decidability assumptions or use `open Classical in`.

Note: This linter can be disabled with `set_option linter.style.openClassical false`
-/
#guard_msgs in
open Classical

#guard_msgs in
def aux : Nat := 1

#guard_msgs in
def aux' : Nat := 1

end openClassical

/- Tests for the `show` linter -/
section showLinter

set_option linter.style.show true

-- The linter doesn't complain if the goal stays the same

#guard_msgs in
example : 1 + 2 = 3 := by
  show 1 + 2 = 3
  rfl

-- Binder names are ignored

#guard_msgs in
example : ∀ a : Nat, a = a := by
  show ∀ b : Nat, b = b
  intro
  rfl

-- Goal changes are linted

/--
warning: The `show` tactic should only be used to indicate intermediate goal states for readability.
However, this tactic invocation changed the goal. Please use `change` instead for these purposes.

Note: This linter can be disabled with `set_option linter.style.show false`
-/
#guard_msgs in
example : (fun a => a) 1 = 1 := by
  show 1 = 1
  rfl

-- Assigning meta-variables in the goal is also linted

/--
warning: The `show` tactic should only be used to indicate intermediate goal states for readability.
However, this tactic invocation changed the goal. Please use `change` instead for these purposes.

Note: This linter can be disabled with `set_option linter.style.show false`
-/
#guard_msgs in
example := by
  show 1 = 1
  rfl

end showLinter
