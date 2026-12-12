module
import Mathlib.Tactic.Linter.EllipsisFewHoles

set_option linter.style.ellipsisFewHoles true
set_option linter.unusedVariables false

/-! Tests for `ellipsisFewHoles`: warn when `..` stands for 0 or 1 `_` placeholders. -/

private def two (a b : Nat) : Nat := a + b
private def five (a b c d e : Nat) : Nat := a + b + c + d + e

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check id ..

/--
warning: `..` fills in 0 `_` placeholders. Remove `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check id 1 ..

-- Two holes: silent.
#guard_msgs(warning, drop info) in
#check two ..

-- Five holes: silent. `ellipsisPlaceholders` owns the long-run direction.
#guard_msgs(warning, drop info) in
#check five ..

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check five 1 2 3 4 ..

/--
warning: `..` fills in 0 `_` placeholders. Remove `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check five 1 2 3 4 5 ..

-- `@` makes the implicit argument a hole, so `@id ..` is two holes.
#guard_msgs(warning, drop info) in
#check @id ..

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check @id Nat ..

/--
warning: `..` fills in 0 `_` placeholders. Remove `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check @id Nat 1 ..

-- Named arguments still leave one explicit hole.
/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check two (b := 1) ..

-- No ellipsis.
#guard_msgs(warning, drop info) in
#check id _

def withDefault (a : Nat := 0) : Nat := a

/--
warning: `..` fills in 0 `_` placeholders. Remove `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check withDefault ..

def reqDef (a : Nat) (b : Nat := 0) : Nat := a + b

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check reqDef ..

/--
warning: `..` fills in 0 `_` placeholders. Remove `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check reqDef 1 ..

def implicitTwo {α : Type} (a b : α) : α := a

-- Both explicit arguments are holes.
#guard_msgs(warning, drop info) in
#check implicitTwo ..

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check implicitTwo (α := Nat) 1 ..

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check (fun (x : Nat) => x) ..

-- Two explicit binders: silent.
#guard_msgs(warning, drop info) in
#check (fun (x y : Nat) => x + y) ..

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check (Nat.add 1) ..

def n : Nat := 0

/--
warning: `..` fills in 1 `_` placeholder. Replace `..` with `_`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check n.add ..

/--
warning: `..` fills in 0 `_` placeholders. Remove `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
#check n.add 1 ..

-- Patterns are ignored; the right-hand side is not.
/--
warning: `..` fills in 0 `_` placeholders. Remove `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisFewHoles false`
-/
#guard_msgs(warning, drop info) in
example (k : Nat) : Nat :=
  match k with
  | Nat.succ .. => 0
  | 0 => id 0 ..

-- Option off.
#guard_msgs(warning, drop info) in
set_option linter.style.ellipsisFewHoles false in
#check id ..
