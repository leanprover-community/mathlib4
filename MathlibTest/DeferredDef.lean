import Mathlib.Tactic.DeferredDef

/-! # Tests for `deferred_def` -/

-- the generic elaboration of a body at its definition is expected to fail in places, which
-- leaves tactics that the unused tactic linter flags
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! ### Binders and tactic bodies -/

#guard_msgs in
deferred_def pair {α : Type} [Inhabited α] (x : α) {n : Nat} (_ : Nat) [Nonempty α] :
    α × α := by
  exact (x, default)

/--
info: @pair : {α : Type} →
  [inst : Inhabited α] →
    (x : α) →
      {n : Nat} →
        (x_1 : Nat) →
          [inst_1 : Nonempty α] →
            autoParam (Mathlib.Tactic.DeferredDef.WithArgs ⟨α, inst, x, n, x_1, ⋯, ()⟩ (α × α)) pair._auto_1 → α × α
-/
#guard_msgs in
#check @pair

/--
info: pair 5 0 (5, default) : Nat × Nat
-/
#guard_msgs in
#check pair (n := 3) (5 : Nat) 0

class HasVal (α : Type) where
  val : α

-- instance arguments are local instances in the body
#guard_msgs in
deferred_def getVal (α : Type) [i : HasVal α] : α := HasVal.val

/--
info: getVal Nat HasVal.val : Nat
-/
#guard_msgs in
#check getVal Nat (i := ⟨3⟩)

#guard_msgs in
example : getVal Nat (i := ⟨3⟩) = 3 := rfl

#guard_msgs in
deferred_def noArgs : Nat := by exact 42

#guard_msgs in
example : noArgs = 42 := rfl

/-! ### Term bodies, and type inference -/

#guard_msgs in
deferred_def succ' (n : Nat) := n + 1

/--
info: succ' 3 (3 + 1) : Nat
-/
#guard_msgs in
#check succ' 3

#guard_msgs in
example : succ' 3 = 4 := rfl

#guard_msgs in
deferred_def succ'' (n : Nat) : Nat := succ' n

/--
info: succ'' 3 (succ' 3 (3 + 1)) : Nat
-/
#guard_msgs in
#check succ'' 3

-- unapplied: the body is elaborated generically
/--
info: List.map (fun n => succ' n (n + 1)) [1, 2] : List Nat
-/
#guard_msgs in
#check List.map succ' [1, 2]

set_option pp.mvars false in
/--
error: `deferred_def`: failed to infer the type of the body;
  List (?_ n)
please provide it explicitly
-/
#guard_msgs in
deferred_def noType (n : Nat) := []

/-! ### Match alternatives: the selected alternative sees concrete pattern variables -/

/--
warning: `n` is not a let binding
---
warning: the body of `pred?` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def pred? : Nat → Option Nat
  | 0 => none
  | n + 1 => by guard_hyp n : Nat := 2; exact some n

/--
info: pred? 3 (some 2) : Option Nat
-/
#guard_msgs in
#check pred? 3

/--
info: pred? 0 none : Option Nat
-/
#guard_msgs in
#check pred? 0

-- the match does not reduce on a variable, so it is elaborated generically
/--
error: `n` is not a let binding
-/
#guard_msgs in
example (m : Nat) : Option Nat := pred? m

/--
warning: `n` is not a let binding
---
warning: `n` is not a let binding
---
warning: the body of `both` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def both : Nat → Bool → Nat
  | 0, _ => 0
  | n + 1, true | n + 1, false => by guard_hyp n : Nat := 4; exact n

/--
info: both 5 true 4 : Nat
-/
#guard_msgs in
#check both 5 true

/--
warning: `a` is not a let binding
---
warning: the body of `head!` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def head! : List Nat → Nat
  | [] => 0
  | a :: _ => by guard_hyp a : Nat := 7; exact a

/--
info: head! [7, 8] 7 : Nat
-/
#guard_msgs in
#check head! [7, 8]

-- without a type
#guard_msgs in
deferred_def pred' | 0 => 0 | n + 1 => n

/--
info: pred' 4 3 : Nat
-/
#guard_msgs in
#check pred' 4

/-! ### Structure instances -/

/--
warning: `n` is not a let binding
---
warning: the body of `twice` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def twice (n : Nat) : Nat × Nat where
  fst := n
  snd := by guard_hyp n : Nat := 7; exact n

/--
info: twice 7 (7, 7) : Nat × Nat
-/
#guard_msgs in
#check twice 7

/-! ### Section variables used by the body are passed to it -/

section
variable {α : Type} [Inhabited α] (k : Nat)

#guard_msgs in
deferred_def usesSection (x : α) : α × Nat := by
  exact (default, k)

/--
info: @usesSection : {α : Type} →
  [inst : Inhabited α] →
    (k : Nat) →
      (x : α) →
        autoParam (Mathlib.Tactic.DeferredDef.WithArgs ⟨α, inst, k, x, ()⟩ (α × Nat)) usesSection._auto_1 → α × Nat
-/
#guard_msgs in
#check @usesSection

/--
info: usesSection 4 3 (default, 4) : Nat × Nat
-/
#guard_msgs in
#check usesSection 4 (3 : Nat)
end

/-! ### Names in the body are resolved at the definition, and locals at call sites are not
captured -/

namespace Foo.Bar
def helper (n : Nat) : Nat := n * 2

#guard_msgs in
deferred_def usesHelper (n : Nat) : Nat := by exact helper n
end Foo.Bar

/--
info: Foo.Bar.usesHelper 3 (Foo.Bar.helper 3) : Nat
-/
#guard_msgs in
#check Foo.Bar.usesHelper 3

/--
info: fun helper => Foo.Bar.usesHelper helper (Foo.Bar.helper helper) : Nat → Nat
-/
#guard_msgs in
#check fun (helper : Nat) => Foo.Bar.usesHelper helper

/-! ### Recursion is an error -/

/--
error: `rec1` refers to itself, but a `deferred_def` cannot be recursive. Consider defining the recursive part as an ordinary `def`, and calling it from the body.
-/
#guard_msgs in
deferred_def rec1 : Nat → Nat
  | 0 => 0
  | k + 1 => rec1 k + 1

/--
warning: Unknown identifier `mutB`
---
warning: the body of `mutA` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def mutA (n : Nat) : Nat := mutB n

/--
warning: Unknown identifier `mutB`
---
warning: the body of `mutB` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def mutB (n : Nat) : Nat := mutA n

/--
error: the body of the `deferred_def` `mutA` refers back to `mutA`, possibly through other `deferred_def`s, but a `deferred_def` cannot be recursive
---
info: mutA 3 (mutB 3 (mutA 3 sorry)) : Nat
-/
#guard_msgs in
#check mutA 3

/-! ### Unsupported features -/

/--
error: `deferred_def` does not support termination hints, since it cannot be recursive
-/
#guard_msgs in
deferred_def withTerminationBy (n : Nat) : Nat := n
termination_by n

/--
error: `deferred_def` does not support `where` clauses
-/
#guard_msgs in
deferred_def withWhere (n : Nat) : Nat := aux n
where aux (n : Nat) := n

/-! ### Turning the generic check off -/

#guard_msgs in
deferred_def (check := false) unchecked (n : Nat) : Nat := by guard_hyp n : Nat := 7; exact n

/--
info: unchecked 7 7 : Nat
-/
#guard_msgs in
#check unchecked 7

#guard_msgs in
deferred_def -check unchecked' (n : Nat) : Nat := by guard_hyp n : Nat := 7; exact n

/--
error: `deferred_def (check := false)` requires the type to be given
-/
#guard_msgs in
deferred_def (check := false) uncheckedNoType (n : Nat) := n

-- with `warningAsError`, as in Mathlib's CI, failing generic checks are reported as infos
set_option warningAsError true in
/--
info: `n` is not a let binding
---
info: the body of `checkedCI` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def checkedCI (n : Nat) : Nat := by guard_hyp n : Nat := 7; exact n

/-! ### Instances: a `deferred_def` called from an instance with a fixed type -/

class Enum (α : Type) where
  elems : List Nat

/--
warning: `n` is not a let binding
---
warning: the body of `enumUpTo` has errors (shown above) when elaborated with generic arguments. This is allowed, since the body of a `deferred_def` may only make sense for concrete arguments, but it will break CI: either fix these errors, or turn the check off with `deferred_def (check := false)`.
-/
#guard_msgs in
deferred_def enumUpTo (n : Nat) : List Nat := by
  guard_hyp n : Nat := 3
  exact List.range n

#guard_msgs in
instance : Enum Unit := ⟨enumUpTo 3⟩

#guard_msgs in
example : Enum.elems Unit = [0, 1, 2] := rfl
