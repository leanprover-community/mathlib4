module

public import Mathlib.Topology.Order

open TopologicalSpace

-- `X` and `Y` have `TopologicalSpace` instances, `Z` does not.
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f : Z → X) (g : X → Y) (h : Y → Z) (s : Set X) (u : Set Z)

section

-- Delab should not trigger when `Topology` scope is not open

section applied

/-- info: [IsOpen s, IsClosed s, Continuous g, Continuous g] : List Prop -/
#guard_msgs(info) in
#check [@IsOpen _ ⊥ s, @IsClosed _ ⊥ s, @Continuous _ _ ⊥ _ g, @Continuous _ _ _ ⊤ g]

/-- info: closure s : Set X -/
#guard_msgs(info) in
#check @closure _ ⊥ s

end applied

section unapplied

/-- info: [IsOpen, IsClosed] : List (Set X → Prop) -/
#guard_msgs(info) in
#check [@IsOpen X ⊥, @IsClosed X ⊥]

/-- info: closure : Set X → Set X -/
#guard_msgs(info) in
#check @closure X ⊥

/-- info: [Continuous, Continuous] : List ((X → Y) → Prop) -/
#guard_msgs(info) in
#check [@Continuous X Y ⊥ _, @Continuous X Y _ ⊤]

end unapplied
end

open scoped Topology
section unary

section applied

-- For unary ops, we check that `⊥`, `⊤`, and `induced f inferInstance` (`Z` has no
-- `TopologicalSpace` instance) trigger the delab and the instance from the local context does not.

/-- info: [IsOpen[⊥] s, IsOpen[⊤] s, IsOpen[induced f inferInstance] u, IsOpen s] : List Prop -/
#guard_msgs(info) in
#check [IsOpen[⊥] s, IsOpen[⊤] s, IsOpen[induced f inferInstance] u, IsOpen s]

/-- info:
[IsClosed[⊥] s, IsClosed[⊤] s, IsClosed[induced f inferInstance] u, IsClosed s] : List Prop -/
#guard_msgs(info) in
#check [IsClosed[⊥] s, IsClosed[⊤] s, IsClosed[induced f inferInstance] u, IsClosed s]

/-- info: [closure[⊥] s, closure[⊤] s, closure s] : List (Set X) -/
#guard_msgs(info) in
#check [closure[⊥] s, closure[⊤] s, closure s]

/-- info: closure[induced f inferInstance] u : Set Z -/
#guard_msgs(info) in
#check closure[induced f inferInstance] u

end applied

section unapplied

-- Same as above, except with unapplied operators.

/-- info: [IsOpen[⊥], IsOpen[⊤], IsOpen] : List (Set X → Prop) -/
#guard_msgs(info) in
#check [IsOpen[⊥], IsOpen[⊤], (IsOpen : Set X → Prop)]

/-- info: IsOpen[induced f inferInstance] : Set Z → Prop -/
#guard_msgs(info) in
#check IsOpen[induced f inferInstance]

/-- info: [IsClosed[⊥], IsClosed[⊤], IsClosed] : List (Set X → Prop) -/
#guard_msgs(info) in
#check [IsClosed[⊥], IsClosed[⊤], (IsClosed : Set X → Prop)]

/-- info: IsClosed[induced f inferInstance] : Set Z → Prop -/
#guard_msgs(info) in
#check IsClosed[induced f inferInstance]

/-- info: [closure[⊥], closure[⊤], closure] : List (Set X → Set X) -/
#guard_msgs(info) in
#check [closure[⊥], closure[⊤], (closure : Set X → Set X)]

/-- info: closure[induced f inferInstance] : Set Z → Set Z -/
#guard_msgs(info) in
#check closure[induced f inferInstance]

end unapplied
end unary

section binary

section applied

-- For binary ops, we check each argument separately: that is,
-- `⊥`, `⊤`, `induced f inferInstance` and `coinduced h inferInstance` (no instance on `Z`)
-- in either or both slots do trigger the delab and the instances from the local context do not.

/-- info: [Continuous[⊥, _] g, Continuous[⊤, _] g] : List Prop -/
#guard_msgs(info) in
#check [Continuous[⊥, inferInstance] g, Continuous[⊤, inferInstance] g]

/-- info: Continuous[induced f inferInstance, _] (g ∘ f) : Prop -/
#guard_msgs(info) in
#check Continuous[induced f inferInstance, inferInstance] (g ∘ f)

/-- info: [Continuous[_, ⊥] g, Continuous[_, ⊤] g] : List Prop -/
#guard_msgs(info) in
#check [Continuous[inferInstance, ⊥] g, Continuous[inferInstance, ⊤] g]

/-- info: Continuous[_, coinduced h inferInstance] h : Prop -/
#guard_msgs(info) in
#check Continuous[inferInstance, coinduced h inferInstance] h

/-- info: [Continuous[⊥, ⊤] g, Continuous g] : List Prop -/
#guard_msgs(info) in
#check [Continuous[⊥, ⊤] g, Continuous g]

end applied

section unapplied

-- Same as above, except for unapplied operators.

/-- info: [Continuous[⊥, _], Continuous[⊤, _]] : List ((X → Y) → Prop) -/
#guard_msgs(info) in
#check [Continuous[(⊥ : TopologicalSpace X), (inferInstance : TopologicalSpace Y)],
  Continuous[(⊤ : TopologicalSpace X), (inferInstance : TopologicalSpace Y)]]

/-- info: Continuous[induced f inferInstance, _] : (Z → X) → Prop -/
#guard_msgs(info) in
#check Continuous[induced f inferInstance, (inferInstance : TopologicalSpace X)]

/-- info: [Continuous[_, ⊥], Continuous[_, ⊤]] : List ((X → Y) → Prop) -/
#guard_msgs(info) in
#check [Continuous[(inferInstance : TopologicalSpace X), (⊥ : TopologicalSpace Y)],
  Continuous[(inferInstance : TopologicalSpace X), (⊤ : TopologicalSpace Y)]]

/-- info: Continuous[_, coinduced h inferInstance] : (Y → Z) → Prop -/
#guard_msgs(info) in
#check Continuous[(inferInstance : TopologicalSpace Y), coinduced h inferInstance]

/-- info: [Continuous[⊥, ⊤], Continuous] : List ((X → Y) → Prop) -/
#guard_msgs(info) in
#check [Continuous[⊥, ⊤], (Continuous : (X → Y) → Prop)]

end unapplied
end binary

section goals

-- Messages and plain-text goals are pretty-printed without the local instances of the goal;
-- the delaborators should recover them from the local context.

set_option linter.unusedVariables false

/--
error: Hypothesis `hs` has type
  IsOpen s
but was expected to have type
  IsClosed s
-/
#guard_msgs in
example (hs : IsOpen s) : True := by
  guard_hyp hs : IsClosed s

/--
trace: X : Type u_1
Y : Type u_2
Z : Type u_3
inst✝¹ : TopologicalSpace X
inst✝ : TopologicalSpace Y
f : Z → X
g : X → Y
h : Y → Z
s : Set X
u : Set Z
hs : IsOpen s
hs' : IsClosed[⊥] s
hc : closure s = s
hg : Continuous g
hg' : Continuous[_, ⊤] g
⊢ True
-/
#guard_msgs in
example (hs : IsOpen s) (hs' : IsClosed[⊥] s) (hc : closure s = s) (hg : Continuous g)
    (hg' : Continuous[inferInstance, ⊤] g) : True := by
  trace_state
  trivial

end goals
