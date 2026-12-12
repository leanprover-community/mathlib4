/-
Copyright (c) 2026 Robin Carlier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Carlier
-/
module

public import Mathlib.Tactic.NonemptyAttr

/-! Tests for the behavior of the `nonempty` attribute. -/

@[expose] public section

def Foo := Unit

/--
error: failed to synthesize
  Nonempty Foo
-/
#guard_msgs (substring := true) in #synth Nonempty Foo

@[nonempty] def F : Foo := .unit

example : Nonempty Foo := inferInstance

/-! Testing that repeated applications do not clash. -/

#guard_msgs in @[nonempty] def G : Foo := .unit

/-! Testing `-inst`, numeric/named priorities, manual names, and arbitrary option ordering. -/

def Bar := Unit

#guard_msgs in @[nonempty -inst] def H : Bar := .unit

/--
error: failed to synthesize
  Nonempty Bar
-/
#guard_msgs (substring := true) in #synth Nonempty Bar

#guard_msgs in @[nonempty (priority := 100) -inst] def K : Bar := .unit

#guard_msgs in @[nonempty (priority := mid) -inst] def U : Bar := .unit

#guard_msgs in @[nonempty (priority := mid) (name := hello) -inst] def V : Bar := .unit

/-- info: hello : Nonempty Bar -/
#guard_msgs in #check hello

#guard_msgs in @[nonempty (name := helloReordered) -inst (priority := low)] def W : Bar := .unit

/-- info: helloReordered : Nonempty Bar -/
#guard_msgs in #check helloReordered

#guard_msgs in @[nonempty -inst (name := helloReordered2) (priority := 50)] def W' : Bar := .unit

/-- info: helloReordered2 : Nonempty Bar -/
#guard_msgs in #check helloReordered2

/-! Testing polymorphic / parameterized declarations. -/

structure Box (α : Type*) where
  val : α

/--
error: failed to synthesize instance of type class
  Nonempty (Box α)
-/
#guard_msgs (substring := true) in
example {α : Type*} [Inhabited α] : Nonempty (Box α) := inferInstance

@[nonempty] def Box.ofInhabited {α : Type*} [Inhabited α] : Box α :=
  ⟨default⟩

example {α : Type*} [Inhabited α] : Nonempty (Box α) := inferInstance

/-! Check that `scoped nonempty` adds a namespaced scoped instance without root collisions. -/
section «scoped»

def Boz := Unit
def Qux := Unit

namespace Boz

/--
error: failed to synthesize
  Nonempty Boz
-/
#guard_msgs (substring := true) in #synth Nonempty Boz

@[scoped nonempty] def foo : Boz := .unit

example : Nonempty Boz := inferInstance

@[scoped nonempty (name := customBoz)] def foo' : Boz := .unit

/-- info: Boz.customBoz : Nonempty Boz -/
#guard_msgs in #check Boz.customBoz

end Boz

namespace Qux

@[scoped nonempty] def foo : Qux := .unit

example : Nonempty Qux := inferInstance

end Qux

/--
error: failed to synthesize
  Nonempty Boz
-/
#guard_msgs (substring := true) in #synth Nonempty Boz

example : Nonempty Boz := by open scoped Boz in exact inferInstance

end «scoped»

/-! Check that `local nonempty` adds a local instance. -/
section «local»

def Loc := Unit

section inner

@[local nonempty] def locDef : Loc := .unit

example : Nonempty Loc := inferInstance

end inner

/--
error: failed to synthesize
  Nonempty Loc
-/
#guard_msgs (substring := true) in #synth Nonempty Loc

end «local»

end

/-! Check interaction of `nonempty` with private/public. -/

section

@[expose] public def Faa := Unit

@[nonempty] def faaAux : Faa := .unit

-- Should be private:
/--
info: private theorem instNonemptyFaa : Nonempty Faa :=
Nonempty.intro faaAux
-/
#guard_msgs in
#print instNonemptyFaa

@[nonempty (name := bar)] def faaAux' : Faa := .unit

/--
info: private theorem bar : Nonempty Faa :=
Nonempty.intro faaAux'
-/
#guard_msgs in #print bar

end
