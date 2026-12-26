import Mathlib.Tactic.Simps.Generalized
import Mathlib.Logic.Equiv.Defs

/-! # Tests for `simps!!` -/

/-! ### A generalized projection that is a projection applied to an argument -/

namespace Toy

structure Pointed (α : Type) where
  e : α ≃ Bool
  extra : Bool

/-- The element of `α` corresponding to `false`. -/
@[simps_proj]
abbrev Pointed.pt {α : Type} (p : Pointed α) : α := p.e.symm false

@[simps!!]
def foo : Pointed Bool where
  e := { toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  extra := true

example : foo.pt = true := foo_pt
example : foo.extra = true := foo_extra
example (a : Bool) : foo.e a = !a := foo_e_apply a

end Toy

/-! ### Generalized projections of parent structures

The pattern of a class `FooStruct` with the data, then generalized projections (notation, say),
then a class `Foo extends FooStruct` with the axioms, stated with them. -/

namespace Parents

class FooStruct (α : Type) where
  e : α ≃ α

/-- A generalized projection of the parent class. -/
@[simps_proj]
def Foo.f {α : Type} [FooStruct α] (x : α) : α := FooStruct.e x

open Foo in
class Foo (α : Type) extends FooStruct α where
  f_f : ∀ x : α, f (f x) = f x

/-- A generalized projection of the class itself. -/
@[simps_proj]
def Foo.g {α : Type} [Foo α] (x : α) : α := FooStruct.e.symm x

-- `e` is a field of the parent: `Foo.f` is a generalized projection of the parent, `Foo.g` one of
-- `Foo` itself
initialize_simps_projections!! Foo (e → f g)

@[simps!!]
instance fooNat : Foo Nat where
  e := Equiv.refl _
  f_f _ := rfl

-- the lemmas about the projections of the parent are about `fooNat.toFooStruct`, which is what
-- instance resolution finds, so they are `simp` lemmas
example (x : Nat) : Foo.f x = x := by simp only [fooNat_f]
example (x : Nat) : Foo.g x = x := by simp only [fooNat_g]
-- `e` is replaced
/-- error: Unknown identifier `fooNat_e_apply` -/
#guard_msgs in
#check fooNat_e_apply

/-- Grandparents, and a diamond: `Bar.toFooStruct` is not a subobject. -/
class Baz (α : Type) extends FooStruct α where
  extra : α

class Bar (α : Type) extends Foo α, Baz α

@[simps!!]
instance barNat : Bar Nat where
  e := Equiv.refl _
  f_f _ := rfl
  extra := 0

example (x : Nat) : Foo.f x = x := by simp only [barNat_f]
example (x : Nat) : Foo.g x = x := by simp only [barNat_g]

/-- Structures, rather than classes. -/
structure Pt (α : Type) where
  pt : α

@[simps_proj]
def Pt.double (p : Pt Nat) : Nat := p.pt + p.pt

structure Pt₂ (α : Type) extends Pt α where
  pt₂ : α

@[simps!!]
def pt₂ : Pt₂ Nat := ⟨⟨1⟩, 2⟩

example : pt₂.toPt.double = 1 + 1 := pt₂_double

end Parents

/-! ### Errors -/

namespace Toy

/-- A function that is not a morphism. -/
def notAMorphism (n : Nat) : Nat := n

/--
error: `simps_proj`: with `comp` or `precomp`, notAMorphism must be a morphism, but its type is
  Nat
-/
#guard_msgs in
attribute [simps_proj comp] notAMorphism

/-- error: `simps_proj`: notAMorphism has no argument m -/
#guard_msgs in
attribute [simps_proj (self := m)] notAMorphism

/-- error: `simps_proj`: notAMorphism has 1 arguments -/
#guard_msgs in
attribute [simps_proj (self := 2)] notAMorphism

/-- error: Pointed.extra is not a generalized projection (registered with `@[simps_proj]`) -/
#guard_msgs in
initialize_simps_projections!! Pointed (e → extra)

/--
error: f is not a projection of the structure Pointed, which Pointed.pt is a generalized projection
of. Its projections are: e, extra
-/
#guard_msgs in
initialize_simps_projections!! Pointed (f → pt)

end Toy
