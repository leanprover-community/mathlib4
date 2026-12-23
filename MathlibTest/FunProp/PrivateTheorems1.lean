module

public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Tactic.FunProp

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Private `fun_prop` theorems

This file tags private theorems of all four kinds with `fun_prop`. They can be used here, and
`MathlibTest.FunProp.PrivateTheorems2` checks that `fun_prop` ignores them in other modules.
-/

@[expose] public section

namespace FunPropPrivate

variable {α β γ : Type}

/-! Lambda theorem -/

@[fun_prop] def Lam (_ : α → β) : Prop := True

@[fun_prop] private theorem lam_id : Lam (fun x : α ↦ x) := trivial

example : Lam (fun n : Nat ↦ n) := by fun_prop

/-! Function theorems -/

@[fun_prop] def Fun (_ : α → β) : Prop := True

@[fun_prop] theorem fun_id : Fun (fun x : α ↦ x) := trivial
@[fun_prop] theorem fun_comp (f : β → γ) (g : α → β) (_ : Fun f) (_ : Fun g) :
    Fun (fun x ↦ f (g x)) := trivial

def foo (n : Nat) : Nat := n
def bar (n : Nat) : Nat := n

@[fun_prop] private theorem fun_foo : Fun foo := trivial

/-- `bar` also has a public theorem, which other modules should be able to use. -/
@[fun_prop] theorem fun_bar_comp (f : α → Nat) (_ : Fun f) : Fun (fun x ↦ bar (f x)) := trivial
@[fun_prop] private theorem fun_bar : Fun bar := trivial

example : Fun (fun n ↦ foo n) := by fun_prop
example : Fun (fun n ↦ bar n) := by fun_prop

/-! Morphism theorem -/

@[fun_prop] def Mor (_ : α → β) : Prop := True

structure Hom (α β : Type) where
  toFun : α → β

instance : FunLike (Hom α β) α β where
  coe := Hom.toFun
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Hom.mk h

@[fun_prop] private theorem mor_coe (f : Hom α β) : Mor (fun x ↦ f x) := trivial

example (f : Hom α β) : Mor (fun x ↦ f x) := by fun_prop

/-! Transition theorem -/

@[fun_prop] def Weak (_ : α → β) : Prop := True
@[fun_prop] def Strong (_ : α → β) : Prop := True

@[fun_prop] private theorem Strong.weak (f : α → β) (_ : Strong f) : Weak f := trivial

example (f : α → β) (hf : Strong f) : Weak f := by fun_prop

end FunPropPrivate
