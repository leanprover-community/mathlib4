import Mathlib.Algebra.Group.FunLike
import Mathlib.Tactic.CasesAll

/-! # Tests for the `cases!` tactic -/

variable {α β : Type*}

opaque Foo {α β} (f : α → β) : Prop
opaque Bar {α β} (f : α → β) : Prop
opaque Baz {α β} (f : α → β) : Prop

variable (α β) in
structure FooHom where
  toFun : α → β
  isFoo : Foo toFun

variable (α β) in
structure BarHom where
  toFun : α → β
  isFoo : Foo toFun

variable (α β) in
structure BazHom where
  toFun : α → β
  isFoo : Foo toFun

variable (α β) in
structure FooBarHom extends FooHom α β, BarHom α β where

variable (α β) in
structure FooBazHom extends FooBarHom α β, BazHom α β where

instance : FunLike (FooBazHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨_⟩⟩⟩
    rcases g with ⟨⟨⟨_⟩⟩⟩
    congr

instance : FunLike (FooHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by cases! f; cases! g; congr

instance : FunLike (FooBarHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by cases! f; cases! g; congr

instance : FunLike (FooBazHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by cases! f; cases! g; congr
