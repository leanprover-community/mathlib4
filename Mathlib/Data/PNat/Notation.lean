/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Simon Hudon, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Order.Nonneg.Defs
public import Mathlib.Data.Nat.Notation

/-! # Definition and notation for positive natural numbers -/

@[expose] public section

/-- `ℕ+` is the type of positive natural numbers. It is defined as `Pos ℕ`,
  and the VM representation of `ℕ+` is the same as `ℕ` because the proof
  is not stored. -/
abbrev PNat := Pos ℕ

@[inherit_doc]
notation "ℕ+" => PNat

instance : Repr ℕ+ :=
  ⟨fun n n' => reprPrec n.val n'⟩
