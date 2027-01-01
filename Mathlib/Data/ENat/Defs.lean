/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Simon Hudon, Yury Kudryashov
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.TypeTags

import Mathlib.Tactic.Basify.Attr

/-! # Definition and notation for extended natural numbers -/

@[expose] public section

/-- Extended natural numbers `ℕ∞ = WithTop ℕ`. -/
def ENat : Type := WithTop ℕ deriving Top, Inhabited, Repr

@[inherit_doc] notation "ℕ∞" => ENat

namespace ENat

instance instNatCast : NatCast ℕ∞ := ⟨WithTop.some⟩

/-- Successor of a `ℕ∞`, as a `ℕ` (`∞` is sent to `0`). -/
def natSucc : ℕ∞ → ℕ := WithTop.recTopCoe 0 Nat.succ

/-- Predecessor of a `ℕ`, as a `ℕ∞` (`0` is sent to `∞`). -/
def _root_.Nat.predENat : ℕ → ℕ∞
| 0 => ⊤
| n + 1 => n

@[simp]
theorem natSucc_natCast (n : ℕ) : natSucc n = n + 1 :=
  rfl

@[simp]
theorem natSucc_top : natSucc ⊤ = 0 :=
  rfl

@[simp]
theorem _root_.Nat.predENat_zero : (0).predENat = ⊤ :=
  rfl

@[simp]
theorem _root_.Nat.predENat_succ (n : ℕ) : (n + 1).predENat = n :=
  rfl

@[simp]
theorem predENat_natSucc (n : ℕ∞) : n.natSucc.predENat = n :=
  WithTop.recTopCoe (by rfl) (fun _ ↦ by rfl) n

@[simp]
theorem _root_.Nat.natSucc_predENat (n : ℕ) : n.predENat.natSucc = n :=
  Nat.rec (by rfl) (by simp) n

/-- Recursor for `ENat` using the preferred forms `⊤` and `↑a`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator, basify_elim]
def recTopCoe {C : ℕ∞ → Sort*} (top : C ⊤) (coe : ∀ a : ℕ, C a) : ∀ n : ℕ∞, C n
  | none => top
  | Option.some a => coe a

@[simp]
theorem recTopCoe_top {C : ℕ∞ → Sort*} (d : C ⊤) (f : ∀ a : ℕ, C a) :
    @recTopCoe C d f ⊤ = d :=
  rfl

@[simp]
theorem recTopCoe_natCast {C : ℕ∞ → Sort*} (d : C ⊤) (f : ∀ a : ℕ, C a) (x : ℕ) :
    @recTopCoe C d f ↑x = f x :=
  rfl

@[deprecated (since := "2026-07-17")] alias recTopCoe_coe := recTopCoe_natCast

end ENat
