/-
Copyright (c) 2026 Mingkai Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mingkai Su
-/
module

public import Mathlib.Basic.IsEmpty.Defs
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Order.Defs.PartialOrder

/-!
# Monotonicity along quiver paths

This file defines `Quiver.IsMonoFun` and `Quiver.IsStrictMonoFun` for functions from the vertices
of a quiver into a preorder, and proves that `Quiver.Reachable` is a partial order when a
strictly monotone function exists.
-/

@[expose] public section

universe u
namespace Quiver

variable {V : Type*} [Quiver V] {α : Type*} [Preorder α] {f : V → α}

/-- A function from the vertices of a quiver to a preorder is monotone if every arrow
`a ⟶ b` gives `f a ≤ f b`. -/
def IsMonoFun (f : V → α) : Prop :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → f a ≤ f b

/-- A function from the vertices of a quiver to a preorder is strictly monotone if every arrow
`a ⟶ b` gives `f a < f b`. -/
def IsStrictMonoFun (f : V → α) : Prop :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → f a < f b

theorem IsStrictMonoFun.isMonoFun (hf : IsStrictMonoFun f) : IsMonoFun f :=
  fun _ _ e ↦ le_of_lt (hf e)

theorem IsMonoFun.le_of_path (hf : IsMonoFun f) {a b : V} (p : Path a b) : f a ≤ f b := by
  induction p with
  | nil => rfl
  | cons _ e ih => exact le_trans ih (hf e)

theorem IsStrictMonoFun.lt_of_path (hf : IsStrictMonoFun f) {a b : V} :
    ∀ {p : Path a b}, 0 < p.length → f a < f b
  | .cons q e, _ => lt_of_le_of_lt (hf.isMonoFun.le_of_path q) (hf e)

theorem IsStrictMonoFun.path_eq_nil (hf : IsStrictMonoFun f) {a : V} (p : Path a a) : p = .nil := by
  cases p with
  | nil => rfl
  | cons q e => exact absurd (hf.lt_of_path (p := q.cons e) (Nat.succ_pos _)) (lt_irrefl _)

theorem IsMonoFun.le_of_reachable (hf : IsMonoFun f) {a b : V} (hab : Reachable a b) :
    f a ≤ f b :=
  hab.elim hf.le_of_path

theorem IsStrictMonoFun.antisymm_reachable (hf : IsStrictMonoFun f) {a b : V}
    (hab : Reachable a b) (hba : Reachable b a) : a = b := by
  obtain ⟨p⟩ := hab
  obtain ⟨q⟩ := hba
  have hlen : (p.comp q).length = 0 := congr_arg Path.length (hf.path_eq_nil (p.comp q))
  rw [Path.length_comp] at hlen
  exact p.eq_of_length_zero (Nat.eq_zero_of_add_eq_zero_right hlen)

theorem IsStrictMonoFun.isPartialOrder_reachable (hf : IsStrictMonoFun f) :
    IsPartialOrder V Reachable where
  antisymm _ _ := hf.antisymm_reachable

theorem exists_isStrictMonoFun_iff {V : Type u} [Quiver V] :
    (∃ (α : Type u) (_ : Preorder α) (f : V → α), IsStrictMonoFun f) ↔
      IsPartialOrder V Reachable ∧ ∀ a : V, IsEmpty (a ⟶ a) := by
  refine ⟨fun ⟨_, _, _, hf⟩ ↦ ⟨hf.isPartialOrder_reachable, fun a ↦ ⟨fun e ↦ lt_irrefl _ (hf e)⟩⟩,
    fun ⟨hpo, hloop⟩ ↦ ?_⟩
  refine ⟨V,
    { le := Reachable
      le_refl := Reachable.refl
      le_trans := fun _ _ _ ↦ Reachable.trans },
    id, fun a b e ↦ ⟨⟨e.toPath⟩, fun hba ↦ ?_⟩⟩
  obtain rfl := hpo.antisymm _ _ ⟨e.toPath⟩ hba
  exact (hloop a).false e

end Quiver
