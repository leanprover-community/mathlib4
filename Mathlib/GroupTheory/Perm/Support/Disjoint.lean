/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Aaron Anderson, Yakov Pechersky, Wrenna Robson
-/
module

public import Mathlib.Algebra.Group.End

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Disjoint permutations

## Main definitions

In the following, `f g : Equiv.Perm α`.

* `Equiv.Perm.Disjoint`: two permutations `f` and `g` are `Disjoint` if every element is fixed
  either by `f` or by `g`.
-/

public section

namespace Equiv.Perm

variable {α : Type*}

section Disjoint

/-- Two permutations `f` and `g` are `Disjoint` if every element is fixed either by `f`
or by `g`. -/
@[mk_iff disjoint_def] protected structure Disjoint (f g : Perm α) : Prop where
  intro :: fixed : ∀ x, f x = x ∨ g x = x

attribute [grind =] disjoint_def

@[deprecated (since := "2026-12-04")] alias disjoint_iff_eq_or_eq := disjoint_def

variable {f g σ : Perm α}

namespace Disjoint

theorem elim {P : Prop} (h : f.Disjoint g) (H : (∀ x : α, f x = x ∨ g x = x) → P) : P := H h.fixed

@[symm] theorem symm (h : f.Disjoint g) : g.Disjoint f := by grind

instance stdSymm : Std.Symm (α := Perm α) Perm.Disjoint where
  symm _ _ := symm

@[deprecated (since := "2026-06-10")] alias symmetric := stdSymm

theorem apply_right_eq_of_apply_left_ne (h : f.Disjoint g) {x} (hf : f x ≠ x) : g x = x := by
  grind

theorem apply_left_eq_of_apply_right_ne (h : f.Disjoint g) {x} (hg : g x ≠ x) : f x = x := by
  grind

theorem commute (h : f.Disjoint g) : Commute f g := h.elim fun H => Equiv.ext fun x => by
  rcases H x with hf | hg <;> [rcases H (g x); rcases H (f x)] <;> simp_all

theorem eq_one (h : f.Disjoint f) : f = 1 := Equiv.ext fun x => (h.fixed x).elim id id

theorem inv_left (h : f.Disjoint g) : f⁻¹.Disjoint g := by grind [inv_eq_iff_eq]

theorem inv_right (h : f.Disjoint g) : f.Disjoint g⁻¹ :=
  h.symm.inv_left.symm

theorem mul_left (hf : f.Disjoint σ) (hg : g.Disjoint σ) : (f * g).Disjoint σ := by
  grind [mul_apply]

theorem mul_right (hf : f.Disjoint g) (hg : f.Disjoint σ) : f.Disjoint (g * σ) :=
  (hf.symm.mul_left hg.symm).symm

theorem conj (h : f.Disjoint g) (σ : Perm α) : (σ * f * σ⁻¹).Disjoint (σ * g * σ⁻¹) := by
  grind [mul_apply, inv_eq_iff_eq]

theorem apply_apply_eq_iff (h : f.Disjoint g) {x} :
    f (g x) = x ↔ f x = x ∧ g x = x :=
  ⟨by rcases h.fixed x <;> grind [f.apply_eq_iff_eq], fun ⟨hf, hg⟩ => hg.symm ▸ hf.symm ▸ rfl⟩

theorem mul_apply_eq_iff (h : f.Disjoint g) {x} :
    (f * g) x = x ↔ f x = x ∧ g x = x := h.apply_apply_eq_iff

theorem mul_eq_one_iff (h : f.Disjoint g) :
    f * g = 1 ↔ f = 1 ∧ g = 1 := by
  simp_rw [Perm.ext_iff, one_apply, mul_apply, h.apply_apply_eq_iff, forall_and]

theorem zpow_disjoint_zpow (h : f.Disjoint g) (m n : ℤ) :
    (f ^ m).Disjoint (g ^ n) := by grind [zpow_apply_eq_self_of_apply_eq_self]

theorem pow_disjoint_pow (h : f.Disjoint g) (m n : ℕ) :
    (f ^ m).Disjoint (g ^ n) := h.zpow_disjoint_zpow m n

theorem extendDomain (h : f.Disjoint g) {β} {p : β → Prop} [DecidablePred p]
    (π : α ≃ Subtype p) : (f.extendDomain π).Disjoint (g.extendDomain π) := by
  grind [extendDomain_apply_subtype, extendDomain_apply_not_subtype]

end Disjoint

theorem exists_apply_ne_and_apply_ne_of_not_disjoint (h : ¬ f.Disjoint g) :
    ∃ x, f x ≠ x ∧ g x ≠ x := by simpa [disjoint_def] using h

theorem not_disjoint_of_apply_ne_of_apply_ne {x} (hf : f x ≠ x) (hg : g x ≠ x) : ¬ f.Disjoint g :=
  fun h => hg (h.apply_right_eq_of_apply_left_ne hf)

theorem not_disjoint_iff_exists_apply_ne_and_apply_ne : ¬ f.Disjoint g ↔ ∃ x, f x ≠ x ∧ g x ≠ x :=
  ⟨exists_apply_ne_and_apply_ne_of_not_disjoint,
    fun ⟨_, hf, hg⟩ => not_disjoint_of_apply_ne_of_apply_ne hf hg⟩

theorem disjoint_iff_isFixedPt_coe_or_isFixedPt_coe : f.Disjoint g ↔
    ∀ x, (⇑f).IsFixedPt x ∨ (⇑g).IsFixedPt x := disjoint_def f g

theorem disjoint_comm : f.Disjoint g ↔ g.Disjoint f := ⟨Disjoint.symm, Disjoint.symm⟩

@[simp]
theorem disjoint_one_left (f : Perm α) : (1 : Perm α).Disjoint f := by grind [one_apply]

@[simp]
theorem disjoint_one_right (f : Perm α) : f.Disjoint 1 := by grind [one_apply]

@[simp]
theorem disjoint_refl_iff : f.Disjoint f ↔ f = 1 := by grind [one_apply]

@[simp] theorem disjoint_inv_left_iff : f⁻¹.Disjoint g ↔ f.Disjoint g :=
  ⟨Disjoint.inv_left, Disjoint.inv_left⟩

@[simp] theorem disjoint_inv_right_iff : f.Disjoint g⁻¹ ↔ f.Disjoint g :=
  ⟨Disjoint.inv_right, Disjoint.inv_right⟩

@[simp]
theorem disjoint_conj_iff (σ : Perm α) : (σ * f * σ⁻¹).Disjoint (σ * g * σ⁻¹) ↔ f.Disjoint g :=
  ⟨(by simpa [mul_assoc] using ·.conj σ⁻¹), (·.conj σ)⟩

@[deprecated (since := "2026-12-04")] alias disjoint_conj := disjoint_conj_iff

theorem disjoint_conj_left_iff (σ : Perm α) :
    (σ * f * σ⁻¹).Disjoint g ↔ f.Disjoint (σ⁻¹ * g * σ) := by
  simp [← disjoint_conj_iff (g := g) σ⁻¹, mul_assoc]

theorem disjoint_conj_right_iff (σ : Perm α) :
    f.Disjoint (σ * g * σ⁻¹) ↔ (σ⁻¹ * f * σ).Disjoint g := by
  rw [disjoint_comm, disjoint_conj_left_iff, disjoint_comm]

@[simp]
theorem disjoint_conj_inv_iff (σ : Perm α) : (σ⁻¹ * f * σ).Disjoint (σ⁻¹ * g * σ) ↔
    f.Disjoint g := by simpa using disjoint_conj_iff σ⁻¹

theorem disjoint_conj_inv_left_iff (σ : Perm α) :
    (σ⁻¹ * f * σ).Disjoint g ↔ f.Disjoint (σ * g * σ⁻¹) := (disjoint_conj_right_iff _).symm

theorem disjoint_conj_inv_right_iff (σ : Perm α) :
    f.Disjoint (σ⁻¹ * g * σ) ↔ (σ * f * σ⁻¹).Disjoint g := (disjoint_conj_left_iff _).symm

theorem disjoint_prod_right (l : List (Perm α)) (h : ∀ g ∈ l, f.Disjoint g) :
    f.Disjoint l.prod := by
  induction l with
  | nil => exact disjoint_one_right _
  | cons g l ih => exact (h _ List.mem_cons_self).mul_right <|
    (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

open scoped List in
theorem disjoint_prod_perm {l₁ l₂ : List (Perm α)} (hl : l₁.Pairwise Perm.Disjoint)
    (hp : l₁ ~ l₂) : l₁.prod = l₂.prod := by induction hp with
  | nil => rfl
  | cons => grind
  | swap x y => simp [← mul_assoc, (List.rel_of_pairwise_cons hl List.mem_cons_self).commute.eq]
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ (hl.perm h₁ Disjoint.symm))

theorem nodup_of_pairwise_disjoint {l : List (Perm α)} (h1 : (1 : Perm α) ∉ l)
    (h2 : l.Pairwise Perm.Disjoint) : l.Nodup :=
  h2.imp_of_mem fun _ hb hab ↦ mt (fun h => (h ▸ hab).eq_one ▸ hb) h1

theorem disjoint_swap_swap [DecidableEq α] {x y z t : α} (h : [x, y, z, t].Nodup) :
    (swap x y).Disjoint (swap z t) := by grind

end Disjoint

end Equiv.Perm
