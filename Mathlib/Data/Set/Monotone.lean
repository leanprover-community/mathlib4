/-
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Andrew Zipperer, Haitao Zhang, Minchao Wu, Yury Kudryashov
-/
module

public import Mathlib.Data.Set.Function

/-!
# Monotone functions over sets
-/

public section

variable {α β : Type*}

open Equiv Equiv.Perm Function

namespace Set

/-! ## Congruence lemmas for monotonicity and antitonicity -/
section Order

variable {s : Set α} {f₁ f₂ : α → β} [Preorder α] [Preorder β]

theorem _root_.MonotoneOn.congr (h₁ : MonotoneOn f₁ s) (h : s.EqOn f₁ f₂) : MonotoneOn f₂ s := by
  intro a ha b hb hab
  rw [← h ha, ← h hb]
  exact h₁ ha hb hab

theorem _root_.AntitoneOn.congr (h₁ : AntitoneOn f₁ s) (h : s.EqOn f₁ f₂) : AntitoneOn f₂ s := by
  intro a ha b hb hab
  rw [← h ha, ← h hb]
  exact h₁ ha hb hab

theorem _root_.StrictMonoOn.congr (h₁ : StrictMonoOn f₁ s) (h : s.EqOn f₁ f₂) :
    StrictMonoOn f₂ s := fun a ha b hb hab ↦ by
  rw [← h ha, ← h hb]
  exact h₁ ha hb hab

theorem _root_.StrictAntiOn.congr (h₁ : StrictAntiOn f₁ s) (h : s.EqOn f₁ f₂) :
    StrictAntiOn f₂ s := fun a ha b hb hab ↦ by
  rw [← h ha, ← h hb]
  exact h₁ ha hb hab

theorem EqOn.congr_monotoneOn (h : s.EqOn f₁ f₂) : MonotoneOn f₁ s ↔ MonotoneOn f₂ s :=
  ⟨fun h₁ => h₁.congr h, fun h₂ => h₂.congr h.symm⟩

theorem EqOn.congr_antitoneOn (h : s.EqOn f₁ f₂) : AntitoneOn f₁ s ↔ AntitoneOn f₂ s :=
  ⟨fun h₁ => h₁.congr h, fun h₂ => h₂.congr h.symm⟩

theorem EqOn.congr_strictMonoOn (h : s.EqOn f₁ f₂) : StrictMonoOn f₁ s ↔ StrictMonoOn f₂ s :=
  ⟨fun h₁ => h₁.congr h, fun h₂ => h₂.congr h.symm⟩

theorem EqOn.congr_strictAntiOn (h : s.EqOn f₁ f₂) : StrictAntiOn f₁ s ↔ StrictAntiOn f₂ s :=
  ⟨fun h₁ => h₁.congr h, fun h₂ => h₂.congr h.symm⟩

end Order

/-! ## Monotonicity lemmas -/
section Mono

variable {s s₂ : Set α} {f : α → β} [Preorder α] [Preorder β]

theorem _root_.MonotoneOn.mono (h : MonotoneOn f s) (h' : s₂ ⊆ s) : MonotoneOn f s₂ :=
  fun _ hx _ hy => h (h' hx) (h' hy)

theorem _root_.AntitoneOn.mono (h : AntitoneOn f s) (h' : s₂ ⊆ s) : AntitoneOn f s₂ :=
  fun _ hx _ hy => h (h' hx) (h' hy)

theorem _root_.StrictMonoOn.mono (h : StrictMonoOn f s) (h' : s₂ ⊆ s) : StrictMonoOn f s₂ :=
  fun _ hx _ hy => h (h' hx) (h' hy)

theorem _root_.StrictAntiOn.mono (h : StrictAntiOn f s) (h' : s₂ ⊆ s) : StrictAntiOn f s₂ :=
  fun _ hx _ hy => h (h' hx) (h' hy)

protected theorem _root_.MonotoneOn.monotone (h : MonotoneOn f s) :
    Monotone (f ∘ Subtype.val : s → β) :=
  fun x y hle => h x.coe_prop y.coe_prop hle

protected theorem _root_.AntitoneOn.monotone (h : AntitoneOn f s) :
    Antitone (f ∘ Subtype.val : s → β) :=
  fun x y hle => h x.coe_prop y.coe_prop hle

protected theorem _root_.StrictMonoOn.strictMono (h : StrictMonoOn f s) :
    StrictMono (f ∘ Subtype.val : s → β) :=
  fun x y hlt => h x.coe_prop y.coe_prop hlt

protected theorem _root_.StrictAntiOn.strictAnti (h : StrictAntiOn f s) :
    StrictAnti (f ∘ Subtype.val : s → β) :=
  fun x y hlt => h x.coe_prop y.coe_prop hlt

lemma monotoneOn_insert_iff {a : α} :
    MonotoneOn f (insert a s) ↔
      (∀ b ∈ s, b ≤ a → f b ≤ f a) ∧ (∀ b ∈ s, a ≤ b → f a ≤ f b) ∧ MonotoneOn f s := by
  simp [MonotoneOn, forall_and]

lemma antitoneOn_insert_iff {a : α} :
    AntitoneOn f (insert a s) ↔
      (∀ b ∈ s, b ≤ a → f a ≤ f b) ∧ (∀ b ∈ s, a ≤ b → f b ≤ f a) ∧ AntitoneOn f s :=
  @monotoneOn_insert_iff α βᵒᵈ ..

end Mono

end Set

open Function

/-! ## Monotone -/

section Monotone

variable [Preorder α] [Preorder β] {f : α → β} {s : Set α}

@[simp]
theorem monotone_domRestrict : Monotone (s.domRestrict f) ↔ MonotoneOn f s := by
  simp [Set.domRestrict, Monotone, MonotoneOn]

protected alias ⟨Monotone.of_domRestrict, MonotoneOn.domRestrict⟩ :=
  monotone_domRestrict

protected theorem Monotone.domRestrict (h : Monotone f) (s : Set α) : Monotone (s.domRestrict f) :=
  (h.monotoneOn s).domRestrict

@[deprecated (since := "2026-07-19")] alias Monotone.restrict := Monotone.domRestrict

@[simp]
theorem monotone_codRestrict {s : Set β} (hs : ∀ x, f x ∈ s) :
    Monotone (Set.codRestrict f s hs) ↔ Monotone f :=
  .rfl

protected alias ⟨Monotone.of_codRestrict, Monotone.codRestrict⟩ :=
  monotone_codRestrict

@[simp]
theorem monotone_rangeFactorization : Monotone (Set.rangeFactorization f) ↔ Monotone f :=
  .rfl

protected alias ⟨Monotone.of_rangeFactorization, Monotone.rangeFactorization⟩ :=
  monotone_rangeFactorization

end Monotone

section StrictMono

variable [Preorder α] [Preorder β] {f : α → β} {s : Set α}

@[simp]
theorem strictMono_domRestrict : StrictMono (s.domRestrict f) ↔ StrictMonoOn f s := by
  simp [Set.domRestrict, StrictMono, StrictMonoOn]

alias ⟨StrictMono.of_domRestrict, StrictMonoOn.domRestrict⟩ :=
  strictMono_domRestrict

@[deprecated (since := "2026-07-19")] alias strictMono_restrict := strictMono_domRestrict
@[deprecated (since := "2026-07-19")]
alias _root_.StrictMono.of_restrict := _root_.StrictMono.of_domRestrict
@[deprecated (since := "2026-07-19")]
alias _root_.StrictMonoOn.restrict := _root_.StrictMonoOn.domRestrict

@[simp]
theorem strictMono_codRestrict {s : Set β} (hs : ∀ x, f x ∈ s) :
    StrictMono (Set.codRestrict f s hs) ↔ StrictMono f :=
  .rfl

protected alias ⟨StrictMono.of_codRestrict, StrictMono.codRestrict⟩ :=
  strictMono_codRestrict

@[simp]
theorem strictMono_rangeFactorization : StrictMono (Set.rangeFactorization f) ↔ StrictMono f :=
  .rfl

protected alias ⟨StrictMono.of_rangeFactorization, StrictMono.rangeFactorization⟩ :=
  strictMono_rangeFactorization

lemma strictMonoOn_insert_iff {a : α} :
    StrictMonoOn f (insert a s) ↔
       (∀ b ∈ s, b < a → f b < f a) ∧ (∀ b ∈ s, a < b → f a < f b) ∧ StrictMonoOn f s := by
  simp [StrictMonoOn, forall_and]

lemma strictAntiOn_insert_iff {a : α} :
    StrictAntiOn f (insert a s) ↔
       (∀ b ∈ s, b < a → f a < f b) ∧ (∀ b ∈ s, a < b → f b < f a) ∧ StrictAntiOn f s :=
  @strictMonoOn_insert_iff α βᵒᵈ ..

lemma strictMonoOn_insert_iff_of_forall_le {a : α} (ha : ∀ x ∈ s, x ≤ a) :
    StrictMonoOn f (insert a s) ↔ (∀ b ∈ s, b < a → f b < f a) ∧ StrictMonoOn f s := by
  rw [strictMonoOn_insert_iff]
  have : ∀ b ∈ s, a < b → f a < f b := by
    intro b hb hab
    cases (ha _ hb).not_gt hab
  tauto

lemma strictMonoOn_insert_iff_of_forall_ge {a : α} (ha : ∀ x ∈ s, a ≤ x) :
    StrictMonoOn f (insert a s) ↔ (∀ b ∈ s, a < b → f a < f b) ∧ StrictMonoOn f s := by
  rw [strictMonoOn_insert_iff]
  have : ∀ b ∈ s, b < a → f b < f a := by
    intro b hb hab
    cases (ha _ hb).not_gt hab
  tauto

lemma strictAntiOn_insert_iff_of_forall_le {a : α} (ha : ∀ x ∈ s, x ≤ a) :
    StrictAntiOn f (insert a s) ↔ (∀ b ∈ s, b < a → f a < f b) ∧ StrictAntiOn f s := by
  rw [strictAntiOn_insert_iff]
  have : ∀ b ∈ s, a < b → f b < f a := by
    intro b hb hab
    cases (ha _ hb).not_gt hab
  tauto

lemma strictAntiOn_insert_iff_of_forall_ge {a : α} (ha : ∀ x ∈ s, a ≤ x) :
    StrictAntiOn f (insert a s) ↔ (∀ b ∈ s, a < b → f b < f a) ∧ StrictAntiOn f s := by
  rw [strictAntiOn_insert_iff]
  have : ∀ b ∈ s, b < a → f a < f b := by
    intro b hb hab
    cases (ha _ hb).not_gt hab
  tauto

end StrictMono

namespace Function

open Set

theorem monotoneOn_of_rightInvOn_of_mapsTo [PartialOrder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} {t : Set β} {s : Set α} (hφ : MonotoneOn φ t)
    (φψs : RightInvOn ψ φ s) (ψts : MapsTo ψ s t) : MonotoneOn ψ s := by
  rintro x xs y ys l
  rcases le_total (ψ x) (ψ y) with (ψxy | ψyx)
  · exact ψxy
  · have := hφ (ψts ys) (ψts xs) ψyx
    rw [φψs.eq ys, φψs.eq xs] at this
    induction le_antisymm l this
    exact le_refl _

theorem strictMonoOn_of_rightInvOn_of_mapsTo [Preorder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} {t : Set β} {s : Set α} (hφ : StrictMonoOn φ t)
    (φψs : RightInvOn ψ φ s) (ψts : MapsTo ψ s t) : StrictMonoOn ψ s := by
  intro x xs y ys l
  rwa [← hφ.lt_iff_lt (ψts xs) (ψts ys), φψs xs, φψs ys]

theorem antitoneOn_of_rightInvOn_of_mapsTo [PartialOrder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} {t : Set β} {s : Set α} (hφ : AntitoneOn φ t)
    (φψs : RightInvOn ψ φ s) (ψts : MapsTo ψ s t) : AntitoneOn ψ s :=
  (monotoneOn_of_rightInvOn_of_mapsTo hφ.dual_left φψs fun _ ma ↦ by simp [ψts ma]).dual_right

theorem strictAntiOn_of_rightInvOn_of_mapsTo [Preorder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} {t : Set β} {s : Set α} (hφ : StrictAntiOn φ t)
    (φψs : RightInvOn ψ φ s) (ψts : MapsTo ψ s t) : StrictAntiOn ψ s :=
  (strictMonoOn_of_rightInvOn_of_mapsTo hφ.dual_left φψs fun _ ma ↦ by simp [ψts ma]).dual_right

theorem monotone_of_rightInverse [PartialOrder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} (hφ : Monotone φ)
    (φψ : RightInverse ψ φ) : Monotone ψ :=
  monotoneOn_univ.mp <| monotoneOn_of_rightInvOn_of_mapsTo
    (hφ.monotoneOn _) (φψ.rightInvOn _) (mapsTo_univ ψ _)

theorem strictMono_of_rightInverse [Preorder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} (hφ : StrictMono φ)
    (φψ : RightInverse ψ φ) : StrictMono ψ :=
  strictMonoOn_univ.mp <| strictMonoOn_of_rightInvOn_of_mapsTo
    (hφ.strictMonoOn _) (φψ.rightInvOn _) (mapsTo_univ ψ _)

theorem antitone_of_rightInverse [PartialOrder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} (hφ : Antitone φ)
    (φψ : RightInverse ψ φ) : Antitone ψ :=
  (monotone_of_rightInverse hφ.dual_left φψ).dual_right

theorem strictAnti_of_rightInverse [Preorder α] [LinearOrder β]
    {φ : β → α} {ψ : α → β} (hφ : StrictAnti φ)
    (φψ : RightInverse ψ φ) : StrictAnti ψ :=
  (strictMono_of_rightInverse hφ.dual_left φψ).dual_right

end Function
