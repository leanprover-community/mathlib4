/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Jeremy Avigad, Yury Kudryashov
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Ultrafilters

An ultrafilter is a minimal (maximal in the set order) proper filter.
In this file we define

* `hyperfilter`: the ultrafilter extending the cofinite filter.
-/

@[expose] public section

universe u v

variable {α : Type u} {β : Type v}

open Set Filter

namespace Ultrafilter

variable {f : Ultrafilter α} {s : Set α}

theorem finite_sUnion_mem_iff {s : Set (Set α)} (hs : s.Finite) : ⋃₀ s ∈ f ↔ ∃ t ∈ s, t ∈ f := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ his => simp [union_mem_iff, his, or_and_right, exists_or]

theorem finite_biUnion_mem_iff {is : Set β} {s : β → Set α} (his : is.Finite) :
    (⋃ i ∈ is, s i) ∈ f ↔ ∃ i ∈ is, s i ∈ f := by
  simp only [← sUnion_image, finite_sUnion_mem_iff (his.image s), exists_mem_image]

lemma eventually_exists_mem_iff {is : Set β} {P : β → α → Prop} (his : is.Finite) :
    (∀ᶠ i in f, ∃ a ∈ is, P a i) ↔ ∃ a ∈ is, ∀ᶠ i in f, P a i := by
  simp only [Filter.Eventually, Ultrafilter.mem_coe]
  rw [show {i | ∃ a ∈ is, P a i} = ⋃ a ∈ is, {i | P a i} by ext; simp]
  exact finite_biUnion_mem_iff his

lemma eventually_exists_iff [Finite β] {P : β → α → Prop} :
    (∀ᶠ i in f, ∃ a, P a i) ↔ ∃ a, ∀ᶠ i in f, P a i := by
  simpa using eventually_exists_mem_iff (f := f) (P := P) Set.finite_univ

theorem eq_pure_of_finite_mem (h : s.Finite) (h' : s ∈ f) : ∃ x ∈ s, f = pure x := by
  rw [← biUnion_of_singleton s] at h'
  rcases (Ultrafilter.finite_biUnion_mem_iff h).mp h' with ⟨a, has, haf⟩
  exact ⟨a, has, eq_of_le (Filter.le_pure_iff.2 haf)⟩

theorem eq_pure_of_finite [Finite α] (f : Ultrafilter α) : ∃ a, f = pure a :=
  (eq_pure_of_finite_mem finite_univ univ_mem).imp fun _ ⟨_, ha⟩ => ha

theorem pure_surjective [Finite α] : Function.Surjective (pure : α → Ultrafilter α) :=
  fun f ↦ (eq_pure_of_finite f).imp fun _ ↦ .symm

theorem le_cofinite_or_eq_pure (f : Ultrafilter α) : (f : Filter α) ≤ cofinite ∨ ∃ a, f = pure a :=
  or_iff_not_imp_left.2 fun h =>
    let ⟨_, hs, hfin⟩ := Filter.disjoint_cofinite_right.1 (disjoint_iff_not_le.2 h)
    let ⟨a, _, hf⟩ := eq_pure_of_finite_mem hfin hs
    ⟨a, hf⟩

theorem exists_ultrafilter_of_finite_inter_nonempty (S : Set (Set α))
    (cond : ∀ T : Finset (Set α), (↑T : Set (Set α)) ⊆ S → (⋂₀ (↑T : Set (Set α))).Nonempty) :
    ∃ F : Ultrafilter α, S ⊆ F.sets :=
  haveI : NeBot (generate S) :=
    generate_neBot_iff.2 fun _ hts ht =>
      ht.coe_toFinset ▸ cond ht.toFinset (ht.coe_toFinset.symm ▸ hts)
  ⟨of (generate S), fun _ ht => (of_le <| generate S) <| GenerateSets.basic ht⟩

section Curry

/- Lifitng Curry.lean APIs -/
variable {γ : Type*} {g : Ultrafilter β} {t : Set β}

theorem eventually_curry_iff {p : α × β → Prop} :
    (∀ᶠ x in f.curry g, p x) ↔ ∀ᶠ x in f, ∀ᶠ y in g, p (x, y) :=
  Filter.eventually_curry_iff

theorem frequently_curry_iff (p : α × β → Prop) :
    (∃ᶠ x in f.curry g, p x) ↔ ∃ᶠ x in f, ∃ᶠ y in g, p (x, y) :=
  Filter.frequently_curry_iff p

theorem tendsto_curry {φ : α → β → γ} {lc : Ultrafilter γ}
    (h : ∀ᶠ a in f, Tendsto (fun b ↦ φ a b) g lc) : Tendsto ↿φ (f.curry g) lc :=
  Filter.Tendsto.curry h

theorem prod_mem_curry_iff : s ×ˢ t ∈ f.curry g ↔ s ∈ f ∧ t ∈ g :=
  Filter.eventually_curry_prod_iff

theorem prod_mem_curry (hs : s ∈ f) (ht : t ∈ g) : s ×ˢ t ∈ f.curry g :=
  Ultrafilter.prod_mem_curry_iff.2 ⟨hs, ht⟩

theorem curry_le_prod : ↑(f.curry g ) ≤ (f : Filter α) ×ˢ (g : Filter β) :=
  Filter.curry_le_prod

theorem frequently_curry_prod_iff :
    (∃ᶠ x in f.curry g, x ∈ s ×ˢ t) ↔ (∃ᶠ x in f, x ∈ s) ∧ ∃ᶠ y in g, y ∈ t :=
  Filter.frequently_curry_prod_iff

theorem eventually_curry_prod_iff : (∀ᶠ x in f.curry g, x ∈ s ×ˢ t) ↔ s ∈ f ∧ t ∈ g :=
  Filter.eventually_curry_prod_iff

end Curry

end Ultrafilter

namespace Filter

open Ultrafilter

@[to_dual]
lemma atTop_eq_pure_of_isTop [PartialOrder α] {x : α} (hx : IsTop x) :
    (atTop : Filter α) = pure x :=
  { top := x, le_top := hx : OrderTop α }.atTop_eq

/-- The `tendsto` relation can be checked on ultrafilters. -/
theorem tendsto_iff_ultrafilter (f : α → β) (l₁ : Filter α) (l₂ : Filter β) :
    Tendsto f l₁ l₂ ↔ ∀ g : Ultrafilter α, ↑g ≤ l₁ → Tendsto f g l₂ := by
  simpa only [tendsto_iff_comap] using le_iff_ultrafilter

section Hyperfilter

variable (α) [Infinite α]

/-- The ultrafilter extending the cofinite filter. -/
noncomputable def hyperfilter : Ultrafilter α :=
  Ultrafilter.of cofinite

variable {α}

theorem hyperfilter_le_cofinite : ↑(hyperfilter α) ≤ @cofinite α :=
  Ultrafilter.of_le cofinite

theorem _root_.Nat.hyperfilter_le_atTop : (hyperfilter ℕ).toFilter ≤ atTop :=
  hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop

@[simp]
theorem bot_ne_hyperfilter : (⊥ : Filter α) ≠ hyperfilter α :=
  (NeBot.ne inferInstance).symm

theorem notMem_hyperfilter_of_finite {s : Set α} (hf : s.Finite) : s ∉ hyperfilter α := fun hy =>
  compl_notMem hy <| hyperfilter_le_cofinite hf.compl_mem_cofinite

alias _root_.Set.Finite.notMem_hyperfilter := notMem_hyperfilter_of_finite

theorem compl_mem_hyperfilter_of_finite {s : Set α} (hf : Set.Finite s) : sᶜ ∈ hyperfilter α :=
  compl_mem_iff_notMem.2 hf.notMem_hyperfilter

alias _root_.Set.Finite.compl_mem_hyperfilter := compl_mem_hyperfilter_of_finite

theorem mem_hyperfilter_of_finite_compl {s : Set α} (hf : Set.Finite sᶜ) : s ∈ hyperfilter α :=
  compl_compl s ▸ hf.compl_mem_hyperfilter

end Hyperfilter

end Filter
