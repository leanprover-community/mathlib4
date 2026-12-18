/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.OrderDual
public import Mathlib.Tactic.GCongr.Core

/-!
# Weight and Hodge filtrations

This file introduces the two filtration classes used in the definition of mixed Hodge structures:
an increasing weight filtration on a vector space `V` over a field `K`, and a decreasing Hodge
filtration on a complex vector space `VC`. Both are indexed by `ℤ`, exhaustive and separated.

## Main definitions

* `WeightFiltration K V` : an increasing, exhaustive, separated `ℤ`-filtration of `V` by
  `K`-submodules, with steps `WeightFiltration.W K V k`.
* `HodgeFiltration VC` : a decreasing, exhaustive, separated `ℤ`-filtration of `VC` by
  `ℂ`-submodules, with steps `HodgeFiltration.F VC p`.
* `WeightFiltration.ofMonotone`, `HodgeFiltration.ofAntitone` : constructors from a plain
  monotone (resp. antitone) function.

## Implementation notes

Both filtrations are stored as bundled monotone maps: `ℤ →o Submodule K V` for the weight
filtration, and `ℤᵒᵈ →o Submodule ℂ VC` for the decreasing Hodge filtration. The accessor
`HodgeFiltration.F` hides the `OrderDual.toDual` coercion.
-/

public section

/-! ### Eventually constant monotone families -/

section Eventually

variable {ι α β : Type*} [LinearOrder ι] [PartialOrder α] [PartialOrder β] {f : ι → α} {g : ι → β}

theorem Monotone.exists_eq_bot_and_eq_bot [OrderBot α] [OrderBot β] (hf : Monotone f)
    (hg : Monotone g) (h : ∃ i, f i = ⊥) (h' : ∃ i, g i = ⊥) : ∃ i, f i = ⊥ ∧ g i = ⊥ := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨min i j, le_bot_iff.1 (hi ▸ hf (min_le_left i j)),
    le_bot_iff.1 (hj ▸ hg (min_le_right i j))⟩

theorem Monotone.exists_eq_top_and_eq_top [OrderTop α] [OrderTop β] (hf : Monotone f)
    (hg : Monotone g) (h : ∃ i, f i = ⊤) (h' : ∃ i, g i = ⊤) : ∃ i, f i = ⊤ ∧ g i = ⊤ := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨max i j, top_le_iff.1 (hi ▸ hf (le_max_left i j)),
    top_le_iff.1 (hj ▸ hg (le_max_right i j))⟩

theorem Antitone.exists_eq_bot_and_eq_bot [OrderBot α] [OrderBot β] (hf : Antitone f)
    (hg : Antitone g) (h : ∃ i, f i = ⊥) (h' : ∃ i, g i = ⊥) : ∃ i, f i = ⊥ ∧ g i = ⊥ := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨max i j, le_bot_iff.1 (hi ▸ hf (le_max_left i j)),
    le_bot_iff.1 (hj ▸ hg (le_max_right i j))⟩

theorem Antitone.exists_eq_top_and_eq_top [OrderTop α] [OrderTop β] (hf : Antitone f)
    (hg : Antitone g) (h : ∃ i, f i = ⊤) (h' : ∃ i, g i = ⊤) : ∃ i, f i = ⊤ ∧ g i = ⊤ := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨min i j, top_le_iff.1 (hi ▸ hf (min_le_left i j)),
    top_le_iff.1 (hj ▸ hg (min_le_right i j))⟩

/-- If a monotone `ℤ`-indexed family reaches `⊥` and `⊤`, and an element `X` below some step
below the top is always below the previous step, then `X = ⊥`. -/
theorem Monotone.eq_bot_of_le_sub_one {α : Type*} [PartialOrder α] [BoundedOrder α]
    {f : ℤ → α} (hf : Monotone f) {k₀ k₁ : ℤ} (hk₀ : f k₀ = ⊥) (hk₁ : f k₁ = ⊤) {X : α}
    (step : ∀ k ≤ k₁, X ≤ f k → X ≤ f (k - 1)) : X = ⊥ := by
  have key (k : ℤ) : k ≤ k₁ → X ≤ f k := by
    induction k using Int.inductionOn' (b := k₁) with
    | zero => simp [hk₁]
    | succ k hk _ => omega
    | pred k hk ih => exact fun _ ↦ step k hk (ih hk)
  exact le_bot_iff.1 (hk₀ ▸ (key _ (min_le_right k₀ k₁)).trans (hf (min_le_left _ _)))

end Eventually

/-! ### Weight filtration -/

/-- An **increasing**, **exhaustive** (`∃ k, W k = ⊤`), **separated** (`∃ k, W k = ⊥`)
`ℤ`-filtration of the `K`-vector space `V` by `K`-submodules.
Stored as a bundled monotone map `ℤ →o Submodule K V`. -/
class WeightFiltration (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The underlying monotone map. -/
  toHom : ℤ →o Submodule K V
  /-- Separatedness: the filtration reaches `⊥` for sufficiently negative index. -/
  exists_eq_bot : ∃ k : ℤ, toHom k = ⊥
  /-- Exhaustiveness: the filtration reaches `⊤` for sufficiently large index. -/
  exists_eq_top : ∃ k : ℤ, toHom k = ⊤

namespace WeightFiltration

section

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [WeightFiltration K V]

/-- The `k`-th step `W_k` of the weight filtration. -/
abbrev W (k : ℤ) : Submodule K V := WeightFiltration.toHom (K := K) (V := V) k

theorem monotone : Monotone (W K V) :=
  toHom.monotone

variable {K V} in
@[gcongr]
theorem W_mono {k l : ℤ} (h : k ≤ l) : W K V k ≤ W K V l :=
  monotone K V h

theorem exists_W_eq_bot : ∃ k, W K V k = ⊥ := exists_eq_bot

theorem exists_W_eq_top : ∃ k, W K V k = ⊤ := exists_eq_top

end

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The weight filtration given by a monotone function that reaches `⊥` and `⊤`. -/
@[expose, instance_reducible]
def ofMonotone (f : ℤ → Submodule K V) (hf : Monotone f) (hbot : ∃ k, f k = ⊥)
    (htop : ∃ k, f k = ⊤) : WeightFiltration K V where
  toHom := ⟨f, hf⟩
  exists_eq_bot := hbot
  exists_eq_top := htop

theorem W_ofMonotone (f : ℤ → Submodule K V) (hf : Monotone f) (hbot : ∃ k, f k = ⊥)
    (htop : ∃ k, f k = ⊤) (k : ℤ) :
    letI := ofMonotone f hf hbot htop
    W K V k = f k := rfl

end WeightFiltration

/-! ### Hodge filtration -/

/-- A **decreasing**, **exhaustive** (`∃ p, F p = ⊤`), **separated** (`∃ p, F p = ⊥`)
`ℤ`-filtration of the complex vector space `VC` by `ℂ`-submodules.
Stored as a bundled monotone map `ℤᵒᵈ →o Submodule ℂ VC` on the order dual of `ℤ`; the accessor
`HodgeFiltration.F` hides the `OrderDual.toDual` coercion. -/
class HodgeFiltration (VC : Type*) [AddCommGroup VC] [Module ℂ VC] where
  /-- The underlying monotone map on the order dual. -/
  toHom : ℤᵒᵈ →o Submodule ℂ VC
  /-- Exhaustiveness: the filtration reaches `⊤` for sufficiently negative index. -/
  exists_eq_top : ∃ p : ℤ, toHom (OrderDual.toDual p) = ⊤
  /-- Separatedness: the filtration reaches `⊥` for sufficiently large index. -/
  exists_eq_bot : ∃ p : ℤ, toHom (OrderDual.toDual p) = ⊥

namespace HodgeFiltration

section

variable (VC : Type*) [AddCommGroup VC] [Module ℂ VC] [HodgeFiltration VC]

/-- The `p`-th step `F^p` of the Hodge filtration. -/
abbrev F (p : ℤ) : Submodule ℂ VC := HodgeFiltration.toHom (VC := VC) (OrderDual.toDual p)

theorem antitone : Antitone (F VC) :=
  fun _ _ h ↦ toHom.monotone (OrderDual.toDual_le_toDual.mpr h)

variable {VC} in
@[gcongr]
theorem F_anti {p q : ℤ} (h : p ≤ q) : F VC q ≤ F VC p :=
  antitone VC h

theorem exists_F_eq_top : ∃ p, F VC p = ⊤ := exists_eq_top

theorem exists_F_eq_bot : ∃ p, F VC p = ⊥ := exists_eq_bot

end

variable {VC : Type*} [AddCommGroup VC] [Module ℂ VC]

/-- The Hodge filtration given by an antitone function that reaches `⊤` and `⊥`. -/
@[expose, instance_reducible]
def ofAntitone (f : ℤ → Submodule ℂ VC) (hf : Antitone f) (htop : ∃ p, f p = ⊤)
    (hbot : ∃ p, f p = ⊥) : HodgeFiltration VC where
  toHom := ⟨fun p ↦ f (OrderDual.ofDual p), fun _ _ h ↦ hf h⟩
  exists_eq_top := htop
  exists_eq_bot := hbot

theorem F_ofAntitone (f : ℤ → Submodule ℂ VC) (hf : Antitone f) (htop : ∃ p, f p = ⊤)
    (hbot : ∃ p, f p = ⊥) (p : ℤ) :
    letI := ofAntitone f hf htop hbot
    F VC p = f p := rfl

end HodgeFiltration

end
