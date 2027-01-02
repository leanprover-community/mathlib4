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

theorem monotone_W : Monotone (W K V) :=
  toHom.monotone

variable {K V} in
@[gcongr]
theorem W_mono {k l : ℤ} (h : k ≤ l) : W K V k ≤ W K V l :=
  monotone_W K V h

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

theorem antitone_F : Antitone (F VC) :=
  fun _ _ h ↦ toHom.monotone (OrderDual.toDual_le_toDual.mpr h)

variable {VC} in
@[gcongr]
theorem F_anti {p q : ℤ} (h : p ≤ q) : F VC q ≤ F VC p :=
  antitone_F VC h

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
