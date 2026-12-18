/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Defs

import Mathlib.Tactic.Linarith

/-!
# Layer 0: constructions of mixed Hodge triples

The triple axioms for the standard constructions, proved once on terms.  The front ends
(layers 1a and 1b) only have to identify their filtrations with the ones below.

## Main statements

* `IsMixedHodgeTriple.tate m` : the Tate triple of weight `-2m` and type `(-m, -m)`.
* `IsMixedHodgeTriple.twist` : the Tate twist `(WC (· + 2m), F (· + m), F'' (· + m))`.
* `IsMixedHodgeTriple.prod` : the componentwise product of two triples.
* `IsMixedHodgeTriple.dual` : the dual triple `(WC (-k-1))^⊥`, `(F (1-p))^⊥`, `(F'' (1-p))^⊥`
  on `Module.Dual ℂ VC`.  No finiteness hypothesis is needed.
-/

@[expose] public section

namespace IsMixedHodgeTriple

variable {VC : Type*} [AddCommGroup VC] [Module ℂ VC] {WC F F'' : ℤ → Submodule ℂ VC}

/-! ### Tate triple -/

/-- The Tate triple of weight `-2m` and Hodge type `(-m, -m)`: the weight filtration jumps
from `⊥` to `⊤` at `-2m`, and both Hodge filtrations jump from `⊤` to `⊥` after `-m`. -/
theorem tate (m : ℤ) :
    IsMixedHodgeTriple (VC := VC)
      (fun k ↦ if -2 * m ≤ k then ⊤ else ⊥)
      (fun p ↦ if p ≤ -m then ⊤ else ⊥)
      (fun p ↦ if p ≤ -m then ⊤ else ⊥) where
  monotone_W a b hab := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | (exfalso; omega)
  antitone_F a b hab := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | (exfalso; omega)
  antitone_F'' a b hab := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | (exfalso; omega)
  W_bot := ⟨-2 * m - 1, ite_eq_right (by omega)⟩
  W_top := ⟨-2 * m, ite_eq_left le_rfl⟩
  F_top := ⟨-m, ite_eq_left le_rfl⟩
  F''_top := ⟨-m, ite_eq_left le_rfl⟩
  gr_opposed k p := by
    rcases lt_trichotomy k (-2 * m) with hk | rfl | hk
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [IsOppModulo]
    · rw [ite_eq_right (by omega), ite_eq_left le_rfl]
      by_cases hp : p ≤ -m
      · rw [ite_eq_left hp, ite_eq_right (by omega)]
        simp [IsOppModulo]
      · rw [ite_eq_right hp, ite_eq_left (by omega)]
        simp [IsOppModulo]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      simp [IsOppModulo]

/-! ### Tate twist -/

/-- The Tate twist of a mixed Hodge triple by `m`: `(WC (· + 2m), F (· + m), F'' (· + m))`. -/
theorem twist (h : IsMixedHodgeTriple WC F F'') (m : ℤ) :
    IsMixedHodgeTriple (fun k ↦ WC (k + 2 * m)) (fun p ↦ F (p + m)) (fun p ↦ F'' (p + m)) where
  monotone_W _ _ hab := h.monotone_W (by linarith)
  antitone_F _ _ hab := h.antitone_F (by linarith)
  antitone_F'' _ _ hab := h.antitone_F'' (by linarith)
  W_bot := by
    obtain ⟨k, hk⟩ := h.W_bot
    exact ⟨k - 2 * m, by simpa using hk⟩
  W_top := by
    obtain ⟨k, hk⟩ := h.W_top
    exact ⟨k - 2 * m, by simpa using hk⟩
  F_top := by
    obtain ⟨p, hp⟩ := h.F_top
    exact ⟨p - m, by simpa using hp⟩
  F''_top := by
    obtain ⟨p, hp⟩ := h.F''_top
    exact ⟨p - m, by simpa using hp⟩
  gr_opposed k p := by
    have key := h.gr_opposed (k + 2 * m) (p + m)
    rwa [show k + 2 * m + 1 - (p + m) = k + 1 - p + m by ring,
      show k + 2 * m - 1 = k - 1 + 2 * m by ring] at key

/-! ### Products -/

section Prod

variable {VC' : Type*} [AddCommGroup VC'] [Module ℂ VC'] {WC' F' F''' : ℤ → Submodule ℂ VC'}

/-- The product of two mixed Hodge triples, with componentwise filtrations. -/
theorem prod (h : IsMixedHodgeTriple WC F F'') (h' : IsMixedHodgeTriple WC' F' F''') :
    IsMixedHodgeTriple (fun k ↦ (WC k).prod (WC' k)) (fun p ↦ (F p).prod (F' p))
      (fun p ↦ (F'' p).prod (F''' p)) where
  monotone_W _ _ hab := Submodule.prod_mono (h.monotone_W hab) (h'.monotone_W hab)
  antitone_F _ _ hab := Submodule.prod_mono (h.antitone_F hab) (h'.antitone_F hab)
  antitone_F'' _ _ hab := Submodule.prod_mono (h.antitone_F'' hab) (h'.antitone_F'' hab)
  W_bot := by
    obtain ⟨k, hk⟩ := h.W_bot
    obtain ⟨k', hk'⟩ := h'.W_bot
    refine ⟨min k k', ?_⟩
    rw [show WC (min k k') = ⊥ from eq_bot_iff.2 (hk ▸ h.monotone_W (min_le_left k k')),
      show WC' (min k k') = ⊥ from eq_bot_iff.2 (hk' ▸ h'.monotone_W (min_le_right k k')),
      Submodule.prod_bot]
  W_top := by
    obtain ⟨k, hk⟩ := h.W_top
    obtain ⟨k', hk'⟩ := h'.W_top
    refine ⟨max k k', ?_⟩
    rw [show WC (max k k') = ⊤ from eq_top_iff.2 (hk ▸ h.monotone_W (le_max_left k k')),
      show WC' (max k k') = ⊤ from eq_top_iff.2 (hk' ▸ h'.monotone_W (le_max_right k k')),
      Submodule.prod_top]
  F_top := by
    obtain ⟨p, hp⟩ := h.F_top
    obtain ⟨p', hp'⟩ := h'.F_top
    refine ⟨min p p', ?_⟩
    rw [show F (min p p') = ⊤ from eq_top_iff.2 (hp ▸ h.antitone_F (min_le_left p p')),
      show F' (min p p') = ⊤ from eq_top_iff.2 (hp' ▸ h'.antitone_F (min_le_right p p')),
      Submodule.prod_top]
  F''_top := by
    obtain ⟨p, hp⟩ := h.F''_top
    obtain ⟨p', hp'⟩ := h'.F''_top
    refine ⟨min p p', ?_⟩
    rw [show F'' (min p p') = ⊤ from eq_top_iff.2 (hp ▸ h.antitone_F'' (min_le_left p p')),
      show F''' (min p p') = ⊤ from eq_top_iff.2 (hp' ▸ h'.antitone_F'' (min_le_right p p')),
      Submodule.prod_top]
  gr_opposed k p := by
    obtain ⟨h₁, h₂⟩ := h.gr_opposed k p
    obtain ⟨h₁', h₂'⟩ := h'.gr_opposed k p
    constructor <;>
      simp only [Submodule.prod_inf_prod, Submodule.prod_sup_prod, h₁, h₂, h₁', h₂']

end Prod

/-! ### Duals -/

/-- The dual of a mixed Hodge triple, on `Module.Dual ℂ VC`: the weight filtration is
`k ↦ (WC (-k-1)).dualAnnihilator` and the Hodge filtrations are `p ↦ (F (1-p)).dualAnnihilator`
and `p ↦ (F'' (1-p)).dualAnnihilator`. -/
theorem dual (h : IsMixedHodgeTriple WC F F'') :
    IsMixedHodgeTriple (fun k ↦ (WC (-k - 1)).dualAnnihilator)
      (fun p ↦ (F (1 - p)).dualAnnihilator) (fun p ↦ (F'' (1 - p)).dualAnnihilator) where
  monotone_W _ _ hab := Submodule.dualAnnihilator_anti (h.monotone_W (by omega))
  antitone_F _ _ hab := Submodule.dualAnnihilator_anti (h.antitone_F (by omega))
  antitone_F'' _ _ hab := Submodule.dualAnnihilator_anti (h.antitone_F'' (by omega))
  W_bot := by
    obtain ⟨k, hk⟩ := h.W_top
    exact ⟨-k - 1, by simp [hk]⟩
  W_top := by
    obtain ⟨k, hk⟩ := h.W_bot
    exact ⟨-k - 1, by simp [hk]⟩
  F_top := by
    obtain ⟨p, hp⟩ := h.F_bot
    exact ⟨1 - p, by simp [hp]⟩
  F''_top := by
    obtain ⟨p, hp⟩ := h.F''_bot
    exact ⟨1 - p, by simp [hp]⟩
  gr_opposed k p := by
    have key := (h.gr_opposed (-k) (1 - p)).of_antiLatticeHom
      (φ := fun U : Submodule ℂ VC ↦ U.dualAnnihilator) Submodule.dualAnnihilator_sup_eq
      Subspace.dualAnnihilator_inf_eq (h.W_le (-k))
    rw [show -(k - 1) - 1 = -k by ring, show 1 - (k + 1 - p) = -k + 1 - (1 - p) by ring,
      ← Submodule.dualAnnihilator_sup_eq, ← Submodule.dualAnnihilator_sup_eq]
    exact key

end IsMixedHodgeTriple

end
