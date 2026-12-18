/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Defs

/-!
# Constructions of mixed Hodge triples

The axioms of a mixed Hodge triple for the standard constructions: Tate objects, Tate twists,
products and duals. The mixed Hodge structures built from these constructions only have to
identify their filtrations with the ones below.

## Main statements

* `IsMixedHodgeTriple.tate m` : the Tate triple of weight `-2m` and type `(-m, -m)`.
* `IsMixedHodgeTriple.deligneI_tate`, `IsMixedHodgeTriple.deligneI_tate_of_ne` : its Deligne
  splitting is concentrated in type `(-m, -m)`.
* `IsMixedHodgeTriple.twist` : the Tate twist `(WC (· + 2m), F (· + m), F'' (· + m))`.
* `IsMixedHodgeTriple.prod` : the componentwise product of two triples of submodules.
* `IsMixedHodgeTriple.dual` : the dual triple `(WC (-k-1))^⊥`, `(F (1-p))^⊥`, `(F'' (1-p))^⊥`
  on `Module.Dual K VC`. No finiteness hypothesis is needed.

## References

The conventions for Tate objects and duals are those of
[P. Deligne, *Théorie de Hodge II*, 2.1.13 and 1.1.6][deligne_hodge2] and
[C. Peters, J. Steenbrink, *Mixed Hodge Structures*, Chapter 3][peters_steenbrink2008].
-/

public section

namespace IsMixedHodgeTriple

/-! ### Tate triple -/

section Tate

variable {α : Type*} [Lattice α] [BoundedOrder α]

/-- The Tate triple of weight `-2m` and Hodge type `(-m, -m)`: the weight filtration jumps
from `⊥` to `⊤` at `-2m`, and both Hodge filtrations jump from `⊤` to `⊥` after `-m`. -/
theorem tate (m : ℤ) :
    IsMixedHodgeTriple (α := α)
      (fun k ↦ if -2 * m ≤ k then ⊤ else ⊥)
      (fun p ↦ if p ≤ -m then ⊤ else ⊥)
      (fun p ↦ if p ≤ -m then ⊤ else ⊥) where
  monotone_W := monotone_ite_le_top_bot _
  antitone_F := antitone_ite_le_top_bot _
  antitone_F'' := antitone_ite_le_top_bot _
  exists_W_eq_bot := ⟨-2 * m - 1, ite_eq_right (by omega)⟩
  exists_W_eq_top := ⟨-2 * m, ite_eq_left le_rfl⟩
  exists_F_eq_top := ⟨-m, ite_eq_left le_rfl⟩
  exists_F''_eq_top := ⟨-m, ite_eq_left le_rfl⟩
  gr_opposed k p := by
    simp only [isOppModulo_iff]
    split_ifs <;> first | (exfalso; omega) | simp

/-- Deligne's subspace $I^{-m,-m}$ of the Tate triple of weight `-2m` is everything. -/
theorem deligneI_tate {α : Type*} [CompleteLattice α] (m : ℤ) :
    deligneI (α := α) (fun k ↦ if -2 * m ≤ k then ⊤ else ⊥) (fun p ↦ if p ≤ -m then ⊤ else ⊥)
      (fun p ↦ if p ≤ -m then ⊤ else ⊥) (-m) (-m) = ⊤ := by
  simp [deligneI_def, ← two_mul]

/-- Deligne's subspaces $I^{p,q}$ of the Tate triple of weight `-2m` vanish for
`(p, q) ≠ (-m, -m)`. With `deligneI_tate`, the Tate triple is concentrated in type `(-m, -m)`. -/
theorem deligneI_tate_of_ne {α : Type*} [CompleteLattice α] (m : ℤ) {p q : ℤ}
    (hpq : p ≠ -m ∨ q ≠ -m) :
    deligneI (α := α) (fun k ↦ if -2 * m ≤ k then ⊤ else ⊥) (fun p ↦ if p ≤ -m then ⊤ else ⊥)
      (fun p ↦ if p ≤ -m then ⊤ else ⊥) p q = ⊥ := by
  simp only [deligneI_def]
  by_cases hp : p ≤ -m
  · by_cases hw : -2 * m ≤ p + q
    · have hq : ¬ q ≤ -m := by omega
      simp only [hp, hw, hq, ↓reduceIte, top_inf_eq, bot_inf_eq, bot_sup_eq]
      refine le_bot_iff.1 (iSup_le fun j ↦ ?_)
      split_ifs <;> simp_all; omega
    · simp only [hw, ↓reduceIte, inf_bot_eq, bot_inf_eq]
  · simp [hp]

end Tate

/-! ### Tate twist -/

variable {α : Type*} [Lattice α] [BoundedOrder α] {WC F F'' : ℤ → α}

/-- The Tate twist of a mixed Hodge triple by `m`: `(WC (· + 2m), F (· + m), F'' (· + m))`. -/
theorem twist (h : IsMixedHodgeTriple WC F F'') (m : ℤ) :
    IsMixedHodgeTriple (fun k ↦ WC (k + 2 * m)) (fun p ↦ F (p + m)) (fun p ↦ F'' (p + m)) where
  monotone_W _ _ hab := h.monotone_W (by omega)
  antitone_F _ _ hab := h.antitone_F (by omega)
  antitone_F'' _ _ hab := h.antitone_F'' (by omega)
  exists_W_eq_bot := by
    obtain ⟨k, hk⟩ := h.exists_W_eq_bot
    exact ⟨k - 2 * m, by simpa using hk⟩
  exists_W_eq_top := by
    obtain ⟨k, hk⟩ := h.exists_W_eq_top
    exact ⟨k - 2 * m, by simpa using hk⟩
  exists_F_eq_top := by
    obtain ⟨p, hp⟩ := h.exists_F_eq_top
    exact ⟨p - m, by simpa using hp⟩
  exists_F''_eq_top := by
    obtain ⟨p, hp⟩ := h.exists_F''_eq_top
    exact ⟨p - m, by simpa using hp⟩
  gr_opposed k p := by
    have key := h.gr_opposed (k + 2 * m) (p + m)
    rwa [show k + 2 * m + 1 - (p + m) = k + 1 - p + m by ring,
      show k + 2 * m - 1 = k - 1 + 2 * m by ring] at key

/-! ### Products -/

section Prod

variable {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']
  {WC F F'' : ℤ → Submodule R M} {WC' F' F''' : ℤ → Submodule R M'}

/-- The product of two mixed Hodge triples, with componentwise filtrations. -/
theorem prod (h : IsMixedHodgeTriple WC F F'') (h' : IsMixedHodgeTriple WC' F' F''') :
    IsMixedHodgeTriple (fun k ↦ (WC k).prod (WC' k)) (fun p ↦ (F p).prod (F' p))
      (fun p ↦ (F'' p).prod (F''' p)) where
  monotone_W _ _ hab := Submodule.prod_mono (h.monotone_W hab) (h'.monotone_W hab)
  antitone_F _ _ hab := Submodule.prod_mono (h.antitone_F hab) (h'.antitone_F hab)
  antitone_F'' _ _ hab := Submodule.prod_mono (h.antitone_F'' hab) (h'.antitone_F'' hab)
  exists_W_eq_bot := by
    obtain ⟨k, hk, hk'⟩ := h.monotone_W.exists_eq_bot_and_eq_bot h'.monotone_W
      h.exists_W_eq_bot h'.exists_W_eq_bot
    exact ⟨k, by simp [hk, hk']⟩
  exists_W_eq_top := by
    obtain ⟨k, hk, hk'⟩ := h.monotone_W.exists_eq_top_and_eq_top h'.monotone_W
      h.exists_W_eq_top h'.exists_W_eq_top
    exact ⟨k, by simp [hk, hk']⟩
  exists_F_eq_top := by
    obtain ⟨p, hp, hp'⟩ := h.antitone_F.exists_eq_top_and_eq_top h'.antitone_F
      h.exists_F_eq_top h'.exists_F_eq_top
    exact ⟨p, by simp [hp, hp']⟩
  exists_F''_eq_top := by
    obtain ⟨p, hp, hp'⟩ := h.antitone_F''.exists_eq_top_and_eq_top h'.antitone_F''
      h.exists_F''_eq_top h'.exists_F''_eq_top
    exact ⟨p, by simp [hp, hp']⟩
  gr_opposed k p := by
    obtain ⟨h₁, h₂⟩ := isOppModulo_iff.1 (h.gr_opposed k p)
    obtain ⟨h₁', h₂'⟩ := isOppModulo_iff.1 (h'.gr_opposed k p)
    rw [isOppModulo_iff]
    constructor <;>
      simp only [Submodule.prod_inf_prod, Submodule.prod_sup_prod, h₁, h₂, h₁', h₂']

end Prod

/-! ### Duals -/

section Dual

variable {K VC : Type*} [Field K] [AddCommGroup VC] [Module K VC] {WC F F'' : ℤ → Submodule K VC}

/-- The dual of a mixed Hodge triple, on `Module.Dual K VC`: the weight filtration is
`k ↦ (WC (-k-1)).dualAnnihilator` and the Hodge filtrations are `p ↦ (F (1-p)).dualAnnihilator`
and `p ↦ (F'' (1-p)).dualAnnihilator`. -/
theorem dual (h : IsMixedHodgeTriple WC F F'') :
    IsMixedHodgeTriple (fun k ↦ (WC (-k - 1)).dualAnnihilator)
      (fun p ↦ (F (1 - p)).dualAnnihilator) (fun p ↦ (F'' (1 - p)).dualAnnihilator) where
  monotone_W _ _ hab := Submodule.dualAnnihilator_anti (h.monotone_W (by omega))
  antitone_F _ _ hab := Submodule.dualAnnihilator_anti (h.antitone_F (by omega))
  antitone_F'' _ _ hab := Submodule.dualAnnihilator_anti (h.antitone_F'' (by omega))
  exists_W_eq_bot := by
    obtain ⟨k, hk⟩ := h.exists_W_eq_top
    exact ⟨-k - 1, by simp [hk]⟩
  exists_W_eq_top := by
    obtain ⟨k, hk⟩ := h.exists_W_eq_bot
    exact ⟨-k - 1, by simp [hk]⟩
  exists_F_eq_top := by
    obtain ⟨p, hp⟩ := h.exists_F_eq_bot
    exact ⟨1 - p, by simp [hp]⟩
  exists_F''_eq_top := by
    obtain ⟨p, hp⟩ := h.exists_F''_eq_bot
    exact ⟨1 - p, by simp [hp]⟩
  gr_opposed k p := by
    have key := (h.gr_opposed (-k) (1 - p)).map_anti
      (φ := fun U : Submodule K VC ↦ U.dualAnnihilator) Submodule.dualAnnihilator_sup_eq
      Subspace.dualAnnihilator_inf_eq (h.W_sub_one_le (-k))
    rw [show -(k - 1) - 1 = -k by ring, show 1 - (k + 1 - p) = -k + 1 - (1 - p) by ring,
      ← Submodule.dualAnnihilator_sup_eq, ← Submodule.dualAnnihilator_sup_eq]
    exact key

end Dual

end IsMixedHodgeTriple

end
