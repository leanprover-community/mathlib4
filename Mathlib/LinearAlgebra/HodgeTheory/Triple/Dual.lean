/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Defs

/-!
# Duals of mixed Hodge triples

## Main statements

* `IsMixedHodgeTriple.dual` : the dual triple `(WC (-k-1))^⊥`, `(F (1-p))^⊥`, `(F'' (1-p))^⊥`
  on `Module.Dual K VC`. No finiteness hypothesis is needed.

## References

The conventions for duals are those of
[P. Deligne, *Théorie de Hodge II*, 1.1.6][deligne_hodge2] and
[C. Peters, J. Steenbrink, *Mixed Hodge Structures*, Chapter 3][peters_steenbrink2008].
-/

public section

namespace IsMixedHodgeTriple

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
