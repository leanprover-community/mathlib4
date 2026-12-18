/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Real.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Constructions

/-!
# Tate twists of mixed Hodge structures

The Tate twist `V(m) = V ⊗ K(m)` of a mixed Hodge structure `V` has the same underlying spaces,
with `W_k(V(m)) = W_{k+2m}(V)` and `F^p(V(m)) = F^{p+m}(V)`. It is implemented by a type synonym
`MixedHodge.TateTwist V m`, used both for `V` and for its complexification `VC`.

The twist keeps the same structure map `V → VC` and the same conjugation: this is the twist of
an abstract mixed Hodge structure. The twist inside a fixed complexification (with lattice
`(2πi)^m • V` and conjugation `(-1)^m • conj`) is a different construction.

## Main definitions

* `MixedHodge.TateTwist V m` : the type synonym, with the shifted filtrations.
* `IsComplexMixedHodge K (TateTwist V m) (TateTwist VC m) (fun p ↦ F'' (p + m))` and
  `IsMixedHodge K (TateTwist V m) (TateTwist VC m)`.

## References

* [P. Deligne, *Théorie de Hodge II*][deligne_hodge2]
-/

public section

open Module.BaseChange (ι)

namespace MixedHodge

/-- The Tate twist of `V` by `m`: a type synonym for `V`, carrying shifted filtrations. -/
@[expose] def TateTwist (V : Type*) (_m : ℤ) : Type _ := V

namespace TateTwist

variable {R S V VC : Type*} (m : ℤ)

/-- The identification of `TateTwist V m` with `V`. -/
@[expose] def equiv : V ≃ TateTwist V m := Equiv.refl _

/-! The algebraic instances on `TateTwist V m` are *reducibly* those of `V` (they are given as
`:= h`, not via `inferInstanceAs`), so that submodules of `V` can be used as submodules of
`TateTwist V m` without casts; this is needed for instance to state the twist of an explicit
opposite filtration `F''` as `fun p ↦ F'' (p + m)`. -/

instance [h : AddCommGroup V] : AddCommGroup (TateTwist V m) := h

instance [Semiring R] [AddCommGroup V] [h : Module R V] : Module R (TateTwist V m) := h

instance [Semiring R] [Semiring S] [SMul R S] [AddCommGroup V] [Module R V] [Module S V]
    [h : IsScalarTower R S V] : IsScalarTower R S (TateTwist V m) := h

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC]

instance [Algebra K ℂ] [IsScalarTower K ℂ VC] [h : Module.BaseChange K V ℂ VC] :
    Module.BaseChange K (TateTwist V m) ℂ (TateTwist VC m) := h

instance [WeightFiltration K V] : WeightFiltration K (TateTwist V m) :=
  .ofMonotone (fun k ↦ WeightFiltration.W K V (k + 2 * m))
    (fun _ _ h ↦ WeightFiltration.W_mono (by omega))
    (by
      obtain ⟨k, hk⟩ := WeightFiltration.exists_W_eq_bot K V
      exact ⟨k - 2 * m, by simp only [sub_add_cancel]; exact hk⟩)
    (by
      obtain ⟨k, hk⟩ := WeightFiltration.exists_W_eq_top K V
      exact ⟨k - 2 * m, by simp only [sub_add_cancel]; exact hk⟩)

instance [HodgeFiltration VC] : HodgeFiltration (TateTwist VC m) :=
  .ofAntitone (fun p ↦ HodgeFiltration.F VC (p + m))
    (fun _ _ h ↦ HodgeFiltration.F_anti (by omega))
    (by
      obtain ⟨p, hp⟩ := HodgeFiltration.exists_F_eq_top VC
      exact ⟨p - m, by simp only [sub_add_cancel]; exact hp⟩)
    (by
      obtain ⟨p, hp⟩ := HodgeFiltration.exists_F_eq_bot VC
      exact ⟨p - m, by simp only [sub_add_cancel]; exact hp⟩)

@[simp]
theorem W_apply [WeightFiltration K V] (k : ℤ) :
    WeightFiltration.W K (TateTwist V m) k = WeightFiltration.W K V (k + 2 * m) := (rfl)

@[simp]
theorem F_apply [HodgeFiltration VC] (p : ℤ) :
    HodgeFiltration.F (TateTwist VC m) p = HodgeFiltration.F VC (p + m) := (rfl)

@[simp]
theorem WC_apply [Algebra K ℂ] [IsScalarTower K ℂ VC] [Module.BaseChange K V ℂ VC]
    [WeightFiltration K V] (k : ℤ) :
    WeightFiltration.WC K (TateTwist V m) (TateTwist VC m) k =
      WeightFiltration.WC K V VC (k + 2 * m) := by
  rw [WeightFiltration.WC_def, WeightFiltration.WC_def]
  rfl

@[simp]
theorem Fbar_apply [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
    [Module.BaseChange K V ℂ VC] [HodgeFiltration VC] (p : ℤ) :
    HodgeFiltration.Fbar K (TateTwist V m) (TateTwist VC m) p =
      HodgeFiltration.Fbar K V VC (p + m) := by
  rw [HodgeFiltration.Fbar_def, HodgeFiltration.Fbar_def]
  rfl

theorem WC_eq [Algebra K ℂ] [IsScalarTower K ℂ VC] [Module.BaseChange K V ℂ VC]
    [WeightFiltration K V] :
    WeightFiltration.WC K (TateTwist V m) (TateTwist VC m) =
      fun k ↦ WeightFiltration.WC K V VC (k + 2 * m) :=
  funext (WC_apply m)

theorem F_eq [HodgeFiltration VC] :
    HodgeFiltration.F (TateTwist VC m) = fun p ↦ HodgeFiltration.F VC (p + m) :=
  funext (F_apply m)

theorem Fbar_eq [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
    [Module.BaseChange K V ℂ VC] [HodgeFiltration VC] :
    HodgeFiltration.Fbar K (TateTwist V m) (TateTwist VC m) =
      fun p ↦ HodgeFiltration.Fbar K V VC (p + m) :=
  funext (Fbar_apply m)

instance [Algebra K ℂ] [IsScalarTower K ℂ VC] [Module.BaseChange K V ℂ VC] [WeightFiltration K V]
    [HodgeFiltration VC] {F'' : ℤ → Submodule ℂ VC} [h : IsComplexMixedHodge K V VC F''] :
    IsComplexMixedHodge K (TateTwist V m) (TateTwist VC m) (fun p ↦ F'' (p + m)) where
  triple := by
    rw [WC_eq, F_eq]
    exact h.triple.twist m

instance [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
    [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
    [h : IsMixedHodge K V VC] :
    IsMixedHodge K (TateTwist V m) (TateTwist VC m) where
  triple := by
    rw [WC_eq (K := K) (V := V) (VC := VC) m, F_eq, Fbar_eq]
    exact h.triple.twist m

end TateTwist

end MixedHodge

end
