/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Complex.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Real.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Constructions

/-!
# Tate twists of mixed Hodge structures

The Tate twist `V(m)` of a mixed Hodge structure `V` has the same underlying spaces, with
`W_k(V(m)) = W_{k+2m}(V)` and `F^p(V(m)) = F^{p+m}(V)`.  It is implemented by a type synonym
`TateTwist V m`, used both for `V` and for its complex model `VC`.

The twist is *abstract*: it keeps the same `toExt` and the same conjugation.  The twist that is
embedded in a fixed complex model (lattice `(2πi)^m • L`, conjugation `(-1)^m • conj`) is a
different construction.

## Main definitions

* `TateTwist V m` : the type synonym.
* `WeightFiltration K (TateTwist V m)` and `HodgeFiltration (TateTwist VC m)` : the shifted
  filtrations; `W` and `F` unfold by `rfl` (`TateTwist.W_apply`, `TateTwist.F_apply`).
* `IsComplexMixedHodge K (TateTwist V m) (TateTwist VC m) (fun p ↦ F'' (p + m))` and
  `IsMixedHodge K (TateTwist V m) (TateTwist VC m)`.
-/

@[expose] public section

/-- The Tate twist of `V` by `m`: a type synonym for `V`, carrying shifted filtrations. -/
def TateTwist (V : Type*) (_m : ℤ) : Type _ := V

namespace TateTwist

variable {R S V VC : Type*} (m : ℤ)

/-- The identification of `TateTwist V m` with `V`. -/
def equiv : V ≃ TateTwist V m := Equiv.refl _

instance [h : AddCommGroup V] : AddCommGroup (TateTwist V m) := h

instance [Semiring R] [AddCommGroup V] [h : Module R V] : Module R (TateTwist V m) := h

instance [Semiring R] [Semiring S] [SMul R S] [AddCommGroup V] [Module R V] [Module S V]
    [h : IsScalarTower R S V] : IsScalarTower R S (TateTwist V m) := h

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC]

instance [Algebra K ℂ] [IsScalarTower K ℂ VC] [h : ComplexModel K V VC] :
    ComplexModel K (TateTwist V m) (TateTwist VC m) := h

instance [Algebra K ℝ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
    [h : Complexification K V VC] :
    Complexification K (TateTwist V m) (TateTwist VC m) := h

instance [WeightFiltration K V] : WeightFiltration K (TateTwist V m) where
  toHom := ⟨fun k ↦ WeightFiltration.W (K := K) (V := V) (k + 2 * m),
    fun _ _ h ↦ WeightFiltration.monotone (by simpa using h)⟩
  exists_eq_bot := by
    obtain ⟨k, hk⟩ := WeightFiltration.exists_eq_bot (K := K) (V := V)
    exact ⟨k - 2 * m, show WeightFiltration.W (K := K) (V := V) (k - 2 * m + 2 * m) = ⊥ by
      rw [sub_add_cancel]; exact hk⟩
  exists_eq_top := by
    obtain ⟨k, hk⟩ := WeightFiltration.exists_eq_top (K := K) (V := V)
    exact ⟨k - 2 * m, show WeightFiltration.W (K := K) (V := V) (k - 2 * m + 2 * m) = ⊤ by
      rw [sub_add_cancel]; exact hk⟩

instance [HodgeFiltration VC] : HodgeFiltration (TateTwist VC m) where
  toHom := ⟨fun p ↦ HodgeFiltration.F (VC := VC) (OrderDual.ofDual p + m),
    fun _ _ h ↦ HodgeFiltration.antitone (by simpa using OrderDual.ofDual_le_ofDual.2 h)⟩
  exists_eq_top := by
    obtain ⟨p, hp⟩ := HodgeFiltration.exists_eq_top (VC := VC)
    exact ⟨p - m, show HodgeFiltration.F (VC := VC) (p - m + m) = ⊤ by
      rw [sub_add_cancel]; exact hp⟩
  exists_eq_bot := by
    obtain ⟨p, hp⟩ := HodgeFiltration.exists_eq_bot (VC := VC)
    exact ⟨p - m, show HodgeFiltration.F (VC := VC) (p - m + m) = ⊥ by
      rw [sub_add_cancel]; exact hp⟩

theorem W_apply [WeightFiltration K V] (k : ℤ) :
    WeightFiltration.W (K := K) (V := TateTwist V m) k =
      WeightFiltration.W (K := K) (V := V) (k + 2 * m) := rfl

theorem F_apply [HodgeFiltration VC] (p : ℤ) :
    HodgeFiltration.F (VC := TateTwist VC m) p = HodgeFiltration.F (VC := VC) (p + m) := rfl

instance [Algebra K ℂ] [IsScalarTower K ℂ VC] [ComplexModel K V VC] [WeightFiltration K V]
    [HodgeFiltration VC] {F'' : ℤ → Submodule ℂ VC} [h : IsComplexMixedHodge K V VC F''] :
    IsComplexMixedHodge K (TateTwist V m) (TateTwist VC m) (fun p ↦ F'' (p + m)) :=
  ⟨h.triple.twist m⟩

instance [Algebra K ℝ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
    [Complexification K V VC] [WeightFiltration K V] [HodgeFiltration VC]
    [h : IsMixedHodge K V VC] :
    IsMixedHodge K (TateTwist V m) (TateTwist VC m) :=
  ⟨h.triple.twist m⟩

end TateTwist

end
