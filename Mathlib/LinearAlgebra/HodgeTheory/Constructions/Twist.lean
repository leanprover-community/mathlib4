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

The Tate twist `V(m)` of a mixed Hodge structure `V` (the tensor product of `V` with the Tate
object `K(m)`) has the same underlying spaces, with $W_k(V(m)) = W_{k+2m}(V)$ and
$F^p(V(m)) = F^{p+m}(V)$. It is implemented by a type synonym `MixedHodge.TateTwist V m`, used
both for `V` and for its complexification `VC`, and identified with `V` by
`MixedHodge.TateTwist.linearEquiv`.

The twist keeps the same structure map `V → VC` and the same conjugation: this is the twist of
an abstract mixed Hodge structure. The twist inside a fixed complexification (with `K`-form
`(2πi)^m • V` and conjugation `(-1)^m • conj`) is a different construction.

## Main definitions

* `MixedHodge.TateTwist V m` : the type synonym, with the shifted filtrations.
* `MixedHodge.TateTwist.linearEquiv R V m : V ≃ₗ[R] TateTwist V m` : the identification with `V`.
* `IsMixedHodge K (TateTwist V m) (TateTwist VC m)`.

## Main statements

* `WeightFiltration.W_tateTwist`, `WeightFiltration.WC_tateTwist`,
  `HodgeFiltration.F_tateTwist`, `HodgeFiltration.Fbar_tateTwist` : the filtrations.
* `Module.BaseChange.ι_tateTwist`, `Module.BaseChange.conj_tateTwist` : the structure map and the
  conjugation.
* `IsComplexMixedHodge.tateTwist` : the twist of a complex mixed Hodge structure, with opposite
  filtration `fun p ↦ F'' (p + m)`. This is a theorem rather than an instance, because instance
  search cannot recognise this opposite filtration in other forms (for instance `F _`).

## References

* [P. Deligne, *Théorie de Hodge II*, 2.1.13][deligne_hodge2]
-/

public section

open Module.BaseChange (ι)

namespace MixedHodge

/-- The Tate twist of `V` by `m`: a type synonym for `V`, carrying shifted filtrations. -/
@[expose] def TateTwist (V : Type*) (_m : ℤ) : Type _ := V

namespace TateTwist

variable {R S V VC : Type*} (m : ℤ)

/-! The algebraic instances on `TateTwist V m` are *reducibly* those of `V` (they are given as
`:= h`, not via `inferInstanceAs`), so that submodules of `V` can be used as submodules of
`TateTwist V m` without casts; this is needed for instance to state the twist of an explicit
opposite filtration `F''` as `fun p ↦ F'' (p + m)`. -/

instance [h : AddCommGroup V] : AddCommGroup (TateTwist V m) := h

instance [Semiring R] [AddCommGroup V] [h : Module R V] : Module R (TateTwist V m) := h

instance [Semiring R] [Semiring S] [SMul R S] [AddCommGroup V] [Module R V] [Module S V]
    [h : IsScalarTower R S V] : IsScalarTower R S (TateTwist V m) := h

variable (R V) in
/-- The identification of `V` with its Tate twist `TateTwist V m`. -/
def linearEquiv [Semiring R] [AddCommGroup V] [Module R V] : V ≃ₗ[R] TateTwist V m :=
  .refl R V

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC]

instance [Algebra K ℂ] [IsScalarTower K ℂ VC] [h : Module.BaseChange K V ℂ VC] :
    Module.BaseChange K (TateTwist V m) ℂ (TateTwist VC m) := h

instance [WeightFiltration K V] : WeightFiltration K (TateTwist V m) :=
  .ofMonotone (fun k ↦ WeightFiltration.W K V (k + 2 * m))
    (fun _ _ h ↦ WeightFiltration.W_mono (by omega))
    (by
      obtain ⟨k, hk⟩ := WeightFiltration.exists_W_eq_bot K V
      exact ⟨k - 2 * m, by rwa [sub_add_cancel]⟩)
    (by
      obtain ⟨k, hk⟩ := WeightFiltration.exists_W_eq_top K V
      exact ⟨k - 2 * m, by rwa [sub_add_cancel]⟩)

instance [HodgeFiltration VC] : HodgeFiltration (TateTwist VC m) :=
  .ofAntitone (fun p ↦ HodgeFiltration.F VC (p + m))
    (fun _ _ h ↦ HodgeFiltration.F_anti (by omega))
    (by
      obtain ⟨p, hp⟩ := HodgeFiltration.exists_F_eq_top VC
      exact ⟨p - m, by rwa [sub_add_cancel]⟩)
    (by
      obtain ⟨p, hp⟩ := HodgeFiltration.exists_F_eq_bot VC
      exact ⟨p - m, by rwa [sub_add_cancel]⟩)

end TateTwist

end MixedHodge

open MixedHodge TateTwist

variable {K V VC : Type*} (m : ℤ) [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC]

@[simp]
theorem WeightFiltration.W_tateTwist [WeightFiltration K V] (k : ℤ) :
    W K (TateTwist V m) k =
      (W K V (k + 2 * m)).map (linearEquiv K V m : V →ₗ[K] TateTwist V m) := by
  ext x
  rw [Submodule.mem_map_equiv]
  rfl

@[simp]
theorem HodgeFiltration.F_tateTwist [HodgeFiltration VC] (p : ℤ) :
    F (TateTwist VC m) p =
      (F VC (p + m)).map (linearEquiv ℂ VC m : VC →ₗ[ℂ] TateTwist VC m) := by
  ext x
  rw [Submodule.mem_map_equiv]
  rfl

section

variable [Algebra K ℂ] [IsScalarTower K ℂ VC] [Module.BaseChange K V ℂ VC]

@[simp]
theorem Module.BaseChange.ι_tateTwist (v : V) :
    (ι K ℂ (linearEquiv K V m v) : TateTwist VC m) = linearEquiv ℂ VC m (ι K ℂ v : VC) := (rfl)

@[simp]
theorem WeightFiltration.WC_tateTwist [WeightFiltration K V] (k : ℤ) :
    WC K (TateTwist V m) (TateTwist VC m) k =
      (WC K V VC (k + 2 * m)).map (linearEquiv ℂ VC m : VC →ₗ[ℂ] TateTwist VC m) := by
  ext x
  rw [Submodule.mem_map_equiv, WC_def, WC_def]
  rfl

/-- The Tate twist of a complex mixed Hodge structure, with opposite filtration
`fun p ↦ F'' (p + m)`. -/
theorem IsComplexMixedHodge.tateTwist [WeightFiltration K V] [HodgeFiltration VC]
    {F'' : ℤ → Submodule ℂ VC} (h : IsComplexMixedHodge K V VC F'') :
    IsComplexMixedHodge K (TateTwist V m) (TateTwist VC m) (fun p ↦ F'' (p + m)) where
  triple := by
    have hW : WeightFiltration.WC K (TateTwist V m) (TateTwist VC m) =
        fun k ↦ WeightFiltration.WC K V VC (k + 2 * m) :=
      funext fun k ↦ by rw [WeightFiltration.WC_def, WeightFiltration.WC_def]; rfl
    rw [hW]
    exact h.triple.twist m

end

section

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower K ℂ VC]
  [Module.BaseChange K V ℂ VC]

@[simp]
theorem Module.BaseChange.conj_tateTwist (x : VC) :
    conj K (TateTwist V m) (linearEquiv ℂ VC m x) = linearEquiv ℂ VC m (conj K V x) :=
  (map_conj (f := (linearEquiv K V m : V →ₗ[K] TateTwist V m))
    (g := (linearEquiv ℂ VC m : VC →ₗ[ℂ] TateTwist VC m)) (fun _ ↦ rfl) x).symm

variable [HodgeFiltration VC]

@[simp]
theorem HodgeFiltration.Fbar_tateTwist (p : ℤ) :
    Fbar K (TateTwist V m) (TateTwist VC m) p =
      (Fbar K V VC (p + m)).map (linearEquiv ℂ VC m : VC →ₗ[ℂ] TateTwist VC m) := by
  ext x
  rw [Submodule.mem_map_equiv, Fbar_def, Fbar_def]
  rfl

instance MixedHodge.TateTwist.instIsMixedHodge [WeightFiltration K V] [h : IsMixedHodge K V VC] :
    IsMixedHodge K (TateTwist V m) (TateTwist VC m) := by
  have hFbar : HodgeFiltration.Fbar K (TateTwist V m) (TateTwist VC m) =
      fun p ↦ HodgeFiltration.Fbar K V VC (p + m) :=
    funext fun p ↦ by rw [HodgeFiltration.Fbar_def, HodgeFiltration.Fbar_def]; rfl
  rw [isMixedHodge_iff_isComplexMixedHodge, hFbar]
  exact (isMixedHodge_iff_isComplexMixedHodge.1 h).tateTwist m

end
