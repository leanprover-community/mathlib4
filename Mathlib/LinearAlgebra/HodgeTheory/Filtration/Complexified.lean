/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Complex.Model
public import Mathlib.LinearAlgebra.HodgeTheory.Filtration.Basic

/-!
# Complexified weight filtration and conjugate Hodge filtration

Given a complex model `VC` of a `K`-vector space `V` with a weight filtration `W`, the weight
filtration extends to `VC` by taking `ℂ`-spans. Given a complexification with a Hodge filtration
`F` on `VC`, the conjugate filtration is the image of `F` under complex conjugation. These are
the filtrations entering the axioms of mixed Hodge structures with a `K`-form.

## Main definitions

* `ComplexModel.weightC K V k` : the complexified weight filtration, the `ℂ`-span of `W_k`.
* `Complexification.conjF K V p` : the conjugate Hodge filtration `conj (F^p)`.

## Main statements

* `Complexification.mem_conjF` : `x ∈ conjF K V p ↔ conj x ∈ F^p`.
* `ComplexModel.map_weightC_le`, `Complexification.map_conjF_le` : complexifications of maps
  respecting the filtrations respect the complexified filtrations.
-/

public section

open ComplexModel (ι)

namespace ComplexModel

variable {K V VC : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
  [ComplexModel K V VC] [WeightFiltration K V]

variable (K V) in
/-- The complexified weight filtration: the extension of `W_k` to `VC`. -/
def weightC (k : ℤ) : Submodule ℂ VC :=
  extend (WeightFiltration.W K V k)

theorem weightC_def (k : ℤ) :
    weightC K V k = extend (VC := VC) (WeightFiltration.W K V k) := (rfl)

theorem weightC_eq_span (k : ℤ) :
    weightC K V k = Submodule.span ℂ (ι K (VC := VC) '' (WeightFiltration.W K V k : Set V)) := by
  rw [weightC_def, extend_eq]

theorem ι_mem_weightC {k : ℤ} {v : V} (hv : v ∈ WeightFiltration.W K V k) :
    ι K v ∈ weightC K V (VC := VC) k :=
  (weightC_def (K := K) (V := V) (VC := VC) k) ▸ toExt_mem_extend hv

variable (K V VC) in
theorem monotone_weightC : Monotone (weightC K V (VC := VC)) :=
  fun _ _ h ↦ by simpa only [weightC_def] using extend.monotone (WeightFiltration.monotone K V h)

@[gcongr]
theorem weightC_mono {k l : ℤ} (h : k ≤ l) : weightC K V (VC := VC) k ≤ weightC K V l :=
  monotone_weightC K V VC h

/-- A `ℂ`-linear map compatible with `ι` along a map respecting the weight filtrations respects
the complexified weight filtrations. -/
theorem map_weightC_le {V' VC' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup VC']
    [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC'] [ComplexModel K V' VC']
    [WeightFiltration K V'] {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K v) = ι K (f v)) {k : ℤ}
    (hf : (WeightFiltration.W K V k).map f ≤ WeightFiltration.W K V' k) :
    (weightC K V (VC := VC) k).map g ≤ weightC K V' k :=
  by simpa only [weightC_def] using map_extend_le hg hf

end ComplexModel

namespace Complexification

variable {K V VC : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
  [Complexification K V VC] [HodgeFiltration VC]

variable (K V) in
/-- The conjugate Hodge filtration: the image of `F^p` under complex conjugation. -/
def conjF (p : ℤ) : Submodule ℂ VC :=
  (HodgeFiltration.F VC p).map (conjEquiv (K := K) (V := V) (VC := VC)).toLinearMap

theorem conjF_def (p : ℤ) :
    conjF K V p = (HodgeFiltration.F VC p).map (conjEquiv (K := K) (V := V)).toLinearMap := (rfl)

@[simp]
theorem mem_conjF {p : ℤ} {x : VC} :
    x ∈ conjF K V p ↔ conjEquiv (K := K) (V := V) x ∈ HodgeFiltration.F VC p := by
  rw [conjF_def, Submodule.mem_map_equiv, conjEquiv_symm_apply]

variable (K V VC) in
theorem antitone_conjF : Antitone (conjF K V (VC := VC)) :=
  fun _ _ h ↦ by simpa only [conjF_def] using Submodule.map_mono (HodgeFiltration.antitone VC h)

@[gcongr]
theorem conjF_anti {p q : ℤ} (h : p ≤ q) : conjF K V (VC := VC) q ≤ conjF K V p :=
  antitone_conjF K V VC h

/-- A `ℂ`-linear map compatible with `ι` respects the conjugate Hodge filtrations, provided it
respects the Hodge filtrations. -/
theorem map_conjF_le {V' VC' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup VC']
    [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC'] [Complexification K V' VC']
    [HodgeFiltration VC'] {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K v) = ι K (f v)) {p : ℤ}
    (hF : (HodgeFiltration.F VC p).map g ≤ HodgeFiltration.F VC' p) :
    (conjF K V p).map g ≤ conjF K V' p := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [mem_conjF] at hx ⊢
  rw [← map_conjEquiv hg]
  exact hF ⟨_, hx, rfl⟩

end Complexification

end
