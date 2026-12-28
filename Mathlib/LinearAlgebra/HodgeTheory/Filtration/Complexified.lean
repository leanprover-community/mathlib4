/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Complex.BaseChange
public import Mathlib.LinearAlgebra.HodgeTheory.Filtration.Basic

/-!
# Complexified weight filtration and conjugate Hodge filtration

Let `VC` be a complexification of a `K`-vector space `V` (`[Module.BaseChange K V ℂ VC]`). A weight
filtration `W` on `V` extends to the filtration $W_ℂ$ of `VC` by the `ℂ`-spans of its pieces. If
`K → ℂ` factors through `ℝ` and `VC` carries a Hodge filtration `F`, the conjugate filtration
$\bar F$ is the image of `F` under complex conjugation. These are the filtrations entering the
axioms of mixed Hodge structures with a `K`-form.

## Main definitions

* `WeightFiltration.WC K V VC k` : the complexified weight filtration $W_ℂ$, the `ℂ`-span of
  `W_k`.
* `HodgeFiltration.Fbar K V VC p` : the conjugate Hodge filtration $\bar F^p = \overline{F^p}$.

## Main statements

* `WeightFiltration.WC_tensorProduct` : for `VC = ℂ ⊗[K] V`, $W_ℂ$ is `Submodule.baseChange`;
  in general $W_ℂ$ is its analogue for an abstract base change.
* `WeightFiltration.WC_eq_top`, `WeightFiltration.WC_eq_bot` : $W_ℂ$ is `⊤` or `⊥` where `W` is.
* `HodgeFiltration.mem_Fbar` : $x \in \bar F^p \iff \bar x \in F^p$.
* `WeightFiltration.map_WC_le`, `HodgeFiltration.map_Fbar_le` : complexifications of maps
  respecting the filtrations respect the complexified filtrations.

## References

The names and statements follow the earlier formalization of mixed Hodge structures in the
Tau Ceti project (`TauCeti.Hodge.MixedHodgeStructure`, in
`TauCeti/Geometry/Hodge/Mixed/Basic.lean`, commit `ee9a02b7`), where `Fbar` is called `conjF`.
-/

public section

open Module.BaseChange (ι)
open scoped TensorProduct

namespace WeightFiltration

variable {K V VC : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
  [Module.BaseChange K V ℂ VC] [WeightFiltration K V]

variable (K V VC) in
/-- The complexified weight filtration $W_ℂ$: the `ℂ`-span of the image of `W_k` in `VC`. -/
def WC (k : ℤ) : Submodule ℂ VC :=
  Submodule.span ℂ (ι K ℂ '' (W K V k : Set V))

theorem WC_def (k : ℤ) : WC K V VC k = Submodule.span ℂ (ι K ℂ '' (W K V k : Set V)) := (rfl)

/-- For the complexification `ℂ ⊗[K] V`, $W_ℂ$ is the base change `Submodule.baseChange` of
`W`. -/
theorem WC_tensorProduct (k : ℤ) : WC K V (ℂ ⊗[K] V) k = (W K V k).baseChange ℂ :=
  Module.BaseChange.span_image_ι_tensorProduct _

theorem ι_mem_WC {k : ℤ} {v : V} (hv : v ∈ W K V k) : ι K ℂ v ∈ WC K V VC k :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem WC_eq_top {k : ℤ} (h : W K V k = ⊤) : WC K V VC k = ⊤ := by
  rw [WC_def, h, Submodule.top_coe, Set.image_univ, Module.BaseChange.span_range_ι]

theorem WC_eq_bot {k : ℤ} (h : W K V k = ⊥) : WC K V VC k = ⊥ := by
  simp [WC_def, h]

variable (K V VC) in
theorem monotone_WC : Monotone (WC K V VC) :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 (W_mono h)))

@[gcongr]
theorem WC_mono {k l : ℤ} (h : k ≤ l) : WC K V VC k ≤ WC K V VC l :=
  monotone_WC K V VC h

/-- A `ℂ`-linear map compatible with `ι` along a map respecting the weight filtrations respects
the complexified weight filtrations. -/
theorem map_WC_le {V' VC' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup VC']
    [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC'] [Module.BaseChange K V' ℂ VC']
    [WeightFiltration K V'] {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K ℂ v) = ι K ℂ (f v)) {k : ℤ} (hf : (W K V k).map f ≤ W K V' k) :
    (WC K V VC k).map g ≤ WC K V' VC' k := by
  rw [WC_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [hg]
  exact ι_mem_WC (hf ⟨v, hv, rfl⟩)

end WeightFiltration

namespace HodgeFiltration

open Module.BaseChange (conjₛₗ conjₛₗ_symm_apply map_conjₛₗ)

variable {K V VC : Type*} [CommSemiring K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommMonoid V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
  [Module.BaseChange K V ℂ VC] [HodgeFiltration VC]

variable (K V VC) in
/-- The conjugate Hodge filtration $\bar F^p$: the image of `F^p` under the complex conjugation
fixing `V`. -/
noncomputable def Fbar (p : ℤ) : Submodule ℂ VC :=
  (F VC p).map (conjₛₗ K V (VC := VC)).toLinearMap

theorem Fbar_def (p : ℤ) : Fbar K V VC p = (F VC p).map (conjₛₗ K V).toLinearMap := (rfl)

@[simp]
theorem mem_Fbar {p : ℤ} {x : VC} : x ∈ Fbar K V VC p ↔ conjₛₗ K V x ∈ F VC p := by
  rw [Fbar_def, Submodule.mem_map_equiv, conjₛₗ_symm_apply]

variable (K V VC) in
theorem antitone_Fbar : Antitone (Fbar K V VC) :=
  fun _ _ h ↦ Submodule.map_mono (F_anti h)

@[gcongr]
theorem Fbar_anti {p q : ℤ} (h : p ≤ q) : Fbar K V VC q ≤ Fbar K V VC p :=
  antitone_Fbar K V VC h

/-- A `ℂ`-linear map compatible with `ι` respects the conjugate Hodge filtrations, provided it
respects the Hodge filtrations. -/
theorem map_Fbar_le {V' VC' : Type*} [AddCommMonoid V'] [Module K V'] [AddCommGroup VC']
    [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC'] [Module.BaseChange K V' ℂ VC']
    [HodgeFiltration VC'] {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K ℂ v) = ι K ℂ (f v)) {p : ℤ}
    (hF : (F VC p).map g ≤ F VC' p) :
    (Fbar K V VC p).map g ≤ Fbar K V' VC' p := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [mem_Fbar] at hx ⊢
  rw [← map_conjₛₗ hg]
  exact hF ⟨_, hx, rfl⟩

end HodgeFiltration

end
