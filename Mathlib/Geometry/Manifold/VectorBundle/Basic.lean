/-
Copyright (c) 2022 Floris van Doorn, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Heather Macbeth
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.FiberwiseLinear
public import Mathlib.Topology.VectorBundle.Constructions

/-! # `C^n` vector bundles

This file defines `C^n` vector bundles over a manifold.

Let `E` be a topological vector bundle, with model fiber `F` and base space `B`.  We consider `E` as
carrying a charted space structure given by its trivializations -- these are charts to `B × F`.
Then, by "composition", if `B` is itself a charted space over `H` (e.g. a smooth manifold), then `E`
is also a charted space over `H × F`.

Now, we define `ContMDiffVectorBundle` as the `Prop` of having `C^n` transition functions.
Recall the structure groupoid `contMDiffFiberwiseLinear` on `B × F` consisting of `C^n`, fiberwise
linear open partial homeomorphisms.  We show that our definition of "`C^n` vector bundle" implies
`HasGroupoid` for this groupoid, and show (by a "composition" of `HasGroupoid` instances) that
this means that a `C^n` vector bundle is a `C^n` manifold.

Since `ContMDiffVectorBundle` is a mixin, it should be easy to make variants and for many such
variants to coexist -- vector bundles can be `C^n` vector bundles over several different base
fields, etc.

## Main definitions and constructions

* `FiberBundle.chartedSpace`: A fiber bundle `E` over a base `B` with model fiber `F` is naturally
  a charted space modelled on `B × F`.
* `FiberBundle.chartedSpace'`: Let `B` be a charted space modelled on `HB`.  Then a fiber bundle
  `E` over a base `B` with model fiber `F` is naturally a charted space modelled on `HB.prod F`.
* `ContMDiffVectorBundle`: Mixin class stating that a (topological) `VectorBundle` is `C^n`, in the
  sense of having `C^n` transition functions, where the smoothness index `n`
  belongs to `ℕ∞ω` (notation for `WithTop ℕ∞` in the `ContDiff` scope).
* `ContMDiffFiberwiseLinear.hasGroupoid`: For a `C^n` vector bundle `E` over `B` with fiber
  modelled on `F`, the change-of-co-ordinates between two preferred trivializations for `E`,
  considered as charts to `B × F`, is `C^n` and fiberwise linear, in the sense of belonging to the
  structure groupoid `contMDiffFiberwiseLinear`.
* `Bundle.TotalSpace.isManifold`: A `C^n` vector bundle is naturally a `C^n` manifold.
* `VectorBundleCore.instContMDiffVectorBundle`: If a (topological) `VectorBundleCore` is `C^n`,
  in the sense of having `C^n` transition functions (cf. `VectorBundleCore.IsContMDiff`),
  then the vector bundle constructed from it is a `C^n` vector bundle.
* `ContMDiffVectorBundle.of_coordChangeL`: If the coordinate changes of a vector bundle are given by
  `C^n` functions to `F →L[𝕜] F`, then this vector bundle is a `C^n` vector bundle.
* `Bundle.Prod.contMDiffVectorBundle`: The direct sum of two `C^n` vector bundles is a `C^n`
  vector bundle.
-/

@[expose] public section

assert_not_exists mfderiv

open Bundle Filter Set OpenPartialHomeomorph
open Function (id_def)
open scoped Manifold Topology ContDiff

variable {n : ℕ∞ω} {𝕜 B F M : Type*} {E : B → Type*}

/-! ### Charted space structure on a fiber bundle -/

section

variable [TopologicalSpace F] [∀ x, TopologicalSpace (E x)]
  {HB : Type*} [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

/-- A fiber bundle `E` over a base `B` with model fiber `F` is naturally a charted space modelled on
`B × F`. -/
instance FiberBundle.chartedSpace' : ChartedSpace (B × F) (TotalSpace F E) where
  atlas := range fun b : B ↦ (trivializationAt F E b).toOpenPartialHomeomorph
  chartAt x := (trivializationAt F E x.proj).toOpenPartialHomeomorph
  mem_chart_source x :=
    (trivializationAt F E x.proj).mem_source.mpr (mem_baseSet_trivializationAt F E x.proj)
  chart_mem_atlas x := mem_range_self x.proj

theorem FiberBundle.chartedSpace'_chartAt (x : TotalSpace F E) :
    chartAt (B × F) x = (trivializationAt F E x.proj).toOpenPartialHomeomorph :=
  rfl

/- Porting note: In Lean 3, the next instance was inside a section with locally reducible
`ModelProd` and it used `ModelProd B F` as the intermediate space. Using `B × F` in the middle
gives the same instance.
-/
--attribute [local reducible] ModelProd

/-- Let `B` be a charted space modelled on `HB`.  Then a fiber bundle `E` over a base `B` with model
fiber `F` is naturally a charted space modelled on `HB.prod F`. -/
instance FiberBundle.chartedSpace : ChartedSpace (ModelProd HB F) (TotalSpace F E) :=
  ChartedSpace.comp _ (B × F) _

theorem FiberBundle.chartedSpace_chartAt (x : TotalSpace F E) :
    chartAt (ModelProd HB F) x =
      (trivializationAt F E x.proj).toOpenPartialHomeomorph ≫ₕ
        (chartAt HB x.proj).prod (OpenPartialHomeomorph.refl F) := by
  dsimp only [chartAt_comp, prodChartedSpace_chartAt, FiberBundle.chartedSpace'_chartAt,
    chartAt_self_eq]
  rw [Trivialization.coe_coe, Trivialization.coe_fst' _ (mem_baseSet_trivializationAt F E x.proj)]

theorem FiberBundle.chartedSpace_chartAt_symm_fst (x : TotalSpace F E) (y : ModelProd HB F)
    (hy : y ∈ (chartAt (ModelProd HB F) x).target) :
    ((chartAt (ModelProd HB F) x).symm y).proj = (chartAt HB x.proj).symm y.1 := by
  simp only [FiberBundle.chartedSpace_chartAt, mfld_simps] at hy ⊢
  exact (trivializationAt F E x.proj).proj_symm_apply hy.2

end

section

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [∀ x, TopologicalSpace (E x)] {EB : Type*}
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} (E' : B → Type*) [∀ x, Zero (E' x)] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]

variable [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

protected theorem FiberBundle.extChartAt (x : TotalSpace F E) :
    extChartAt (IB.prod 𝓘(𝕜, F)) x =
      (trivializationAt F E x.proj).toPartialEquiv ≫
        (extChartAt IB x.proj).prod (PartialEquiv.refl F) := by
  simp_rw [extChartAt, FiberBundle.chartedSpace_chartAt, OpenPartialHomeomorph.extend]
  simp only [PartialEquiv.trans_assoc, mfld_simps]
  -- Porting note: should not be needed
  rw [PartialEquiv.prod_trans, PartialEquiv.refl_trans]

protected theorem FiberBundle.extChartAt_target (x : TotalSpace F E) :
    (extChartAt (IB.prod 𝓘(𝕜, F)) x).target =
      ((extChartAt IB x.proj).target ∩
        (extChartAt IB x.proj).symm ⁻¹' (trivializationAt F E x.proj).baseSet) ×ˢ univ := by
  rw [FiberBundle.extChartAt, PartialEquiv.trans_target, Trivialization.target_eq, inter_prod]
  rfl

theorem FiberBundle.writtenInExtChartAt_trivializationAt {x : TotalSpace F E} {y}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) x).target) :
    writtenInExtChartAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) x
      (trivializationAt F E x.proj) y = y :=
  writtenInExtChartAt_chartAt_comp _ hy

theorem FiberBundle.writtenInExtChartAt_trivializationAt_symm {x : TotalSpace F E} {y}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) x).target) :
    writtenInExtChartAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) (trivializationAt F E x.proj x)
      (trivializationAt F E x.proj).toOpenPartialHomeomorph.symm y = y :=
  writtenInExtChartAt_chartAt_symm_comp _ hy

/-! ### Regularity of maps in/out fiber bundles

Note: For these results we don't need that the bundle is a `C^n` vector bundle, or even a vector
bundle at all, just that it is a fiber bundle over a charted base space.
-/

namespace Bundle

/-- Characterization of `C^n` functions into a vector bundle.
Version at a point within a set. -/
theorem contMDiffWithinAt_totalSpace_iff {f : M → TotalSpace F E} {s : Set M} {x₀ : M} :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n f s x₀ ↔
      ContMDiffWithinAt IM IB n (fun x => (f x).proj) s x₀ ∧
      ContMDiffWithinAt IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E (f x₀).proj (f x)).2) s x₀ := by
  simp +singlePass only [contMDiffWithinAt_iff_target]
  rw [and_and_and_comm, ← FiberBundle.continuousWithinAt_totalSpace, and_congr_right_iff]
  intro hf
  simp_rw +instances [modelWithCornersSelf_prod, FiberBundle.extChartAt, Function.comp_def,
    PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
    extChartAt_self_apply, modelWithCornersSelf_coe, Function.id_def, ← chartedSpaceSelf_prod]
  refine (contMDiffWithinAt_prod_iff _).trans (and_congr ?_ Iff.rfl)
  have h1 : (fun x => (f x).proj) ⁻¹' (trivializationAt F E (f x₀).proj).baseSet ∈ 𝓝[s] x₀ :=
    ((FiberBundle.continuous_proj F E).continuousWithinAt.comp hf (mapsTo_image f s))
      ((Trivialization.open_baseSet _).mem_nhds (mem_baseSet_trivializationAt F E _))
  refine EventuallyEq.contMDiffWithinAt_iff (eventually_of_mem h1 fun x hx => ?_) ?_
  · simp_rw [Function.comp, OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe]
    rw [Trivialization.coe_fst']
    exact hx
  · simp only [mfld_simps]

@[deprecated (since := "2026-11-02")]
alias contMDiffWithinAt_totalSpace := contMDiffWithinAt_totalSpace_iff

/-- Characterization of `C^n` functions into a vector bundle. Version at a point. -/
theorem contMDiffAt_totalSpace_iff {f : M → TotalSpace F E} {x₀ : M} :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n f x₀ ↔
      ContMDiffAt IM IB n (fun x ↦ (f x).proj) x₀ ∧
        ContMDiffAt IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E (f x₀).proj (f x)).2) x₀ := by
  simp_rw [← contMDiffWithinAt_univ]; exact contMDiffWithinAt_totalSpace_iff

@[deprecated (since := "2026-11-02")] alias contMDiffAt_totalSpace := contMDiffAt_totalSpace_iff

/-- Characterization of `C^n` sections within a set at a point of a vector bundle. -/
theorem contMDiffWithinAt_section_iff {s : ∀ x, E x} {a : Set B} {x₀ : B} :
    ContMDiffWithinAt IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) a x₀ ↔
      ContMDiffWithinAt IB 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E x₀ ⟨x, s x⟩).2) a x₀ := by
  simp_rw [contMDiffWithinAt_totalSpace_iff, and_iff_right_iff_imp]
  intro; exact contMDiffWithinAt_id

@[deprecated (since := "2026-11-02")]
alias contMDiffWithinAt_section := contMDiffWithinAt_section_iff

/-- Characterization of `C^n` sections of a vector bundle. -/
theorem contMDiffAt_section_iff {s : ∀ x, E x} (x₀ : B) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x₀ ↔
      ContMDiffAt IB 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E x₀ ⟨x, s x⟩).2) x₀ := by
  simp_rw [contMDiffAt_totalSpace_iff, and_iff_right_iff_imp]; intro; exact contMDiffAt_id

@[deprecated (since := "2026-11-02")] alias contMDiffAt_section := contMDiffAt_section_iff

variable (E)

theorem contMDiff_proj : ContMDiff (IB.prod 𝓘(𝕜, F)) IB n (π F E) := fun x ↦ by
  have : ContMDiffAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n id x := contMDiffAt_id
  rw [contMDiffAt_totalSpace_iff] at this
  exact this.1

theorem contMDiffOn_proj {s : Set (TotalSpace F E)} :
    ContMDiffOn (IB.prod 𝓘(𝕜, F)) IB n (π F E) s :=
  (contMDiff_proj E).contMDiffOn

theorem contMDiffAt_proj {p : TotalSpace F E} : ContMDiffAt (IB.prod 𝓘(𝕜, F)) IB n (π F E) p :=
  (contMDiff_proj E).contMDiffAt

theorem contMDiffWithinAt_proj {s : Set (TotalSpace F E)} {p : TotalSpace F E} :
    ContMDiffWithinAt (IB.prod 𝓘(𝕜, F)) IB n (π F E) s p :=
  (contMDiffAt_proj E).contMDiffWithinAt

section

variable (𝕜) [∀ x, AddCommMonoid (E x)]
variable [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E]

theorem contMDiff_zeroSection : ContMDiff IB (IB.prod 𝓘(𝕜, F)) n (zeroSection F E) := by
  intro x
  unfold zeroSection
  rw [contMDiffAt_section_iff]
  apply (contMDiffAt_const (c := 0)).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F E x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F E x)] with y hy
    using congr($((trivializationAt F E x).zeroSection 𝕜 hy).snd)

theorem contMDiffOn_zeroSection {t : Set B} :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (zeroSection F E) t :=
  (contMDiff_zeroSection _ _).contMDiffOn

theorem contMDiffAt_zeroSection {x : B} : ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (zeroSection F E) x :=
  (contMDiff_zeroSection _ _).contMDiffAt

theorem contMDiffWithinAt_zeroSection {t : Set B} {x : B} :
    ContMDiffWithinAt IB (IB.prod 𝓘(𝕜, F)) n (zeroSection F E) t x :=
  (contMDiff_zeroSection _ _ x).contMDiffWithinAt

end

variable {s : ∀ x, E x} {u : Set B} {x : B}

@[nontriviality]
lemma contMDiffWithinAt_section_of_subsingleton [Subsingleton F] :
    ContMDiffWithinAt IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) u x := by
  rw [contMDiffWithinAt_section_iff]
  apply contMDiffWithinAt_const |>.congr
  · intro y _
    apply Subsingleton.elim
  rfl

@[nontriviality]
lemma contMDiffAt_section_of_subsingleton [Subsingleton F] :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x := by
  rw [← contMDiffWithinAt_univ]
  apply contMDiffWithinAt_section_of_subsingleton

@[nontriviality]
lemma contMDiffOn_section_of_subsingleton [Subsingleton F] :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) u :=
  fun _x _hx ↦ contMDiffWithinAt_section_of_subsingleton ..

@[nontriviality]
lemma contMDiff_section_of_subsingleton [Subsingleton F] :
    ContMDiff IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) :=
  fun _x ↦ contMDiffAt_section_of_subsingleton ..

end Bundle

end

/-! ### `C^n` vector bundles -/

variable [NontriviallyNormedField 𝕜] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {EM : Type*} [NormedAddCommGroup EM]
  [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section WithTopology

variable [∀ x, TopologicalSpace (E x)] (F E)
variable [FiberBundle F E] [VectorBundle 𝕜 F E]

variable (n IB) in
/-- When `B` is a manifold with respect to a model `IB` and `E` is a
topological vector bundle over `B` with fibers isomorphic to `F`,
then `ContMDiffVectorBundle n F E IB` registers that the bundle is `C^n`, in the sense of having
`C^n` transition functions. This is a mixin, not carrying any new data. -/
class ContMDiffVectorBundle : Prop where
  protected contMDiffOn_coordChangeL :
    ∀ b₀ b₁ : B, ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n
      (fun b : B => ((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) b :
        F →L[𝕜] F))
      ((trivializationAt F E b₀).baseSet ∩ (trivializationAt F E b₁).baseSet)

variable {F E} in
protected theorem ContMDiffVectorBundle.of_le {m n : ℕ∞ω} (hmn : m ≤ n)
    [h : ContMDiffVectorBundle n F E IB] : ContMDiffVectorBundle m F E IB :=
  ⟨fun b₀ b₁ ↦ (h.contMDiffOn_coordChangeL b₀ b₁).of_le hmn⟩

instance {a : ℕ∞ω} [ContMDiffVectorBundle ∞ F E IB] [h : ENat.LEInfty a] :
    ContMDiffVectorBundle a F E IB :=
  ContMDiffVectorBundle.of_le h.out

instance {a : ℕ∞ω} [ContMDiffVectorBundle ω F E IB] : ContMDiffVectorBundle a F E IB :=
  ContMDiffVectorBundle.of_le le_top

instance [ContMDiffVectorBundle 2 F E IB] : ContMDiffVectorBundle 1 F E IB :=
  ContMDiffVectorBundle.of_le one_le_two

instance : ContMDiffVectorBundle 0 F E IB := by
  constructor
  intro b₀ b₁
  rw [contMDiffOn_zero_iff]
  exact VectorBundle.continuousOn_coordChange' _ _

variable [ContMDiffVectorBundle n F E IB]

section ContMDiffCoordChange

section

variable (b₀ b₁ : B)

theorem contMDiffOn_coordChangeL :
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n
      (fun b : B => ((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) b :
        F →L[𝕜] F))
      ((trivializationAt F E b₀).baseSet ∩ (trivializationAt F E b₁).baseSet) :=
  ContMDiffVectorBundle.contMDiffOn_coordChangeL b₀ b₁

theorem contMDiffOn_symm_coordChangeL :
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n
      (fun b : B => (((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) b).symm :
        F →L[𝕜] F))
      ((trivializationAt F E b₀).baseSet ∩ (trivializationAt F E b₁).baseSet) := by
  rw [inter_comm]
  refine (contMDiffOn_coordChangeL F E b₁ b₀).congr fun b hb ↦ ?_
  rw [Trivialization.symm_coordChangeL _ _ hb]

end

variable {F E} {b₀ b₁ : B}

theorem contMDiffAt_coordChangeL {x : B} (h : x ∈ (trivializationAt F E b₀).baseSet)
    (h' : x ∈ (trivializationAt F E b₁).baseSet) :
    ContMDiffAt IB 𝓘(𝕜, F →L[𝕜] F) n
      (fun b : B => ((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) b :
        F →L[𝕜] F)) x :=
  (contMDiffOn_coordChangeL F E b₀ b₁).contMDiffAt <|
    (Trivialization.open_baseSet _ |>.inter <| Trivialization.open_baseSet _).mem_nhds ⟨h, h'⟩

variable {s : Set M} {f : M → B} {g : M → F} {x : M}

protected theorem ContMDiffWithinAt.coordChangeL
    (hf : ContMDiffWithinAt IM IB n f s x) (he : f x ∈ (trivializationAt F E b₀).baseSet)
    (he' : f x ∈ (trivializationAt F E b₁).baseSet) :
    ContMDiffWithinAt IM 𝓘(𝕜, F →L[𝕜] F) n
      (fun y ↦ ((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) (f y) :
        F →L[𝕜] F)) s x :=
  (contMDiffAt_coordChangeL he he').comp_contMDiffWithinAt _ hf

protected nonrec theorem ContMDiffAt.coordChangeL
    (hf : ContMDiffAt IM IB n f x) (he : f x ∈ (trivializationAt F E b₀).baseSet)
    (he' : f x ∈ (trivializationAt F E b₁).baseSet) :
    ContMDiffAt IM 𝓘(𝕜, F →L[𝕜] F) n
      (fun y ↦ ((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) (f y) :
        F →L[𝕜] F)) x :=
  hf.coordChangeL he he'

protected theorem ContMDiffOn.coordChangeL
    (hf : ContMDiffOn IM IB n f s) (he : MapsTo f s (trivializationAt F E b₀).baseSet)
    (he' : MapsTo f s (trivializationAt F E b₁).baseSet) :
    ContMDiffOn IM 𝓘(𝕜, F →L[𝕜] F) n
      (fun y ↦ ((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) (f y) :
        F →L[𝕜] F)) s :=
  fun x hx ↦ (hf x hx).coordChangeL (he hx) (he' hx)

protected theorem ContMDiff.coordChangeL
    (hf : ContMDiff IM IB n f) (he : ∀ x, f x ∈ (trivializationAt F E b₀).baseSet)
    (he' : ∀ x, f x ∈ (trivializationAt F E b₁).baseSet) :
    ContMDiff IM 𝓘(𝕜, F →L[𝕜] F) n
      (fun y ↦ ((trivializationAt F E b₀).coordChangeL 𝕜 (trivializationAt F E b₁) (f y) :
        F →L[𝕜] F)) := fun x ↦
  (hf x).coordChangeL (he x) (he' x)

protected theorem ContMDiffWithinAt.coordChange
    (hf : ContMDiffWithinAt IM IB n f s x) (hg : ContMDiffWithinAt IM 𝓘(𝕜, F) n g s x)
    (he : f x ∈ (trivializationAt F E b₀).baseSet)
    (he' : f x ∈ (trivializationAt F E b₁).baseSet) :
    ContMDiffWithinAt IM 𝓘(𝕜, F) n
      (fun y ↦ (trivializationAt F E b₀).coordChange (trivializationAt F E b₁) (f y) (g y))
      s x := by
  refine ((hf.coordChangeL he he').clm_apply hg).congr_of_eventuallyEq ?_ ?_
  · have : (trivializationAt F E b₀).baseSet ∩ (trivializationAt F E b₁).baseSet ∈ 𝓝 (f x) :=
     (Trivialization.open_baseSet _ |>.inter <| Trivialization.open_baseSet _).mem_nhds ⟨he, he'⟩
    filter_upwards [hf.continuousWithinAt this] with y hy
    exact (Trivialization.coordChangeL_apply' _ _ hy (g y)).symm
  · exact (Trivialization.coordChangeL_apply' _ _ ⟨he, he'⟩ (g x)).symm

protected nonrec theorem ContMDiffAt.coordChange
    (hf : ContMDiffAt IM IB n f x) (hg : ContMDiffAt IM 𝓘(𝕜, F) n g x)
    (he : f x ∈ (trivializationAt F E b₀).baseSet)
    (he' : f x ∈ (trivializationAt F E b₁).baseSet) :
    ContMDiffAt IM 𝓘(𝕜, F) n
      (fun y ↦ (trivializationAt F E b₀).coordChange (trivializationAt F E b₁) (f y) (g y)) x :=
  hf.coordChange hg he he'

protected theorem ContMDiffOn.coordChange (hf : ContMDiffOn IM IB n f s)
    (hg : ContMDiffOn IM 𝓘(𝕜, F) n g s) (he : MapsTo f s (trivializationAt F E b₀).baseSet)
    (he' : MapsTo f s (trivializationAt F E b₁).baseSet) :
    ContMDiffOn IM 𝓘(𝕜, F) n
      (fun y ↦ (trivializationAt F E b₀).coordChange (trivializationAt F E b₁) (f y) (g y)) s :=
  fun x hx ↦ (hf x hx).coordChange (hg x hx) (he hx) (he' hx)

protected theorem ContMDiff.coordChange (hf : ContMDiff IM IB n f)
    (hg : ContMDiff IM 𝓘(𝕜, F) n g) (he : ∀ x, f x ∈ (trivializationAt F E b₀).baseSet)
    (he' : ∀ x, f x ∈ (trivializationAt F E b₁).baseSet) :
    ContMDiff IM 𝓘(𝕜, F) n
      (fun y ↦ (trivializationAt F E b₀).coordChange (trivializationAt F E b₁) (f y) (g y)) :=
  fun x ↦ (hf x).coordChange (hg x) (he x) (he' x)

variable (F E b₀ b₁)

variable (IB) in
theorem Bundle.Trivialization.contMDiffOn_symm_trans :
    ContMDiffOn (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      ((trivializationAt F E b₀).toOpenPartialHomeomorph.symm ≫ₕ
        (trivializationAt F E b₁).toOpenPartialHomeomorph)
      ((trivializationAt F E b₀).target ∩ (trivializationAt F E b₁).target) := by
  set e := trivializationAt F E b₀
  set e' := trivializationAt F E b₁
  have Hmaps : MapsTo Prod.fst (e.target ∩ e'.target) (e.baseSet ∩ e'.baseSet) := fun x hx ↦
    ⟨e.mem_target.1 hx.1, e'.mem_target.1 hx.2⟩
  rw [mapsTo_inter] at Hmaps
  -- TODO: drop `congr` https://github.com/leanprover-community/mathlib4/issues/5473
  refine (contMDiffOn_fst.prodMk
    (contMDiffOn_fst.coordChange contMDiffOn_snd Hmaps.1 Hmaps.2)).congr ?_
  rintro ⟨b, x⟩ hb
  refine Prod.ext ?_ rfl
  have : (e.toOpenPartialHomeomorph.symm (b, x)).proj ∈ e'.baseSet := by
    simp_all only [Trivialization.mem_target, mfld_simps]
  exact (e'.coe_fst' this).trans (e.proj_symm_apply hb.1)

variable {F E b₀ b₁}

theorem ContMDiffWithinAt.change_section_trivialization {f : M → TotalSpace F E}
    (hp : ContMDiffWithinAt IM IB n (π F E ∘ f) s x)
    (hf : ContMDiffWithinAt IM 𝓘(𝕜, F) n (fun y ↦ (trivializationAt F E b₀ (f y)).2) s x)
    (he : f x ∈ (trivializationAt F E b₀).source) (he' : f x ∈ (trivializationAt F E b₁).source) :
    ContMDiffWithinAt IM 𝓘(𝕜, F) n (fun y ↦ (trivializationAt F E b₁ (f y)).2) s x := by
  rw [Trivialization.mem_source] at he he'
  refine (hp.coordChange hf he he').congr_of_eventuallyEq ?_ (by simp [he])
  filter_upwards [hp.continuousWithinAt ((Trivialization.open_baseSet _).mem_nhds he)] with y hy
  simp_all

theorem Bundle.Trivialization.contMDiffWithinAt_snd_comp_iff₂ {f : M → TotalSpace F E}
    (hp : ContMDiffWithinAt IM IB n (π F E ∘ f) s x)
    (he : f x ∈ (trivializationAt F E b₀).source) (he' : f x ∈ (trivializationAt F E b₁).source) :
    ContMDiffWithinAt IM 𝓘(𝕜, F) n (fun y ↦ (trivializationAt F E b₀ (f y)).2) s x ↔
      ContMDiffWithinAt IM 𝓘(𝕜, F) n (fun y ↦ (trivializationAt F E b₁ (f y)).2) s x :=
  ⟨(hp.change_section_trivialization · he he'), (hp.change_section_trivialization · he' he)⟩

theorem Bundle.Trivialization.contMDiffAt_snd_comp_iff₂ {f : M → TotalSpace F E}
    (hp : ContMDiffAt IM IB n (π F E ∘ f) x)
    (he : f x ∈ (trivializationAt F E b₀).source) (he' : f x ∈ (trivializationAt F E b₁).source) :
    ContMDiffAt IM 𝓘(𝕜, F) n (fun y ↦ (trivializationAt F E b₀ (f y)).2) x ↔
      ContMDiffAt IM 𝓘(𝕜, F) n (fun y ↦ (trivializationAt F E b₁ (f y)).2) x := by
  simpa [← contMDiffWithinAt_univ] using contMDiffWithinAt_snd_comp_iff₂ hp he he'

end ContMDiffCoordChange

variable [IsManifold IB n B] in
/-- For a `C^n` vector bundle `E` over `B` with fiber modelled on `F`, the change-of-co-ordinates
between two trivializations `trivializationAt F E b₀`, `trivializationAt F E b₁` for `E`,
considered as charts to `B × F`, is `C^n` and fiberwise linear. -/
instance ContMDiffFiberwiseLinear.hasGroupoid :
    HasGroupoid (TotalSpace F E) (contMDiffFiberwiseLinear B F IB n) where
  compatible := by
    rintro _ _ ⟨b₀, rfl⟩ ⟨b₁, rfl⟩
    rw [mem_contMDiffFiberwiseLinear_iff]
    refine ⟨_, _, (Trivialization.open_baseSet _).inter (Trivialization.open_baseSet _),
      contMDiffOn_coordChangeL F E b₀ b₁, contMDiffOn_symm_coordChangeL F E b₀ b₁, ?_⟩
    refine OpenPartialHomeomorph.eqOnSourceSetoid.symm ⟨?_, ?_⟩
    · simp only [FiberwiseLinear.openPartialHomeomorph, trans_toPartialEquiv, symm_toPartialEquiv,
        Trivialization.symm_trans_source_eq]
    · rintro ⟨b, v⟩ hb
      exact (Trivialization.apply_symm_apply_eq_coordChangeL _ _ hb.1 v).symm

variable [IsManifold IB n B] in
/-- A `C^n` vector bundle `E` is naturally a `C^n` manifold. -/
instance Bundle.TotalSpace.isManifold :
    IsManifold (IB.prod 𝓘(𝕜, F)) n (TotalSpace F E) := by
  refine { StructureGroupoid.HasGroupoid.comp (contMDiffFiberwiseLinear B F IB n) ?_ with }
  intro e he
  rw [mem_contMDiffFiberwiseLinear_iff] at he
  obtain ⟨φ, U, hU, hφ, h2φ, heφ⟩ := he
  rw [isLocalStructomorphOn_contDiffGroupoid_iff]
  refine ⟨ContMDiffOn.congr ?_ (EqOnSource.eqOn heφ),
      ContMDiffOn.congr ?_ (EqOnSource.eqOn (EqOnSource.symm' heφ))⟩
  · rw [EqOnSource.source_eq heφ]
    apply contMDiffOn_fst.prodMk
    exact (hφ.comp contMDiffOn_fst <| prod_subset_preimage_fst _ _).clm_apply contMDiffOn_snd
  · rw [EqOnSource.target_eq heφ]
    apply contMDiffOn_fst.prodMk
    exact (h2φ.comp contMDiffOn_fst <| prod_subset_preimage_fst _ _).clm_apply contMDiffOn_snd

section

variable {F E}

namespace Bundle.Trivialization

section

variable {b₀ : B}

theorem contMDiffWithinAt_iff {f : M → TotalSpace F E} {s : Set M} {x₀ : M}
    (he : f x₀ ∈ (trivializationAt F E b₀).source) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n f s x₀ ↔
      ContMDiffWithinAt IM IB n (fun x => (f x).proj) s x₀ ∧
      ContMDiffWithinAt IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ (f x)).2) s x₀ :=
  contMDiffWithinAt_totalSpace_iff.trans <| and_congr_right fun h ↦
    Trivialization.contMDiffWithinAt_snd_comp_iff₂ h FiberBundle.mem_trivializationAt_proj_source he

theorem contMDiffAt_iff {f : M → TotalSpace F E} {x₀ : M}
    (he : f x₀ ∈ (trivializationAt F E b₀).source) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n f x₀ ↔
      ContMDiffAt IM IB n (fun x => (f x).proj) x₀ ∧
      ContMDiffAt IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ (f x)).2) x₀ :=
  contMDiffWithinAt_iff he

theorem contMDiffOn_iff {f : M → TotalSpace F E} {s : Set M}
    (he : MapsTo f s (trivializationAt F E b₀).source) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F)) n f s ↔
      ContMDiffOn IM IB n (fun x => (f x).proj) s ∧
      ContMDiffOn IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ (f x)).2) s := by
  simp only [ContMDiffOn, ← forall_and]
  exact forall₂_congr fun x hx ↦ contMDiffWithinAt_iff (he hx)

theorem contMDiff_iff {f : M → TotalSpace F E}
    (he : ∀ x, f x ∈ (trivializationAt F E b₀).source) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F)) n f ↔
      ContMDiff IM IB n (fun x => (f x).proj) ∧
      ContMDiff IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ (f x)).2) :=
  (forall_congr' fun x ↦ contMDiffAt_iff (he x)).trans forall_and

end

theorem contMDiffOn (b₀ : B) :
    ContMDiffOn (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n (trivializationAt F E b₀)
      (trivializationAt F E b₀).source := by
  have : ContMDiffOn (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n id (trivializationAt F E b₀).source :=
    contMDiffOn_id
  rw [contMDiffOn_iff (mapsTo_id _)] at this
  exact (this.1.prodMk this.2).congr fun x hx ↦ (mk_proj_snd _ hx).symm

theorem contMDiffAt (b₀ : B) {x} (hx : x ∈ (trivializationAt F E b₀).source) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n (trivializationAt F E b₀) x :=
  (contMDiffOn b₀).contMDiffAt ((trivializationAt F E b₀).open_source.mem_nhds hx)

theorem contMDiffOn_symm (b₀ : B) :
    ContMDiffOn (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (trivializationAt F E b₀).toOpenPartialHomeomorph.symm (trivializationAt F E b₀).target := by
  rw [contMDiffOn_iff (trivializationAt F E b₀).toOpenPartialHomeomorph.mapsTo_symm]
  refine ⟨contMDiffOn_fst.congr fun x hx ↦ proj_symm_apply _ hx,
    contMDiffOn_snd.congr fun x hx ↦ ?_⟩
  rw [apply_symm_apply _ hx]

theorem contMDiffAt_symm (b₀ : B) {x} (hx : x ∈ (trivializationAt F E b₀).target) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (trivializationAt F E b₀).toOpenPartialHomeomorph.symm x :=
  (contMDiffOn_symm b₀).contMDiffAt ((trivializationAt F E b₀).open_target.mem_nhds hx)

/-- Smoothness of a `C^n` section at `x₀` within a set `a` can be determined
using any preferred trivialisation whose `baseSet` contains `x₀`. -/
theorem contMDiffWithinAt_section_iff {s : ∀ x, E x} (a : Set B) {b₀ x₀ : B}
    (hx₀ : x₀ ∈ (trivializationAt F E b₀).baseSet) :
    ContMDiffWithinAt IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) a x₀ ↔
      ContMDiffWithinAt IB 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ ⟨x, s x⟩).2) a x₀ := by
  rw [contMDiffWithinAt_iff (b₀ := b₀)]
  · change ContMDiffWithinAt IB IB n id a x₀ ∧ _ ↔ _
    simp [contMDiffWithinAt_id]
  · rwa [mem_source]

@[deprecated (since := "2026-11-02")]
alias contMDiffWithinAt_section := contMDiffWithinAt_section_iff

/-- Smoothness of a `C^n` section at `x₀` can be determined
using any preferred trivialisation whose `baseSet` contains `x₀`. -/
theorem contMDiffAt_section_iff {s : ∀ x, E x} {b₀ x₀ : B}
    (hx₀ : x₀ ∈ (trivializationAt F E b₀).baseSet) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x₀ ↔
      ContMDiffAt IB 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ ⟨x, s x⟩).2) x₀ := by
  simp_rw [← contMDiffWithinAt_univ]
  exact contMDiffWithinAt_section_iff univ hx₀

@[deprecated (since := "2026-11-02")] alias contMDiffAt_section := contMDiffAt_section_iff

/-- Smoothness of a `C^n` section on `s` can be determined
using any preferred trivialisation whose `baseSet` contains `s`. -/
theorem contMDiffOn_section_iff {s : ∀ x, E x} {a : Set B} {b₀ : B}
    (ha : IsOpen a) (ha' : a ⊆ (trivializationAt F E b₀).baseSet) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) a ↔
      ContMDiffOn IB 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ ⟨x, s x⟩).2) a := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩ <;>
  have := (h x hx).contMDiffAt <| ha.mem_nhds hx
  · exact ((contMDiffAt_section_iff (ha' hx)).mp this).contMDiffWithinAt
  · exact ((contMDiffAt_section_iff (ha' hx)).mpr this).contMDiffWithinAt

/-- For any `b₀`, the smoothness of a `C^n` section on `(trivializationAt F E b₀).baseSet`
can be determined using `trivializationAt F E b₀`. -/
theorem contMDiffOn_section_baseSet_iff {s : ∀ x, E x} (b₀ : B) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x))
        (trivializationAt F E b₀).baseSet ↔
      ContMDiffOn IB 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E b₀ ⟨x, s x⟩).2)
        (trivializationAt F E b₀).baseSet :=
  contMDiffOn_section_iff (trivializationAt F E b₀).open_baseSet subset_rfl

end Bundle.Trivialization

end

/-! ### The trivial `C^n` vector bundle -/

/-- A trivial vector bundle over a manifold is a `C^n` vector bundle. -/
instance Bundle.Trivial.contMDiffVectorBundle :
    ContMDiffVectorBundle n F (Bundle.Trivial B F) IB where
  contMDiffOn_coordChangeL := by
    intro _ _
    change ContMDiffOn _ _ _ (fun b ↦ ((Bundle.Trivial.trivialization B F).coordChangeL 𝕜
      (Bundle.Trivial.trivialization B F) b : F →L[𝕜] F)) _
    simp_rw [Bundle.Trivial.trivialization.coordChangeL]
    exact contMDiff_const.contMDiffOn

/-! ### Direct sums of `C^n` vector bundles -/

section Prod

variable (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] (E₁ : B → Type*)
  [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]

variable (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] (E₂ : B → Type*)
  [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]

variable [∀ x : B, TopologicalSpace (E₁ x)] [∀ x : B, TopologicalSpace (E₂ x)] [FiberBundle F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]
  [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]

variable [IsManifold IB n B]

/-- The direct sum of two `C^n` vector bundles over the same base is a `C^n` vector bundle. -/
instance Bundle.Prod.contMDiffVectorBundle : ContMDiffVectorBundle n (F₁ × F₂) (E₁ ×ᵇ E₂) IB where
  contMDiffOn_coordChangeL := by
    intro b₀ b₁
    refine ContMDiffOn.congr ?_ (Trivialization.coordChangeL_prod 𝕜 (trivializationAt F₁ E₁ b₀)
      (trivializationAt F₁ E₁ b₁) (trivializationAt F₂ E₂ b₀) (trivializationAt F₂ E₂ b₁))
    refine ContMDiffOn.clm_prodMap ?_ ?_
    · exact (contMDiffOn_coordChangeL F₁ E₁ b₀ b₁).mono fun b hb ↦ ⟨hb.1.1, hb.2.1⟩
    · exact (contMDiffOn_coordChangeL F₂ E₂ b₀ b₁).mono fun b hb ↦ ⟨hb.1.2, hb.2.2⟩

end Prod

end WithTopology

/-! ### Constructor based on operator-valued coordinate changes -/

section OfCoordChangeL

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- A vector bundle is a `C^n` vector bundle if the coordinate changes between its preferred
trivializations are given by `C^n` functions `B → F →L[𝕜] F`.
See also `VectorBundle.of_coordChangeL`. -/
theorem ContMDiffVectorBundle.of_coordChangeL (coordChange : B → B → B → F →L[𝕜] F)
    (contMDiffOn_coordChange : ∀ b₀ b₁, ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (coordChange b₀ b₁)
      ((trivializationAt F E b₀).baseSet ∩ (trivializationAt F E b₁).baseSet))
    (coordChange_apply : ∀ b₀ b₁,
      ∀ b ∈ (trivializationAt F E b₀).baseSet ∩ (trivializationAt F E b₁).baseSet, ∀ v,
        coordChange b₀ b₁ b v =
          (trivializationAt F E b₁ ⟨b, (trivializationAt F E b₀).symm b v⟩).2) :
    ContMDiffVectorBundle n F E IB where
  contMDiffOn_coordChangeL b₀ b₁ := by
    refine (contMDiffOn_coordChange b₀ b₁).congr fun b hb ↦ ?_
    ext v
    rw [coordChange_apply b₀ b₁ b hb v, ContinuousLinearEquiv.coe_coe,
      Trivialization.coordChangeL_apply _ _ hb]

end OfCoordChangeL

/-! ### Prebundle construction for `C^n` vector bundles (deprecated) -/

namespace VectorPrebundle

set_option linter.deprecated false

variable [∀ x, TopologicalSpace (E x)]

variable (IB) in
/-- Mixin for a `VectorPrebundle` stating that coordinate changes are `C^n`. -/
@[deprecated "Use `ContMDiffVectorBundle.of_coordChangeL` instead." (since := "2026-12-27")]
class IsContMDiff (a : VectorPrebundle 𝕜 F E) (n : ℕ∞ω) : Prop where
  exists_contMDiffCoordChange :
    ∀ b₀ b₁ : B, ∃ f : B → F →L[𝕜] F,
      ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n f
          ((a.pretrivializationAt b₀).baseSet ∩ (a.pretrivializationAt b₁).baseSet) ∧
        ∀ b ∈ (a.pretrivializationAt b₀).baseSet ∩ (a.pretrivializationAt b₁).baseSet, ∀ v : F,
          f b v = (a.pretrivializationAt b₁ ⟨b, (a.pretrivializationAt b₀).symm b v⟩).2

variable (a : VectorPrebundle 𝕜 F E) [ha : a.IsContMDiff IB n]

variable (IB n) in
/-- A randomly chosen coordinate change on a `VectorPrebundle` satisfying `IsContMDiff`, given by
  the field `exists_coordChange`. Note that `a.contMDiffCoordChange` need not be the same as
  `a.coordChange`. -/
@[deprecated "`VectorPrebundle` is deprecated." (since := "2026-12-27"), no_expose]
noncomputable def contMDiffCoordChange (b₀ b₁ b : B) : F →L[𝕜] F :=
  Classical.choose (ha.exists_contMDiffCoordChange b₀ b₁) b

@[deprecated "`VectorPrebundle` is deprecated." (since := "2026-12-27")]
theorem contMDiffOn_contMDiffCoordChange (b₀ b₁ : B) :
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (a.contMDiffCoordChange n IB b₀ b₁)
      ((a.pretrivializationAt b₀).baseSet ∩ (a.pretrivializationAt b₁).baseSet) :=
  (Classical.choose_spec (ha.exists_contMDiffCoordChange b₀ b₁)).1

@[deprecated "`VectorPrebundle` is deprecated." (since := "2026-12-27")]
theorem contMDiffCoordChange_apply {b₀ b₁ b : B}
    (hb : b ∈ (a.pretrivializationAt b₀).baseSet ∩ (a.pretrivializationAt b₁).baseSet) (v : F) :
    a.contMDiffCoordChange n IB b₀ b₁ b v =
      (a.pretrivializationAt b₁ ⟨b, (a.pretrivializationAt b₀).symm b v⟩).2 :=
  (Classical.choose_spec (ha.exists_contMDiffCoordChange b₀ b₁)).2 b hb v

@[deprecated "`VectorPrebundle` is deprecated." (since := "2026-12-27")]
theorem mk_contMDiffCoordChange {b₀ b₁ b : B}
    (hb : b ∈ (a.pretrivializationAt b₀).baseSet ∩ (a.pretrivializationAt b₁).baseSet) (v : F) :
    (b, a.contMDiffCoordChange n IB b₀ b₁ b v) =
      a.pretrivializationAt b₁ ⟨b, (a.pretrivializationAt b₀).symm b v⟩ := by
  ext
  · rw [Pretrivialization.mk_symm _ hb.1 v, Pretrivialization.coe_fst',
      Pretrivialization.proj_symm_apply' _ hb.1]
    rw [Pretrivialization.proj_symm_apply' _ hb.1]; exact hb.2
  · exact a.contMDiffCoordChange_apply hb v

variable (IB) in
/-- Make a `ContMDiffVectorBundle` from a `ContMDiffVectorPrebundle`. -/
@[deprecated "Use `ContMDiffVectorBundle.of_coordChangeL` instead." (since := "2026-12-27")]
theorem contMDiffVectorBundle :
    letI := a.toFiberBundle; letI := a.toVectorBundle
    ContMDiffVectorBundle n F E IB :=
  letI := a.toFiberBundle; letI := a.toVectorBundle
  .of_coordChangeL (a.contMDiffCoordChange n IB) a.contMDiffOn_contMDiffCoordChange
    fun _ _ _ hb ↦ a.contMDiffCoordChange_apply hb

end VectorPrebundle

/-! ### Core construction for `C^n` vector bundles -/

namespace VectorBundleCore

variable {ι : Type*} (Z : VectorBundleCore 𝕜 B F ι)

/-- Mixin for a `VectorBundleCore` stating that transition functions are `C^n`. -/
class IsContMDiff (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω) : Prop where
  contMDiffOn_coordChange :
    ∀ i j, ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (Z.coordChange i j) (Z.baseSet i ∩ Z.baseSet j)

theorem contMDiffOn_coordChange (IB : ModelWithCorners 𝕜 EB HB) [h : Z.IsContMDiff IB n] (i j : ι) :
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (Z.coordChange i j) (Z.baseSet i ∩ Z.baseSet j) :=
  h.contMDiffOn_coordChange i j

variable [Z.IsContMDiff IB n]

/-- If a `VectorBundleCore` has the `IsContMDiff` mixin, then the vector bundle constructed from it
is a `C^n` vector bundle. -/
instance instContMDiffVectorBundle : ContMDiffVectorBundle n F Z.Fiber IB :=
  .of_coordChangeL (fun b₀ b₁ ↦ Z.coordChange (Z.indexAt b₀) (Z.indexAt b₁))
    (fun _ _ ↦ Z.contMDiffOn_coordChange IB _ _)
    fun _ _ _ hb v ↦ (Z.localPretriv_coordChange _ _ hb v).symm

end VectorBundleCore
