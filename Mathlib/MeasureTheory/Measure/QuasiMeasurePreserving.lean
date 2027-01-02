/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Quasi-Measure-Preserving Functions

A map `f : α → β` is said to be _quasi-measure-preserving_ (a.k.a. non-singular) w.r.t. measures
`μa` and `μb` if it is a.e. measurable and `μb s = 0` implies `μa (f ⁻¹' s) = 0`.
That last condition can also be written `μa.map f ≪ μb` (the map of `μa` by `f` is
absolutely continuous with respect to `μb`).

## Main definitions

* `MeasureTheory.QuasiMeasurePreserving f μa μb`: `f` is quasi-measure-preserving with
  respect to `μa` and `μb`.
-/

public section

variable {α β γ δ : Type*}

namespace MeasureTheory

open Set Function Measure
open scoped ENNReal
open Filter hiding map

variable {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
  {μ ν : Measure α} {s : Set α}

/-- A map `f : α → β` is said to be _quasi-measure-preserving_ (a.k.a. non-singular) w.r.t. measures
`μa` and `μb` if it is a.e. measurable and `μb s = 0` implies `μa (f ⁻¹' s) = 0`. Using
`MeasureTheory.Measure.AbsolutelyContinuous.mk`, only measurable sets `s` may be considered. -/
@[fun_prop]
structure QuasiMeasurePreserving {m0 : MeasurableSpace α} (f : α → β)
  (μa : Measure α := by volume_tac)
  (μb : Measure β := by volume_tac) : Prop where
  protected aemeasurable : AEMeasurable f μa
  protected absolutelyContinuous : μa.map f ≪ μb

attribute [fun_prop] QuasiMeasurePreserving.aemeasurable

namespace QuasiMeasurePreserving

@[deprecated "After a change of definition, quasi-measure-preserving maps are no longer necessarily
measurable." (since := "2026-10-24")]
protected alias measurable := QuasiMeasurePreserving.aemeasurable

@[fun_prop]
protected theorem id {_m0 : MeasurableSpace α} (μ : Measure α) : QuasiMeasurePreserving id μ μ :=
  ⟨aemeasurable_id, map_id.absolutelyContinuous⟩

variable {μa μa' : Measure α} {μb μb' : Measure β} {μc : Measure γ} {f : α → β}

protected theorem _root_.AEMeasurable.quasiMeasurePreserving
    {_m0 : MeasurableSpace α} {μ : Measure α} (hf : AEMeasurable f μ) :
    QuasiMeasurePreserving f μ (μ.map f) :=
  ⟨hf, AbsolutelyContinuous.rfl⟩

protected theorem _root_.Measurable.quasiMeasurePreserving
    {_m0 : MeasurableSpace α} (hf : Measurable f) (μ : Measure α) :
    QuasiMeasurePreserving f μ (μ.map f) :=
  hf.aemeasurable.quasiMeasurePreserving

theorem mono_left (h : QuasiMeasurePreserving f μa μb) (ha : μa' ≪ μa) :
    QuasiMeasurePreserving f μa' μb :=
  ⟨h.aemeasurable.mono_ac ha, (ha.map_of_aemeasurable h.aemeasurable).trans h.absolutelyContinuous⟩

theorem mono_right (h : QuasiMeasurePreserving f μa μb) (ha : μb ≪ μb') :
    QuasiMeasurePreserving f μa μb' :=
  ⟨h.aemeasurable, h.absolutelyContinuous.trans ha⟩

@[gcongr, mono]
theorem mono (ha : μa' ≪ μa) (hb : μb ≪ μb') (h : QuasiMeasurePreserving f μa μb) :
    QuasiMeasurePreserving f μa' μb' :=
  (h.mono_left ha).mono_right hb

theorem of_eq_ae {μ' ν' : Measure α} {f : α → α} (hf : QuasiMeasurePreserving f μ ν)
    (hμ : ae μ = ae μ') (hν : ae ν = ae ν') :
    QuasiMeasurePreserving f μ' ν' :=
  hf.mono hμ.ge.absolutelyContinuous_of_ae hν.le.absolutelyContinuous_of_ae

theorem congr_ae {μ' ν' : Measure α} {f : α → α} (hμ : ae μ = ae μ') (hν : ae ν = ae ν') :
    QuasiMeasurePreserving f μ ν ↔ QuasiMeasurePreserving f μ' ν' :=
  ⟨fun h ↦ h.of_eq_ae hμ hν, fun h ↦ h.of_eq_ae hμ.symm hν.symm⟩

theorem congr_ae' {f : α → α} (h : ae μ = ae ν) :
    QuasiMeasurePreserving f μ μ ↔ QuasiMeasurePreserving f ν ν :=
  QuasiMeasurePreserving.congr_ae h h

theorem of_eq_ae' {f : α → α} (hf : QuasiMeasurePreserving f μ μ) (h : ae μ = ae ν) :
    QuasiMeasurePreserving f ν ν :=
  (QuasiMeasurePreserving.congr_ae' h).1 hf

@[fun_prop]
protected theorem comp {g : β → γ} {f : α → β} (hg : QuasiMeasurePreserving g μb μc)
    (hf : QuasiMeasurePreserving f μa μb) : QuasiMeasurePreserving (g ∘ f) μa μc :=
  have hg' : AEMeasurable g (μa.map f) := hg.aemeasurable.mono_ac hf.absolutelyContinuous
  ⟨hg'.comp_aemeasurable hf.aemeasurable, by
    rw [← hg'.map_map_of_aemeasurable hf.aemeasurable]
    exact hf.absolutelyContinuous.map_of_aemeasurable hg.aemeasurable
      |>.trans hg.absolutelyContinuous⟩

@[fun_prop]
protected theorem iterate {f : α → α} (hf : QuasiMeasurePreserving f μa μa) :
    ∀ n, QuasiMeasurePreserving f^[n] μa μa
  | 0 => QuasiMeasurePreserving.id μa
  | n + 1 => hf.comp (hf.iterate n)

protected theorem congr (hf : QuasiMeasurePreserving f μa μb) {f' : α → β}
    (h : f =ᵐ[μa] f') : QuasiMeasurePreserving f' μa μb := by
  refine ⟨hf.aemeasurable.congr h, ?_⟩
  rw [Measure.map_congr h.symm]
  exact hf.absolutelyContinuous

theorem smul_measure {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (hf : QuasiMeasurePreserving f μa μb) (c : R) : QuasiMeasurePreserving f (c • μa) (c • μb) :=
  ⟨hf.aemeasurable.smul_measure c, by
    rw [Measure.map_smul _ hf.aemeasurable]
    exact hf.absolutelyContinuous.smul c⟩

theorem ae_map_le (h : QuasiMeasurePreserving f μa μb) : ae (μa.map f) ≤ ae μb :=
  h.absolutelyContinuous.ae_le

theorem tendsto_ae (h : QuasiMeasurePreserving f μa μb) : Tendsto f (ae μa) (ae μb) :=
  (tendsto_ae_map h.aemeasurable).mono_right h.ae_map_le

theorem ae (h : QuasiMeasurePreserving f μa μb) {p : β → Prop} (hg : ∀ᵐ x ∂μb, p x) :
    ∀ᵐ x ∂μa, p (f x) :=
  h.tendsto_ae hg

@[gcongr]
theorem ae_eq_comp (h : QuasiMeasurePreserving f μa μb) {g₁ g₂ : β → δ} (hg : g₁ =ᵐ[μb] g₂) :
    g₁ ∘ f =ᵐ[μa] g₂ ∘ f :=
  h.ae hg

@[deprecated (since := "2026-08-01")] alias ae_eq := ae_eq_comp

theorem preimage_null (h : QuasiMeasurePreserving f μa μb) {s : Set β} (hs : μb s = 0) :
    μa (f ⁻¹' s) = 0 :=
  preimage_null_of_map_null h.aemeasurable (h.absolutelyContinuous hs)

theorem preimage_mono_ae {s t : Set β} (hf : QuasiMeasurePreserving f μa μb) (h : s ≤ᵐ[μb] t) :
    f ⁻¹' s ≤ᵐ[μa] f ⁻¹' t :=
  eventually_map.mp <|
    Eventually.filter_mono (tendsto_ae_map hf.aemeasurable) (Eventually.filter_mono hf.ae_map_le h)

theorem preimage_ae_eq {s t : Set β} (hf : QuasiMeasurePreserving f μa μb) (h : s =ᵐ[μb] t) :
    f ⁻¹' s =ᵐ[μa] f ⁻¹' t :=
  EventuallySubset.antisymm (hf.preimage_mono_ae h.subset) (hf.preimage_mono_ae h.symm.subset)

/-- The preimage of a null measurable set under a (quasi-)measure-preserving map is a null
measurable set. -/
theorem _root_.MeasureTheory.NullMeasurableSet.preimage {s : Set β} (hs : NullMeasurableSet s μb)
    (hf : QuasiMeasurePreserving f μa μb) : NullMeasurableSet (f ⁻¹' s) μa :=
  let ⟨_t, htm, hst⟩ := hs
  (hf.aemeasurable.nullMeasurableSet_preimage htm).congr (hf.preimage_ae_eq hst).symm

theorem preimage_iterate_ae_eq {s : Set α} {f : α → α} (hf : QuasiMeasurePreserving f μ μ) (k : ℕ)
    (hs : f ⁻¹' s =ᵐ[μ] s) : f^[k] ⁻¹' s =ᵐ[μ] s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ, preimage_comp]
    exact (hf.preimage_ae_eq ih).trans hs

theorem image_zpow_ae_eq {s : Set α} {e : α ≃ α} (he : QuasiMeasurePreserving e μ μ)
    (he' : QuasiMeasurePreserving e.symm μ μ) (k : ℤ) (hs : e '' s =ᵐ[μ] s) :
    (⇑(e ^ k)) '' s =ᵐ[μ] s := by
  rw [Equiv.image_eq_preimage_symm]
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · replace hs : (⇑e⁻¹) ⁻¹' s =ᵐ[μ] s := by rwa [Equiv.image_eq_preimage_symm] at hs
    replace he' : (⇑e⁻¹)^[k] ⁻¹' s =ᵐ[μ] s := he'.preimage_iterate_ae_eq k hs
    rwa [Equiv.Perm.iterate_eq_pow e⁻¹ k, inv_pow e k] at he'
  · rw [zpow_neg, zpow_natCast]
    replace hs : e ⁻¹' s =ᵐ[μ] s := by
      convert he.preimage_ae_eq hs.symm
      rw [Equiv.preimage_image]
    replace he : (⇑e)^[k] ⁻¹' s =ᵐ[μ] s := he.preimage_iterate_ae_eq k hs
    rwa [Equiv.Perm.iterate_eq_pow e k] at he

-- Need to specify `α := Set α` below because of diamond; see https://github.com/leanprover-community/mathlib4/issues/10941
theorem limsup_preimage_iterate_ae_eq {f : α → α} (hf : QuasiMeasurePreserving f μ μ)
    (hs : f ⁻¹' s =ᵐ[μ] s) : limsup (α := Set α) (fun n => (preimage f)^[n] s) atTop =ᵐ[μ] s :=
  limsup_ae_eq_of_forall_ae_eq (fun n => (preimage f)^[n] s) fun n ↦ by
    simpa only [Set.preimage_iterate_eq] using hf.preimage_iterate_ae_eq n hs

-- Need to specify `α := Set α` below because of diamond; see https://github.com/leanprover-community/mathlib4/issues/10941
theorem liminf_preimage_iterate_ae_eq {f : α → α} (hf : QuasiMeasurePreserving f μ μ)
    (hs : f ⁻¹' s =ᵐ[μ] s) : liminf (α := Set α) (fun n => (preimage f)^[n] s) atTop =ᵐ[μ] s :=
  liminf_ae_eq_of_forall_ae_eq (fun n => (preimage f)^[n] s) fun n ↦ by
    simpa only [Set.preimage_iterate_eq] using hf.preimage_iterate_ae_eq n hs

/-- For a quasi-measure-preserving measurable self-map `f`, if a null measurable set `s` is a.e.
invariant, then it is a.e. equal to a measurable invariant set.
-/
theorem exists_preimage_eq_of_preimage_ae {f : α → α} (h : QuasiMeasurePreserving f μ μ)
    (hfm : Measurable f) (hs : NullMeasurableSet s μ) (hs' : f ⁻¹' s =ᵐ[μ] s) :
    ∃ t : Set α, MeasurableSet t ∧ t =ᵐ[μ] s ∧ f ⁻¹' t = t := by
  obtain ⟨t, htm, ht⟩ := hs
  refine ⟨limsup (f^[·] ⁻¹' t) atTop, ?_, ?_, ?_⟩
  · exact .measurableSet_limsup fun n ↦ hfm.iterate n htm
  · have : f ⁻¹' t =ᵐ[μ] t := (h.preimage_ae_eq ht.symm).trans (hs'.trans ht)
    exact limsup_ae_eq_of_forall_ae_eq _ fun n ↦ .trans (h.preimage_iterate_ae_eq _ this) ht.symm
  · simp only [Set.preimage_iterate_eq]
    exact CompleteLatticeHom.apply_limsup_iterate (CompleteLatticeHom.setPreimage f) t

/-- For a quasi-measure-preserving self-map `f`, if a null measurable set `s` is a.e. invariant,
then it is a.e. equal to a null measurable invariant set. -/
theorem exists_preimage_eq_of_preimage_ae₀ {f : α → α} (h : QuasiMeasurePreserving f μ μ)
    (hs : NullMeasurableSet s μ) (hs' : f ⁻¹' s =ᵐ[μ] s) :
    ∃ t : Set α, NullMeasurableSet t μ ∧ t =ᵐ[μ] s ∧ f ⁻¹' t = t := by
  refine ⟨limsup (f^[·] ⁻¹' s) atTop, ?_, ?_, ?_⟩
  · simp only [limsup_eq_iInf_iSup_of_nat']
    exact .iInter fun _ ↦ .iUnion fun _ ↦ hs.preimage (h.iterate _)
  · exact limsup_ae_eq_of_forall_ae_eq _ fun n ↦ h.preimage_iterate_ae_eq n hs'
  · simp only [Set.preimage_iterate_eq]
    exact CompleteLatticeHom.apply_limsup_iterate (CompleteLatticeHom.setPreimage f) s

/-- If a quasi-measure-preserving map `f` maps a set `s` to a set `t`,
then it is quasi-measure-preserving with respect to the restrictions of the measures. -/
protected theorem restrict {ν : Measure β} {f : α → β}
    (hf : QuasiMeasurePreserving f μ ν) {t : Set β} (hmaps : MapsTo f s t) :
    QuasiMeasurePreserving f (μ.restrict s) (ν.restrict t) where
  aemeasurable := hf.aemeasurable.restrict
  absolutelyContinuous := AbsolutelyContinuous.mk fun u hum hu ↦ by
    have hfr : AEMeasurable f (μ.restrict s) := hf.aemeasurable.restrict
    rw [restrict_apply hum] at hu
    rw [map_apply_of_aemeasurable hfr hum, restrict_apply₀ (hfr.nullMeasurableSet_preimage hum),
      measure_mono_null _ (hf.preimage_null hu)]
    grw [preimage_inter, hmaps.subset_preimage]

open scoped Pointwise

@[to_additive]
theorem smul_ae_eq_of_ae_eq {G α : Type*} [Group G] [MulAction G α] {_ : MeasurableSpace α}
    {s t : Set α} {μ : Measure α} (g : G)
    (h_qmp : QuasiMeasurePreserving (g⁻¹ • · : α → α) μ μ)
    (h_ae_eq : s =ᵐ[μ] t) : (g • s : Set α) =ᵐ[μ] (g • t : Set α) := by
  simpa only [← preimage_smul_inv] using! h_qmp.preimage_ae_eq h_ae_eq

end QuasiMeasurePreserving

section Pointwise

open scoped Pointwise

@[to_additive]
theorem pairwise_aedisjoint_of_aedisjoint_forall_ne_one {G α : Type*} [Group G] [MulAction G α]
    {_ : MeasurableSpace α} {μ : Measure α} {s : Set α}
    (h_ae_disjoint : ∀ g ≠ (1 : G), AEDisjoint μ (g • s) s)
    (h_qmp : ∀ g : G, QuasiMeasurePreserving (g • ·) μ μ) :
    Pairwise (AEDisjoint μ on fun g : G => g • s) := by
  intro g₁ g₂ hg
  let g := g₂⁻¹ * g₁
  replace hg : g ≠ 1 := by
    rw [Ne, inv_mul_eq_one]
    exact hg.symm
  have : (g₂⁻¹ • ·) ⁻¹' (g • s ∩ s) = g₁ • s ∩ g₂ • s := by
    rw [preimage_eq_iff_eq_image (MulAction.bijective g₂⁻¹), image_smul, smul_set_inter, smul_smul,
      smul_smul, inv_mul_cancel, one_smul]
  change μ (g₁ • s ∩ g₂ • s) = 0
  exact this ▸ (h_qmp g₂⁻¹).preimage_null (h_ae_disjoint g hg)

end Pointwise

theorem NullMeasurable.comp_quasiMeasurePreserving {ν : Measure β}
    {f : α → β} {g : β → γ} (hg : NullMeasurable g ν) (hf : QuasiMeasurePreserving f μ ν) :
    NullMeasurable (g ∘ f) μ := fun _s hs ↦ (hg hs).preimage hf

theorem AEDisjoint.preimage {ν : Measure β} {f : α → β} {s t : Set β} (ht : AEDisjoint ν s t)
    (hf : QuasiMeasurePreserving f μ ν) : AEDisjoint μ (f ⁻¹' s) (f ⁻¹' t) :=
  hf.preimage_null ht

/-! ### Deprecated aliases for the former `MeasureTheory.Measure` namespace -/

@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving := MeasureTheory.QuasiMeasurePreserving
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.mk := MeasureTheory.QuasiMeasurePreserving.mk
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.measurable :=
  MeasureTheory.QuasiMeasurePreserving.aemeasurable
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.absolutelyContinuous :=
  MeasureTheory.QuasiMeasurePreserving.absolutelyContinuous
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.id := MeasureTheory.QuasiMeasurePreserving.id
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.mono_left :=
  MeasureTheory.QuasiMeasurePreserving.mono_left
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.mono_right :=
  MeasureTheory.QuasiMeasurePreserving.mono_right
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.mono := MeasureTheory.QuasiMeasurePreserving.mono
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.comp := MeasureTheory.QuasiMeasurePreserving.comp
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.iterate :=
  MeasureTheory.QuasiMeasurePreserving.iterate
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.aemeasurable :=
  MeasureTheory.QuasiMeasurePreserving.aemeasurable
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.congr := MeasureTheory.QuasiMeasurePreserving.congr
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.smul_measure :=
  MeasureTheory.QuasiMeasurePreserving.smul_measure
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.ae_map_le :=
  MeasureTheory.QuasiMeasurePreserving.ae_map_le
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.tendsto_ae :=
  MeasureTheory.QuasiMeasurePreserving.tendsto_ae
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.ae := MeasureTheory.QuasiMeasurePreserving.ae
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.ae_eq_comp :=
  MeasureTheory.QuasiMeasurePreserving.ae_eq_comp
@[deprecated (since := "2026-08-01")]
protected alias Measure.QuasiMeasurePreserving.ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.ae_eq_comp
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.preimage_null :=
  MeasureTheory.QuasiMeasurePreserving.preimage_null
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.preimage_mono_ae :=
  MeasureTheory.QuasiMeasurePreserving.preimage_mono_ae
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.preimage_ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.preimage_ae_eq
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.preimage_iterate_ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.preimage_iterate_ae_eq
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.image_zpow_ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.image_zpow_ae_eq
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.limsup_preimage_iterate_ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.limsup_preimage_iterate_ae_eq
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.liminf_preimage_iterate_ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.liminf_preimage_iterate_ae_eq
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.exists_preimage_eq_of_preimage_ae :=
  MeasureTheory.QuasiMeasurePreserving.exists_preimage_eq_of_preimage_ae
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.restrict :=
  MeasureTheory.QuasiMeasurePreserving.restrict
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.smul_ae_eq_of_ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.smul_ae_eq_of_ae_eq
@[deprecated (since := "2026-09-23")]
protected alias Measure.QuasiMeasurePreserving.vadd_ae_eq_of_ae_eq :=
  MeasureTheory.QuasiMeasurePreserving.vadd_ae_eq_of_ae_eq
@[deprecated (since := "2026-09-23")]
protected alias Measure.pairwise_aedisjoint_of_aedisjoint_forall_ne_one :=
  MeasureTheory.pairwise_aedisjoint_of_aedisjoint_forall_ne_one
@[deprecated (since := "2026-09-23")]
protected alias Measure.pairwise_aedisjoint_of_aedisjoint_forall_ne_zero :=
  MeasureTheory.pairwise_aedisjoint_of_aedisjoint_forall_ne_zero

end MeasureTheory

open MeasureTheory

namespace MeasurableEquiv

variable {_ : MeasurableSpace α} [MeasurableSpace β]

theorem quasiMeasurePreserving_symm (μ : Measure α) (e : α ≃ᵐ β) :
    QuasiMeasurePreserving e.symm (μ.map e) μ :=
  ⟨e.symm.aemeasurable, by
    rw [Measure.map_map, e.symm_comp_self, Measure.map_id] <;> measurability⟩

end MeasurableEquiv

namespace AEMeasurable

variable {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
  {μa : Measure α} {μb : Measure β} {f : α → β}

@[fun_prop]
theorem comp_quasiMeasurePreserving {g : β → γ} (hg : AEMeasurable g μb)
    (hf : QuasiMeasurePreserving f μa μb) : AEMeasurable (g ∘ f) μa :=
  (hg.mono_ac hf.absolutelyContinuous).comp_aemeasurable hf.aemeasurable

theorem map_map_of_quasiMeasurePreserving {g : β → γ} (hg : AEMeasurable g μb)
    (hf : QuasiMeasurePreserving f μa μb) : (μa.map f).map g = μa.map (g ∘ f) :=
  (hg.mono_ac hf.absolutelyContinuous).map_map_of_aemeasurable hf.aemeasurable

end AEMeasurable
