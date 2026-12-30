/-
Copyright (c) 2018 Rohan Mitta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Mitta, Kevin Buzzard, Alistair Tucker, Johannes Hölzl, Yury Kudryashov, Winston Yin
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Topology.EMetricSpace.Diam

/-!
# Lipschitz continuous functions

A map `f : X → Y` between two (extended) metric spaces is called _Lipschitz continuous_
with constant `K ≥ 0` if for all `x, y` we have `edist (f x) (f y) ≤ K * edist x y`.
For a metric space, the latter inequality is equivalent to `dist (f x) (f y) ≤ K * dist x y`.
There is also a version asserting this inequality only for `x` and `y` in some set `s`.
Finally, `f : X → Y` is called _locally Lipschitz continuous_ if each `x : X` has a neighbourhood
on which `f` is Lipschitz continuous (with some constant).

In this file we provide various ways to prove that various combinations of Lipschitz continuous
functions are Lipschitz continuous. We also prove that Lipschitz continuous functions are
uniformly continuous, and that locally Lipschitz functions are continuous.

## Main definitions and lemmas

* `LipschitzWith K f`: states that `f` is Lipschitz with constant `K : ℝ≥0`
* `LipschitzOnWith K f s`: states that `f` is Lipschitz with constant `K : ℝ≥0` on a set `s`
* `LipschitzWith.uniformContinuous`: a Lipschitz function is uniformly continuous
* `LipschitzOnWith.uniformContinuousOn`: a function which is Lipschitz on a set `s` is uniformly
  continuous on `s`.
* `LocallyLipschitz f`: states that `f` is locally Lipschitz
* `LocallyLipschitzOn f s`: states that `f` is locally Lipschitz on `s`.
* `LocallyLipschitz.continuous`: a locally Lipschitz function is continuous.

## Implementation notes

The parameter `K` has type `ℝ≥0`. This way we avoid conjunction in the definition and have
coercions both to `ℝ` and `ℝ≥0∞`. Constructors whose names end with `'` take `K : ℝ` as an
argument, and return `LipschitzWith (Real.toNNReal K) f`.
-/

@[expose] public section

universe u v w x

open Filter Function Set
open scoped NNReal ENNReal

open scoped Topology

variable {X : Type u} {Y : Type v} {Z : Type w} {ι : Type x}

section WeakPseudoEMetricSpace
variable {K : ℝ≥0} {s t : Set X} {f : X → Y}

/-- A function `f` is *Lipschitz continuous* with constant `K ≥ 0` if for all `x, y`
we have `dist (f x) (f y) ≤ K * dist x y`. -/
def LipschitzWith [EDist X] [EDist Y] (K : ℝ≥0) (f : X → Y) :=
  ∀ x y, edist (f x) (f y) ≤ K * edist x y

/-- A function `f` is *Lipschitz continuous* with constant `K ≥ 0` *on `s`* if
for all `x, y` in `s` we have `dist (f x) (f y) ≤ K * dist x y`. -/
def LipschitzOnWith [EDist X] [EDist Y] (K : ℝ≥0) (f : X → Y) (s : Set X) :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → edist (f x) (f y) ≤ K * edist x y

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]

/-- `f : X → Y` is called *locally Lipschitz continuous* iff every point `x`
has a neighbourhood on which `f` is Lipschitz. -/
def LocallyLipschitz (f : X → Y) : Prop := ∀ x, ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t

/-- `f : X → Y` is called *locally Lipschitz continuous* on `s` iff every point `x` of `s`
has a neighbourhood within `s` on which `f` is Lipschitz. -/
def LocallyLipschitzOn (s : Set X) (f : X → Y) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∃ K, ∃ t ∈ 𝓝[s] x, LipschitzOnWith K f t

/-- Every function is Lipschitz on the empty set (with any Lipschitz constant). -/
@[simp]
theorem lipschitzOnWith_empty (K : ℝ≥0) (f : X → Y) : LipschitzOnWith K f ∅ := fun _ => False.elim

@[simp] lemma locallyLipschitzOn_empty (f : X → Y) : LocallyLipschitzOn ∅ f := fun _ ↦ False.elim

/-- Being Lipschitz on a set is monotone w.r.t. that set. -/
@[gcongr]
theorem LipschitzOnWith.mono (hf : LipschitzOnWith K f t) (h : s ⊆ t) : LipschitzOnWith K f s :=
  fun _x x_in _y y_in => hf (h x_in) (h y_in)

@[gcongr]
lemma LocallyLipschitzOn.mono (hf : LocallyLipschitzOn t f) (h : s ⊆ t) : LocallyLipschitzOn s f :=
  fun x hx ↦ by obtain ⟨K, u, hu, hfu⟩ := hf (h hx); exact ⟨K, u, nhdsWithin_mono _ h hu, hfu⟩

/-- `f` is Lipschitz iff it is Lipschitz on the entire space. -/
@[simp] lemma lipschitzOnWith_univ : LipschitzOnWith K f univ ↔ LipschitzWith K f := by
  simp [LipschitzOnWith, LipschitzWith]

@[simp] lemma locallyLipschitzOn_univ : LocallyLipschitzOn univ f ↔ LocallyLipschitz f := by
  simp [LocallyLipschitzOn, LocallyLipschitz]

protected lemma LocallyLipschitz.locallyLipschitzOn (h : LocallyLipschitz f) :
    LocallyLipschitzOn s f := (locallyLipschitzOn_univ.2 h).mono s.subset_univ

theorem lipschitzOnWith_iff_restrict :
    LipschitzOnWith K f s ↔ LipschitzWith K (s.domRestrict f) := by
  simp [LipschitzOnWith, LipschitzWith]

lemma lipschitzOnWith_restrict {t : Set s} :
    LipschitzOnWith K (s.domRestrict f) t ↔ LipschitzOnWith K f (s ∩ Subtype.val '' t) := by
  simp [LipschitzOnWith]

lemma locallyLipschitzOn_iff_restrict :
    LocallyLipschitzOn s f ↔ LocallyLipschitz (s.domRestrict f) := by
  simp only [LocallyLipschitzOn, LocallyLipschitz, SetCoe.forall',
    lipschitzOnWith_restrict,
    nhds_subtype_eq_comap_nhdsWithin, mem_comap]
  congr! with x K
  constructor
  · rintro ⟨t, ht, hft⟩
    exact ⟨_, ⟨t, ht, Subset.rfl⟩, hft.mono <| inter_subset_right.trans <| image_preimage_subset ..⟩
  · rintro ⟨t, ⟨u, hu, hut⟩, hft⟩
    exact ⟨s ∩ u, Filter.inter_mem self_mem_nhdsWithin hu,
      hft.mono fun x hx ↦ ⟨hx.1, ⟨x, hx.1⟩, hut hx.2, rfl⟩⟩

alias ⟨LipschitzOnWith.to_restrict, _⟩ := lipschitzOnWith_iff_restrict
alias ⟨LocallyLipschitzOn.restrict, _⟩ := locallyLipschitzOn_iff_restrict

lemma Set.MapsTo.lipschitzOnWith_iff_restrict {t : Set Y} (h : MapsTo f s t) :
    LipschitzOnWith K f s ↔ LipschitzWith K (h.restrict f s t) :=
  _root_.lipschitzOnWith_iff_restrict

alias ⟨LipschitzOnWith.mapsToRestrict, _⟩ := Set.MapsTo.lipschitzOnWith_iff_restrict

end WeakPseudoEMetricSpace

namespace LipschitzWith

open Metric

variable {K : ℝ≥0} {f : X → Y} {x y : X} {r : ℝ≥0∞} {s : Set X}

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]

protected theorem lipschitzOnWith (h : LipschitzWith K f) : LipschitzOnWith K f s :=
  fun x _ y _ => h x y

theorem edist_le_mul (h : LipschitzWith K f) (x y : X) : edist (f x) (f y) ≤ K * edist x y :=
  h x y

theorem edist_le_mul_of_le (h : LipschitzWith K f) (hr : edist x y ≤ r) :
    edist (f x) (f y) ≤ K * r :=
  (h x y).trans <| mul_right_mono hr

theorem edist_lt_mul_of_lt (h : LipschitzWith K f) (hK : K ≠ 0) (hr : edist x y < r) :
    edist (f x) (f y) < K * r := by grw [h x y]; gcongr; simp

theorem mapsTo_closedEBall (h : LipschitzWith K f) (x : X) (r : ℝ≥0∞) :
    MapsTo f (closedEBall x r) (closedEBall (f x) (K * r)) := fun _y hy => h.edist_le_mul_of_le hy

theorem mapsTo_eball (h : LipschitzWith K f) (hK : K ≠ 0) (x : X) (r : ℝ≥0∞) :
    MapsTo f (eball x r) (eball (f x) (K * r)) := fun _y hy => h.edist_lt_mul_of_lt hK hy

theorem edist_lt_top (hf : LipschitzWith K f) {x y : X} (h : edist x y ≠ ⊤) :
    edist (f x) (f y) < ⊤ :=
  (hf x y).trans_lt (by finiteness)

theorem mul_edist_le (h : LipschitzWith K f) (x y : X) :
    (K⁻¹ : ℝ≥0∞) * edist (f x) (f y) ≤ edist x y := by
  rw [mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul' (h x y)

protected theorem of_edist_le (h : ∀ x y, edist (f x) (f y) ≤ edist x y) : LipschitzWith 1 f :=
  fun x y => by simp [h]

protected theorem weaken (hf : LipschitzWith K f) {K' : ℝ≥0} (h : K ≤ K') : LipschitzWith K' f :=
  fun x y => le_trans (hf x y) <| mul_left_mono (ENNReal.coe_le_coe.2 h)

theorem ediam_image_le (hf : LipschitzWith K f) (s : Set X) :
    Metric.ediam (f '' s) ≤ K * Metric.ediam s := by
  apply Metric.ediam_le
  rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
  exact hf.edist_le_mul_of_le (Metric.edist_le_ediam_of_mem hx hy)

theorem edist_lt_of_edist_lt_div (hf : LipschitzWith K f) {x y : X} {d : ℝ≥0∞}
    (h : edist x y < d / K) : edist (f x) (f y) < d :=
  calc
    edist (f x) (f y) ≤ K * edist x y := hf x y
    _ < d := ENNReal.mul_lt_of_lt_div' h

end WeakPseudoEMetricSpace

/-- A Lipschitz function is uniformly continuous. -/
protected theorem uniformContinuous [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hf : LipschitzWith K f) : UniformContinuous f :=
  EMetric.uniformContinuous_iff.2 fun ε εpos =>
    ⟨ε / K, ENNReal.div_pos_iff.2 ⟨ne_of_gt εpos, ENNReal.coe_ne_top⟩, hf.edist_lt_of_edist_lt_div⟩

/-- A Lipschitz function is continuous. -/
protected theorem continuous [PseudoEMetricSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    (hf : LipschitzWith K f) : Continuous f :=
  let := PseudoEMetricSpace.ofEDist (α := Y) edist edist_self edist_comm edist_triangle
  continuous_le_rng WeakPseudoEMetricSpace.topology_le hf.uniformContinuous.continuous

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
  [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]

/-- Constant functions are Lipschitz (with any constant). -/
protected theorem const (b : Y) : LipschitzWith 0 fun _ : X => b := fun x y => by
  simp

protected theorem const' (b : Y) {K : ℝ≥0} : LipschitzWith K fun _ : X => b := fun x y => by
  simp

@[simp]
lemma zero_iff {X Y : Type*} [EDist X] [TopologicalSpace Y] [WeakEMetricSpace Y] (f : X → Y) :
    LipschitzWith 0 f ↔ ∀ x y, f x = f y := by
  simp [LipschitzWith]

/-- The identity is 1-Lipschitz. -/
protected theorem id : LipschitzWith 1 (@id X) :=
  LipschitzWith.of_edist_le fun _ _ => le_rfl

/-- The inclusion of a subset is 1-Lipschitz. -/
protected theorem subtypeVal (s : Set X) : LipschitzWith 1 (Subtype.val : s → X) :=
  LipschitzWith.of_edist_le fun _ _ => le_rfl

@[deprecated (since := "2026-11-10")]
protected alias subtype_val := LipschitzWith.subtypeVal

theorem subtype_mk (hf : LipschitzWith K f) {p : Y → Prop} (hp : ∀ x, p (f x)) :
    LipschitzWith K (fun x => ⟨f x, hp x⟩ : X → { y // p y }) :=
  hf

protected theorem eval {X : ι → Type u} [∀ i, EDist (X i)] [Fintype ι] (i : ι) :
    LipschitzWith 1 (Function.eval i : (∀ i, X i) → X i) := by
  intro f g
  simpa only [ENNReal.coe_one, one_mul] using edist_le_pi_edist f g i

/-- The restriction of a `K`-Lipschitz function is `K`-Lipschitz. -/
protected theorem restrict (hf : LipschitzWith K f) (s : Set X) :
    LipschitzWith K (s.domRestrict f) := fun x y => hf x y

/-- The composition of Lipschitz functions is Lipschitz. -/
protected theorem comp {Kf Kg : ℝ≥0} {f : Y → Z} {g : X → Y} (hf : LipschitzWith Kf f)
    (hg : LipschitzWith Kg g) : LipschitzWith (Kf * Kg) (f ∘ g) := fun x y =>
  calc
    edist (f (g x)) (f (g y)) ≤ Kf * edist (g x) (g y) := hf _ _
    _ ≤ Kf * (Kg * edist x y) := mul_right_mono (hg _ _)
    _ = (Kf * Kg : ℝ≥0) * edist x y := by rw [← mul_assoc, ENNReal.coe_mul]

theorem comp_lipschitzOnWith {Kf Kg : ℝ≥0} {f : Y → Z} {g : X → Y} {s : Set X}
    (hf : LipschitzWith Kf f) (hg : LipschitzOnWith Kg g s) : LipschitzOnWith (Kf * Kg) (f ∘ g) s :=
  lipschitzOnWith_iff_restrict.mpr <| hf.comp hg.to_restrict

end WeakPseudoEMetricSpace

section Prod

/-- If `f` and `g` are Lipschitz functions, so is the induced map `f × g` to the product type. -/
protected theorem prodMk [TopologicalSpace X] [WeakPseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {f : X → Y} {Kf : ℝ≥0} (hf : LipschitzWith Kf f) {g : X → Z} {Kg : ℝ≥0}
    (hg : LipschitzWith Kg g) : LipschitzWith (max Kf Kg) fun x => (f x, g x) := by
  intro x y
  rw [ENNReal.coe_mono.map_max, Prod.edist_eq, max_mul]
  exact max_le_max (hf x y) (hg x y)

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

protected theorem prod_fst : LipschitzWith 1 (@Prod.fst X Y) :=
  LipschitzWith.of_edist_le fun _ _ => le_max_left _ _

protected theorem prod_snd : LipschitzWith 1 (@Prod.snd X Y) :=
  LipschitzWith.of_edist_le fun _ _ => le_max_right _ _

protected theorem prodMk_left (a : X) : LipschitzWith 1 (Prod.mk a : Y → X × Y) := by
  simpa only [max_eq_right zero_le_one] using! (LipschitzWith.const a).prodMk LipschitzWith.id

protected theorem prodMk_right (b : Y) : LipschitzWith 1 fun a : X => (a, b) := by
  simpa only [max_eq_left zero_le_one] using! LipschitzWith.id.prodMk (LipschitzWith.const b)

protected theorem uncurry [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]
    {f : X → Y → Z} {Kα Kβ : ℝ≥0}
    (hα : ∀ b, LipschitzWith Kα fun a => f a b) (hβ : ∀ a, LipschitzWith Kβ (f a)) :
    LipschitzWith (Kα + Kβ) (Function.uncurry f) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Function.uncurry, ENNReal.coe_add, add_mul]
  apply le_trans (edist_triangle _ (f a₂ b₁) _)
  exact
    add_le_add (le_trans (hα _ _ _) <| mul_right_mono <| le_max_left _ _)
      (le_trans (hβ _ _ _) <| mul_right_mono <| le_max_right _ _)

end Prod

section End

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- Iterates of a Lipschitz function are Lipschitz. -/
protected theorem iterate {f : X → X} (hf : LipschitzWith K f) : ∀ n, LipschitzWith (K ^ n) f^[n]
  | 0 => by simpa only [pow_zero] using! LipschitzWith.id
  | n + 1 => by rw [pow_succ']; exact hf.comp (LipschitzWith.iterate hf n)

theorem edist_iterate_succ_le_geometric {f : X → X} (hf : LipschitzWith K f) (x n) :
    edist (f^[n] x) (f^[n + 1] x) ≤ edist x (f x) * (K : ℝ≥0∞) ^ n := by
  rw [iterate_succ, mul_comm]
  simpa only [ENNReal.coe_pow] using! (hf.iterate n) x (f x)

protected theorem mul_end {f g : Function.End X} {Kf Kg} (hf : LipschitzWith Kf f)
    (hg : LipschitzWith Kg g) : LipschitzWith (Kf * Kg) (f * g : Function.End X) :=
  hf.comp hg

/-- The product of a list of Lipschitz continuous endomorphisms is a Lipschitz continuous
endomorphism. -/
protected theorem list_prod (f : ι → Function.End X) (K : ι → ℝ≥0)
    (h : ∀ i, LipschitzWith (K i) (f i)) : ∀ l : List ι, LipschitzWith (l.map K).prod (l.map f).prod
  | [] => by simpa using! LipschitzWith.id
  | i::l => by
    simp only [List.map_cons, List.prod_cons]
    exact (h i).mul_end (LipschitzWith.list_prod f K h l)

protected theorem pow_end {f : Function.End X} {K} (h : LipschitzWith K f) :
    ∀ n : ℕ, LipschitzWith (K ^ n) (f ^ n : Function.End X)
  | 0 => by simpa only [pow_zero] using! LipschitzWith.id
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (LipschitzWith.pow_end h n).mul_end h

end End

end LipschitzWith

namespace LipschitzOnWith

variable {K : ℝ≥0} {s : Set X} {f : X → Y}

@[simp]
lemma zero_iff [EDist X] [TopologicalSpace Y] [WeakEMetricSpace Y] (f : X → Y) :
    LipschitzOnWith 0 f s ↔ ∀ x ∈ s, ∀ y ∈ s, f x = f y := by
  simp [LipschitzOnWith]

protected theorem uniformContinuousOn [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hf : LipschitzOnWith K f s) : UniformContinuousOn f s :=
  uniformContinuousOn_iff_restrict.mpr hf.to_restrict.uniformContinuous

protected theorem continuousOn [PseudoEMetricSpace X] [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] (hf : LipschitzOnWith K f s) : ContinuousOn f s :=
  continuousOn_iff_continuous_domRestrict.mpr hf.to_restrict.continuous

/-- If `f` and `g` are Lipschitz on `s`, so is the induced map `f × g` to the product type. -/
protected theorem prodMk [TopologicalSpace X] [WeakPseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {g : X → Z} {Kf Kg : ℝ≥0} (hf : LipschitzOnWith Kf f s)
    (hg : LipschitzOnWith Kg g s) : LipschitzOnWith (max Kf Kg) (fun x => (f x, g x)) s := by
  intro _ hx _ hy
  rw [ENNReal.coe_mono.map_max, Prod.edist_eq, max_mul]
  exact max_le_max (hf hx hy) (hg hx hy)

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
  [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]

protected theorem weaken (hf : LipschitzOnWith K f s) {K' : ℝ≥0} (h : K ≤ K') :
    LipschitzOnWith K' f s :=
  fun _ hx _ hy => (hf hx hy).trans <| mul_left_mono (ENNReal.coe_le_coe.2 h)

theorem edist_le_mul_of_le (h : LipschitzOnWith K f s) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    {r : ℝ≥0∞} (hr : edist x y ≤ r) :
    edist (f x) (f y) ≤ K * r :=
  (h hx hy).trans <| mul_right_mono hr

theorem edist_lt_of_edist_lt_div (hf : LipschitzOnWith K f s) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    {d : ℝ≥0∞} (hd : edist x y < d / K) : edist (f x) (f y) < d :=
  hf.to_restrict.edist_lt_of_edist_lt_div <| show edist (⟨x, hx⟩ : s) ⟨y, hy⟩ < d / K from hd

protected theorem comp {g : Y → Z} {t : Set Y} {Kg : ℝ≥0} (hg : LipschitzOnWith Kg g t)
    (hf : LipschitzOnWith K f s) (hmaps : MapsTo f s t) : LipschitzOnWith (Kg * K) (g ∘ f) s :=
  lipschitzOnWith_iff_restrict.mpr <| hg.to_restrict.comp (hf.mapsToRestrict hmaps)

theorem ediam_image2_le (f : X → Y → Z) {K₁ K₂ : ℝ≥0} (s : Set X) (t : Set Y)
    (hf₁ : ∀ b ∈ t, LipschitzOnWith K₁ (f · b) s) (hf₂ : ∀ a ∈ s, LipschitzOnWith K₂ (f a) t) :
    Metric.ediam (Set.image2 f s t) ≤ ↑K₁ * Metric.ediam s + ↑K₂ * Metric.ediam t := by
  simp only [Metric.ediam_le_iff, forall_mem_image2]
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
  refine (edist_triangle _ (f a₂ b₁) _).trans ?_
  exact
    add_le_add
      ((hf₁ b₁ hb₁ ha₁ ha₂).trans <| mul_right_mono <| Metric.edist_le_ediam_of_mem ha₁ ha₂)
      ((hf₂ a₂ ha₂ hb₁ hb₂).trans <| mul_right_mono <| Metric.edist_le_ediam_of_mem hb₁ hb₂)

end WeakPseudoEMetricSpace

end LipschitzOnWith

namespace LocallyLipschitz

variable {f : X → Y}

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]

/-- A Lipschitz function is locally Lipschitz. -/
protected lemma _root_.LipschitzWith.locallyLipschitz {K : ℝ≥0} (hf : LipschitzWith K f) :
    LocallyLipschitz f :=
  fun _ ↦ ⟨K, univ, Filter.univ_mem, lipschitzOnWith_univ.mpr hf⟩

/-- The identity function is locally Lipschitz. -/
protected lemma id : LocallyLipschitz (@id X) := LipschitzWith.id.locallyLipschitz

/-- Constant functions are locally Lipschitz. -/
protected lemma const (b : Y) : LocallyLipschitz (fun _ : X ↦ b) :=
  (LipschitzWith.const b).locallyLipschitz

end WeakPseudoEMetricSpace

/-- A locally Lipschitz function is continuous. (The converse is false: for example,
$`x ↦ \sqrt{x}` is continuous, but not locally Lipschitz at 0.) -/
protected theorem continuous [PseudoEMetricSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    (hf : LocallyLipschitz f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases hf x with ⟨K, t, ht, hK⟩
  exact hK.continuousOn.continuousAt ht

/-- The composition of locally Lipschitz functions is locally Lipschitz. -/
protected lemma comp [PseudoEMetricSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [TopologicalSpace Z] [WeakPseudoEMetricSpace Z] {f : Y → Z} {g : X → Y}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz (f ∘ g) := by
  intro x
  -- g is Lipschitz on t ∋ x, f is Lipschitz on u ∋ g(x)
  rcases hg x with ⟨Kg, t, ht, hgL⟩
  rcases hf (g x) with ⟨Kf, u, hu, hfL⟩
  refine ⟨Kf * Kg, t ∩ g⁻¹' u, inter_mem ht (hg.continuous.continuousAt hu), ?_⟩
  exact hfL.comp (hgL.mono inter_subset_left)
    ((mapsTo_preimage g u).mono_left inter_subset_right)

/-- If `f` and `g` are locally Lipschitz, so is the induced map `f × g` to the product type. -/
protected lemma prodMk [TopologicalSpace X] [WeakPseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {f : X → Y} (hf : LocallyLipschitz f) {g : X → Z}
    (hg : LocallyLipschitz g) : LocallyLipschitz fun x => (f x, g x) := by
  intro x
  rcases hf x with ⟨Kf, t₁, h₁t, hfL⟩
  rcases hg x with ⟨Kg, t₂, h₂t, hgL⟩
  refine ⟨max Kf Kg, t₁ ∩ t₂, Filter.inter_mem h₁t h₂t, ?_⟩
  exact (hfL.mono inter_subset_left).prodMk (hgL.mono inter_subset_right)

section PseudoEMetricSpace

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

protected theorem prodMk_left (a : X) : LocallyLipschitz (Prod.mk a : Y → X × Y) :=
  (LipschitzWith.prodMk_left a).locallyLipschitz

protected theorem prodMk_right (b : Y) : LocallyLipschitz (fun a : X => (a, b)) :=
  (LipschitzWith.prodMk_right b).locallyLipschitz

protected theorem iterate {f : X → X} (hf : LocallyLipschitz f) : ∀ n, LocallyLipschitz f^[n]
  | 0 => by simpa only [pow_zero] using! LocallyLipschitz.id
  | n + 1 => by rw [iterate_add, iterate_one]; exact (hf.iterate n).comp hf

protected theorem mul_end {f g : Function.End X} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) : LocallyLipschitz (f * g : Function.End X) := hf.comp hg

protected theorem pow_end {f : Function.End X} (h : LocallyLipschitz f) :
    ∀ n : ℕ, LocallyLipschitz (f ^ n : Function.End X)
  | 0 => by simpa only [pow_zero] using! LocallyLipschitz.id
  | n + 1 => by
    rw [pow_succ]
    exact (h.pow_end n).mul_end h

end PseudoEMetricSpace

end LocallyLipschitz

namespace LocallyLipschitzOn
variable [PseudoEMetricSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y] {f : X → Y}
  {s : Set X}

protected lemma continuousOn (hf : LocallyLipschitzOn s f) : ContinuousOn f s :=
  continuousOn_iff_continuous_domRestrict.2 hf.restrict.continuous

end LocallyLipschitzOn

/--
Consider a function `f : X × Y → Z`. Suppose that it is continuous on each “vertical fiber”
`{a} × t`, `a ∈ s`, and is Lipschitz continuous on each “horizontal fiber” `s × {b}`, `b ∈ t`
with the same Lipschitz constant `K`. Then it is continuous on `s × t`. Moreover, it suffices
to require continuity on vertical fibers for `a` from a subset `s' ⊆ s` that is dense in `s`.

The actual statement uses (Lipschitz) continuity of `fun y ↦ f (a, y)` and `fun x ↦ f (x, b)`
instead of continuity of `f` on subsets of the product space.
-/
theorem continuousOn_prod_of_subset_closure_continuousOn_lipschitzOnWith [PseudoEMetricSpace X]
    [TopologicalSpace Y] [PseudoEMetricSpace Z] (f : X × Y → Z) {s s' : Set X} {t : Set Y}
    (hs' : s' ⊆ s) (hss' : s ⊆ closure s') (K : ℝ≥0)
    (ha : ∀ a ∈ s', ContinuousOn (fun y => f (a, y)) t)
    (hb : ∀ b ∈ t, LipschitzOnWith K (fun x => f (x, b)) s) : ContinuousOn f (s ×ˢ t) := by
  rintro ⟨x, y⟩ ⟨hx : x ∈ s, hy : y ∈ t⟩
  refine Metric.nhds_basis_closedEBall.tendsto_right_iff.2 fun ε (ε0 : 0 < ε) => ?_
  replace ε0 : 0 < ε / 2 := ENNReal.half_pos ε0.ne'
  obtain ⟨δ, δpos, hδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) * ↑(3 * K) < ε / 2 :=
    ENNReal.exists_nnreal_pos_mul_lt ENNReal.coe_ne_top ε0.ne'
  rw [← ENNReal.coe_pos] at δpos
  rcases EMetric.mem_closure_iff.1 (hss' hx) δ δpos with ⟨x', hx', hxx'⟩
  have A : s ∩ Metric.eball x δ ∈ 𝓝[s] x :=
    inter_mem_nhdsWithin _ (Metric.eball_mem_nhds _ δpos)
  have B : t ∩ { b | edist (f (x', b)) (f (x', y)) ≤ ε / 2 } ∈ 𝓝[t] y :=
    inter_mem self_mem_nhdsWithin (ha x' hx' y hy (Metric.closedEBall_mem_nhds (f (x', y)) ε0))
  filter_upwards [nhdsWithin_prod A B] with ⟨a, b⟩ ⟨⟨has, hax⟩, ⟨hbt, hby⟩⟩
  calc
    edist (f (a, b)) (f (x, y)) ≤ edist (f (a, b)) (f (x', b)) + edist (f (x', b)) (f (x', y)) +
        edist (f (x', y)) (f (x, y)) := edist_triangle4 _ _ _ _
    _ ≤ K * (δ + δ) + ε / 2 + K * δ := by
      gcongr
      · refine (hb b hbt).edist_le_mul_of_le has (hs' hx') ?_
        exact (edist_triangle _ _ _).trans (add_le_add (le_of_lt hax) hxx'.le)
      · exact hby
      · exact (hb y hy).edist_le_mul_of_le (hs' hx') hx ((edist_comm _ _).trans_le hxx'.le)
    _ = δ * ↑(3 * K) + ε / 2 := by push_cast; ring
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves _

/--
Consider a function `f : X × Y → Z`. Suppose that it is continuous on each “vertical fiber”
`{a} × t`, `a ∈ s`, and is Lipschitz continuous on each “horizontal fiber” `s × {b}`, `b ∈ t`
with the same Lipschitz constant `K`. Then it is continuous on `s × t`.

The actual statement uses (Lipschitz) continuity of `fun y ↦ f (a, y)` and `fun x ↦ f (x, b)`
instead of continuity of `f` on subsets of the product space.
-/
theorem continuousOn_prod_of_continuousOn_lipschitzOnWith [PseudoEMetricSpace X]
    [TopologicalSpace Y] [PseudoEMetricSpace Z] (f : X × Y → Z) {s : Set X} {t : Set Y} (K : ℝ≥0)
    (ha : ∀ a ∈ s, ContinuousOn (fun y => f (a, y)) t)
    (hb : ∀ b ∈ t, LipschitzOnWith K (fun x => f (x, b)) s) : ContinuousOn f (s ×ˢ t) :=
  continuousOn_prod_of_subset_closure_continuousOn_lipschitzOnWith
    f Subset.rfl subset_closure K ha hb

/--
Consider a function `f : X × Y → Z`. Suppose that it is continuous on each “vertical section”
`{a} × univ` for `a : X` from a dense set. Suppose that it is Lipschitz continuous on each
“horizontal section” `univ × {b}`, `b : Y` with the same Lipschitz constant `K`. Then it is
continuous.

The actual statement uses (Lipschitz) continuity of `fun y ↦ f (a, y)` and `fun x ↦ f (x, b)`
instead of continuity of `f` on subsets of the product space.
-/
theorem continuous_prod_of_dense_continuous_lipschitzWith [PseudoEMetricSpace X]
    [TopologicalSpace Y] [PseudoEMetricSpace Z] (f : X × Y → Z) (K : ℝ≥0) {s : Set X}
    (hs : Dense s) (ha : ∀ a ∈ s, Continuous fun y => f (a, y))
    (hb : ∀ b, LipschitzWith K fun x => f (x, b)) : Continuous f := by
  simp only [← continuousOn_univ, ← univ_prod_univ, ← lipschitzOnWith_univ] at *
  exact continuousOn_prod_of_subset_closure_continuousOn_lipschitzOnWith f (subset_univ _)
    hs.closure_eq.ge K ha fun b _ => hb b

/--
Consider a function `f : X × Y → Z`. Suppose that it is continuous on each “vertical section”
`{a} × univ`, `a : X`, and is Lipschitz continuous on each “horizontal section”
`univ × {b}`, `b : Y` with the same Lipschitz constant `K`. Then it is continuous.

The actual statement uses (Lipschitz) continuity of `fun y ↦ f (a, y)` and `fun x ↦ f (x, b)`
instead of continuity of `f` on subsets of the product space.
-/
theorem continuous_prod_of_continuous_lipschitzWith [PseudoEMetricSpace X] [TopologicalSpace Y]
    [PseudoEMetricSpace Z] (f : X × Y → Z) (K : ℝ≥0) (ha : ∀ a, Continuous fun y => f (a, y))
    (hb : ∀ b, LipschitzWith K fun x => f (x, b)) : Continuous f :=
  continuous_prod_of_dense_continuous_lipschitzWith f K dense_univ (fun _ _ ↦ ha _) hb

theorem continuousOn_prod_of_subset_closure_continuousOn_lipschitzOnWith' [TopologicalSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] (f : X × Y → Z) {s : Set X} {t t' : Set Y}
    (ht' : t' ⊆ t) (htt' : t ⊆ closure t') (K : ℝ≥0)
    (ha : ∀ a ∈ s, LipschitzOnWith K (fun y => f (a, y)) t)
    (hb : ∀ b ∈ t', ContinuousOn (fun x => f (x, b)) s) : ContinuousOn f (s ×ˢ t) :=
  have : ContinuousOn (f ∘ Prod.swap) (t ×ˢ s) :=
    continuousOn_prod_of_subset_closure_continuousOn_lipschitzOnWith _ ht' htt' K hb ha
  this.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _)

theorem continuousOn_prod_of_continuousOn_lipschitzOnWith' [TopologicalSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] (f : X × Y → Z) {s : Set X} {t : Set Y} (K : ℝ≥0)
    (ha : ∀ a ∈ s, LipschitzOnWith K (fun y => f (a, y)) t)
    (hb : ∀ b ∈ t, ContinuousOn (fun x => f (x, b)) s) : ContinuousOn f (s ×ˢ t) :=
  have : ContinuousOn (f ∘ Prod.swap) (t ×ˢ s) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ K hb ha
  this.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _)

theorem continuous_prod_of_dense_continuous_lipschitzWith' [TopologicalSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] (f : X × Y → Z) (K : ℝ≥0) {t : Set Y}
    (ht : Dense t) (ha : ∀ a, LipschitzWith K fun y => f (a, y))
    (hb : ∀ b ∈ t, Continuous fun x => f (x, b)) : Continuous f :=
  have : Continuous (f ∘ Prod.swap) :=
    continuous_prod_of_dense_continuous_lipschitzWith _ K ht hb ha
  this.comp continuous_swap

theorem continuous_prod_of_continuous_lipschitzWith' [TopologicalSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] (f : X × Y → Z) (K : ℝ≥0) (ha : ∀ a, LipschitzWith K fun y => f (a, y))
    (hb : ∀ b, Continuous fun x => f (x, b)) : Continuous f :=
  have : Continuous (f ∘ Prod.swap) :=
    continuous_prod_of_continuous_lipschitzWith _ K hb ha
  this.comp continuous_swap
