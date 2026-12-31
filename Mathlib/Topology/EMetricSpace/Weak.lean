/-
Copyright (c) 2026 Felix Pernegger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Pernegger
-/
module

public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.WithTop

/-!
# Lemmas around weak (pseudo) extended metric spaces.

In this file we show that whenever `some : α → Option α` is an open embedding and `α` is a
`WeakPseudoEMetricSpace`, then `Option α` is as well in a natural manner. We then use this to prove
`ℝ≥0` and `EReal` are weak extended metric spaces.

## Main statements

* `Option.weakPseudoEMetricSpace_of_isOpenEmbedding`: states that under a weak condition, if `α` is
  a weak pseudo extended space, so is `Option α`.
* `instWeakPseudoEMetricSpaceOnePoint`: The one point compactification of a weak pseudo extended
  metric space is a weak pseudo extended metric space.
* `instWeakEMetricSpaceENNReal`: `ℝ≥0∞` is a weak extended metric space.
* `instWeakEMetricSpaceEReal`: `EReal` is a weak extended metric space.

TODO: Some lemmas around order topologies can likely be generalised from linear orders to pre-
or partial orders.
-/

@[expose] public section

open Set Filter Topology WithTop WithBot

open scoped Uniformity Topology NNReal ENNReal Pointwise

universe u

variable {X : Type u} [t : TopologicalSpace X]

section

namespace Option

/-- Given some (extended) distance function on `α`, it can be extended to a distance function on
`Option α` by defining `edist none a = 0` if `a = none` and `∞` otherwise. -/
instance (priority := low) toEDist {α : Type u} [EDist α] : EDist (Option α) where
  edist
  | none, (x : α) => ∞
  | none, none => 0
  | (x : α), none => ∞
  | (x : α), (y : α) => edist x y

variable [m : WeakPseudoEMetricSpace X]

@[simp]
theorem edist_none_none : edist (self := Option.toEDist (α := X))
    none none = 0 := rfl

@[simp]
theorem edist_none_some {a : X} :
    edist (self := Option.toEDist (α := X)) none a = ⊤ := rfl

@[simp]
theorem edist_some_none {a : X} :
    edist (self := Option.toEDist (α := X)) a none = ⊤ := rfl

@[simp]
theorem edist_some_some {a b : X} :
    edist (self := Option.toEDist (α := X)) a b = edist a b := rfl

theorem some_eball (a : X) (r : ENNReal) :
    Option.some '' Metric.eball a r = Metric.eball (X := Option X) a r := by
  ext x
  constructor <;> intro h
  · obtain ⟨y, yh, yx⟩ := h
    rw [← yx]
    simpa
  match x with
  | none => simp at h
  | (y : X) =>
    exact ⟨y, h, rfl⟩

protected lemma edist_self {X : Type u} [TopologicalSpace X] (m : WeakPseudoEMetricSpace X) :
    ∀ x : Option X, edist x x = 0
  | (_ : X) => by simp
  | none => rfl

@[deprecated (since := "2026-11-23")] alias edist_self' := Option.edist_self

protected lemma edist_comm {X : Type u} [TopologicalSpace X] (m : WeakPseudoEMetricSpace X) :
    ∀ x y : Option X, edist x y = edist y x
  | (_ : X), (_ : X) => by simp [m.edist_comm]
  | (_ : X), none => by simp
  | none, (_ : X) => by simp
  | none, none => by simp

@[deprecated (since := "2026-11-23")] alias edist_comm' := Option.edist_comm

protected lemma edist_triangle {X : Type u} [TopologicalSpace X] (m : WeakPseudoEMetricSpace X) :
    ∀ x y z : Option X, edist x z ≤ edist x y + edist y z
  | (_ : X), (_ : X), (_ : X) => by simp [m.edist_triangle]
  | none, (_ : X), (_ : X) => by simp
  | (_ : X), none, (_ : X) => by simp
  | none, none, (_ : X) => by simp
  | (_ : X), (_ : X), none => by simp
  | none, (_ : X), none => by simp
  | (_ : X), none, none => by simp
  | none, none, none => by simp

@[deprecated (since := "2026-11-23")] alias edist_triangle' := Option.edist_triangle

theorem ball_infty_of_pos {r : ENNReal} (hr : 0 < r) :
    Metric.eball (none : Option X) r = {none} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨Metric.mem_eball.mpr hr, ?_⟩
  intro x
  match x with
  | (_ : X) => simp
  | none => tauto

/-- If `some : X → Option X` is an open embedding and `X` is has a weak pseudo extended metric
structure, the structure extends naturally to `Option X`. -/
abbrev WeakPseudoEMetricSpace.OfIsOpenEmbedding {X : Type u} [t : TopologicalSpace X]
    [TopologicalSpace (Option X)] [m : WeakPseudoEMetricSpace X] [inst : EDist (Option X)]
    (h_edist : inst = Option.toEDist) (h : IsOpenEmbedding (some (α := X))) :
    WeakPseudoEMetricSpace (Option X) where
  edist := edist
  edist_self := h_edist ▸ Option.edist_self m
  edist_comm := h_edist ▸ Option.edist_comm m
  edist_triangle := h_edist ▸ Option.edist_triangle m
  topology_le s so := by
    apply (@EMetric.isOpen_iff (Option X) _ (PseudoEMetricSpace.ofEDist edist
      (h_edist ▸ Option.edist_self m) (h_edist ▸ Option.edist_comm m)
      (h_edist ▸ Option.edist_triangle m))).mpr
    intro x xs
    suffices ∃ ε > 0, @Metric.eball (Option X) Option.toEDist x ε ⊆ s by rwa [← h_edist] at this
    match x with
    | none =>
      exact ⟨1, by norm_num, by simpa [ball_infty_of_pos]⟩
    | (x : X) =>
      obtain ⟨ε, εp, εt⟩ := (@EMetric.isOpen_iff X _ (PseudoEMetricSpace.ofEDist edist
        m.edist_self m.edist_comm m.edist_triangle)).mp
          (m.topology_le _ <| h.continuous.isOpen_preimage s so) x (mem_preimage.mpr xs)
      exact ⟨ε, εp, some_eball x ε ▸ image_subset_iff.mpr εt⟩
  topology_eq_on_restrict := by
    intro x r
    rw [h_edist]
    match x with
    | (x : X) =>
      obtain ⟨s', s'o, s's⟩ := m.topology_eq_on_restrict x r
      refine ⟨some '' s', ?_, ?_⟩
      · exact (IsOpenEmbedding.isOpen_iff_image_isOpen h).mp s'o
      ext ⟨y, yh⟩
      match y with
      | none => contradiction
      | (z : X) =>
        apply Set.ext_iff.mp at s's
        simp only [mem_preimage, Subtype.forall, Metric.mem_eball, mem_image] at s's ⊢ yh
        specialize s's z yh
        refine ⟨fun ⟨r, rh, rh'⟩ ↦ ?_, fun _ ↦ ⟨z, by tauto⟩⟩
        exact s's.1 <| h.injective rh' ▸ rh
    | none =>
      apply discreteTopology_iff_forall_isOpen.mp
      rw [ball_infty_of_pos ENNReal.zero_lt_top]
      exact Subsingleton.discreteTopology

/-- If `some : X → Option X` is an open embedding and `X` is has a weak pseudo extended metric
structure, the structure extends naturally to `Option X`. -/
abbrev WeakEMetricSpace.OfIsOpenEmbedding {X : Type u} [t : TopologicalSpace X]
    [TopologicalSpace (Option X)] [m : WeakEMetricSpace X] [inst : EDist (Option X)]
    (h_edist : inst = Option.toEDist) (h : IsOpenEmbedding (some (α := X))) :
    WeakEMetricSpace (Option X) :=
  { toWeakPseudoEMetricSpace := WeakPseudoEMetricSpace.OfIsOpenEmbedding h_edist h,
    eq_of_edist_eq_zero {x y} xy := by
      rw [congr(@edist _ $h_edist x y)] at xy
      cases x <;> cases y
      · rfl
      · simp at xy
      · simp at xy
      rw [m.eq_of_edist_eq_zero xy]
    }

end Option

variable [LinearOrder X] [OrderTopology X]

@[deprecated (since := "2026-11-18")] alias WithTop.isOpenEmbedding_some :=
  WithTop.isOpenEmbedding_coe
@[to_dual existing, deprecated (since := "2026-11-18")] alias WithBot.isOpenEmbedding_some :=
  WithBot.isOpenEmbedding_coe

@[to_dual]
instance [EDist X] : EDist (WithTop X) where
  edist
  | ⊤, (x : X) => ∞
  | ⊤, ⊤ => 0
  | (x : X), ⊤ => ∞
  | (x : X), (y : X) => edist x y

/-- If `X` has a topology induced by a linear order and is a weak pseudo extended metric space,
so is `WithTop X` -/
@[to_dual]
instance instWeakPseudoEMetricSpaceWithTop [m : WeakPseudoEMetricSpace X] :
    WeakPseudoEMetricSpace (WithTop X) :=
  letI : TopologicalSpace (WithTop X) := TopologicalSpace.instWithTopOfOrderTopology
  letI : TopologicalSpace (Option X) := .induced (WithTop.toOption X).symm inferInstance
  haveI h : IsOpenEmbedding (WithTop.toOption X) := {
    eq_induced := by rw [induced_compose]; simp [induced_id]
    injective := Equiv.injective _
    isOpen_range := by simp
  }
  Option.WeakPseudoEMetricSpace.OfIsOpenEmbedding rfl (h.comp WithTop.isOpenEmbedding_coe)
    |>.IsInducing h.isInducing

/-- If `X` has a topology induced by a linear order and is a weak extended metric space,
so is `WithTop X` -/
@[to_dual]
instance instWeakEMetricSpaceWithTop [m : WeakEMetricSpace X] : WeakEMetricSpace (WithTop X) :=
  let : TopologicalSpace (WithTop X) := TopologicalSpace.instWithTopOfOrderTopology
  letI : TopologicalSpace (Option X) := .induced (WithTop.toOption X).symm inferInstance
  haveI h : IsOpenEmbedding (WithTop.toOption X) := {
    eq_induced := by rw [induced_compose]; simp [induced_id]
    injective := Equiv.injective _
    isOpen_range := by simp
  }
  h.isInducing.weakEMetricSpace h.injective <|
    Option.WeakEMetricSpace.OfIsOpenEmbedding rfl (h.comp WithTop.isOpenEmbedding_coe)

open scoped OnePoint in
instance [EDist X] : EDist (OnePoint X) where
  edist
  | ∞, (x : X) => ⊤
  | ∞, ∞ => 0
  | (x : X), ∞ => ⊤
  | (x : X), (y : X) => edist x y

/-- The one point compactification of a weak pseudo extended metric space is again a weak pseudo
extended metric space. -/
instance instWeakPseudoEMetricSpaceOnePoint [m : WeakPseudoEMetricSpace X] :
    WeakPseudoEMetricSpace (OnePoint X) :=
  let : TopologicalSpace (Option X) := OnePoint.instTopologicalSpace
  let : WeakPseudoEMetricSpace (Option X) := Option.WeakPseudoEMetricSpace.OfIsOpenEmbedding
    (inst := instEDistOnePoint) rfl OnePoint.isOpenEmbedding_coe
  inferInstanceAs <| WeakPseudoEMetricSpace (Option X)

/-- The one point compactification of a weak extended metric space is again a weak extended metric
space. -/
instance instWeakEMetricSpaceOnePoint [m : WeakEMetricSpace X] :
    WeakEMetricSpace (OnePoint X) :=
  let : TopologicalSpace (Option X) := OnePoint.instTopologicalSpace
  let : WeakEMetricSpace (Option X) := Option.WeakEMetricSpace.OfIsOpenEmbedding
    (inst := instEDistOnePoint) rfl OnePoint.isOpenEmbedding_coe
  inferInstanceAs <| WeakEMetricSpace (Option X)

/-- `ℝ≥0∞` is a weak extended metric space with its usual distance function. -/
noncomputable instance instWeakEMetricSpaceENNReal : WeakEMetricSpace ℝ≥0∞ :=
  inferInstanceAs <| WeakEMetricSpace (WithTop ℝ≥0)

/-- `EReal` is a weak extended metric space with its usual distance function. -/
noncomputable instance instWeakEMetricSpaceEReal : WeakEMetricSpace EReal :=
  inferInstanceAs <| WeakEMetricSpace (WithBot (WithTop ℝ))

/-- `ℕ∞` is a weak extended metric space with its usual distance function. -/
noncomputable instance instWeakEMetricSpaceENat : WeakEMetricSpace ℕ∞ :=
  inferInstanceAs <| WeakEMetricSpace (WithTop ℕ)

namespace ENNReal

@[simp]
theorem edist_top_coe (a : ℝ≥0) : edist ∞ ↑a = ∞ :=
  rfl

@[simp]
theorem edist_coe_top (a : ℝ≥0) : edist ↑a ∞ = ∞ :=
  rfl

@[simp, norm_cast]
theorem edist_coe (a b : ℝ≥0) : edist (a : ℝ≥0∞) b = edist a b :=
  rfl

@[simp]
theorem edist_eq_top_iff (a b : ℝ≥0∞) : edist a b = ∞ ↔ a ≠ b ∧ (a = ∞ ∨ b = ∞) := by
  cases a <;> cases b <;> simp

theorem edist_eq_max (a b : ℝ≥0∞) : edist a b = max (a - b) (b - a) := by
  cases a <;> cases b
  case coe.coe =>
    rw [edist_coe, ← coe_nnreal_ennreal_nnDist, NNReal.nnDist_eq]
    norm_cast
  all_goals simp

theorem edist_le_iff_le_add_left (a b c : ℝ≥0∞) : edist a b ≤ c ↔ a ≤ c + b ∧ b ≤ c + a := by
  simp [edist_eq_max]

theorem edist_le_iff_le_add_right (a b c : ℝ≥0∞) : edist a b ≤ c ↔ a ≤ b + c ∧ b ≤ a + c := by
  simp only [edist_le_iff_le_add_left, add_comm]

theorem sub_le_dist (a b : ℝ≥0∞) : a - b ≤ edist a b := by
  grw [edist_eq_max, ← le_max_left]

theorem le_add_edist (a b : ℝ≥0∞) : a ≤ b + edist a b := by
  grw [← sub_le_dist, ← le_add_tsub]

@[simp]
theorem edist_zero_left (a : ℝ≥0∞) : edist 0 a = a := by
  simp [edist_eq_max]

@[simp]
theorem edist_zero_right (a : ℝ≥0∞) : edist a 0 = a := by
  simp [edist_eq_max]

@[simp]
theorem edist_add_left (a b : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    edist (c + a) (c + b) = edist a b := by
  simp only [edist_eq_max, add_sub_add_eq_sub_left hc]

@[simp]
theorem edist_add_right (a b : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    edist (a + c) (b + c) = edist a b := by
  simp only [edist_eq_max, add_sub_add_eq_sub_right hc]

theorem edist_mul_left (a b : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    edist (c * a) (c * b) = c * edist a b := by
  simp_rw [edist_eq_max, mul_max, ENNReal.mul_sub fun _ _ => hc]

theorem edist_mul_right (a b : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    edist (a * c) (b * c) = edist a b * c := by
  simp_rw [edist_eq_max, max_mul, ENNReal.sub_mul fun _ _ => hc]

end ENNReal

--TODO: Add lemmas about `edist` on `ℕ∞` etc.
