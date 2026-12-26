/-
Copyright (c) 2026 Jiedong Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-!
# The topology on a ring induced by a valuation

In this file, we define the non-Archimedean topology induced by a valuation on a ring.

## Main definitions

* If we have both `[ValuativeRel R]` and `[TopologicalSpace R]`, then writing
  `[IsValuativeTopology R]` ensures that the topology on `R` agrees with the one induced by the
  valuation.
* `ValuativeRel.uniformSpace`: The uniform structure introduced by a `ValuativeRel`.

_NOTE_ (2026-03-17): The `Valued` instance on a ring `R` would be
replaced by `[ValuativeRel R] [UniformSpace R] [IsValuativeTopology R] [IsUniformAddGroup R]`
(or `[ValuativeRel R] [TopologicalSpace R] [IsValuativeTopology R]` when the uniformity is
not relevant). Additional input `(v : Valuation R Γ₀) [v.Compatible]` can be introduced whenever
a specific compatible valuation is chosen.

The canonical way to introduce the topological structure from a chosen valuation is:
1. First define the `ValuativeRel` structure using `ValuativeRel.ofValuation`;
2. Then define the `UniformSpace` structure using `ValuativeRel.uniformSpace`.
-/

public section

open scoped Topology Uniformity
open Set Filter Valuation ValuativeRel MonoidWithZeroHom ValueGroup₀ ValueGroupWithZero

noncomputable section

variable (R : Type*) [Ring R] [ValuativeRel R]

variable {R} in
lemma Valuation.exists_setOfPred_restrict_le_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) [v.Compatible] (x : R) (s : Set R) :
    (∃ γ : v.ValueGroup₀ˣ, {z | v.restrict (z - x) < γ.val} ⊆ s) ↔
    ∃ γ : (ValueGroupWithZero R)ˣ, {a | valuation R (a - x) < γ} ⊆ s := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.mapEquiv (orderMonoidIso v).symm, ?_⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.mapEquiv (orderMonoidIso v), ?_⟩⟩
  all_goals convert! hr; simp

@[deprecated (since := "2026-07-09")]
alias Valuation.exists_setOf_restrict_le_iff := Valuation.exists_setOfPred_restrict_le_iff

/-- We say that a topology on `R` is valuative if the neighborhoods of `0` in `R`
are determined by the valuative relation `· ≤ᵥ ·`. -/
class IsValuativeTopology [TopologicalSpace R] where
  mem_nhds_iff {s : Set R} {x : R} : s ∈ 𝓝 (x : R) ↔
    ∃ γ : (ValueGroupWithZero R)ˣ, (x + ·) '' { z | valuation _ z < γ } ⊆ s

theorem isValuativeTopology_iff [TopologicalSpace R] :
    IsValuativeTopology R ↔ ∀ {s : Set R} {x : R},
      s ∈ 𝓝 x ↔ ∃ γ : (ValueGroupWithZero R)ˣ, (x + ·) '' { z | valuation _ z < γ } ⊆ s :=
  ⟨fun h ↦ h.mem_nhds_iff, fun h ↦ ⟨h⟩⟩

namespace ValuativeRel

/-- The topology induced by a valuative relation. Note that this is not made into a global instance
to avoid diamonds. If desired, one can equip a ring with a topological space from a valuative
relation by hand. But as long as they do so, the fact that the topology is valuative and
nonarchimedean can be automatically inferred. -/
local instance topologicalSpace : TopologicalSpace R := (valuation R).subgroups_basis.topology

instance nonarchimedeanRing : NonarchimedeanRing R :=
  (valuation R).subgroups_basis.nonarchimedean

instance isValuativeTopology : IsValuativeTopology R where
  mem_nhds_iff {s x} := by
    rw [Filter.hasBasis_iff.mp ((valuation R).subgroups_basis.hasBasis_nhds x) s]
    simp [neg_add_eq_sub, ← (valuation R).exists_setOfPred_restrict_le_iff,
      ← restrict_lt_iff_lt_embedding]

/-- The uniform structure induced by a valuative relation. Note that this is not made into a
global instance to avoid diamonds. If desired, one can equip a ring with a uniform space
from a valuative relation by hand. But as long as they do so, the fact that the topology is
valuative and nonarchimedean, and the addition is uniformly continuous,
can be automatically inferred. -/
local instance uniformSpace : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R

/-- This is not made into a global instance to avoid diamonds. -/
local instance isUniformAddGroup : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup

end ValuativeRel

variable {R}

variable {K : Type*} [DivisionRing K] [ValuativeRel K] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]

section TopologicalSpace

variable [TopologicalSpace R] [TopologicalSpace K] (v : Valuation R Γ₀) [v.Compatible]

namespace IsValuativeTopology

theorem _root_.isValuativeTopology_iff_mem_nhds_iff_exists_mul_vlt_subset :
    IsValuativeTopology R ↔ ∀ {s : Set R} {x : R},
      s ∈ 𝓝 x ↔ ∃ (a b : posSubmonoid R), {z | (z - x) * a <ᵥ b} ⊆ s := by
  rw [isValuativeTopology_iff]
  congrm ∀ s x, _ ↔ $(⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · obtain ⟨γ, h⟩ := h
    obtain ⟨b, a, hab⟩ := exists_valuation_posSubmonoid_div_valuation_posSubmonoid_eq γ
    use a, b
    convert h with z
    suffices (z - x) * a <ᵥ b ↔ valuation R (-x + z) < γ by simpa
    rw [← hab, lt_div_iff₀ (by simp), ← map_mul, (valuation R).vlt_iff_lt, neg_add_eq_sub]
  · obtain ⟨a, b, hab⟩ := h
    use .mk0 (valuation R b / valuation R a) (by simp)
    convert hab with z
    suffices valuation R (-x + z) < valuation R b / valuation R a ↔ (z - x) * a <ᵥ b by
      simpa
    rw [lt_div_iff₀ (by simp), ← map_mul, (valuation R).vlt_iff_lt, neg_add_eq_sub]

theorem mem_nhds_iff_exists_mul_vlt_subset [IsValuativeTopology R] {s : Set R} {x : R} :
    s ∈ 𝓝 x ↔ ∃ (a b : posSubmonoid R), {z | (z - x) * a <ᵥ b} ⊆ s :=
  (isValuativeTopology_iff_mem_nhds_iff_exists_mul_vlt_subset).mp ‹_›

theorem _root_.isValuativeTopology_iff_mem_nhds_iff_exists_vlt_subset :
    IsValuativeTopology K ↔ ∀ {s : Set K} {x : K}, s ∈ 𝓝 x ↔ ∃ y ≠ 0, {z | z - x <ᵥ y} ⊆ s := by
  rw [isValuativeTopology_iff_mem_nhds_iff_exists_mul_vlt_subset]
  congrm ∀ s x, _ ↔ $(⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · obtain ⟨a, b, h⟩ := h
    use b.val / a.val, (by simp)
    convert h using 3 with z
    rw [vlt_div_iff (by simp)]
  · obtain ⟨y, hy, h⟩ := h
    use 1, ⟨y, by simpa using hy⟩
    convert h with x
    simp

theorem mem_nhds_iff_exists_vlt_subset [IsValuativeTopology K] {s : Set K} {x : K} :
    s ∈ 𝓝 x ↔ ∃ y ≠ 0, {z | z - x <ᵥ y} ⊆ s :=
  (isValuativeTopology_iff_mem_nhds_iff_exists_vlt_subset).mp ‹_›

/-- If the neighborhoods of every point for a given topology are defined by a valuation `v`
compatible with the valuative relation, then the topology is a valuative topology. -/
theorem of_mem_nhds_iff_vle (H : ∀ {s : Set R} {x : R}, s ∈ 𝓝 x ↔
    ∃ (γ : v.ValueGroup₀ˣ), {z : R | v.restrict (z - x) < γ} ⊆ s) :
    IsValuativeTopology R := by
  constructor
  refine fun {s x} ↦ ⟨fun h_mem ↦ ?_, fun ⟨γ, hγ⟩ ↦
    H.mpr ⟨.mk0 ((orderMonoidIso v) γ) (by simp), subset_trans (by simp [neg_add_eq_sub]) hγ⟩⟩
  obtain ⟨γ, hγ⟩ := H.mp h_mem
  exact ⟨.mk0 ((orderMonoidIso v).symm γ) (by simp), subset_trans (by simp [neg_add_eq_sub]) hγ⟩

open scoped Pointwise in
/-- In a topological group, if the neighborhoods of zero are defined by a valuation `v` compatible
with the valuative relation, then the underlying topology is valuative. -/
theorem of_mem_nhds_zero_iff_vle [IsTopologicalAddGroup R]
    (H : ∀ {s : Set R}, s ∈ 𝓝 0 ↔ ∃ (γ : v.ValueGroup₀ˣ),
    {z : R | v.restrict z < γ} ⊆ s) : IsValuativeTopology R := by
  apply of_mem_nhds_iff_vle v (fun {s x} ↦ ?_)
  rw [← vadd_mem_nhds_vadd_iff (g := -x)]
  simp only [vadd_eq_add, neg_add_cancel, H, subset_vadd_set_iff, neg_neg]
  suffices ∀ (γ : v.ValueGroup₀ˣ), (x +ᵥ {z | v.restrict z < ↑γ}) =
    {a | v.restrict (-x + a) < ↑γ} by simp_all [neg_add_eq_sub]
  simp [Set.ext_iff, mem_vadd_set_iff_neg_vadd_mem]

variable [IsValuativeTopology R]

/-- A variant of `IsValuativeTopology.mem_nhds_iff` using subtraction. -/
lemma mem_nhds_iff' {s : Set R} {x : R} :
    s ∈ 𝓝 x ↔ ∃ γ : (ValueGroupWithZero R)ˣ, { z | valuation R (z - x) < γ } ⊆ s := by
  convert! mem_nhds_iff (s := s) using 4
  simp [neg_add_eq_sub]

lemma mem_nhds_zero_iff (s : Set R) :
    s ∈ 𝓝 0 ↔ ∃ γ : (ValueGroupWithZero R)ˣ, { x | valuation R x < γ } ⊆ s := by
  simp [mem_nhds_iff']

theorem hasBasis_nhds (x : R) :
    (𝓝 x).HasBasis (fun _ ↦ True)
      fun γ : (ValueGroupWithZero R)ˣ ↦ { z | valuation R (z - x) < γ } := by
  simp [Filter.hasBasis_iff, mem_nhds_iff']

/-- A variant of `hasBasis_nhds` where `· ≠ 0` is unbundled. -/
lemma hasBasis_nhds' (x : R) :
    (𝓝 x).HasBasis (· ≠ 0) ({ y | valuation R (y - x) < · }) :=
  (hasBasis_nhds x).to_hasBasis (fun γ _ ↦ ⟨γ, by simp⟩)
    fun γ hγ ↦ ⟨.mk0 γ hγ, by simp⟩

variable (R) in
theorem hasBasis_nhds_zero :
    (𝓝 0).HasBasis (fun _ ↦ True)
      fun γ : (ValueGroupWithZero R)ˣ ↦ { x | valuation R x < γ } := by
  convert! hasBasis_nhds (0 : R)
  rw [sub_zero]

variable (R) in
/-- A variant of `hasBasis_nhds_zero` where `· ≠ 0` is unbundled. -/
lemma hasBasis_nhds_zero' :
    (𝓝 0).HasBasis (· ≠ 0) ({ x | valuation R x < · }) :=
  (hasBasis_nhds_zero R).to_hasBasis (fun γ _ ↦ ⟨γ, by simp⟩)
    fun γ hγ ↦ ⟨.mk0 γ hγ, by simp⟩

theorem isOpen_mul_vlt (a b : R) : IsOpen {x | x * a <ᵥ b} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  rw [mem_ofPred_eq] at hx
  have hb : 0 <ᵥ b := fun hb ↦ by simpa using hx.trans_vle hb
  by_cases ha : a ≤ᵥ 0
  · have (z : R) : z * a <ᵥ b := vle.trans_vlt (by simpa using mul_vle_mul (vle_refl z) ha) hb
    simp [this]
  refine mem_nhds_iff_exists_mul_vlt_subset.mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  suffices ∀ z, (z - x) * a <ᵥ b → z * a <ᵥ b by simpa
  intro z hz
  simpa [← add_mul] using add_vlt_of_vlt_of_vlt hx hz

theorem isOpen_vlt (a : R) : IsOpen {x | x <ᵥ a} := by simpa using isOpen_mul_vlt 1 a

theorem isClosed_mul_vlt (a b : R) : IsClosed {x | x * a <ᵥ b} := by
  simp_rw [← isOpen_compl_iff, isOpen_iff_mem_nhds, mem_compl_iff, mem_ofPred_eq, not_vlt]
  intro x hx
  by_cases hb : b ≤ᵥ 0
  · have (z : R) : b ≤ᵥ z * a := hb.trans (zero_vle (z * a))
    simp [Set.compl_ofPred, this]
  have ha : 0 <ᵥ a := fun ha ↦ hb <| by simpa using hx.trans (mul_vle_mul (vle_refl x) ha)
  refine mem_nhds_iff_exists_mul_vlt_subset.mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  suffices ∀ z, (z - x) * a <ᵥ b → b ≤ᵥ z * a by simpa [Set.compl_ofPred]
  intro z hz
  rw [← neg_sub, neg_mul, neg_vlt_iff] at hz
  contrapose! hx
  simpa [← add_mul] using add_vlt_of_vlt_of_vlt hz hx

theorem isClosed_vlt (a : R) : IsClosed {x | x <ᵥ a} := by simpa using isClosed_mul_vlt 1 a

theorem isClopen_mul_vlt (a b : R) : IsClopen {x | x * a <ᵥ b} :=
  ⟨isClosed_mul_vlt a b, isOpen_mul_vlt a b⟩

theorem isClopen_vlt (a : R) : IsClopen {x | x <ᵥ a} := ⟨isClosed_vlt a, isOpen_vlt a⟩

theorem isOpen_mul_vle (a : R) {b : R} (hb : 0 <ᵥ b) : IsOpen {x | x * a ≤ᵥ b} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  rw [mem_ofPred_eq] at hx
  by_cases ha : a ≤ᵥ 0
  · have (z : R) : z * a ≤ᵥ b := vle.trans (by simpa using mul_vle_mul (vle_refl z) ha) (zero_vle b)
    simp [this]
  refine mem_nhds_iff_exists_mul_vlt_subset.mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  suffices ∀ z, (z - x) * a <ᵥ b → z * a ≤ᵥ b by simpa
  intro z hz
  simpa [← add_mul] using vle_add hx hz.vle

theorem isOpen_vle {a : R} (ha : 0 <ᵥ a) : IsOpen {x | x ≤ᵥ a} := by simpa using isOpen_mul_vle 1 ha

theorem isClosed_mul_vle (a b : R) : IsClosed {x | x * a ≤ᵥ b} := by
  simp_rw [← isOpen_compl_iff, isOpen_iff_mem_nhds, mem_compl_iff, mem_ofPred_eq, not_vle]
  intro x hx
  have ha : 0 <ᵥ a := fun h ↦ by
    have : b <ᵥ 0 := hx.trans_vle <| by simpa using hx.trans_vle (mul_vle_mul (vle_refl x) h)
    simp at this
  refine mem_nhds_iff_exists_mul_vlt_subset.mpr ⟨⟨a, ha⟩, ⟨x * a, (zero_vle b).trans_vlt hx⟩, ?_⟩
  suffices ∀ z, (z - x) * a <ᵥ x * a → b <ᵥ z * a by simpa [Set.compl_ofPred]
  intro z hz h
  rw [← neg_sub, neg_mul, neg_vlt_iff] at hz
  have : x * a <ᵥ x * a := by simpa [← add_mul] using add_vlt_of_vlt_of_vlt hz (h.trans_vlt hx)
  exact this (vle_refl (x * a))

theorem isClosed_vle (a : R) : IsClosed {x | x ≤ᵥ a} := by simpa using isClosed_mul_vle 1 a

theorem isClopen_mul_vle (a : R) {b : R} (hb : 0 <ᵥ b) : IsClopen {x | x * a ≤ᵥ b} :=
  ⟨isClosed_mul_vle a b, isOpen_mul_vle a hb⟩

theorem isClopen_vle {a : R} (ha : 0 <ᵥ a) : IsClopen {x | x ≤ᵥ a} :=
  ⟨isClosed_vle a, isOpen_vle ha⟩

theorem isClopen_mul_veq (a : R) {b : R} (hb : 0 <ᵥ b) : IsClopen {x | x * a =ᵥ b} := by
  convert (isClopen_mul_vle a hb).diff (isClopen_mul_vlt a b) with x
  simp [veq_def]

theorem isClopen_veq {a : R} (ha : 0 <ᵥ a) : IsClopen {x | x =ᵥ a} := by
  simpa using isClopen_mul_veq 1 ha

theorem isOpen_mul_veq (a : R) {b : R} (hb : 0 <ᵥ b) : IsOpen {x | x * a =ᵥ b} :=
  (isClopen_mul_veq a hb).isOpen

theorem isOpen_veq {a : R} (ha : 0 <ᵥ a) : IsOpen {x | x =ᵥ a} := (isClopen_veq ha).isOpen

theorem isClosed_mul_veq (a b : R) : IsClosed {x | x * a =ᵥ b} := by
  by_cases hb : b ≤ᵥ 0
  · convert isClosed_mul_vle a 0 with x
    rw [veq_def]
    exact ⟨fun h ↦ h.1.trans hb, fun h ↦ ⟨h.trans (zero_vle b), hb.trans (zero_vle _)⟩⟩
  exact (isClopen_mul_veq a hb).isClosed

theorem isClosed_veq (a : R) : IsClosed {x | x =ᵥ a} := by simpa using isClosed_mul_veq 1 a

end IsValuativeTopology

open IsValuativeTopology

variable [IsValuativeTopology R]

namespace Valuation

lemma mem_nhds_iff {s : Set R} {x : R} : s ∈ 𝓝 x ↔
    ∃ γ : v.ValueGroup₀ˣ, { z | v.restrict (z - x) < γ.val } ⊆ s := by
  convert IsValuativeTopology.mem_nhds_iff (s := s) using 4
  simpa [neg_add_eq_sub] using v.exists_setOfPred_restrict_le_iff _ _

lemma mem_nhds_zero_iff (s : Set R) : s ∈ 𝓝 0 ↔
    ∃ γ : v.ValueGroup₀ˣ, { x | v.restrict x < γ.val } ⊆ s := by
  simp [v.mem_nhds_iff]

alias is_topological_valuation := mem_nhds_zero_iff

theorem hasBasis_nhds (x : R) :
    (𝓝 x).HasBasis (fun _ ↦ True)
      fun γ : v.ValueGroup₀ˣ ↦ { z | v.restrict (z - x) < γ.val } := by
  simp [Filter.hasBasis_iff, v.mem_nhds_iff]

theorem hasBasis_nhds_zero :
    (𝓝 (0 : R)).HasBasis (fun _ ↦ True)
      fun γ : v.ValueGroup₀ˣ ↦ { x | v.restrict x < γ.val } := by
  simp [Filter.hasBasis_iff, v.is_topological_valuation]

/-- The set `{ y : R | v y = v x }` is a neighbourhood of `x`.
This does not imply that `v` is locally constant everywhere (since `v ⁻¹' {0}` is not open),
but it is equivalent to the restriction of `v` to the complement of its support being
locally constant. -/
theorem locally_const {x : R} (h : (v x : Γ₀) ≠ 0) : { y : R | v y = v x } ∈ 𝓝 x := by
  rw [v.mem_nhds_iff]
  have h' : v.restrict x ≠ 0 := by simp [h]
  use Units.mk0 _ h'
  rw [Units.val_mk0]
  intro y y_in
  exact Valuation.map_eq_of_sub_lt _ (v.restrict_lt_iff.mp y_in)

end Valuation

namespace IsValuativeTopology

variable (R) in
instance (priority := low) : IsTopologicalAddGroup R := by
  have cts_add : ContinuousConstVAdd R R :=
    ⟨fun x ↦ continuous_iff_continuousAt.2 fun z ↦
      (((valuation R).hasBasis_nhds z).tendsto_iff ((valuation R).hasBasis_nhds (x + z))).2
        fun γ _ ↦ ⟨γ, trivial, fun y hy ↦ by simpa using hy⟩⟩
  have basis := (valuation R).hasBasis_nhds_zero
  refine .of_comm_of_nhds_zero ?_ ?_ fun x₀ ↦ (map_eq_of_inverse (-x₀ + ·) ?_ ?_ ?_).symm
  · exact (basis.prod_self.tendsto_iff basis).2 fun γ _ ↦
      ⟨γ, trivial, fun ⟨_, _⟩ hx ↦ (valuation R).restrict.map_add_lt hx.left hx.right⟩
  · exact (basis.tendsto_iff basis).2 fun γ _ ↦ ⟨γ, trivial, fun y hy ↦ by simpa using hy⟩
  · ext; simp
  · simpa [ContinuousAt] using (cts_add.continuous_const_vadd x₀).continuousAt (x := 0)
  · simpa [ContinuousAt] using (cts_add.continuous_const_vadd (-x₀)).continuousAt (x := x₀)

end IsValuativeTopology

end TopologicalSpace

section IsInducing

namespace IsValuativeTopology

variable [TopologicalSpace R]
variable {S : Type*} [Ring S] [ValuativeRel S] [TopologicalSpace S] [IsValuativeTopology S]

open ValuativeRel Topology in
/-- Transfer an `IsValuativeTopology` instance along a surjective and inducing ring homomorphism,
which preserves the valuative ordering. -/
theorem of_isInducing {F : Type*} [FunLike F R S] [RingHomClass F R S] {f : F}
    (hsurj : Function.Surjective f) (hf : IsInducing f) (hv : ∀ a b, f a ≤ᵥ f b ↔ a ≤ᵥ b) :
    IsValuativeTopology R where
  mem_nhds_iff {s x} := by
    have hvlt (a b : R) : f a <ᵥ f b ↔ a <ᵥ b := by simp [← not_vle, hv]
    have hpos (a : R) : 0 <ᵥ f a ↔ 0 <ᵥ a := by simpa using hvlt 0 a
    rw [hf.nhds_eq_comap, mem_comap]
    refine ⟨fun ⟨t, ht, hts⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
    · obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff'.1 ht
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ :=
        exists_valuation_posSubmonoid_div_valuation_posSubmonoid_eq γ
      obtain ⟨a, rfl⟩ := hsurj a
      obtain ⟨b, rfl⟩ := hsurj b
      refine ⟨.mk0 _ (div_ne_zero (valuation_posSubmonoid_ne_zero ⟨a, (hpos a).1 ha⟩)
        (valuation_posSubmonoid_ne_zero ⟨b, (hpos b).1 hb⟩)), fun _ ⟨z, hz, hz'⟩ ↦ hts (hγ ?_)⟩
      rw [Set.mem_ofPred_eq, ← hab, ← hz', map_add, add_sub_cancel_left, lt_div_iff_mul_vlt _ hb,
        ← map_mul, hvlt]
      rwa [Set.mem_ofPred_eq, Units.val_mk0, lt_div_iff_mul_vlt _ ((hpos b).1 hb)] at hz
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ :=
        exists_valuation_posSubmonoid_div_valuation_posSubmonoid_eq γ
      refine ⟨{z | valuation S (z - f x) < valuation S (f a) / valuation S (f b)}, ?_,
        fun y hy ↦ hγ ⟨y - x, ?_, by simp⟩⟩
      · exact IsValuativeTopology.mem_nhds_iff'.2 ⟨.mk0 _ (div_ne_zero
          (valuation_posSubmonoid_ne_zero ⟨_, (hpos a).2 ha⟩)
          (valuation_posSubmonoid_ne_zero ⟨_, (hpos b).2 hb⟩)), subset_of_eq rfl⟩
      · rw [Set.mem_preimage, Set.mem_ofPred_eq, ← _root_.map_sub,
          lt_div_iff_mul_vlt _ ((hpos b).2 hb), ← map_mul, hvlt] at hy
        rwa [Set.mem_ofPred_eq, ← hab, lt_div_iff_mul_vlt _ hb]

/-- If `R` is a ring of integers for the valuative relation of a field `K`, and if `R` carries
the restricted valuative relation together with the topology induced by `R → K`, then the
topology of `R` is the topology of its valuative relation. -/
theorem of_integers {K R : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsValuativeTopology K] [CommRing R] [ValuativeRel R] [Algebra R K] [ValuativeExtension R K]
    [TopologicalSpace R] (hR : (valuation K).IsIntegers R)
    (hi : Topology.IsInducing (algebraMap R K)) : IsValuativeTopology R := by
  have := hi.isTopologicalAddGroup (algebraMap R K)
  set v := (valuation K).comap (algebraMap R K) with hv
  refine of_mem_nhds_zero_iff_vle v fun {s} ↦ ?_
  rw [hi.nhds_eq_comap, map_zero, Filter.mem_comap]
  constructor
  · intro ⟨t, ht, hts⟩
    obtain ⟨γ, hγ⟩ := (mem_nhds_zero_iff t).mp ht
    obtain ⟨x, hx⟩ := valuation_surjective γ.val
    obtain ⟨y, hy0, hyγ⟩ : ∃ y, v y ≠ 0 ∧ v y ≤ γ.val := by
      obtain h | h := le_or_gt (valuation K x) 1
      · obtain ⟨y, rfl⟩ := hR.exists_of_le_one h
        exact ⟨y, by simp [hv, hx]⟩
      · exact ⟨1, by simpa [hv, ← hx] using h.le⟩
    use Units.mk0 (v.restrict y) (by simpa)
    exact fun z hz ↦ hts <| hγ <| lt_of_lt_of_le (v.restrict_lt_iff.mp hz) hyγ
  · intro ⟨δ, hδ⟩
    use {x | valuation K x < embedding δ.val}
    exact ⟨(hasBasis_nhds_zero K).mem_of_mem (i := Units.mk0 (embedding δ.val) (by simp)) trivial,
      fun z hz ↦ hδ <| v.restrict_lt_iff_lt_embedding.mpr hz⟩

end IsValuativeTopology

end IsInducing

namespace Valuation

section UniformSpace

variable [_u : UniformSpace R] [IsUniformAddGroup R] [IsValuativeTopology R] (v : Valuation R Γ₀)
  [v.Compatible]

theorem hasBasis_uniformity : (𝓤 R).HasBasis (fun _ ↦ True)
    fun γ : v.ValueGroup₀ˣ ↦
      { p : R × R | v.restrict (p.2 - p.1) < γ.val } := by
  rw [uniformity_eq_comap_nhds_zero]
  exact v.hasBasis_nhds_zero.comap _

theorem toUniformSpace_eq : _u =
    @IsTopologicalAddGroup.rightUniformSpace R _ v.subgroups_basis.topology _ := by
  refine UniformSpace.ext (v.hasBasis_uniformity.eq_of_same_basis ?_)
  convert! v.subgroups_basis.hasBasis_nhds_zero.comap _
  simp [restrict_lt_iff_lt_embedding, sub_eq_add_neg]

theorem cauchy_iff {F : Filter R} : Cauchy F ↔
    F.NeBot ∧ ∀ γ : v.ValueGroup₀ˣ,
      ∃ M ∈ F, ∀ x ∈ M, ∀ y ∈ M, v.restrict (y - x) < γ.val := by
  rw [v.toUniformSpace_eq, AddGroupFilterBasis.cauchy_iff]
  apply and_congr Iff.rfl
  simp_rw [v.subgroups_basis.mem_addGroupFilterBasis_iff]
  constructor
  · intro h γ
    simp_rw [restrict_lt_iff_lt_embedding]
    exact h _ (v.subgroups_basis.mem_addGroupFilterBasis γ)
  · rintro h - ⟨γ, rfl⟩
    simp_rw [restrict_lt_iff_lt_embedding] at h
    exact h γ

end UniformSpace

section TopologicalSpace

variable [_t : TopologicalSpace R] [IsValuativeTopology R] (v : Valuation R Γ₀) [v.Compatible]
  [TopologicalSpace K] [IsValuativeTopology K]

theorem toTopologicalSpace_eq :
    _t = v.subgroups_basis.topology := by
  let u := IsTopologicalAddGroup.rightUniformSpace R
  let := isUniformAddGroup_of_addCommGroup (G := R)
  exact congrArg (fun u ↦ @UniformSpace.toTopologicalSpace R u) v.toUniformSpace_eq

instance (priority := low) _root_.IsValuativeTopology.isTopologicalRing : IsTopologicalRing R := by
  convert (ValuativeRel.nonarchimedeanRing R).toIsTopologicalRing
  exact toTopologicalSpace_eq _

section Discrete

lemma discreteTopology_of_forall_map_eq_one (h : ∀ x : R, x ≠ 0 → v x = 1) :
    DiscreteTopology R := by
  simp only [discreteTopology_iff_isOpen_singleton_zero, isOpen_iff_mem_nhds, mem_singleton_iff,
    forall_eq, v.mem_nhds_zero_iff, subset_singleton_iff, mem_ofPred_eq]
  use 1
  contrapose! h
  obtain ⟨x, hx, hx'⟩ := h
  rw [restrict_lt_iff_lt_embedding, Units.val_one, map_one] at hx
  exact ⟨x, hx', hx.ne⟩

lemma discreteTopology_of_forall_lt [MulArchimedean Γ₀] (v : Valuation K Γ₀)
    [v.Compatible] {r : Γ₀} (hr : r ≠ 0) (h : ∀ x : K, v x ≠ 0 → r < v x) :
    DiscreteTopology K :=
  v.discreteTopology_of_forall_map_eq_one (by simpa using v.map_eq_one_of_forall_lt hr h)

end Discrete

variable {v}

/-- For any valuation `v` compatible with the valuative relation on `R`, the open `r`-ball
around zero `{x | v.restrict x < r}` is open in the valuative topology. -/
theorem isOpen_ball (r : v.ValueGroup₀) : IsOpen {x | v.restrict x < r} := by
  rw [isOpen_iff_mem_nhds]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  intro x hx
  rw [v.mem_nhds_iff]
  simp only [ofPred_subset_ofPred]
  exact ⟨Units.mk0 _ hr,
    fun y hy ↦ (sub_add_cancel y x).symm ▸ (v.restrict.map_add _ x).trans_lt (max_lt hy hx)⟩

/-- For any valuation `v` compatible with the valuative relation on `R`, the open `r`-ball
around zero `{x | v.restrict x < r}` is closed in the valuative topology. -/
theorem isClosed_ball (r : v.ValueGroup₀) :
    IsClosed {x | v.restrict x < r} := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  exact AddSubgroup.isClosed_of_isOpen (Valuation.ltAddSubgroup v.restrict (Units.mk0 r hr))
    (isOpen_ball _)

/-- For any valuation `v` compatible with the valuative relation on `R`, the open `r`-ball
around zero `{x | v.restrict x < r}` is clopen in the valuative topology. -/
theorem isClopen_ball (r : v.ValueGroup₀) :
    IsClopen {x | v.restrict x < r} :=
  ⟨isClosed_ball _, isOpen_ball _⟩

/-- For any valuation `v` compatible with the valuative relation on `R`, the closed `r`-ball
around zero `{x | v.restrict x ≤ r}` is open in the valuative topology. -/
theorem isOpen_closedBall {r : v.ValueGroup₀} (hr : r ≠ 0) :
  IsOpen {x | v.restrict x ≤ r} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [v.mem_nhds_iff, ofPred_subset_ofPred]
  exact ⟨Units.mk0 _ hr, fun y hy ↦
    (sub_add_cancel y x).symm ▸ le_trans (v.restrict.map_add _ _) (max_le (le_of_lt hy) hx)⟩

/-- For any valuation `v` compatible with the valuative relation on `R`, the closed `r`-ball
around zero `{x | v.restrict x ≤ r}` is closed in the valuative topology. -/
theorem isClosed_closedBall (r : v.ValueGroup₀) :
    IsClosed {x | v.restrict x ≤ r} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx
  rw [v.mem_nhds_iff]
  have hx' : v.restrict x ≠ 0 := hx.ne_zero
  exact ⟨Units.mk0 _ hx', fun y hy hy' ↦ ne_of_lt hy <| map_sub_swap v.restrict x y ▸
      (Valuation.map_sub_eq_of_lt_left _ <| lt_of_le_of_lt hy' hx)⟩

/-- For any valuation `v` compatible with the valuative relation on `R`, the closed `r`-ball
around zero `{x | v.restrict x ≤ r}` is clopen in the valuative topology. -/
theorem isClopen_closedBall {r : v.ValueGroup₀} (hr : r ≠ 0) :
    IsClopen {x | v.restrict x ≤ r} :=
  ⟨isClosed_closedBall _, isOpen_closedBall hr⟩

/-- For any valuation `v` compatible with the valuative relation on `R`, the sphere of radius `r`
around zero `{x | v.restrict x = r}` is clopen in the valuative topology. -/
theorem isClopen_sphere {r : v.ValueGroup₀} (hr : r ≠ 0) :
    IsClopen {x | v.restrict x = r} := by
  have h : {x : R | v.restrict x = r} = {x | v.restrict x ≤ r} \ {x | v.restrict x < r} := by
    ext x
    simp [← le_antisymm_iff]
  rw [h]
  exact IsClopen.diff (isClopen_closedBall hr) (isClopen_ball _)

/-- For any valuation `v` compatible with the valuative relation on `R`, the sphere of radius `r`
around zero `{x | v.restrict x = r}` is open in the valuative topology. -/
theorem isOpen_sphere {r : v.ValueGroup₀} (hr : r ≠ 0) :
    IsOpen {x | v.restrict x = r} :=
  isClopen_sphere hr |>.isOpen

/-- For any valuation `v` compatible with the valuative relation on `R`, the sphere of radius `r`
around zero `{x | v.restrict x = r}` is closed in the valuative topology. -/
theorem isClosed_sphere (r : v.ValueGroup₀) :
    IsClosed {x | v.restrict x = r} := by
  rcases eq_or_ne r 0 with rfl | hr
  · convert! v.isClosed_closedBall 0 using 3
    simp
  exact isClopen_sphere hr |>.isClosed

/-- For any valuation `v` compatible with the valuative relation on `R`, the closed unit ball
around zero `{x | v x ≤ 1}` is open in the valuative topology. -/
theorem isOpen_integer : IsOpen (v.integer : Set R) := by
  simp only [integer, Subring.coe_set_mk, Subsemiring.coe_set_mk, Submonoid.coe_set_mk,
    Subsemigroup.coe_set_mk, ← v.restrict_le_one_iff]
  apply isOpen_closedBall one_ne_zero

/-- For any valuation `v` compatible with the valuative relation on `R`, the closed unit ball
around zero `{x | v x ≤ 1}` is closed in the valuative topology. -/
theorem isClosed_integer : IsClosed (v.integer : Set R) := by
  simp only [integer, Subring.coe_set_mk, Subsemiring.coe_set_mk, Submonoid.coe_set_mk,
    Subsemigroup.coe_set_mk, ← v.restrict_le_one_iff]
  exact isClosed_closedBall _

/-- For any valuation `v` compatible with the valuative relation on `R`, the closed unit ball
around zero `{x | v x ≤ 1}` is clopen in the valuative topology. -/
theorem isClopen_integer : IsClopen (v.integer : Set R) :=
  ⟨isClosed_integer, isOpen_integer⟩

section Field

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]

/-- For any valuation `v` compatible with the valuative relation on a field `K`, the valuation
subring defined by `v` is open in the valuative topology. -/
theorem isOpen_valuationSubring (v : Valuation K Γ₀) [v.Compatible] :
    IsOpen (v.valuationSubring : Set K) :=
  isOpen_integer

/-- For any valuation `v` compatible with the valuative relation on a field `K`, the valuation
subring defined by `v` is closed in the valuative topology. -/
theorem isClosed_valuationSubring (v : Valuation K Γ₀) [v.Compatible] :
    IsClosed (v.valuationSubring : Set K) :=
  isClosed_integer

/-- For any valuation `v` compatible with the valuative relation on a field `K`, the valuation
subring defined by `v` is clopen in the valuative topology. -/
theorem isClopen_valuationSubring (v : Valuation K Γ₀) [v.Compatible] :
    IsClopen (v.valuationSubring : Set K) :=
  isClopen_integer

end Field

end TopologicalSpace

end Valuation

namespace IsValuativeTopology

/-- The topology on the ring of integers of a ring `R` carrying a valuative topology is linear:
the open balls `Valuation.ltIdeal (valuation R) γ` form a basis of neighborhoods of zero
made of ideals. -/
instance [TopologicalSpace R] [IsValuativeTopology R] :
    IsLinearTopology (valuation R).integer (valuation R).integer := by
  refine IsLinearTopology.mk_of_hasBasis _
    (p := fun _ : (ValueGroupWithZero R)ˣ ↦ True) (s := (valuation R).ltIdeal) ?_
  rw [nhds_subtype_eq_comap]
  exact (IsValuativeTopology.hasBasis_nhds_zero R).comap _

/-- The topology on a ring `R` carrying a valuative topology is linear over its ring of integers:
the open balls `Valuation.ltSubmodule (valuation R) γ` form a basis of neighborhoods of zero
made of `(valuation R).integer`-submodules. -/
instance [TopologicalSpace R] [IsValuativeTopology R] :
    IsLinearTopology (valuation R).integer R :=
  IsLinearTopology.mk_of_hasBasis _ (p := fun _ : (ValueGroupWithZero R)ˣ ↦ True)
    (s := (valuation R).ltSubmodule) (IsValuativeTopology.hasBasis_nhds_zero R)

end IsValuativeTopology
