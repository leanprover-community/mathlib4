/-
Copyright (c) 2026 Bjørn Solheim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Solheim
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Exposed sets of cones and their hyperplane sections

We characterize the exposed subsets of a cone `C` and of its sections `↑C ∩ f ⁻¹' {1}` by a
continuous linear functional `f` that is nonnegative on `C` (such a section is a base of `C` when
`f` is positive on the nonzero elements of `C`).

## Main results

* `PointedCone.isExposed_iff`: the nonempty exposed subsets of `C` are the sets on which some
  continuous linear functional that is nonnegative on `C` vanishes.
* `PointedCone.isExposed_inter_preimage_one_iff`: the exposed subsets of `↑C ∩ f ⁻¹' {1}` are the
  intersections of the exposed subsets of `C` with `f ⁻¹' {1}`.
-/

public section

open Set

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

omit [ContinuousConstSMul 𝕜 𝕜] in
/-- The nonempty exposed subsets of a cone `C` are the sets on which some continuous linear
functional that is nonnegative on `C` vanishes. -/
theorem PointedCone.isExposed_iff (C : PointedCone 𝕜 E) {F : Set E} :
    IsExposed 𝕜 (C : Set E) F ↔
      F = ∅ ∨ ∃ p : StrongDual 𝕜 E, (∀ x ∈ C, 0 ≤ p x) ∧ F = (C : Set E) ∩ p ⁻¹' {0} := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · obtain rfl | ⟨w, hw⟩ := F.eq_empty_or_nonempty
    · exact .inl rfl
    obtain ⟨l, rfl⟩ := hF ⟨w, hw⟩
    have hlw : l w = 0 := by
      have h0 := hw.2 0 C.zero_mem
      have h2 := hw.2 ((2 : 𝕜) • w) (C.smul_mem zero_le_two hw.1)
      rw [map_zero] at h0
      rw [map_smul, smul_eq_mul] at h2
      exact le_antisymm (by simpa [two_mul] using h2) h0
    refine .inr ⟨-l, fun x hx ↦ by simpa [hlw] using hw.2 x hx,
      Set.ext fun x ↦ and_congr_right fun hx ↦ ?_⟩
    simp only [mem_preimage, mem_singleton_iff, neg_apply, neg_eq_zero]
    exact ⟨fun hmax ↦ ((hlw ▸ hw.2 x hx).antisymm (by simpa using hmax 0 C.zero_mem)),
      fun h0 y hy ↦ h0 ▸ hlw ▸ hw.2 y hy⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact isExposed_empty
    exact p.isExposed_inter_preimage_of_le hp

/-- If a continuous linear functional `f` is nonnegative on a cone `C`, then the exposed subsets of
`↑C ∩ f ⁻¹' {1}` are the subsets on which some continuous linear functional that is nonnegative
on `C` vanishes. -/
theorem PointedCone.isExposed_inter_preimage_one_iff_exists_nonneg (C : PointedCone 𝕜 E)
    {f : StrongDual 𝕜 E} (hf : ∀ x ∈ C, 0 ≤ f x) {F : Set E} :
    IsExposed 𝕜 ((C : Set E) ∩ f ⁻¹' {1}) F ↔
      ∃ p : StrongDual 𝕜 E, (∀ x ∈ C, 0 ≤ p x) ∧ F = (C : Set E) ∩ f ⁻¹' {1} ∩ p ⁻¹' {0} := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · obtain rfl | ⟨w, hw⟩ := F.eq_empty_or_nonempty
    · exact ⟨f, hf, by ext x; simp +contextual⟩
    obtain ⟨l, rfl⟩ := hF ⟨w, hw⟩
    have hfw : f w = 1 := hw.1.2
    refine ⟨l w • f - l, fun x hx ↦ ?_, ?_⟩
    · have hpos : 0 < 1 + f x := add_pos_of_pos_of_nonneg one_pos (hf x hx)
      have h : l ((1 + f x)⁻¹ • (w + x)) ≤ l w :=
        hw.2 _ ⟨C.smul_mem (inv_nonneg.mpr hpos.le) (C.add_mem hw.1.1 hx), by
          rw [mem_preimage, map_smul, map_add, hfw, smul_eq_mul, inv_mul_cancel₀ hpos.ne']; rfl⟩
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hpos, map_add] at h
      rw [add_mul, one_mul, add_le_add_iff_left] at h
      simp only [sub_apply, smul_apply, smul_eq_mul]
      exact sub_nonneg.mpr (by rwa [mul_comm])
    · refine Set.ext fun x ↦ and_congr_right fun hx ↦ ?_
      have hfx : f x = 1 := hx.2
      simp only [mem_preimage, mem_singleton_iff, sub_apply, smul_apply, hfx, smul_eq_mul,
        mul_one, sub_eq_zero]
      exact ⟨fun hmax ↦ (hmax w hw.1).antisymm (hw.2 x hx), fun heq ↦ heq ▸ hw.2⟩
  · rintro ⟨p, hp, rfl⟩
    exact p.isExposed_inter_preimage_of_le fun x hx ↦ hp x hx.1

/-- If a continuous linear functional `f` is nonnegative on a cone `C`, then the exposed subsets of
`↑C ∩ f ⁻¹' {1}` are the intersections of the exposed subsets of `C` with `f ⁻¹' {1}`. -/
theorem PointedCone.isExposed_inter_preimage_one_iff (C : PointedCone 𝕜 E)
    {f : StrongDual 𝕜 E} (hf : ∀ x ∈ C, 0 ≤ f x) {F : Set E} :
    IsExposed 𝕜 ((C : Set E) ∩ f ⁻¹' {1}) F ↔
      ∃ G : Set E, IsExposed 𝕜 (C : Set E) G ∧ F = G ∩ f ⁻¹' {1} := by
  rw [C.isExposed_inter_preimage_one_iff_exists_nonneg hf]
  refine ⟨fun ⟨p, hp, hF⟩ ↦ ⟨_, C.isExposed_iff.mpr (.inr ⟨p, hp, rfl⟩), hF.trans
    (inter_right_comm ..)⟩, ?_⟩
  rintro ⟨G, hG, rfl⟩
  obtain rfl | ⟨p, hp, rfl⟩ := C.isExposed_iff.mp hG
  · exact ⟨f, hf, by ext x; simp +contextual⟩
  · exact ⟨p, hp, inter_right_comm ..⟩
