/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Allamigeon, Arne Kuhrs, Louis Theran, Vlad Tsyrklevich, Juni Vogt
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# (Finite) Dimension of an affine subspace

This file defines the dimension of an affine subspace to be `⊥` for the empty subspace,
and otherwise equal to the `Module.rank` of the direction of the subspace. The finite dimension
is similarly defined using `Module.finrank`.

## Main definitions

* `AffineSubspace.dim`: Dimension expressed as `WithBot Cardinal`
* `AffineSubspace.finDim`: Dimension expressed as `WithBot ℕ` with a junk value of 0 for infinite
  dimensional spaces.
-/

public section

open Cardinal

namespace AffineSubspace

universe u v v' a a'

variable {R : Type u} {V : Type v} {V' : Type v'} {A A₁ : Type a} {A' : Type a'}
variable [AddCommGroup V] [AddTorsor V A] [AddTorsor V A₁] [AddCommGroup V'] [AddTorsor V' A']

section Ring

variable [Ring R] [Module R V] [Module R V']
variable {s t : AffineSubspace R A}

open Classical in
/-- The dimension of `s` is equal to `⊥` if `s = ⊥`, and otherwise it is equal to the dimension of
`s` interpreted as a linear space. -/
noncomputable def dim (s : AffineSubspace R A) : WithBot Cardinal :=
  if s = ⊥ then ⊥
  else Module.rank R s.direction

/-- The dimension of `s` is equal to `⊥` if `s = ⊥`, and otherwise it is equal to the finite
dimension of `s` interpreted as a linear space. Note that this inherits `Module.finrank`s junk
value: `AffineSubspace.finDim s = 0` for infinite dimensional subspaces. -/
noncomputable def finDim (s : AffineSubspace R A) : WithBot ℕ :=
  WithBot.map Cardinal.toNat (dim s)

@[simp]
theorem dim_bot : dim (⊥ : AffineSubspace R A) = ⊥ := by
  simp [dim]

@[simp]
theorem finDim_bot : finDim (⊥ : AffineSubspace R A) = ⊥ := by
  simp [finDim]

@[simp]
theorem dim_singleton [Nontrivial R] (x : A) : dim ({x} : AffineSubspace R A) = 0 := by
  unfold dim
  rw [direction_singleton]
  simp

@[simp]
theorem finDim_singleton [Nontrivial R] (x : A) : finDim ({x} : AffineSubspace R A) = 0 := by
  simp [finDim]

@[simp]
theorem dim_eq_bot_iff : dim s = ⊥ ↔ s = ⊥ := by
  simp [dim]

@[simp]
theorem finDim_eq_bot_iff : finDim s = ⊥ ↔ s = ⊥ := by
  simp [finDim]

theorem dim_ne_bot_iff : dim s ≠ ⊥ ↔ (s : Set A).Nonempty := by
  contrapose!
  simp

theorem finDim_ne_bot_iff : finDim s ≠ ⊥ ↔ (s : Set A).Nonempty := by
  contrapose!
  simp

theorem dim_eq_rank (h : s ≠ ⊥) : dim s = Module.rank R s.direction := by
  simpa [dim]

theorem finDim_eq_finrank (h : s ≠ ⊥) : finDim s = Module.finrank R s.direction := by
  simp [finDim, dim_eq_rank h]
  norm_cast

@[simp]
theorem dim_toAffineSubspace (s : Submodule R V) : s.toAffineSubspace.dim = Module.rank R s := by
  rw [dim_eq_rank (toAffineSubspace_ne_bot _), Submodule.toAffineSubspace_direction]

@[simp]
theorem finDim_toAffineSubspace (s : Submodule R V) :
    s.toAffineSubspace.finDim = Module.finrank R s := by
  rw [finDim_eq_finrank (toAffineSubspace_ne_bot _), Submodule.toAffineSubspace_direction]

@[simp]
theorem finDim_eq_finrank_of_not_finite [Module.Free R s.direction] [StrongRankCondition R]
    (h : ¬Module.Finite R s.direction) : finDim s = 0 := by
  by_cases hs : s = ⊥
  · rw [hs, direction_bot] at h
    exact False.elim <| h <| Module.Finite.bot ..
  rw [finDim_eq_finrank hs, Nat.cast_eq_zero]
  exact Module.finrank_of_not_finite h

@[simp]
theorem dim_lt_aleph0 [StrongRankCondition R] (s : AffineSubspace R A)
    [Module.Finite R s.direction] : dim s < ℵ₀ := by
  dsimp [dim]
  split_ifs <;> simp [Module.rank_lt_aleph0]

theorem finite_iff_dim_lt_aleph0 [StrongRankCondition R] (s : AffineSubspace R A)
    [Module.Free R s.direction] : Module.Finite R s.direction ↔ dim s < ℵ₀ := by
  refine ⟨fun h ↦ dim_lt_aleph0 s, fun h ↦ ?_⟩
  rcases eq_or_ne s ⊥ with rfl | hs
  · rw [direction_bot]
    infer_instance
  · exact Module.rank_lt_aleph0_iff.mp (by simpa [dim_eq_rank hs] using h)

theorem finite_of_finDim_ne_zero [StrongRankCondition R] (s : AffineSubspace R A)
    [Module.Free R s.direction] (h : finDim s ≠ 0) : Module.Finite R s.direction := by
  rcases eq_or_ne s ⊥ with rfl | hs
  · rw [direction_bot]
    infer_instance
  exact Module.finite_of_finrank_pos <| Nat.pos_of_ne_zero (by simpa [finDim_eq_finrank hs] using h)

theorem finDim_eq_map_dim_toNat : finDim s = (dim s).map Cardinal.toNat := by
  simp [finDim]

theorem dim_eq_finDim_unbot (hs : s ≠ ⊥) [StrongRankCondition R] [Module.Finite R s.direction] :
    dim s = (finDim s).unbot (by simpa) := by
  simp only [dim_eq_rank hs, finDim, WithBot.map_coe, WithBot.unbot_coe]
  norm_cast
  exact Cardinal.cast_toNat_of_lt_aleph0 (Module.rank_lt_aleph0 _ _) |>.symm

@[gcongr]
theorem dim_mono (h : s ≤ t) : dim s ≤ dim t := by
  by_cases hs : s = ⊥
  · simp [hs]
  simp [dim_eq_rank hs, dim_eq_rank (ne_bot_of_le_ne_bot hs h),
    Submodule.rank_mono (direction_le h)]

@[gcongr]
theorem finDim_mono [StrongRankCondition R] [Module.Finite R t.direction] (h : s ≤ t) :
    finDim s ≤ finDim t := by
  by_cases hs : s = ⊥
  · simp [hs]
  simp [finDim_eq_finrank hs, finDim_eq_finrank (ne_bot_of_le_ne_bot hs h),
    Submodule.finrank_mono (direction_le h)]

theorem lift_dim_map_le (f : A →ᵃ[R] A') (s : AffineSubspace R A) :
    WithBot.map Cardinal.lift.{v} (map f s).dim ≤
      WithBot.map Cardinal.lift.{v'} s.dim := by
  by_cases hs : map f s = ⊥
  · simp [hs]
  rw [dim_eq_rank hs, dim_eq_rank (by simp_all), map_direction]
  simp [lift_rank_map_le]

theorem dim_map_le (f : A →ᵃ[R] A₁) (s : AffineSubspace R A) : (map f s).dim ≤ s.dim := by
  simpa using lift_dim_map_le f s

theorem finDim_map_le_finDim [StrongRankCondition R] (f : A →ᵃ[R] A') (s : AffineSubspace R A)
    [Module.Finite R s.direction] : (map f s).finDim ≤ s.finDim := by
  by_cases hs : (map f s) = ⊥
  · simp [hs]
  rw [finDim_eq_finrank hs, finDim_eq_finrank (by simp_all), map_direction]
  simp [Submodule.finrank_map_le]

theorem lift_dim_map_of_injective {f : A →ᵃ[R] A'} (hf : Function.Injective f)
    (s : AffineSubspace R A) :
    WithBot.map Cardinal.lift.{v} (map f s).dim =
      WithBot.map Cardinal.lift.{v'} s.dim := by
  by_cases hs : map f s = ⊥
  · simp_all
  rw [dim_eq_rank hs, dim_eq_rank (by simp_all), map_direction]
  simp only [WithBot.map_coe, WithBot.coe_inj]
  refine LinearEquiv.lift_rank_eq (Submodule.equivMapOfInjective _ ?_ _).symm
  exact f.linear_injective_iff.mpr hf

theorem dim_map_of_injective {f : A →ᵃ[R] A₁} (hf : Function.Injective f)
    (s : AffineSubspace R A) : (map f s).dim = s.dim := by
  simpa using lift_dim_map_of_injective hf s

theorem finDim_map_of_injective {f : A →ᵃ[R] A'} (hf : Function.Injective f)
    (s : AffineSubspace R A) : (map f s).finDim = s.finDim := by
  by_cases hs : map f s = ⊥
  · simp_all
  rw [finDim_eq_finrank hs, finDim_eq_finrank (by simp_all), map_direction]
  norm_cast
  refine LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ?_ _).symm
  exact f.linear_injective_iff.mpr hf

@[simp]
theorem dim_le_zero_iff_isTorsion [IsDomain R] :
    dim s ≤ 0 ↔ Module.IsTorsion R s.direction := by
  by_cases hs : s = ⊥
  · simpa [hs] using exists_ne 0
  simp [dim_eq_rank, hs, rank_eq_zero_iff]

@[simp]
theorem finDim_le_zero_iff_isTorsion [StrongRankCondition R] [IsDomain R]
    [Module.Finite R s.direction] :
    finDim s ≤ 0 ↔ Module.IsTorsion R s.direction := by
  by_cases hs : s = ⊥
  · simpa [hs] using exists_ne 0
  simp [finDim_eq_finrank, hs, Module.finrank_eq_zero_iff]

theorem dim_eq_zero_iff [IsDomain R] [Module.IsTorsionFree R s.direction] :
    dim s = 0 ↔ ∃ x : A, s = {x} := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ by simp [h]⟩
  simp_rw [AffineSubspace.ext_iff, coe_singleton, Set.exists_eq_singleton_iff_nonempty_subsingleton]
  refine ⟨dim_ne_bot_iff.mp (by simp [h]), ?_⟩
  rw [dim_eq_rank (by simp [← nonempty_iff_ne_bot, ← dim_ne_bot_iff, h]), WithBot.coe_eq_zero,
    rank_zero_iff] at h
  exact direction_eq_bot_iff.mp <| Submodule.subsingleton_iff_eq_bot.mp h

theorem finDim_eq_zero_iff [StrongRankCondition R] [IsDomain R] [Module.IsTorsionFree R s.direction]
    [Module.Finite R s.direction] : finDim s = 0 ↔ ∃ x : A, s = {x} := by
  rcases eq_or_ne s ⊥ with rfl | hs
  · simpa using fun x ↦ Ne.symm (singleton_ne_bot _ _ _)
  simp [finDim_eq_map_dim_toNat, WithBot.map_eq_coe_unbot, dim_eq_zero_iff, show s.dim ≠ ⊥ by simpa,
    WithBot.unbot_eq_iff]

end Ring

section DivisionRing

variable [DivisionRing R] [Module R V]
variable {s t : AffineSubspace R A}

@[gcongr]
theorem finDim_strictMono [Module.Finite R t.direction] (h : s < t) : finDim s < finDim t := by
  by_cases hs : s = ⊥
  · simp_all [bot_lt_iff_ne_bot]
  rw [finDim_eq_finrank hs, finDim_eq_finrank (ne_bot_of_gt h), Nat.cast_lt]
  refine Submodule.finrank_lt_finrank_of_lt (direction_lt_of_nonempty h ?_)
  exact (nonempty_iff_ne_bot _).mpr hs

@[simp]
theorem _root_.Module.finrank_vectorSpan_pair_eq_one_iff {x y : A} :
    Module.finrank R (vectorSpan R {x, y}) = 1 ↔ x ≠ y := by
  refine ⟨fun h hcontra ↦ ?_, fun h ↦ ?_⟩
  · rw [hcontra, Set.pair_eq_singleton, vectorSpan_singleton] at h
    simp at h
  · rw [vectorSpan_pair, finrank_span_singleton]
    simpa

@[simp] alias ⟨_, _root_.Module.finrank_vectorSpan_pair⟩ :=
  Module.finrank_vectorSpan_pair_eq_one_iff

@[simp]
theorem dim_affineSpan_eq_one_iff {x y : A} : line[R, x, y].dim = 1 ↔ x ≠ y := by
  refine ⟨fun h hcontra ↦ by simp [hcontra] at h, fun h ↦ ?_⟩
  rw [dim_eq_rank (nonempty_iff_ne_bot _ |>.mp ⟨x, left_mem_affineSpan_pair ..⟩),
    direction_affineSpan]
  simp [Module.rank_eq_one_iff_finrank_eq_one, h]

@[simp]
theorem finDim_affineSpan_eq_one_iff {x y : A} : line[R, x, y].finDim = 1 ↔ x ≠ y := by
  refine ⟨fun h hcontra ↦ by simp [hcontra] at h, fun h ↦ ?_⟩
  simp [finDim_eq_map_dim_toNat, dim_affineSpan_eq_one_iff.mpr h]

@[simp] alias ⟨_, dim_affineSpan_pair⟩ := dim_affineSpan_eq_one_iff
@[simp] alias ⟨_, finDim_affineSpan_pair⟩ := finDim_affineSpan_eq_one_iff

theorem dim_eq_one_iff : dim s = 1 ↔ ∃ x y, x ≠ y ∧ s = line[R, x, y] := by
  rcases eq_or_ne s ⊥ with rfl | hs
  · simp [Ne.symm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := dim_le_zero_iff_isTorsion (s := s) |>.not.mp (by simp [h])
    rw [Module.isTorsion_iff_subsingleton, Submodule.subsingleton_iff_eq_bot, direction_eq_bot_iff,
      Set.not_subsingleton_iff] at this
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    refine ⟨x, y, by simpa, ext_of_direction_eq ?_ ⟨x, by simp_all [left_mem_affineSpan_pair]⟩⟩
    rw [dim_eq_rank hs, WithBot.coe_eq_one, Module.rank_eq_one_iff_finrank_eq_one] at h
    have := eq_span_singleton_of_mem_of_finrank_eq_one h (vsub_mem_direction hx hy) (by simpa)
    grind [direction_affineSpan, vectorSpan_pair]
  · obtain ⟨_, _, h₁, h₂⟩ := h
    rw [dim_eq_rank hs, WithBot.coe_eq_one, Module.rank_eq_one_iff_finrank_eq_one, h₂,
      direction_affineSpan]
    simp [h₁]

theorem finDim_eq_one_iff : finDim s = 1 ↔ ∃ x y, x ≠ y ∧ s = line[R, x, y] := by
  rcases eq_or_ne s ⊥ with rfl | hs
  · simp [Ne.symm]
  rw [finDim_eq_finrank hs, Nat.cast_eq_one, ← Module.rank_eq_one_iff_finrank_eq_one]
  simpa [dim_eq_rank hs] using dim_eq_one_iff (s := s)

end DivisionRing

end AffineSubspace
