/-
Copyright (c) 2024 Judith Ludwig, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anouk Brose, Judith Ludwig, Christian Merten, Justus Springer
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lattices

Let `A` be an `R`-algebra and `V` an `A`-module. An `R`-submodule `M` of `V` is a lattice if it is
finitely generated and every `R`-linearly independent subset of `M` is `A`-linearly independent.
If `A` is a domain, this is equivalent to the `R`-rank of `M` being equal to the `A`-rank of its
`A`-span (see `Submodule.IsLattice.iff_fg_and_finrank_span_eq_finrank`).

The typical use-case of this is when `A = K` is a field with `[FaithfulSMul R K]`,
which includes e.g. `(R, K) = (ℤ, ℚ)` or `(R, K) = (ℤ, ℝ)`.

We do not require a lattice to be full. See `Submodule.IsFullLattice` for full lattices.

## Main definitions

* `Submodule.IsLattice`: an `R`-submodule `M` of `V` that is finitely generated
  and such that every `R`-linearly independent subset of `M` is `A`-linearly independent.

## Main statements

* `Submodule.IsLattice.of_fg`: over the fraction field `A = K` of a domain `R` the second axiom
  is automatic, so there lattices are exactly the finitely generated submodules.
* `Submodule.IsLattice.free`: over a PID, every lattice is `R`-free.
* `Submodule.IsLattice.inf_left`, `Submodule.IsLattice.inf_right`: over a
  Noetherian ring, the intersection of a lattice with a submodule is a lattice.

## TODO

In the fraction field setting with `V = ι → K` for finite `ι`, scaling a lattice by a unit of `K`
again gives a lattice, which yields a homothety relation. For `R` a DVR and `ι = Fin 2`, the
quotient by it is the vertex set of the Bruhat-Tits tree of `GL 2 K`.

For `R = ℤ` and `K` a normed field, `IsZLattice K L` instead asks that `L` be discrete and span
`K`, making it the topological analogue of `Submodule.IsFullLattice`; it is used for instance for
complex tori. The two notions agree in common cases, e.g. when `K = ℝ` and `V` is
finite-dimensional, but API relating them is still missing.

## References

* {cite "viguie2011"}[S. Viguié, _Index-modules and applications_]
-/
@[expose] public section

open Module
open scoped Pointwise

variable {R : Type*} [CommRing R]

namespace Submodule

/-- An `R`-submodule `M` of an `A`-module `V` is a lattice if it is finitely generated and every
`R`-linearly independent subset of `M` is `A`-linearly independent. If `A` is a domain, this is
equivalent to the `R`-rank of `M` being equal to the `A`-rank of its `A`-span, see
`Submodule.IsLattice.iff_fg_and_finrank_span_eq_finrank`.

Note: for `R = ℤ` and `A` a normed field there is also `IsZLattice`, the analogue of
`Submodule.IsFullLattice` with discreteness in place of the two conditions here. -/
@[mk_iff]
class IsLattice (A : Type*) [CommRing A] [Algebra R A] {V : Type*} [AddCommGroup V]
    [Module R V] [Module A V] [IsScalarTower R A V] (M : Submodule R V) : Prop where
  fg (M) : M.FG
  linearIndepOn : ∀ s ⊆ (M : Set V), LinearIndepOn R id s → LinearIndepOn A id s

namespace IsLattice

section CommRing

variable (A : Type*) [CommRing A] [Algebra R A]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable (M : Submodule R V)

@[nontriviality]
theorem of_subsingleton [Nontrivial A] [Subsingleton R] : IsLattice A M :=
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  (not_subsingleton R inferInstance).elim

/-- Any `R`-independent family of vectors in a lattice is `A`-linearly independent. -/
theorem linearIndependent [IsLattice A M] {ι : Type*} {v : ι → V}
    (hv : ∀ i, v i ∈ M) (h : LinearIndependent R v) : LinearIndependent A v := by
  nontriviality R using Algebra.subsingleton R A
  rw [← linearIndepOn_id_range_iff h.injective]
  exact linearIndepOn _ (Set.range_subset_iff.mpr hv) h.linearIndepOn_id

/-- Any basis of an `R`-lattice in `V` is `A`-linearly independent. -/
theorem basis_linearIndependent [IsLattice A M] {ι : Type*} (b : Basis ι R M) :
    LinearIndependent A (fun i ↦ (b i).val) :=
  linearIndependent A M (fun i ↦ (b i).property) (b.linearIndependent.map' M.subtype M.ker_subtype)

/-- Any `R`-lattice is finite. Not an instance, since `A` cannot be inferred. -/
theorem finite [IsLattice A M] : Module.Finite R M := by
  rw [Module.Finite.iff_fg]
  exact IsLattice.fg A M

/-- The `R`-rank of a lattice is at most the `A`-rank of its `A`-span. -/
theorem rank_le_rank_span [Nontrivial A] [IsLattice A M] :
    Module.rank R M ≤ Module.rank A (span A (M : Set V)) :=
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  M.rank_le_rank_span_of_linearIndepOn linearIndepOn

/-- A finitely generated submodule of a lattice is a lattice. -/
theorem mono_of_fg {M N : Submodule R V} (hle : M ≤ N) (hfg : M.FG) [IsLattice A N] :
    IsLattice A M where
  fg := hfg
  linearIndepOn s hs hli := linearIndepOn s (hs.trans hle) hli

/-- Over a Noetherian ring, any submodule of a lattice is a lattice. -/
theorem mono [IsNoetherianRing R] {M N : Submodule R V} (hle : M ≤ N) [IsLattice A N] :
    IsLattice A M :=
  mono_of_fg A hle ((fg A N).of_le hle)

/-- Over a Noetherian ring, the intersection of two submodules,
the first a lattice, is a lattice. -/
instance inf_left [IsNoetherianRing R] (M N : Submodule R V) [IsLattice A M] :
    IsLattice A (M ⊓ N) :=
  mono A inf_le_left

/-- Over a Noetherian ring, the intersection of two submodules,
the second a lattice, is a lattice. -/
instance inf_right [IsNoetherianRing R] (M N : Submodule R V) [IsLattice A N] :
    IsLattice A (M ⊓ N) :=
  mono A inf_le_right

set_option backward.isDefEq.respectTransparency false in
/-- The action of `Aˣ` on `R`-submodules of `V` preserves `IsLattice`. -/
instance smul [IsLattice A M] (a : Aˣ) : IsLattice A (a • M : Submodule R V) where
  fg := by
    obtain ⟨s, rfl⟩ := IsLattice.fg A M
    exact (fg A _).map _
  linearIndepOn s hsM hs := by
    rw [coe_pointwise_smul, Set.subset_smul_set_iff] at hsM
    rw [← linearIndepOn_id_smul_set_iff a⁻¹] at hs ⊢
    exact linearIndepOn _ hsM hs

/-- If a lattice contains an element that is not `R`-torsion, then `A` has no `R`-torsion. -/
theorem isTorsionFree [IsLattice A M] [IsDomain R] {m : V} (hmM : m ∈ M)
    (hm : ∀ r : R, r • m = 0 → r = 0) : Module.IsTorsionFree R A := by
  refine .of_smul_eq_zero fun r a hra ↦ or_iff_not_imp_left.mpr fun hr ↦ ?_
  refine linearIndepOn _ (Set.singleton_subset_iff.mpr (M.smul_mem r hmM))
    (.singleton' fun c hc ↦ ?_) |>.eq_zero_of_smul_mem_span rfl a ?_
  · rw [id, smul_smul] at hc
    exact (mul_eq_zero.mp (hm _ hc)).resolve_right hr
  simp [smul_comm a r m, ← smul_assoc, hra]

/-- The `R`-rank of a lattice equals the `A`-rank of its `A`-span. -/
theorem rank_span_eq_rank [IsDomain R] [FaithfulSMul R A] [IsLattice A M] :
    Module.rank A (span A (M : Set V)) = Module.rank R M := by
  have : Nontrivial A := (FaithfulSMul.algebraMap_injective R A).nontrivial
  refine le_antisymm ?_ (rank_le_rank_span A M)
  obtain ⟨S, hS⟩ := fg A M
  obtain ⟨s, -, -, hs, r, hr0, hr⟩ := exists_linearIndepOn_extension_smul_mem_span
    (linearIndepOn_empty R ((↑) : S → V)) (Set.empty_subset .univ) (Set.toFinite _)
  rw [Set.image_univ, Subtype.range_coe, hS] at hr
  set s' := ((↑) : S → V) '' s
  have hsub : s' ⊆ M := by rintro _ ⟨x, _, rfl⟩; exact hS ▸ subset_span x.property
  have hs' : LinearIndepOn R id s' := hs.id_image
  have hrV : r • span A (M : Set V) ≤ span A s' := by
    rw [← span_smul]
    exact (span_mono (Set.smul_set_subset_iff.mpr hr)).trans (span_span_of_tower R A s').le
  rcases s'.eq_empty_or_nonempty with hs₀ | ⟨m₀, hm₀⟩
  · refine (rank_eq_zero_iff.mpr fun x ↦ ⟨algebraMap R A r, ?_, Subtype.ext ?_⟩).trans_le zero_le
    · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hr0
    · simpa [hs₀] using hrV ⟨x.val, x.property, rfl⟩
  have := isTorsionFree A M (hsub hm₀) fun c hc ↦ hs'.eq_zero_of_smul_mem_span hm₀ _ (by simp [hc])
  have hc : IsRightRegular (algebraMap R A r) :=
    ((isSMulRegular_algebraMap_iff A).mpr (.of_ne_zero hr0)).isLeftRegular.right_of_commute
      (Commute.all _)
  grw [rank_le_of_isRightRegular _ _ hc fun x hx ↦ by simpa using hrV ⟨x, hx, rfl⟩,
    rank_span_set (linearIndepOn s' hsub hs'), ← rank_span_set hs']
  exact Submodule.rank_mono (span_le.mpr hsub)

/-- The `R`-rank of a lattice equals the `A`-rank of its `A`-span.
This is the finrank version of `rank_span_eq_rank`. -/
theorem finrank_span_eq_finrank [IsDomain R] [FaithfulSMul R A] [IsLattice A M] :
    finrank A (span A (M : Set V)) = finrank R M :=
  congr(Cardinal.toNat $(rank_span_eq_rank A M))

/-- If the `R`-span of `s` is a lattice, then the `A`-rank of `s` equals its `R`-rank. -/
theorem _root_.Set.finrank_eq_of_isLattice [IsDomain R] [FaithfulSMul R A] (s : Set V)
    (hs : IsLattice A (span R s)) : Set.finrank A s = Set.finrank R s := by
  rw [Set.finrank, Set.finrank, ← span_span_of_tower R A s]
  exact finrank_span_eq_finrank A _

/-- Over a domain `A`, an `R`-module `M` is a lattice in an ambient `A`-module `V` if and only
if `M` is finitely generated, and its `R`-rank equals the `A`-rank of its `A`-span. -/
theorem iff_fg_and_finrank_span_eq_finrank [IsDomain A] [FaithfulSMul R A] :
    IsLattice A M ↔ M.FG ∧ finrank A (span A (M : Set V)) = finrank R M := by
  have : IsDomain R := .of_faithfulSMul R A
  refine ⟨fun _ ↦ ⟨fg A M, finrank_span_eq_finrank A M⟩, fun ⟨hfg, h⟩ ↦ ⟨hfg, fun s hsM hs ↦ ?_⟩⟩
  have : Module.Finite R M := .of_fg hfg
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨t, hts, hst, ht, a, ha, hat⟩ := exists_linearIndepOn_extension_smul_mem_span hs
    (Set.subset_union_left (t := S)) (by rw [Set.union_sdiff_left]; exact S.finite_toSet.sdiff)
  rw [Set.image_id, Set.image_id] at hat
  have htM : t ⊆ M := hts.trans (Set.union_subset hsM fun x hx ↦ hS ▸ subset_span hx)
  have htfin : t.Finite := (ht.linearIndependent.codRestrict M fun x ↦ htM x.property).finite
  refine LinearIndepOn.mono (?_ : LinearIndependent A ((↑) : t → V)) hst
  have := htfin.fintype
  rw [linearIndependent_iff_card_le_finrank_span, ← Set.toFinset_card,
    ← finrank_span_set_eq_card ht, Set.finrank, Subtype.range_coe]
  grw [finrank_mono (span_le.mpr htM), h.ge]
  have hc : IsRightRegular (algebraMap R A a) := (IsRegular.of_ne_zero (by simpa)).right
  refine Cardinal.toNat_le_toNat (rank_le_of_isRightRegular _ _ hc fun x hx ↦ ?_) ?_
  · rw [← hS, span_span_of_tower] at hx
    refine span_le (p := (span A t).comap (LinearMap.lsmul A V _)) |>.mpr (fun y hy ↦ ?_) hx
    simpa using span_le_restrictScalars R A t (hat y (subset_span (.inr hy)))
  · have := Module.Finite.span_of_finite A htfin
    exact rank_lt_aleph0 A ↥(span A t)

section map

variable {W : Type*} [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

protected theorem map [IsLattice A M] {f : V →ₗ[A] W} (hf : Set.InjOn f (span A (M : Set V))) :
    IsLattice A (M.map (f.restrictScalars R)) where
  fg := (fg A M).map _
  linearIndepOn s hs hli := by
    obtain ⟨t, ht, rfl⟩ := Set.subset_image_iff.mp hs
    refine (linearIndepOn t ht ?_).id_imageₛ (hf.mono (span_mono ht))
    exact (linearIndepOn_id_imageₛ_iff (hf.mono fun _ hx ↦ subset_span (span_le.mpr ht hx))).mp hli

theorem of_map {f : V →ₗ[A] W} (hf : Set.InjOn f M) [IsLattice A (M.map (f.restrictScalars R))] :
    IsLattice A M where
  fg := by
    apply fg_of_fg_map_of_fg_inf_ker (f.restrictScalars R) (fg A _)
    suffices M ⊓ (f.restrictScalars R).ker = ⊥ from this ▸ fg_bot
    exact eq_bot_iff.mpr fun x ⟨hxM, hxf⟩ ↦ hf hxM (zero_mem M) (by simpa using hxf)
  linearIndepOn t ht hli := by
    refine .of_comp f ((linearIndepOn_iff_image (hf.mono ht)).mpr ?_)
    apply linearIndepOn (M := M.map (f.restrictScalars R))
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_map_of_mem (ht hx)
    · exact hli.id_imageₛ (f := f.restrictScalars R) (hf.mono (span_le.mpr ht))

theorem map_iff {f : V →ₗ[A] W} (hf : Set.InjOn f (span A (M : Set V))) :
    IsLattice A (M.map (f.restrictScalars R)) ↔ IsLattice A M :=
  ⟨fun _ ↦ of_map A M (hf.mono subset_span), fun _ ↦ IsLattice.map A M hf⟩

protected theorem comap [IsLattice A M] {f : W →ₗ[A] V} (hf : Function.Injective f)
    (hM : (M : Set V) ⊆ Set.range f) : IsLattice A (M.comap (f.restrictScalars R)) :=
  have : IsLattice A ((M.comap (f.restrictScalars R)).map (f.restrictScalars R)) := by
    rwa [map_comap_eq_of_le hM]
  of_map A _ hf.injOn

theorem of_comap {f : W →ₗ[A] V} (hf : Function.Injective f) (hM : (M : Set V) ⊆ Set.range f)
    [IsLattice A (M.comap (f.restrictScalars R))] : IsLattice A M := by
  have := IsLattice.map A (M.comap (f.restrictScalars R)) hf.injOn
  rwa [map_comap_eq_of_le hM] at this

theorem comap_iff {f : W →ₗ[A] V} (hf : Function.Injective f) (hM : (M : Set V) ⊆ Set.range f) :
    IsLattice A (M.comap (f.restrictScalars R)) ↔ IsLattice A M :=
  ⟨fun _ ↦ of_comap A M hf hM, fun _ ↦ IsLattice.comap A M hf hM⟩

/-- The image of a lattice under an `A`-linear equivalence is a lattice. -/
instance [IsLattice A M] (e : V ≃ₗ[A] W) :
    IsLattice A (M.map (e.restrictScalars R).toLinearMap) :=
  IsLattice.map A M e.injective.injOn

/-- The preimage of a lattice under an `A`-linear equivalence is a lattice. -/
instance [IsLattice A M] (e : W ≃ₗ[A] V) :
    IsLattice A (M.comap (e.restrictScalars R).toLinearMap) :=
  IsLattice.comap A M e.injective fun x _ ↦ e.surjective x

end map

end CommRing

section Field

variable (K : Type*) [Field K] [Algebra R K] [FaithfulSMul R K]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
variable (M : Submodule R V)

/-- The `R`-span of a finite `K`-linearly independent family is a lattice. -/
theorem span_of_linearIndependent {ι : Type*} [Finite ι] {v : ι → V}
    (hv : LinearIndependent K v) : IsLattice K (span R (Set.range v)) := by
  nontriviality R
  have := Fintype.ofFinite ι
  refine (iff_fg_and_finrank_span_eq_finrank _ _).mpr ⟨fg_span (Set.finite_range v), ?_⟩
  rw [span_span_of_tower, finrank_span_eq_card hv, finrank_span_eq_card (hv.restrict_scalars' R)]

/-- Any lattice is contained in the `R`-span of a finite `K`-linearly independent set with the
same `K`-span. In particular, every lattice is contained in a free lattice with the same `K`-span.

Note that if `R` is a PID, every lattice is free (`IsLattice.free`), so this holds trivially. -/
theorem exists_finite_linearIndepOn_le_span [IsLattice K M] :
    ∃ s : Set V, s.Finite ∧ LinearIndepOn K id s ∧ M ≤ span R s ∧
      span K s = span K (M : Set V) := by
  have := IsDomain.of_faithfulSMul R K
  have := finite K M
  obtain ⟨n, g, hg⟩ := Finite.exists_fin (R := R) (M := M)
  obtain ⟨I, hI, a, ha, haM⟩ := exists_linearIndepOn_smul_mem_span hg
  have ha' : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).mpr ha
  let φ : V →ₗ[R] V := (LinearMap.lsmul K V (algebraMap R K a)⁻¹).restrictScalars R
  have hM : M ≤ span R ((fun i ↦ φ (g i)) '' I) := fun m hm ↦ by
    simpa [map_span, ← Set.image_comp, Function.comp_def, φ, -algebraMap_smul,
      ← algebraMap_smul K a m, smul_smul, mul_inv_cancel₀ ha'] using
      mem_map_of_mem (f := φ ∘ₗ M.subtype) (haM ⟨m, hm⟩)
  refine ⟨_, I.toFinite.image _, ?_, hM, le_antisymm ?_ ?_⟩
  · exact .id_image <|
      (linearIndependent K M (fun i : I ↦ (g i).prop) (hI.map' M.subtype M.ker_subtype)).units_smul
        fun _ ↦ Units.mk0 _ (inv_ne_zero ha')
  · exact span_le.mpr <| Set.image_subset_iff.mpr fun i _ ↦ smul_mem _ _ (subset_span (g i).prop)
  · exact span_le.mpr <| hM.trans (span_le_restrictScalars R K _)

/-- The `K`-span of a lattice is finite-dimensional. -/
instance finiteDimensional_span [IsLattice K M] : FiniteDimensional K (span K (M : Set V)) := by
  obtain ⟨s, rfl⟩ := fg K (M := M)
  rw [span_span_of_tower]
  exact FiniteDimensional.span_finset K s

section IsPrincipalIdealRing

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Any lattice over a PID is a free `R`-module. Not an instance, since `K` cannot be inferred. -/
theorem free [IsLattice K M] : Module.Free R M := by
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  have := finite K M
  -- any torsion free finite module over a PID is free
  infer_instance

/-- A lattice over a PID has a basis that's `K`-linearly independent. -/
theorem exists_basis_linearIndependent [IsLattice K M] :
    ∃ b : Basis (Fin (finrank R M)) R M, LinearIndependent K (fun i ↦ (b i).val) :=
  have := free K M
  have := finite K M
  ⟨finBasis R M, basis_linearIndependent K M _⟩

end IsPrincipalIdealRing

section IsFractionRing

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- If `K` is the field of fractions of `R`, any finitely generated `R`-submodule of `V`
is a lattice. -/
theorem of_fg {M : Submodule R V} (hM : M.FG) : IsLattice K M where
  fg := hM
  linearIndepOn _ _ := (LinearIndependent.iff_fractionRing R K).mp

/-- If `K` is the field of fractions of `R`, then a submodule of `V` is a lattice if and
only if it is finitely generated. -/
theorem iff_fg {M : Submodule R V} : IsLattice K M ↔ M.FG :=
  ⟨fun _ ↦ fg K M, of_fg K⟩

/-- If `K` is the field of fractions of `R`, the supremum of two lattices is a lattice. -/
instance sup (M N : Submodule R V) [IsLattice K M] [IsLattice K N] : IsLattice K (M ⊔ N) :=
  of_fg _ ((fg K M).sup (fg K N))

end IsFractionRing

end Field

end IsLattice

end Submodule
