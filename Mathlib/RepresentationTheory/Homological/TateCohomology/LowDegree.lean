/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunzhou Xie, Yaël Dillies
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Functoriality

/-!
# Tate cohomology in low degrees

We give concrete descriptions of Tate cohomology in degrees `0` and `-1`.

## Main definitions

* `TateCohomology.zeroIso`: `tateCohomology M 0` is the invariants of `M` modulo the image of the
  norm.
* `TateCohomology.negOneIso`: `tateCohomology M (-1)` is the kernel of the norm modulo the kernel
  of the projection to the coinvariants.
* `TateCohomology.zeroIsoOfIsTrivial`, `TateCohomology.negOneIsoOfIsTrivial`: for trivial `M`,
  `tateCohomology M 0` is `M ⧸ |G|M` and `tateCohomology M (-1)` is the `|G|`-torsion of `M`.
* `TateCohomology.zeroTrivialInt`: `tateCohomology (trivial ℤ G ℤ) 0` is `ℤ/|G|ℤ`.

## Main results

* `TateCohomology.isZero_neg_one_trivial_of_isAddTorsionFree`: `tateCohomology M (-1)` is zero
  for trivial torsion-free `M`.
-/

@[expose] public noncomputable section

open
  CategoryTheory
  Limits
  groupCohomology
  groupHomology
  Rep
  LinearMap

universe u v w

variable {R G H : Type u} [CommRing R] [Group G] [Fintype G] [Group H] [Fintype H]

namespace TateCohomology

variable (M : Rep R G)

namespace zeroIso

/-- The concrete short complex computing `0`-th Tate cohomology. -/
@[implicit_reducible, simps] def sc : ShortComplex (ModuleCat R) :=
  .mk M.norm.asHom.toModuleCatHom (d₀₁ M) (norm_comp_d_eq_zero M)

/-- The isomorphism between the concrete short complex computing `0`-th Tate cohomology
  and the corresponding parts of the Tate complex. -/
def isoShortComplexH0 :
    (tateComplex M).sc 0 ≅ sc M :=
  (tateComplex M).isoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (by exact chainsIso₀ M) (cochainsIso₀ M) (cochainsIso₁ M)
      (Rep.tateNorm_comp_cochainsIso₀_hom M).symm (comp_d₀₁_eq M)

end zeroIso

/-- A concrete description of `0`-th Tate cohomology
  as the quotient of invariants by the image of the norm. -/
def zeroIso (M : Rep R G) : tateCohomology M 0 ≅
    ModuleCat.of R (M.ρ.invariants ⧸ (range M.ρ.norm).submoduleOf M.ρ.invariants) := calc
  tateCohomology M 0
    ≅ (zeroIso.sc M).homology := ShortComplex.homologyMapIso (zeroIso.isoShortComplexH0 M)
  _ ≅ ModuleCat.of R (LinearMap.ker (groupCohomology.d₀₁ M).hom ⧸ _) :=
    ShortComplex.moduleCatHomologyIso _
  _ ≅ ModuleCat.of R (M.ρ.invariants ⧸ (range M.ρ.norm).submoduleOf M.ρ.invariants) := by
    refine (Submodule.Quotient.equiv _ _
      (LinearEquiv.ofEq _ _ (d₀₁_ker_eq_invariants M)) ?_).toModuleIso
    refine Submodule.ext fun ⟨x, hx⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩; exact ⟨y, congr(Subtype.val $hy)⟩
    · rintro ⟨y, rfl⟩; exact ⟨⟨M.norm.asHom.hom y, norm_comp_d_eq_zero_apply _ y⟩, ⟨_, rfl⟩, rfl⟩

namespace negOneIso

/-- The concrete short complex computing `-1`-st Tate cohomology. -/
@[implicit_reducible, simps] def sc : ShortComplex (ModuleCat R) :=
  .mk (d₁₀ M) M.norm.asHom.toModuleCatHom (comp_eq_zero M)

/-- The isomorphism between the concrete short complex computing `-1`-st Tate cohomology
and the corresponding parts of the Tate complex. -/
def isoShortComplexHneg1 :
    (tateComplex M).sc (-1) ≅ sc M :=
  (tateComplex M).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (chainsIso₁ M) (chainsIso₀ M) (cochainsIso₀ M)
      (groupHomology.comp_d₁₀_eq M)
      (Rep.tateNorm_comp_cochainsIso₀_hom M).symm

end negOneIso

attribute [local implicit_reducible] Rep.norm in
/-- A concrete description of the `-1`-st Tate cohomology group
as the quotient of the kernel of the norm by the kernel of the coinvariants. -/
def negOneIso (M : Rep R G) :
    tateCohomology M (-1) ≅
      ModuleCat.of R (ker M.ρ.norm ⧸
        (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)) := calc
  tateCohomology M (-1)
    ≅ (negOneIso.sc M).homology := ShortComplex.homologyMapIso (negOneIso.isoShortComplexHneg1 M)
  _ ≅ ModuleCat.of R (LinearMap.ker M.ρ.norm ⧸ _) := ShortComplex.moduleCatHomologyIso _
  _ ≅ _ := by
    refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ rfl) ?_).toModuleIso
    rw [← range_d₁₀_eq_coinvariantsKer]
    refine Submodule.ext fun ⟨x, hx⟩ ↦ ?_
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_submoduleOf]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      exact ⟨y, by simpa [Subtype.ext_iff] using hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, by simp [Subtype.ext_iff]⟩

variable [M.ρ.IsTrivial] {n : ℤ} {N : ℕ}

/-- A concrete description of the `0`-th Tate cohomology of a trivial representation. -/
def zeroIsoOfIsTrivial :
    tateCohomology M 0 ≅ .of R (M.V ⧸ (range (Nat.card G : M.V →ₗ[R] M.V))) :=
  TateCohomology.zeroIso M ≪≫ (LinearEquiv.toModuleIso <| Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (Representation.invariants_eq_top M.ρ) |>.trans Submodule.topEquiv) <| by
  refine Submodule.ext fun x ↦ ⟨fun ⟨⟨m, hm1⟩, hm2, hm3⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [Representation.invariants_eq_top M.ρ] at hm1
    simp only [SetLike.mem_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      Submodule.topEquiv_apply, LinearEquiv.coe_ofEq_apply] at hm2 hm3
    rw [hm3.symm]
    obtain ⟨k, hk⟩ := hm2
    exact ⟨k, by simpa [Representation.norm, Representation.isTrivial_apply] using hk⟩
  · simp [← hk, Submodule.submoduleOf, Representation.norm, Representation.isTrivial_apply])

/-- A concrete description of the `-1`-st Tate cohomology of a trivial representation. -/
def negOneIsoOfIsTrivial :
    tateCohomology M (-1) ≅ ModuleCat.of R (ker (Nat.card G : M.V →ₗ[R] M.V)) :=
  TateCohomology.negOneIso M ≪≫
  (LinearEquiv.toModuleIso (Submodule.quotEquivOfEqBot _ (by
  ext m; simp [Submodule.submoduleOf, Representation.Coinvariants.ker,
    Representation.isTrivial_apply]) ≪≫ₗ
  LinearEquiv.ofEq _ _ (by ext m; simp [Representation.norm, Representation.isTrivial_apply])))

variable {G : Type} [Group G] [Fintype G]

/-- The zeroth Tate cohomology of a trivial representation of a finite group of order `N` is `ℤ/Nℤ`.
-/
def zeroTrivialInt (hG : Nat.card G = N) :
    tateCohomology (trivial ℤ G ℤ) 0 ≅ .of ℤ (ZMod N) := by
  refine zeroIsoOfIsTrivial _ ≪≫ ((QuotientAddGroup.quotientAddEquivOfEq ?_).trans <|
    Int.quotientZMultiplesEquivZMod N).toIntLinearEquiv.toModuleIso
  ext
  simp [AddSubgroup.mem_zmultiples_iff, ← hG, mul_comm]

/-- A trivial torsion-free representation of a finite group of order `N` has trivial -1-st Tate
cohomology. -/
lemma isZero_neg_one_trivial_of_isAddTorsionFree {M : Type} [AddCommGroup M] [IsAddTorsionFree M] :
    IsZero (tateCohomology (trivial ℤ G M) (-1)) :=
  .of_iso (by simp [subsingleton_iff]) <| negOneIsoOfIsTrivial _

end TateCohomology
