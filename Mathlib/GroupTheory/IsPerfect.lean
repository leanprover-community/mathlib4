/-
Copyright (c) 2026 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Inna Capdeboscq, Damiano Testa
-/
module

public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent

/-!
# Perfect groups

A group `G` is perfect if it equals its commutator subgroup, that is `⁅G, G⁆ = G`.

Among the basic results, we show that

* a nontrivial perfect group is not solvable (`IsPerfect.not_isSolvable`);
* an abelian perfect group is trivial (`IsPerfect.subsingleton_of_isMulCommutative`).

## Main Definition

* `Group.IsPerfect`: a group `G` is _perfect_ if it equals its own commutator,
  that is `⁅⊤, ⊤⁆ = ⊤`, where `⊤` is the full subgroup `G`.

## Main Theorems

* `subsingleton_abelianization_iff_isPerfect`: a group is perfect if and only if its abelianization
  is trivial.
* `IsPerfect.map`: The image of a perfect group under a monoid homomorphism is perfect.
* `IsPerfect.instQuotientSubgroup`: The quotient of a perfect group by a normal subgroup is perfect.
* `IsPerfect.ofSurjective`: The image of a perfect group under a surjective monoid
  homomorphism is perfect.
* `IsSimpleGroup.isPerfect_iff`: A simple group is perfect if and only if it is not commutative.
* `IsPerfect.le_map_inf`: If the images of two normal subgroups under a homomorphism both contain a
  perfect subgroup, then so does the image of their intersection.
* `IsPerfect.le_map_inf_of_isSubnormal`: The same as `IsPerfect.le_map_inf` for subnormal subgroups.
* `IsPerfect.map_inf_eq`: If a homomorphism maps a normal subgroup onto a perfect subgroup, and the
  image of a second normal subgroup contains it, then their intersection also maps onto it.
-/

public section

/-- An additive group `G` is perfect if `G` equals its commutator subgroup `⁅G, G⁆`. -/
class AddGroup.IsPerfect (G : Type*) [AddGroup G] : Prop where
  /-- The commutator of the group `G` with itself is the whole group `G`. -/
  addCommutator_eq_top : addCommutator G = (⊤ : AddSubgroup G)

namespace Group
open Subgroup

variable {G G' : Type*} [Group G] [Group G'] {H : Subgroup G} (f : G →* G')

variable (G) in
/-- A group `G` is perfect if `G` equals its commutator subgroup `⁅G, G⁆`. -/
@[to_additive]
class IsPerfect where
  /-- The commutator of the group `G` with itself is the whole group `G`. -/
  commutator_eq_top : commutator G = (⊤ : Subgroup G)

attribute [simp] IsPerfect.commutator_eq_top

@[to_additive]
lemma isPerfect_def : IsPerfect G ↔ commutator G = ⊤ :=
  ⟨fun h ↦ h.commutator_eq_top, fun h ↦ ⟨h⟩⟩

@[to_additive]
lemma _root_.Subgroup.isPerfect_iff : IsPerfect H ↔ ⁅H, H⁆ = H := by
  rw [Group.isPerfect_def, ← map_subtype_inj,
    map_subtype_commutator, Subgroup.map_top, range_subtype]

@[to_additive]
lemma _root_.Subgroup.commutator_eq_self [hH : IsPerfect H] : ⁅H, H⁆ = H :=
  isPerfect_iff.mp hH

@[to_additive]
theorem subsingleton_abelianization_iff_isPerfect :
    Subsingleton (Abelianization G) ↔ IsPerfect G :=
  QuotientGroup.subsingleton_iff.trans isPerfect_def.symm

@[to_additive]
theorem IsAbelianization.subsingleton_iff_isPerfect {A : Type*} [Group A] {f : G →* A}
    (hf : IsAbelianization f) : Subsingleton A ↔ IsPerfect G :=
  hf.subsingleton_iff.trans isPerfect_def.symm

namespace IsPerfect

@[to_additive]
lemma mem_commutator [hP : IsPerfect G] {g : G} : g ∈ commutator G := by
  simp

/-- The trivial group is perfect. -/
@[to_additive /-- The trivial group is perfect. -/]
instance [Subsingleton G] : IsPerfect G where
  commutator_eq_top := Subsingleton.elim _ _

@[to_additive]
theorem top_iff : IsPerfect (⊤ : Subgroup G) ↔ IsPerfect G := by
  rw [isPerfect_def, isPerfect_def, ← map_subtype_inj,
    map_subtype_commutator, Subgroup.map_top, subtype_range, commutator_def]

@[to_additive]
instance [IsPerfect G] : IsPerfect (⊤ : Subgroup G) :=
  top_iff.mpr inferInstance

variable (G) in
@[to_additive]
lemma not_isSolvable [Nontrivial G] [IsPerfect G] : ¬ IsSolvable G := by
  intro h
  exact (h.commutator_lt_top_of_nontrivial G).ne commutator_eq_top

variable (G) in
@[to_additive]
lemma not_isNilpotent [Nontrivial G] [IsPerfect G] : ¬ IsNilpotent G :=
  fun _ ↦ not_isSolvable G inferInstance

open scoped IsMulCommutative in
variable (G) in
@[to_additive]
lemma not_isMulCommutative [Nontrivial G] [IsPerfect G] : ¬ IsMulCommutative G :=
  fun _ ↦ not_isSolvable G inferInstance

@[to_additive]
theorem subsingleton_of_isMulCommutative
    [hG : IsPerfect G] [h_comm : IsMulCommutative G] : Subsingleton G := by
  by_contra! h_not_subsingleton
  exact not_isMulCommutative G h_comm

@[to_additive]
theorem _root_.IsSimpleGroup.isPerfect_iff [IsSimpleGroup G] :
    IsPerfect G ↔ ¬ IsMulCommutative G := by
  refine ⟨fun _ ↦ not_isMulCommutative G, fun hG ↦ ⟨?_⟩⟩
  exact Normal.eq_bot_or_eq_top _ |>.resolve_left fun h ↦ hG ((commutator_eq_bot_iff G).mp h)

@[to_additive]
protected lemma map [IsPerfect H] : IsPerfect (H.map f) := by
  rw [isPerfect_iff, ← map_commutator, commutator_eq_self]

@[to_additive]
protected lemma range [IsPerfect G] : IsPerfect f.range := by
  rw [MonoidHom.range_eq_map]
  exact IsPerfect.map _

variable {f} in
@[to_additive]
lemma ofSurjective [IsPerfect G] (hf : Function.Surjective f) : IsPerfect G' := by
  rw [← top_iff, ← MonoidHom.range_eq_top_of_surjective f hf]
  exact IsPerfect.range f

@[to_additive]
instance instQuotientSubgroup [H.Normal] [IsPerfect G] : IsPerfect (G ⧸ H) :=
  ofSurjective (QuotientGroup.mk'_surjective H)

variable {f} in
@[to_additive]
theorem le_map_inf {A B : Subgroup G} [A.Normal] [B.Normal] {K : Subgroup G'} [IsPerfect K]
    (hA : K ≤ A.map f) (hB : K ≤ B.map f) : K ≤ (A ⊓ B).map f := by
  grw [← commutator_le_inf, map_commutator, ← hA, ← hB, commutator_eq_self]

variable {f} in
@[to_additive]
theorem map_inf_eq {A B : Subgroup G} [A.Normal] [B.Normal] {K : Subgroup G'} [IsPerfect K]
    (hA : A.map f = K) (hB : K ≤ B.map f) : (A ⊓ B).map f = K :=
  le_antisymm ((map_mono inf_le_left).trans hA.le) (le_map_inf hA.ge hB)

variable {f} in
/-- Auxiliary step: `M` normalizes `A`. -/
@[to_additive]
private theorem le_map_inf_aux {A M B : Subgroup G} {K : Subgroup G'} [IsPerfect K]
    (hM : M ≤ normalizer A) (hB : B.IsSubnormal)
    (hA : K ≤ A.map f) (hMB : K ≤ (M ⊓ B).map f) : K ≤ (A ⊓ B).map f := by
  induction hB with
  | top => simpa using hA
  | step B C hBC _ hN ih =>
    have hC := (normal_subgroupOf_iff_le_normalizer hBC).mp hN
    have h : ⁅A ⊓ C, M ⊓ B⁆ ≤ A ⊓ B := le_inf
      ((commutator_mono inf_le_left inf_le_left).trans (le_normalizer_iff_commutator_le_left.mp hM))
      ((commutator_mono inf_le_right inf_le_right).trans
        (le_normalizer_iff_commutator_le_right.mp hC))
    grw [← h, map_commutator, ← ih (hMB.trans (map_mono (inf_le_inf_left M hBC))), ← hMB,
      commutator_eq_self]

variable {f} in
@[to_additive]
theorem le_map_inf_of_isSubnormal {A B : Subgroup G} {K : Subgroup G'} [IsPerfect K]
    (sA : A.IsSubnormal) (sB : B.IsSubnormal)
    (hA : K ≤ A.map f) (hB : K ≤ B.map f) : K ≤ (A ⊓ B).map f := by
  induction sA with
  | top => simpa using hB
  | step A M hAM _ hN ih =>
    exact le_map_inf_aux ((normal_subgroupOf_iff_le_normalizer hAM).mp hN) sB hA
      (ih (hA.trans (map_mono hAM)))

variable (G) in
@[to_additive (attr := simp)]
theorem derivedSeries_eq_top [IsPerfect G] (n : ℕ) : Subgroup.derivedSeries G n = ⊤ := by
  match n with
  | 0 => simp
  | n + 1 =>
    rw [Subgroup.derivedSeries_succ, derivedSeries_eq_top, commutator_eq_self]

@[to_additive (attr := simp)]
theorem lowerCentralSeries_eq_top (H : Subgroup G) [IsPerfect H] (n : ℕ) :
    H.lowerCentralSeries n = H := by
  match n with
  | 0 => simp
  | n + 1 =>
    rw [Subgroup.lowerCentralSeries_succ, lowerCentralSeries_eq_top, commutator_eq_self]

variable (G) in
@[to_additive (attr := simp)]
theorem upperCentralSeries_eq_center [IsPerfect G] {n : ℕ} (hn : n ≠ 0) :
    Subgroup.upperCentralSeries G n = center G := by
  rw [← Subgroup.upperCentralSeries_one, eq_comm]
  apply Subgroup.upperCentralSeries.eq_ge_of_eq_succ <| by lia
  apply le_antisymm <| Subgroup.upperCentralSeries_mono G one_le_two
  rw [Subgroup.upperCentralSeries_one, ← commutator_top_right_eq_bot_iff_le_center,
    ← commutator_eq_top, commutator_comm, commutator_def]
  suffices ⁅⁅Subgroup.upperCentralSeries G 2, ⊤⁆, ⊤⁆ = ⊥ from
    commutator_commutator_eq_bot_of_rotate (by simpa [commutator_comm]) this
  rw [commutator_top_right_eq_bot_iff_le_center, ← Subgroup.upperCentralSeries_one]
  apply commutator_upperCentralSeries_top_le

variable (G) in
/-- *Grün's lemma* -/
@[to_additive (attr := simp)]
theorem center_quotient_center_eq_bot [IsPerfect G] : center (G ⧸ center G) = ⊥ := by
  rw [← Subgroup.upperCentralSeries_one (G ⧸ center G),
    ← comap_eq_ker_of_surjective <| QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk',
    Subgroup.comap_upperCentralSeries_quotient_center, upperCentralSeries_eq_center G <| by lia]

end Group.IsPerfect
