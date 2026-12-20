/-
Copyright (c) 2026 Immanuel Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Immanuel Albrecht
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Transversal matroids

Let `A : ι → Set α` be a family of sets and `I : Set ι` a set of indices. A _partial transversal_
of `(A i)_{i ∈ I}` is a set `P` together with an injection `f : P → I` such that `p ∈ A (f p)` for
all `p ∈ P`; it is a _transversal_ if `f` is a bijection. If `α` and `ι` are finite, the partial
transversals are the independent sets of a matroid, the _transversal matroid_ of the family.

We construct it as an instance of a more general construction: if `f : Set α → ℕ` is monotone
and submodular, then the sets `X` with `Y.ncard ≤ f Y` for all `Y ⊆ X` are the independent sets of
a matroid. By Hall's theorem, the partial transversals are exactly the independent sets for
`f X = {i ∈ I | ∃ x ∈ X, x ∈ A i}.ncard`.

## Main definitions

* `Set.IsPartialTransversal P A I`, `Set.IsTransversal P A I`: `P` is a (partial) transversal of
  the family `(A i)_{i ∈ I}`.
* `IndepMatroid.ofSubmodular f`: the matroid on a finite type whose independent sets are the `X`
  with `Y.ncard ≤ f Y` for all `Y ⊆ X`, for monotone submodular `f`.
* `Matroid.transversal A I`: the transversal matroid of `(A i)_{i ∈ I}`.

## Main results

* `Set.isPartialTransversal_iff_forall_ncard_le`: Hall's condition for partial transversals.
* `Matroid.transversal_indep_iff`: the independent sets of `Matroid.transversal A I` are the
  partial transversals of `(A i)_{i ∈ I}`.
* `Set.IsTransversal.isBase`, `Matroid.IsBase.isTransversal`: if the family has a transversal,
  then the bases of the transversal matroid are exactly its transversals.

## References

* {cite "welsh1976"}[D. J. A. Welsh, _Matroid Theory_]
* {cite "albrecht2018"}[I. Albrecht, _Contributions to the Problems of Recognizing and Coloring
  Gammoids_], Theorem 1.2.25 and Section 1.4
-/

@[expose] public section

open Set Function

variable {α ι : Type*}

namespace Set

/-- `P` is a _partial transversal_ of the family `(A i)_{i ∈ I}` if there is an injection
`f : P → I` with `p ∈ A (f p)` for all `p ∈ P`. -/
def IsPartialTransversal (P : Set α) (A : ι → Set α) (I : Set ι) : Prop :=
  ∃ f : P → ι, Injective f ∧ ∀ p, f p ∈ I ∧ (p : α) ∈ A (f p)

/-- `P` is a _transversal_ of the family `(A i)_{i ∈ I}` if there is a bijection `f : P → I`
with `p ∈ A (f p)` for all `p ∈ P`. -/
def IsTransversal (P : Set α) (A : ι → Set α) (I : Set ι) : Prop :=
  ∃ f : P → ι, Injective f ∧ (∀ p, f p ∈ I ∧ (p : α) ∈ A (f p)) ∧ ∀ i ∈ I, ∃ p, f p = i

variable {A : ι → Set α} {I J : Set ι} {P Q : Set α}

theorem IsTransversal.isPartialTransversal (h : P.IsTransversal A I) :
    P.IsPartialTransversal A I :=
  let ⟨f, hinj, hmem, _⟩ := h
  ⟨f, hinj, hmem⟩

@[simp]
theorem isPartialTransversal_empty (A : ι → Set α) (I : Set ι) :
    (∅ : Set α).IsPartialTransversal A I :=
  ⟨fun ⟨_, hp⟩ ↦ (notMem_empty _ hp).elim, fun ⟨_, hp⟩ ↦ (notMem_empty _ hp).elim,
    fun ⟨_, hp⟩ ↦ (notMem_empty _ hp).elim⟩

theorem IsPartialTransversal.subset (h : Q.IsPartialTransversal A I) (hPQ : P ⊆ Q) :
    P.IsPartialTransversal A I :=
  let ⟨f, hinj, hmem⟩ := h
  ⟨f ∘ inclusion hPQ, hinj.comp (inclusion_injective hPQ), fun _ ↦ hmem _⟩

theorem IsPartialTransversal.ncard_le [Finite ι] (h : P.IsPartialTransversal A I) :
    P.ncard ≤ I.ncard := by
  obtain ⟨f, hinj, hmem⟩ := h
  exact Nat.card_le_card_of_injective (fun p ↦ (⟨f p, (hmem p).1⟩ : I))
    fun p q hpq ↦ hinj (congrArg Subtype.val hpq)

theorem IsTransversal.ncard_eq (h : P.IsTransversal A I) : P.ncard = I.ncard := by
  obtain ⟨f, hinj, hmem, hsurj⟩ := h
  refine Nat.card_eq_of_bijective (fun p ↦ (⟨f p, (hmem p).1⟩ : I))
    ⟨fun p q hpq ↦ hinj (congrArg Subtype.val hpq), fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hsurj i hi
  exact ⟨p, rfl⟩

/-- A transversal of `(A i)_{i ∈ I}` contains a transversal of every subfamily. -/
theorem IsTransversal.exists_subset (h : P.IsTransversal A I) (hJI : J ⊆ I) :
    ∃ P' ⊆ P, P'.IsTransversal A J := by
  obtain ⟨f, hinj, hmem, hsurj⟩ := h
  refine ⟨{p | ∃ hp : p ∈ P, f ⟨p, hp⟩ ∈ J}, fun p hp ↦ hp.1,
    fun q ↦ f ⟨q, q.property.1⟩, fun q q' hqq' ↦ Subtype.ext (congrArg Subtype.val (hinj hqq') :),
    fun q ↦ ⟨q.property.2, (hmem _).2⟩, fun j hj ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hsurj j (hJI hj)
  exact ⟨⟨p, p.property, hj⟩, rfl⟩

theorem IsTransversal.of_bijOn {f : α → ι} (hf : BijOn f P I) (hmem : ∀ p ∈ P, p ∈ A (f p)) :
    P.IsTransversal A I := by
  refine ⟨fun p ↦ f p, fun p q hpq ↦ Subtype.ext (hf.injOn p.property q.property hpq),
    fun p ↦ ⟨hf.mapsTo p.property, hmem p p.property⟩, fun i hi ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := hf.surjOn hi
  exact ⟨⟨p, hp⟩, rfl⟩

/-- A transversal is witnessed by a bijection `α → ι` that agrees with a given `g` off `P`. -/
theorem IsTransversal.exists_bijOn (h : P.IsTransversal A I) (g : α → ι) :
    ∃ f : α → ι, BijOn f P I ∧ ∀ p ∈ P, p ∈ A (f p) := by
  classical
  obtain ⟨f, hinj, hmem, hsurj⟩ := h
  have hF : ∀ p (hp : p ∈ P), (fun x ↦ if hx : x ∈ P then f ⟨x, hx⟩ else g x) p = f ⟨p, hp⟩ :=
    fun p hp ↦ by simp only [hp, ↓reduceDIte]
  refine ⟨fun x ↦ if hx : x ∈ P then f ⟨x, hx⟩ else g x,
    ⟨fun p hp ↦ by rw [hF p hp]; exact (hmem _).1, fun p hp q hq hpq ↦ ?_, fun i hi ↦ ?_⟩,
    fun p hp ↦ by rw [hF p hp]; exact (hmem ⟨p, hp⟩).2⟩
  · rw [hF p hp, hF q hq] at hpq
    exact congrArg Subtype.val (hinj hpq)
  · obtain ⟨p, rfl⟩ := hsurj i hi
    exact ⟨p, p.property, hF p p.property⟩

/-- **Hall's theorem** for partial transversals: `P` is a partial transversal of `(A i)_{i ∈ I}`
if and only if every `X ⊆ P` meets at least `X.ncard` of the sets `A i`, `i ∈ I`. -/
theorem isPartialTransversal_iff_forall_ncard_le [Finite ι] :
    P.IsPartialTransversal A I ↔ ∀ X ⊆ P, X.ncard ≤ {i ∈ I | ∃ x ∈ X, x ∈ A i}.ncard := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨f, hinj, hmem⟩ X hXP
    exact Nat.card_le_card_of_injective
      (fun x : X ↦ (⟨f ⟨x, hXP x.property⟩, (hmem _).1, x, x.property, (hmem _).2⟩ :
        {i ∈ I | ∃ x ∈ X, x ∈ A i}))
      fun x y hxy ↦ Subtype.ext (congrArg Subtype.val (hinj (congrArg Subtype.val hxy)) :)
  · intro hall
    let t : P → Finset ι := fun p ↦ Finset.univ.filter fun i ↦ i ∈ I ∧ (p : α) ∈ A i
    have ht : ∀ p i, i ∈ t p ↔ i ∈ I ∧ (p : α) ∈ A i := fun p i ↦ by simp [t]
    obtain ⟨f, hinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp
      fun s ↦ by
        have h := hall (Subtype.val '' (s : Set P)) (by simp)
        rw [ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset] at h
        refine h.trans (le_of_eq ?_)
        rw [← ncard_coe_finset]
        congr 1
        ext i
        simp only [mem_sep_iff, Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, ht, mem_image]
        constructor
        · rintro ⟨hi, x, ⟨p, hp, rfl⟩, hxi⟩
          exact ⟨p, hp, hi, hxi⟩
        · rintro ⟨p, hp, hi, hxi⟩
          exact ⟨hi, p, ⟨p, hp, rfl⟩, hxi⟩
    exact ⟨f, hinj, fun p ↦ (ht p (f p)).mp (hft p)⟩

end Set

/-! ### Matroids from submodular functions -/

/-- The augmentation property for `IndepMatroid.ofSubmodular`.

If no `y ∈ Y \ X` can be added to `X`, each such `y` lies in a set `Z y ⊆ insert y X` with
`f (Z y) < (Z y).ncard`. The deficiency `Z.ncard - f Z` is supermodular, so the union of the
`Z y` has deficiency at least `(Y \ X).ncard`, while `Y` bounds it by `(X \ Y).ncard`. -/
theorem Set.exists_insert_forall_ncard_le_of_submodular {f : Set α → ℕ} (hmono : Monotone f)
    (hsub : ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) {X Y : Set α} (hYfin : Y.Finite)
    (hX : ∀ X' ⊆ X, X'.ncard ≤ f X') (hY : ∀ Y' ⊆ Y, Y'.ncard ≤ f Y')
    (hXY : X.ncard < Y.ncard) (hXfin : X.Finite) :
    ∃ y ∈ Y, y ∉ X ∧ ∀ Z ⊆ insert y X, Z.ncard ≤ f Z := by
  classical
  by_contra! hcon
  have hfin : ∀ Z ⊆ X ∪ Y, Z.Finite := fun Z hZ ↦ (hXfin.union hYfin).subset hZ
  /- the deficiency `δ Z = |Z| - f Z` -/
  let δ : Set α → ℤ := fun Z ↦ (Z.ncard : ℤ) - f Z
  have hδX : ∀ Z ⊆ X, δ Z ≤ 0 := fun Z hZ ↦ by simp only [δ]; have := hX Z hZ; omega
  have hδY : ∀ Z ⊆ Y, δ Z ≤ 0 := fun Z hZ ↦ by simp only [δ]; have := hY Z hZ; omega
  have hsuper : ∀ A ⊆ X ∪ Y, ∀ B ⊆ X ∪ Y, δ A + δ B ≤ δ (A ∪ B) + δ (A ∩ B) :=
    fun A hA B hB ↦ by
      simp only [δ]
      have h1 := ncard_union_add_ncard_inter A B (hfin A hA) (hfin B hB)
      have h2 := hsub A B
      omega
  choose Z hZsub hZlt using hcon
  let U : Finset α → Set α :=
    fun F ↦ ⋃ y ∈ F, if hy : y ∈ Y ∧ y ∉ X then Z y hy.1 hy.2 else ∅
  have hUins : ∀ y F (hy : y ∈ Y ∧ y ∉ X), U (insert y F) = Z y hy.1 hy.2 ∪ U F :=
    fun y F hy ↦ by simp only [U, Finset.mem_insert, iUnion_iUnion_eq_or_left, hy, and_self,
      not_false_eq_true, ↓reduceDIte]
  have hU : ∀ F : Finset α, F.Nonempty → (F : Set α) ⊆ Y \ X →
      U F ⊆ X ∪ F ∧ (F.card : ℤ) ≤ δ (U F) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert y F hyF ih =>
      intro _ hFsub
      have hy : y ∈ Y ∧ y ∉ X := hFsub (Finset.mem_insert_self y F)
      have hZy := hZsub y hy.1 hy.2
      have hZyδ : (1 : ℤ) ≤ δ (Z y hy.1 hy.2) := by
        simp only [δ]; have := hZlt y hy.1 hy.2; omega
      have hsub' : ∀ G : Finset α, U G ⊆ X ∪ G → Z y hy.1 hy.2 ∪ U G ⊆ X ∪ ↑(insert y G) := by
        intro G hG v hv
        rw [Finset.coe_insert]
        rcases hv with hv | hv
        · rcases hZy hv with rfl | hvX
          · exact Or.inr (mem_insert _ _)
          · exact Or.inl hvX
        · rcases hG hv with hvX | hvG
          · exact Or.inl hvX
          · exact Or.inr (mem_insert_of_mem _ hvG)
      rcases F.eq_empty_or_nonempty with rfl | hF
      · have hU0 : U ∅ = ∅ := by simp [U]
        refine ⟨hUins y ∅ hy ▸ hsub' ∅ (by simp [hU0]), ?_⟩
        rw [hUins y ∅ hy, hU0, union_empty]
        simpa using hZyδ
      obtain ⟨ihsub, ihδ⟩ := ih hF fun x hx ↦ hFsub (Finset.mem_insert_of_mem hx)
      have hUF : U F ⊆ X ∪ Y := ihsub.trans
        (union_subset subset_union_left fun x hx ↦ Or.inr (hFsub (by simp [hx])).1)
      have hZXY : Z y hy.1 hy.2 ⊆ X ∪ Y :=
        hZy.trans (insert_subset (Or.inr hy.1) subset_union_left)
      refine ⟨hUins y F hy ▸ hsub' F ihsub, ?_⟩
      · /- the overlap lies in `X`, so it has deficiency `≤ 0` -/
        have hint : Z y hy.1 hy.2 ∩ U F ⊆ X := by
          rintro v ⟨hv1, hv2⟩
          rcases hZy hv1 with rfl | hvX
          · rcases ihsub hv2 with hvX | hvF
            · exact hvX
            · exact absurd hvF hyF
          · exact hvX
        have h1 := hsuper _ hZXY _ hUF
        have h2 := hδX _ hint
        rw [hUins y F hy, Finset.card_insert_of_notMem hyF]
        push_cast
        omega
  have hYX : (Y \ X).Nonempty := by
    by_contra! h
    rw [sdiff_eq_empty] at h
    exact (ncard_le_ncard h hXfin).not_gt hXY
  obtain ⟨hUsub, hUδ⟩ := hU (hYfin.sdiff).toFinset (by simpa using hYX) (by simp)
  set V := U (hYfin.sdiff).toFinset
  rw [← ncard_coe_finset, Finite.coe_toFinset] at hUδ
  have hVXY : V ⊆ X ∪ Y := hUsub.trans (union_subset_union_right _ (by simp))
  /- but `δ V ≤ δ (V ∩ Y) + |V \ Y| ≤ |X \ Y|` -/
  have hVY : (V \ Y).ncard ≤ (X \ Y).ncard := by
    refine ncard_le_ncard (fun v ⟨hv, hvY⟩ ↦ ⟨?_, hvY⟩) hXfin.sdiff
    rcases hUsub hv with hvX | hvF
    · exact hvX
    · exact absurd (by simpa using hvF : v ∈ Y \ X).1 hvY
  have hsplit : ∀ s t : Set α, s.Finite → s.ncard = (s ∩ t).ncard + (s \ t).ncard :=
    fun s t hs ↦ by rw [← ncard_union_eq disjoint_sdiff_inter.symm (hs.subset inter_subset_left)
      hs.sdiff, inter_union_sdiff]
  have hδV : δ V ≤ δ (V ∩ Y) + (V \ Y).ncard := by
    simp only [δ]
    have h1 := hsplit V Y (hfin V hVXY)
    have h2 := hmono (inter_subset_left : V ∩ Y ⊆ V)
    omega
  have h1 := hδY (V ∩ Y) inter_subset_right
  have h2 := hsplit X Y hXfin
  have h3 := hsplit Y X hYfin
  rw [inter_comm] at h3
  omega

namespace IndepMatroid

/-- The matroid on a finite type whose independent sets are the sets `X` with `Y.ncard ≤ f Y`
for all `Y ⊆ X`, where `f : Set α → ℕ` is monotone and submodular. -/
def ofSubmodular [Finite α] (f : Set α → ℕ) (hmono : Monotone f)
    (hsub : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y) : IndepMatroid α :=
  IndepMatroid.ofFinite finite_univ (fun X ↦ ∀ Y ⊆ X, Y.ncard ≤ f Y)
    (fun Y hY ↦ by simp [subset_empty_iff.mp hY])
    (fun _ _ hJ hIJ Y hY ↦ hJ Y (hY.trans hIJ))
    (fun _ _ hI hJ h ↦
      exists_insert_forall_ncard_le_of_submodular hmono hsub (toFinite _) hI hJ h (toFinite _))
    (fun _ _ ↦ subset_univ _)

@[simp]
theorem ofSubmodular_E [Finite α] (f : Set α → ℕ) hmono hsub :
    (ofSubmodular f hmono hsub).E = univ := rfl

@[simp]
theorem ofSubmodular_indep_iff [Finite α] (f : Set α → ℕ) hmono hsub {X : Set α} :
    (ofSubmodular f hmono hsub).Indep X ↔ ∀ Y ⊆ X, Y.ncard ≤ f Y := Iff.rfl

end IndepMatroid

/-! ### Transversal matroids -/

namespace Matroid

variable [Finite α] [Finite ι]

/-- The _transversal matroid_ of the family `(A i)_{i ∈ I}`: its independent sets are the
partial transversals of the family (see `Matroid.transversal_indep_iff`). -/
noncomputable def transversal (A : ι → Set α) (I : Set ι) : Matroid α :=
  (IndepMatroid.ofSubmodular (fun X ↦ {i ∈ I | ∃ x ∈ X, x ∈ A i}.ncard)
    (fun _ _ hXY ↦ ncard_le_ncard fun _ ⟨hi, x, hx, hxi⟩ ↦ ⟨hi, x, hXY hx, hxi⟩)
    (fun X Y ↦ by
      have hU : {i ∈ I | ∃ x ∈ X ∪ Y, x ∈ A i} =
          {i ∈ I | ∃ x ∈ X, x ∈ A i} ∪ {i ∈ I | ∃ x ∈ Y, x ∈ A i} := by
        ext i
        simp only [mem_sep_iff, mem_union]
        constructor
        · rintro ⟨hi, x, hx | hx, hxi⟩
          · exact Or.inl ⟨hi, x, hx, hxi⟩
          · exact Or.inr ⟨hi, x, hx, hxi⟩
        · rintro (⟨hi, x, hx, hxi⟩ | ⟨hi, x, hx, hxi⟩)
          · exact ⟨hi, x, Or.inl hx, hxi⟩
          · exact ⟨hi, x, Or.inr hx, hxi⟩
      have hI : {i ∈ I | ∃ x ∈ X ∩ Y, x ∈ A i} ⊆
          {i ∈ I | ∃ x ∈ X, x ∈ A i} ∩ {i ∈ I | ∃ x ∈ Y, x ∈ A i} :=
        fun i ⟨hi, x, ⟨hxX, hxY⟩, hxi⟩ ↦ ⟨⟨hi, x, hxX, hxi⟩, ⟨hi, x, hxY, hxi⟩⟩
      have h1 := ncard_union_add_ncard_inter {i ∈ I | ∃ x ∈ X, x ∈ A i}
        {i ∈ I | ∃ x ∈ Y, x ∈ A i}
      have h2 := ncard_le_ncard hI
      rw [hU]
      omega)).matroid

variable {A : ι → Set α} {I : Set ι} {B P T : Set α}

@[simp]
theorem transversal_ground (A : ι → Set α) (I : Set ι) : (transversal A I).E = univ := rfl

@[simp]
theorem transversal_indep_iff : (transversal A I).Indep P ↔ P.IsPartialTransversal A I := by
  rw [isPartialTransversal_iff_forall_ncard_le]
  rfl

end Matroid

theorem Set.IsTransversal.isBase [Finite α] [Finite ι] {A : ι → Set α} {I : Set ι} {P : Set α}
    (h : P.IsTransversal A I) : (Matroid.transversal A I).IsBase P := by
  refine (Matroid.transversal_indep_iff.mpr h.isPartialTransversal).isBase_of_maximal
    fun Q hQ hPQ ↦ eq_of_subset_of_ncard_le hPQ ?_
  rw [h.ncard_eq]
  exact (Matroid.transversal_indep_iff.mp hQ).ncard_le

/-- If the family `(A i)_{i ∈ I}` has a transversal, then every base of its transversal matroid
is a transversal. -/
theorem Matroid.IsBase.isTransversal [Finite α] [Finite ι] {A : ι → Set α} {I : Set ι}
    {B T : Set α} (hB : (Matroid.transversal A I).IsBase B) (hT : T.IsTransversal A I) :
    B.IsTransversal A I := by
  obtain ⟨f, hinj, hmem⟩ := Matroid.transversal_indep_iff.mp hB.indep
  have hcard : B.ncard = I.ncard := by
    rw [hB.ncard_eq_ncard_of_isBase hT.isBase, hT.ncard_eq]
  have hinj' : Injective (fun p ↦ (⟨f p, (hmem p).1⟩ : I)) :=
    fun p q hpq ↦ hinj (congrArg Subtype.val hpq :)
  have hbij := hinj'.bijective_of_nat_card_le hcard.symm.le
  refine ⟨f, hinj, hmem, fun i hi ↦ ?_⟩
  obtain ⟨p, hp⟩ := hbij.2 ⟨i, hi⟩
  exact ⟨p, congrArg Subtype.val hp⟩
