/-
Copyright (c) 2026 Dexin Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dexin Zhang
-/
module

public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Δ-systems

A family of sets forms a Δ-system if they share the same pairwise intersection. This file proves the
Δ-system lemma, which says for any regular cardinal `θ` and infinite cardinal `κ < θ`, if
`∀ c < θ, c ^< κ < θ`, any `θ`-sized family of sets whose cardinalities are less than `κ` must
contain a `θ`-sized Δ-system (this condition is called Δ-system property for `θ` and `κ`, noted as
`Δ(θ, k)`). As a special case, `Δ(ℵ₁, ℵ₀)` ensures any uncountable family of finite sets must
contain an uncountable Δ-system.

## Main statements

* `Cardinal.IsRegular.delta_system_property_of_powerlt_lt`: Δ-system lemma for any regular cardinal
  `θ` and infinite cardinal `κ < θ`.
* `Cardinal.IsRegular.exists_pairwise_inter_eq_finset` and
  `Uncountable.exists_pairwise_inter_eq_finset`: Δ-system lemma specialized for families
  of finite sets.

## TODO

* Prove that `Δ(θ, κ)` is equivalent to `∀ c < θ, c ^< κ < θ` for any regular `θ` and infinite
  `κ < θ`. (See <https://mathoverflow.net/questions/130879>.)
* Prove that `Δ(θ, κ)` does not hold for singluar `θ`.

## References

* [Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs.*][kunen1980set]
* [Kenneth Kunen, *Set Theory.*][kunen2011set]
-/

@[expose] public section

universe u v w

open Order Cardinal Ordinal Set

section

variable {ι α : Type*} {f : ι → Set α} {s s' : Set ι} {t : Set α}

private lemma eq_iInter_of_pairwise_inter_eq (h : s.Pairwise (f · ∩ f · = t))
    (hs : s.Nontrivial) : t = ⋂ i ∈ s, f i := by
  apply subset_antisymm
  · refine Set.subset_iInter₂ fun i hi => ?_
    rcases hs.exists_ne i with ⟨j, hj, hij⟩
    grind [h hj hi hij]
  · rcases hs with ⟨i, hi, j, hj, hij⟩
    grind [Set.mem_iInter, h hi hj hij]

private lemma subset_of_pairwise_inter_eq (h : s.Pairwise (f · ∩ f · = t))
    (hs : s.Nontrivial) : ∃ i ∈ s, t ⊆ f i := by
  rcases hs with ⟨i, hi, j, hj, hij⟩
  rw [← h hi hj hij]
  exact ⟨i, hi, inter_subset_left⟩

end

variable {θ κ μ : Cardinal.{u}}

namespace Cardinal

/-- For cardinals `θ` and `κ`, the Δ-system property says any `θ`-sized family of sets whose
cardinalities are less than `κ` must contain a `θ`-sized Δ-system. Also noted as `Δ(θ, κ)`. -/
def DeltaSystemProperty (θ κ : Cardinal.{u}) :=
  ∀ ι α (f : ι → Set α), #ι = θ → (∀ i, #(f i) < κ) →
    ∃ (s : Set ι) (t : Set α), #s = θ ∧ s.Pairwise (f · ∩ f · = t)

@[gcongr]
theorem DeltaSystemProperty.mono (h : κ ≤ μ) (hμ : DeltaSystemProperty θ μ) :
    DeltaSystemProperty θ κ :=
  fun ι α f hι hf => hμ ι α f hι fun i => (hf i).trans_le h

/-- An alternative formalization of Δ-system property, with weaker assumption and generalized
universes. -/
theorem DeltaSystemProperty.exists_pairwise_eq (h : DeltaSystemProperty θ κ) {ι : Type v}
    {α : Type w} {f : ι → Set α} (hι : lift.{v} θ ≤ lift.{u} #ι)
    (hf : ∀ i, lift.{u} #(f i) < lift.{w} κ) :
    ∃ (s : Set ι) (t : Set α), lift.{u} #s = lift.{v} θ ∧ s.Pairwise (f · ∩ f · = t) := by
  rw [lift_le_lift_mk_iff_exists_set] at hι
  rcases hι with ⟨s, hs⟩
  have : Small.{u} s := by rw [small_iff_exists_lift_mk_le]; use θ, hs.le
  have : Small.{u} (⋃ i ∈ s, f i) := by
    rw [small_iff_exists_lift_mk_le]
    exists θ * κ
    rw [← lift_le.{v}, lift_lift, lift_lift, ← lift_lift.{v, u, w} #_]
    apply (lift_le.2 (mk_biUnion_le_lift _ _)).trans
    simp only [lift_mul, lift_lift, lift_iSup bddAbove_of_small]
    gcongr
    · rw [← lift_inj.{_, w}] at hs
      simpa using hs.le
    · refine ciSup_le' fun i => ?_
      specialize hf i
      rw [← lift_lt.{_, v}] at hf
      simpa using hf.le
  let g : s → Set (⋃ i ∈ s, f i) := fun i =>
    Set.range (Set.embeddingOfSubset (f i) _ (subset_biUnion_of_mem i.property))
  rcases h (Shrink s) (Shrink (⋃ i ∈ s, f i))
    (fun i => equivShrink _ '' g ((equivShrink _).symm i))
    (by rw [← lift_inj.{_, v}, lift_mk_shrink', hs])
    (fun i => by
      simp only [g]
      rw [← lift_lt.{_, w}, mk_image_eq_lift _ _ (Equiv.injective _),
        mk_range_eq _ (Function.Embedding.injective _)]
      apply hf) with ⟨s', t, hs', ht⟩
  refine ⟨Subtype.val '' ((equivShrink s).symm '' s'),
    Subtype.val '' ((equivShrink (⋃ i ∈ s, f i)).symm '' t), ?_, ?_⟩
  · rw [mk_image_eq Subtype.val_injective, mk_image_eq_lift _ _ (Equiv.injective _), hs']
  · refine .image (.image (ht.imp fun i j h => ?_))
    simp only [← h, image_inter (Equiv.injective _), Equiv.symm_image_image,
      image_inter Subtype.val_injective, Function.onFun_apply, g]
    simp_rw [← Set.range_comp]
    congr 1 <;> exact Subtype.range_coe.symm

namespace IsRegular

private lemma deltaSystemProperty_aux (hκμ : κ ≤ μ) (hμθ : μ < θ) (hμ : μ.IsRegular)
    (hθ : θ.IsRegular) (hθ' : ∀ c < θ, c ^< κ < θ) {f : Iio θ.ord → Set (Iio θ.ord)}
    (hf : ∀ i, #(f i) < Cardinal.lift.{u + 1} κ) :
    ∃ (s : Set (Iio θ.ord)) (t : Set (Iio θ.ord)),
      #s = Cardinal.lift.{u + 1} θ ∧ s.Pairwise (f · ∩ f · = t) := by
  let : Inhabited (Set.Iio θ.ord) := ⟨0, by simp [hθ.pos]⟩
  have : NoMaxOrder (Iio θ.ord) := noMaxOrder_Iio_ord hθ.aleph0_le
  have hθ'' : ℵ₀ < Order.cof (Iio θ.ord) := by
    simpa [← lift_ord, ← lift_cof, hθ.cof_ord] using hμ.aleph0_le.trans_lt hμθ
  have := Cardinal.IsRegular.isRegularCardinalOrder_Iio hθ
  rcases exists_isStationary_preimage_singleton (f := fun i => sSup (Set.Iio i ∩ f i))
    (ne_of_gt (by assumption)) (hθ.isStationary_setOfPred_cof_eq hμ hμθ)
    (by
      intro i hi
      simp only [mem_ofPred] at hi
      rw [← Subtype.coe_lt_coe, Set.OrdConnected.coe_sSup_of_bot_mem _ (by simp [hθ.pos])
        (bddAbove_Iio.mono inter_subset_left)]
      apply Ordinal.sSup_lt_of_lt_cof
      · grw [mk_image_eq Subtype.val_injective, mk_le_mk_of_subset inter_subset_right]
        apply (hf i).trans_le
        simpa [← lift_cof, hi]
      · simp +contextual [← Subtype.coe_lt_coe]) with ⟨ξ, hξ⟩
  rcases exists_gt ξ with ⟨ν, hν⟩
  rcases exists_isStationary_preimage_singleton_of_cardinalMk_range_lt_cof
    (f := fun i => f i ∩ Iio ν) hθ''.ne'
    (isStationary_inter_of_isClub hθ''.ne' hξ (isClub_almost_fixed_points (f := sSup ∘ f) hθ''.ne'))
    (by
      grw [mk_range_le_powerlt (Cardinal.lift.{u + 1} κ) (Iio ν)]
      · rw [mk_Iio_ord, ← lift_aleph0.{u + 1, u}]
        simp only [← lift_max, ← lift_powerlt, Ordinal.cof_Iio, ← lift_cof, lift_lt]
        rw [hθ.cof_ord]
        refine hθ' _ (max_lt ?_ (hμ.aleph0_le.trans_lt hμθ))
        rw [← lt_ord]
        exact ν.property
      · grind
      · exact fun i => (mk_le_mk_of_subset inter_subset_left).trans_lt (hf _)) with ⟨w, hw⟩
  refine ⟨_, w, hθ.card_eq_of_isStationary hw, ?_⟩
  intro i hi j hj hij
  wlog hij' : i < j generalizing i j
  · rw [inter_comm]
    exact this hj hi hij.symm (lt_of_le_of_ne (le_of_not_gt hij') hij.symm)
  simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists, mem_inter_iff,
    mem_ofPred_eq, exists_and_left, exists_prop, exists_eq_right_right] at hi hj
  rcases hi with ⟨hi, -⟩
  rcases hj with ⟨hj, ⟨⟨-, hj'⟩, hj''⟩⟩
  nth_rw 1 [← inter_self w, ← hi, ← hj, ← inter_inter_distrib_right,
    inter_eq_self_of_subset_left (t := Iio ν)]
  intro x hx
  simp only [mem_inter_iff, mem_Iio] at hx ⊢
  apply hν.trans_le'
  rw [← hj']
  apply le_csSup (bddAbove_Iio.mono inter_subset_left)
  simp only [mem_inter_iff, mem_Iio, hx.2, and_true]
  apply (hj'' _ hij').trans_le'
  refine le_csSup (bddAbove_Iio_of_lt_cof ?_) hx.1
  grw [hf]
  simpa [hθ.cof_ord] using hκμ.trans hμθ.le

/-- **Δ-system lemma**: `Δ(θ, κ)` holds for any regular cardinal `θ` and infinite cardinal `κ < θ`
such that `∀ c < θ, c ^< κ < θ`. -/
theorem deltaSystemProperty_of_powerlt_lt (hκθ : κ < θ) (hκ : ℵ₀ ≤ κ) (hθ : θ.IsRegular)
    (hθ' : ∀ c < θ, c ^< κ < θ) : DeltaSystemProperty θ κ := by
  intro ι α f hι hf
  have : ∃ μ ≥ κ, μ < θ ∧ μ.IsRegular := by
    rcases lt_or_eq_of_le (cof_ord_le κ) with hκ' | hκ'
    · refine ⟨Order.succ κ, Order.le_succ _, ?_, isRegular_succ hκ⟩
      apply (hθ' _ hκθ).trans_le'
      rw [Order.succ_le_iff]
      apply (lt_power_cof_ord hκ).trans_le
      exact power_le_powerlt _ hκ'
    · exact ⟨κ, le_rfl, hκθ, hκ, hκ'.ge⟩
  rcases this with ⟨μ, hμ, hμ', hμ''⟩
  have : Nonempty ι := by simp [← mk_ne_zero_iff, hι, ← pos_iff_ne_zero, hθ.pos]
  have : #(⋃ i, f i) ≤ θ := by
    refine mk_iUnion_le_sum_mk.trans <| (sum_le_mk_mul_iSup _).trans <|
      (mul_le_mul_right (ciSup_mono bddAbove_of_small fun i => (hf i).le) _).trans ?_
    rw [ciSup_const, mul_eq_left (hκ.trans hκθ.le |>.trans hι.ge) (hκθ.le.trans hι.ge)
      (aleph0_pos.trans_le hκ).ne', hι]
  rw [← card_ord θ, ← Cardinal.lift_le, ← cardinalMk_Iio, ← Cardinal.lift_id #(Iio θ.ord),
    Cardinal.lift_mk_le.{u + 1}] at this
  rcases this with ⟨g⟩
  rw [← Cardinal.lift_inj.{u, u + 1}, ← card_ord θ, ← cardinalMk_Iio,
    ← Cardinal.lift_id #(Iio θ.ord), Cardinal.lift_mk_eq.{u, u + 1, u + 1}] at hι
  rcases hι with ⟨e⟩
  rcases deltaSystemProperty_aux
    (f := fun i => Set.range ((Set.embeddingOfSubset _ _ (Set.subset_iUnion f (e.symm i))).trans g))
    hμ hμ' hμ'' hθ hθ' (fun _ => by
      rw [← Cardinal.lift_id'.{u, u + 1} #_,
        mk_range_eq_of_injective (Function.Embedding.injective _), Cardinal.lift_lt]
      apply hf) with ⟨s, t, hs, ht⟩
  refine ⟨e.symm '' s, Subtype.val '' (g ⁻¹' t), ?_, ?_⟩
  · rw [← Cardinal.lift_inj, mk_image_eq_of_injOn_lift _ _ e.symm.injective.injOn]
    simp [hs]
  · refine .image (ht.imp fun i j h => ?_)
    simp only [← h, preimage_inter, image_inter Subtype.val_injective, Function.onFun_apply]
    congr <;> ext i
      <;> simp only [Function.Embedding.coe_trans, mem_image, mem_preimage, mem_range,
        Function.comp_apply, EmbeddingLike.apply_eq_iff_eq, Subtype.exists, mem_iUnion,
        exists_and_right, exists_eq_right]
      <;> simp_rw [← Subtype.coe_inj]
      <;> grind [embeddingOfSubset_apply_coe]

/-- `Δ(θ, ℵ₀)` holds for any uncountable regular cardinal `θ`. -/
theorem deltaSystemProperty_aleph0 (hθ : θ.IsRegular) (hθ' : θ ≠ ℵ₀) :
    DeltaSystemProperty θ ℵ₀ := by
  replace hθ' := hθ.aleph0_le.lt_of_ne' hθ'
  apply deltaSystemProperty_of_powerlt_lt hθ' le_rfl hθ
  intro c hc
  apply (powerlt_aleph0_le _).trans_lt
  simp [hc, hθ']

/-- **Δ-system lemma** for `Δ(θ, ℵ₀)`: for any uncountable regular cardinal `θ`, any `θ`-sized
family of finite sets must contain a `θ`-sized Δ-system. -/
theorem exists_pairwise_inter_eq_finset (hθ : θ.IsRegular) (hθ' : θ ≠ ℵ₀) {ι : Type u} {α : Type v}
    [DecidableEq α] (f : ι → Finset α) (hι : θ ≤ #ι) :
    ∃ (s : Set ι) (t : Finset α), #s = θ ∧ s.Pairwise (f · ∩ f · = t) := by
  rcases (deltaSystemProperty_aleph0 hθ hθ').exists_pairwise_eq (f := fun i : ι => (f i : Set α))
    (by simpa) (by simp) with ⟨s, t, hs, h⟩
  simp only [lift_id] at hs
  have hs' : s.Nontrivial := by
    simpa [← nontrivial_coe_sort, ← one_lt_iff_nontrivial, hs] using hθ.nat_lt 1
  have ht : t.Finite := by
    rcases subset_of_pairwise_inter_eq h hs' with ⟨i, hi, ht⟩
    exact (f i).finite_toSet.subset ht
  refine ⟨s, ht.toFinset, hs, ?_⟩
  simpa [← Finset.coe_inj, Finset.coe_inter]

end IsRegular

end Cardinal

open Cardinal

/-- **Δ-system lemma** for `Δ(ℵ₁, ℵ₀)`: any uncountable family of finite sets must contain an
uncountable Δ-system. -/
theorem Uncountable.exists_pairwise_inter_eq_finset {ι : Type u} {α : Type v}
    [Uncountable ι] [DecidableEq α] (f : ι → Finset α) :
    ∃ (s : Set ι) (t : Finset α), Uncountable s ∧ s.Pairwise (f · ∩ f · = t) := by
  rcases isRegular_aleph_one.exists_pairwise_inter_eq_finset aleph0_lt_aleph_one.ne' f (by simp)
    with ⟨s, t, hs, ht⟩
  refine ⟨s, t, ?_, ht⟩
  simp [← aleph0_lt_mk_iff, hs]
