/-
Copyright (c) 2022 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Seung-Hyeon Hyeon
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Qify

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Commuting Probability

This file introduces the commuting probability of finite groups.

## Main definitions

* `commProb`: The commuting probability of a finite type with a multiplication operation.

## Main statements

* `Subgroup.commProb_le_commProb_quotient`: The commuting probability does not decrease when
  passing to a quotient.
* `commProb_le_index_center`: An upper bound on the commuting probability in terms of the index
  of the center.
* `isMulCommutative_of_five_eighths_lt_commProb`: A finite group with commuting probability
  greater than `5 / 8` is commutative.
* `isNilpotent_of_one_half_lt_commProb`: A finite group with commuting probability greater than
  `1 / 2` is nilpotent.

## TODO

* Neumann's theorem.
-/

@[expose] public section

assert_not_exists Ideal TwoSidedIdeal

noncomputable section

open Fintype Group Subgroup

variable (M : Type*) [Mul M]

/-- The commuting probability of a finite type with a multiplication operation. -/
def commProb : ℚ :=
  Nat.card { p : M × M // Commute p.1 p.2 } / (Nat.card M : ℚ) ^ 2

theorem commProb_def :
    commProb M = Nat.card { p : M × M // Commute p.1 p.2 } / (Nat.card M : ℚ) ^ 2 :=
  rfl

theorem commProb_prod (M' : Type*) [Mul M'] : commProb (M × M') = commProb M * commProb M' := by
  simp_rw [commProb_def, div_mul_div_comm, Nat.card_prod, Nat.cast_mul, mul_pow, ← Nat.cast_mul,
    ← Nat.card_prod, Commute, SemiconjBy, Prod.ext_iff]
  congr 2
  exact Nat.card_congr ⟨fun x => ⟨⟨⟨x.val.1.1, x.val.2.1⟩, x.property.1⟩,
      ⟨⟨x.val.1.2, x.val.2.2⟩, x.property.2⟩⟩,
    fun x => ⟨⟨⟨x.1.val.1, x.2.val.1⟩, ⟨x.1.val.2, x.2.val.2⟩⟩, ⟨x.1.property, x.2.property⟩⟩,
    fun x => rfl, fun x => rfl⟩

theorem commProb_pi {α : Type*} (i : α → Type*) [Fintype α] [∀ a, Mul (i a)] :
    commProb (∀ a, i a) = ∏ a, commProb (i a) := by
  simp_rw [commProb_def, Finset.prod_div_distrib, Finset.prod_pow, ← Nat.cast_prod,
    ← Nat.card_pi, Commute, SemiconjBy, funext_iff]
  congr 2
  exact Nat.card_congr ⟨fun x a => ⟨⟨x.val.1 a, x.val.2 a⟩, x.property a⟩,
    fun x => ⟨⟨fun a => (x a).val.1, fun a => (x a).val.2⟩, fun a => (x a).property⟩,
    fun x => rfl, fun x => rfl⟩

theorem commProb_function {α β : Type*} [Fintype α] [Mul β] :
    commProb (α → β) = (commProb β) ^ Fintype.card α := by
  rw [commProb_pi, Finset.prod_const, Finset.card_univ]

@[simp]
theorem commProb_eq_zero_of_infinite [Infinite M] : commProb M = 0 :=
  div_eq_zero_iff.2 (Or.inl (Nat.cast_eq_zero.2 Nat.card_eq_zero_of_infinite))

variable [Finite M]

theorem commProb_pos [h : Nonempty M] : 0 < commProb M :=
  h.elim fun x ↦
    div_pos (Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ⟨⟨(x, x), rfl⟩⟩))
      (pow_pos (Nat.cast_pos.mpr Finite.card_pos) 2)

theorem commProb_le_one : commProb M ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (sq_nonneg (Nat.card M : ℚ))
  norm_cast
  rw [sq, ← Nat.card_prod]
  apply Finite.card_subtype_le

variable {M}

theorem commProb_eq_one_iff [h : Nonempty M] : commProb M = 1 ↔ IsMulCommutative M := by
  classical
  have := Fintype.ofFinite M
  rw [commProb, ← Set.coe_ofPred, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [div_eq_one_iff_eq, ← Nat.cast_pow, Nat.cast_inj, sq, ← card_prod,
    set_fintype_card_eq_univ_iff, Set.eq_univ_iff_forall]
  · exact ⟨fun h ↦ ⟨⟨fun x y ↦ h (x, y)⟩⟩, fun h x ↦ mul_comm' ..⟩
  · exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr card_ne_zero)

theorem commProb_eq_one [Nonempty M] [IsMulCommutative M] : commProb M = 1 :=
  commProb_eq_one_iff.mpr ‹_›

variable (G : Type*) [Group G]

theorem commProb_def' : commProb G = Nat.card (ConjClasses G) / Nat.card G := by
  rw [commProb, card_comm_eq_card_conjClasses_mul_card, Nat.cast_mul, sq]
  by_cases h : (Nat.card G : ℚ) = 0
  · rw [h, zero_mul, div_zero, div_zero]
  · exact mul_div_mul_right _ _ h

theorem commProb_eq_sum_card_centralizer [Fintype G] :
    commProb G = (∑ g : G, Nat.card (centralizer {g})) / Nat.card G ^ 2 := by
  rw [commProb, ← Nat.card_sigma,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun g h : G ↦ Commute g h)]
  exact congr($(Nat.card_congr (Equiv.sigmaCongrRight fun _ ↦
    Equiv.subtypeEquivRight fun _ ↦
      mem_centralizer_singleton_iff.trans Commute.symm_iff).symm) / _)

variable {G}
variable [Finite G] (H : Subgroup G)

theorem Subgroup.commProb_subgroup_le : commProb H ≤ commProb G * (H.index : ℚ) ^ 2 := by
  /- After rewriting with `commProb_def`, we reduce to showing that `G` has at least as many
      commuting pairs as `H`. -/
  rw [commProb_def, commProb_def, div_le_iff₀, mul_assoc, ← mul_pow, ← Nat.cast_mul,
    mul_comm H.index, H.card_mul_index, div_mul_cancel₀, Nat.cast_le]
  · refine Nat.card_le_card_of_injective
      (fun p ↦ ⟨⟨p.val.1, p.val.2⟩, Subtype.ext_iff.mp p.property⟩) ?_
    exact fun p q h ↦ by simpa only [Subtype.ext_iff, Prod.ext_iff] using h
  · exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  · exact pow_pos (Nat.cast_pos.mpr Finite.card_pos) 2

/-- An upper bound of `commProb (G ⧸ H)`. -/
theorem Subgroup.commProb_quotient_le [H.Normal] : commProb (G ⧸ H) ≤ commProb G * Nat.card H := by
  /- After rewriting with `commProb_def'`, we reduce to showing that `G` has at least as many
      conjugacy classes as `G ⧸ H`. -/
  rw [commProb_def', commProb_def', div_le_iff₀, mul_assoc, ← Nat.cast_mul, ← Subgroup.index,
    H.card_mul_index, div_mul_cancel₀, Nat.cast_le]
  · apply Nat.card_le_card_of_surjective (f := ConjClasses.map (QuotientGroup.mk' H))
    exact ConjClasses.map_surjective Quotient.mk''_surjective
  · exact Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  · exact Nat.cast_pos.mpr Finite.card_pos

/-- A lower bound of `commProb (G ⧸ H)`: the commuting probability does not decrease when passing
to a quotient. -/
theorem Subgroup.commProb_le_commProb_quotient [H.Normal] :
    commProb G ≤ commProb (G ⧸ H) := by
  let f (x : G) : H := ⟨(x : G ⧸ H).out⁻¹ * x, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩
  have hf (x : G) : x = (x : G ⧸ H).out * f x := by simp [f]
  have key : Nat.card {p : G × G // Commute p.1 p.2} ≤
      Nat.card {p : (G ⧸ H) × (G ⧸ H) // Commute p.1 p.2} * (Nat.card H * Nat.card H) := by
    rw [← Nat.card_prod, ← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun p ↦ (⟨((p.val.1 : G ⧸ H), (p.val.2 : G ⧸ H)),
      p.property.map (QuotientGroup.mk' H)⟩, f p.val.1, f p.val.2)) fun p q hpq ↦ ?_
    simp only [Prod.mk.injEq, Subtype.ext_iff] at hpq
    ext
    · rw [hf p.val.1, hf q.val.1, hpq.1.1, hpq.2.1]
    · rw [hf p.val.2, hf q.val.2, hpq.1.2, hpq.2.2]
  have hq : (0 : ℚ) < Nat.card (G ⧸ H) := Nat.cast_pos.mpr Nat.card_pos
  have hN : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  rw [commProb_def, commProb_def, H.card_eq_card_quotient_mul_card_subgroup, Nat.cast_mul,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right (Nat.card (G ⧸ H) ^ 2) key).trans_eq (by ring)

variable (G)

theorem inv_card_commutator_le_commProb : (↑(Nat.card (commutator G)))⁻¹ ≤ commProb G :=
  (inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr Finite.card_pos)).mpr
    (commProb_eq_one.ge.trans (commutator G).commProb_quotient_le)

variable {G}

/-- An upper bound on `commProb G` in terms of the index of the center: writing `p` for the
smallest prime factor of `Nat.card G` and `i` for the index of the center,
`commProb G ≤ (1 + (p - 1) / i) / p`. -/
theorem commProb_le_index_center :
    commProb G ≤ (1 + ((Nat.card G).minFac - 1) / (center G).index) / (Nat.card G).minFac := by
  classical
  have := Fintype.ofFinite G
  set n := Nat.card G
  set p := n.minFac
  have hn : 0 < n := Nat.card_pos
  have hp : 0 < p := n.minFac_pos
  -- Central elements have centralizer `G`; the others have centralizer of index at least `p`.
  have hC (g : G) :
      p * Nat.card (centralizer {g}) ≤ n + if g ∈ center G then p * n - n else 0 := by
    split_ifs with hg
    · rw [centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hg), card_top]
      change p * n ≤ n + (p * n - n)
      have : n ≤ p * n := Nat.le_mul_of_pos_left n hp
      omega
    · have hi := Nat.minFac_le_of_dvd (one_lt_index_of_ne_top fun h ↦
        hg (centralizer_eq_top_iff_subset.mp h (Set.mem_singleton g))) (index_dvd_card _)
      refine (Nat.mul_le_mul_right _ hi).trans_eq ?_
      rw [mul_comm, card_mul_index, add_zero]
  have hsum : p * ∑ g : G, Nat.card (centralizer {g}) ≤
      n * n + Nat.card (center G) * (p * n - n) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun g _ ↦ hC g).trans_eq ?_
    simp [Finset.sum_add_distrib, Finset.sum_ite, n, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  qify [Nat.le_mul_of_pos_left n hp] at hsum
  have hZ : (Nat.card (center G) : ℚ) * (center G).index = n := by
    exact_mod_cast (center G).card_mul_index
  have hi : (0 : ℚ) < (center G).index := Nat.cast_pos.mpr (center G).index_pos
  have hn : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have : (1 + (p - 1) / (center G).index : ℚ) * n ^ 2 =
      n * n + Nat.card (center G) * (p * n - n) := by
    rw [← hZ]; field_simp
  rw [commProb_eq_sum_card_centralizer, Nat.cast_sum, div_le_div_iff₀ (by positivity)
    (Nat.cast_pos.mpr hp), this]
  linarith

/-- A finite group with commuting probability greater than `5 / 8` is commutative. -/
theorem isMulCommutative_of_five_eighths_lt_commProb (h : 5 / 8 < commProb G) :
    IsMulCommutative G := by
  classical
  have := Fintype.ofFinite G
  by_contra hG
  -- `G ⧸ center G` is not cyclic, so `center G` has index at least `4`.
  have hZ : 4 * Nat.card (center G) ≤ Nat.card G := by
    rw [← (center G).card_mul_index, mul_comm]
    refine Nat.mul_le_mul_left _ (not_lt.mp fun hi ↦ hG ?_)
    suffices IsCyclic (G ⧸ center G) from isMulCommutative_of_isCyclic_quotient_center_self G
    have := (center G).index_pos
    interval_cases hZ : (center G).index
    · exact isCyclic_of_card_dvd_prime (p := 2) (by rw [← index_eq_card, hZ]; exact one_dvd 2)
    · exact isCyclic_of_card_dvd_prime (p := 2) (by rw [← index_eq_card, hZ])
    · exact isCyclic_of_card_dvd_prime (p := 3) (by rw [← index_eq_card, hZ])
  -- Index of each centralizer is `= 1` for central elements, and `≥ 2` otherwise.
  have hC (g : G) :
      2 * Nat.card (centralizer {g}) ≤ Nat.card G + if g ∈ center G then Nat.card G else 0 := by
    split_ifs with hg
    · rw [centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hg), card_top]
      omega
    · rw [← (centralizer {g}).card_mul_index, mul_comm, add_zero]
      exact Nat.mul_le_mul_left _ (one_lt_index_of_ne_top fun h ↦
        hg (centralizer_eq_top_iff_subset.mp h (Set.mem_singleton g)))
  have hsum : 2 * ∑ g : G, Nat.card (centralizer {g}) ≤
      Nat.card G * Nat.card G + Nat.card G * Nat.card (center G) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun g _ ↦ hC g).trans_eq ?_
    simp [Finset.sum_add_distrib, Finset.sum_ite, Nat.card_eq_fintype_card, Fintype.card_subtype,
      mul_comm]
  have key : 8 * ∑ g : G, Nat.card (centralizer {g}) ≤ 5 * Nat.card G ^ 2 := by nlinarith
  rw [commProb_eq_sum_card_centralizer,
    lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr Finite.card_pos) 2)] at h
  have : ((8 * ∑ g : G, Nat.card (centralizer {g}) : ℕ) : ℚ) ≤ (5 * Nat.card G ^ 2 : ℕ) := by
    exact_mod_cast key
  push_cast at this h
  linarith

/-- A finite group is commutative if and only if its commuting probability is greater than
`5 / 8`. -/
theorem five_eighths_lt_commProb_iff : 5 / 8 < commProb G ↔ IsMulCommutative G :=
  ⟨isMulCommutative_of_five_eighths_lt_commProb, fun _ ↦ by rw [commProb_eq_one]; norm_num⟩

/-- A nontrivial finite group with trivial center has commuting probability at most `1 / 2`. -/
theorem commProb_le_one_half_of_center_eq_bot [Nontrivial G] (hZ : center G = ⊥) :
    commProb G ≤ 1 / 2 := by
  classical
  have := Fintype.ofFinite G
  have hn : 1 < Nat.card G := Finite.one_lt_card
  have hp : 2 ≤ (Nat.card G).minFac := (Nat.minFac_prime hn.ne').two_le
  -- Every nontrivial element has a centralizer of index at least `(Nat.card G).minFac`.
  have hC (g : G) : (Nat.card G).minFac * Nat.card (centralizer {g}) ≤
      Nat.card G + if g = 1 then (Nat.card G).minFac * Nat.card G - Nat.card G else 0 := by
    split_ifs with hg
    · rw [hg, centralizer_eq_top_iff_subset.mpr (by simp), card_top]
      omega
    · have : centralizer {g} ≠ ⊤ := fun h ↦
        hg (mem_bot.mp (hZ ▸ centralizer_eq_top_iff_subset.mp h (Set.mem_singleton g)))
      have hi := Nat.minFac_le_of_dvd (one_lt_index_of_ne_top this) (index_dvd_card _)
      refine (Nat.mul_le_mul_right _ hi).trans_eq ?_
      rw [mul_comm, card_mul_index, add_zero]
  have hsum : (Nat.card G).minFac * ∑ g : G, Nat.card (centralizer {g}) ≤
      Nat.card G * Nat.card G + ((Nat.card G).minFac * Nat.card G - Nat.card G) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun g _ ↦ hC g).trans_eq ?_
    simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card]
  -- The sum of the centralizer orders is `Nat.card G * Nat.card (ConjClasses G)`.
  have hS : ∑ g : G, Nat.card (centralizer {g}) = Nat.card G * Nat.card (ConjClasses G) := by
    have hG : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    have h := (commProb_def' G).symm.trans (commProb_eq_sum_card_centralizer G)
    rw [div_eq_div_iff hG.ne' (by positivity)] at h
    have h : Nat.card (ConjClasses G) * Nat.card G ^ 2 =
        (∑ g : G, Nat.card (centralizer {g})) * Nat.card G := by exact_mod_cast h
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [← h]; ring)
  rw [hS] at hsum
  set n := Nat.card G
  set k := Nat.card (ConjClasses G)
  set p := n.minFac
  have hk : p * k + 1 ≤ n + p := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n)
    have : n ≤ p * n := Nat.le_mul_of_pos_left n (by omega)
    have e1 : n * (p * k + 1) = p * (n * k) + n := by ring
    have e2 : n * (n + p) = n * n + p * n := by ring
    omega
  rw [commProb_def', div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
  by_contra! hlt
  have hlt : n < 2 * k := by exact_mod_cast (by linarith : (n : ℚ) < 2 * k)
  rcases hp.eq_or_lt with h2 | h3
  · obtain ⟨m, hm⟩ : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
    rw [← h2] at hk
    omega
  · nlinarith [Nat.mul_le_mul_left p hlt, Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : 2 ≤ n)]

/-- A finite group with commuting probability greater than `1 / 2` is nilpotent. -/
theorem isNilpotent_of_one_half_lt_commProb (h : 1 / 2 < commProb G) : IsNilpotent G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  rcases subsingleton_or_nontrivial G with hG | hG
  · infer_instance
  have hZ : center G ≠ ⊥ := fun hZ ↦ h.not_ge (commProb_le_one_half_of_center_eq_bot hZ)
  refine of_quotient_center_nilpotent
    (ih _ ?_ (h.trans_le (center G).commProb_le_commProb_quotient) rfl)
  rw [← hn, (center G).card_eq_card_quotient_mul_card_subgroup]
  exact lt_mul_of_one_lt_right Nat.card_pos ((center G).one_lt_card_iff_ne_bot.mpr hZ)

-- Construction of group with commuting probability `1 / n`
namespace DihedralGroup

lemma commProb_odd {n : ℕ} (hn : Odd n) :
    commProb (DihedralGroup n) = (n + 3) / (4 * n) := by
  rw [commProb_def', DihedralGroup.card_conjClasses_odd hn, nat_card]
  qify [show 2 ∣ n + 3 by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.odd_iff.mp hn]]
  rw [div_div, ← mul_assoc]
  congr
  norm_num

/-- The dihedral group of order `6` has commuting probability `1 / 2`. It is not nilpotent, so the
bound in `isNilpotent_of_one_half_lt_commProb` is optimal. -/
lemma commProb_three : commProb (DihedralGroup 3) = 1 / 2 := by
  rw [commProb_odd (by decide)]
  norm_num

/-- The dihedral group of order `8` has commuting probability `5 / 8`, so the bound in
`isMulCommutative_of_five_eighths_lt_commProb` is optimal. -/
lemma commProb_four : commProb (DihedralGroup 4) = 5 / 8 := by
  simp only [commProb_def, Commute, SemiconjBy, nat_card]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, show (Finset.univ.filter
    fun p : DihedralGroup 4 × DihedralGroup 4 ↦ p.1 * p.2 = p.2 * p.1).card = 40 by decide]
  norm_num

/-- A list of Dihedral groups whose product will have commuting probability `1 / n`. -/
def reciprocalFactors (n : ℕ) : List ℕ :=
  if _ : n = 0 then [0]
  else if _ : n = 1 then []
  else if Even n then
    3 :: reciprocalFactors (n / 2)
  else
    n % 4 * n :: reciprocalFactors (n / 4 + 1)

@[simp] lemma reciprocalFactors_zero : reciprocalFactors 0 = [0] := by
  unfold reciprocalFactors; rfl

@[simp] lemma reciprocalFactors_one : reciprocalFactors 1 = [] := by
  unfold reciprocalFactors; rfl

lemma reciprocalFactors_even {n : ℕ} (h0 : n ≠ 0) (h2 : Even n) :
    reciprocalFactors n = 3 :: reciprocalFactors (n / 2) := by
  have h1 : n ≠ 1 := by
    rintro rfl
    simp at h2
  rw [reciprocalFactors, dite_eq_right h0, dite_eq_right h1, ite_eq_left h2]

lemma reciprocalFactors_odd {n : ℕ} (h1 : n ≠ 1) (h2 : Odd n) :
    reciprocalFactors n = n % 4 * n :: reciprocalFactors (n / 4 + 1) := by
  have h0 : n ≠ 0 := by
    rintro rfl
    simp [← Nat.not_even_iff_odd] at h2
  rw [reciprocalFactors, dite_eq_right h0, dite_eq_right h1,
    ite_eq_right (Nat.not_even_iff_odd.2 h2)]

/-- A finite product of Dihedral groups. -/
abbrev Product (l : List ℕ) : Type :=
  ∀ i : Fin l.length, DihedralGroup l[i]

lemma commProb_nil : commProb (Product []) = 1 := by
  simp [Product, commProb_pi]

set_option backward.isDefEq.respectTransparency false in
lemma commProb_cons (n : ℕ) (l : List ℕ) :
    commProb (Product (n :: l)) = commProb (DihedralGroup n) * commProb (Product l) := by
  simp only [commProb_pi, Fin.prod_univ_succ, Fin.getElem_fin, Fin.val_succ, Fin.val_zero,
    List.getElem_cons_zero, List.length_cons, List.getElem_cons_succ]

/-- Construction of a group with commuting probability `1 / n`. -/
theorem commProb_reciprocal (n : ℕ) :
    commProb (Product (reciprocalFactors n)) = 1 / n := by
  by_cases h0 : n = 0
  · rw [h0, reciprocalFactors_zero, commProb_cons, commProb_nil, mul_one, Nat.cast_zero, div_zero]
    apply commProb_eq_zero_of_infinite
  by_cases h1 : n = 1
  · rw [h1, reciprocalFactors_one, commProb_nil, Nat.cast_one, div_one]
  rcases Nat.even_or_odd n with h2 | h2
  · rw [reciprocalFactors_even h0 h2, commProb_cons, commProb_reciprocal (n / 2),
        commProb_odd (by decide)]
    simp [field, h2.two_dvd]
    norm_num
  · rw [reciprocalFactors_odd h1 h2, commProb_cons, commProb_reciprocal (n / 4 + 1)]
    have hn : Odd (n % 4) := by grind
    rw [commProb_odd (hn.mul h2), div_mul_div_comm, div_eq_div_iff] <;> norm_cast
    · grind [Nat.div_add_mod n 4, Odd]
    · positivity [hn.pos.ne']

end DihedralGroup
