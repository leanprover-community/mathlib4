/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Jireh Loreaux
-/
module

public import Mathlib.Analysis.MeanInequalities

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# ℓp space

This file describes properties of elements `f` of a pi-type `Π i, E i` with finite "norm",
defined for `p : ℝ≥0∞` as the size of the support of `f` if `p=0`, `(∑' a, ‖f a‖^p) ^ (1/p)` for
`0 < p < ∞` and `⨆ a, ‖f a‖` for `p=∞`.

The Prop-valued `Memℓp f p` states that a function `f : Π i, E i` has finite norm according
to the above definition; that is, `f` has finite support if `p = 0`, `Summable (fun a ↦ ‖f a‖^p)` if
`0 < p < ∞`, and `BddAbove (norm '' (Set.range f))` if `p = ∞`.

The space `lp E p` is the subtype of elements of `Π i, E i` which satisfy `Memℓp f p`. Its norm
is defined in `Mathlib/Analysis/Normed/Lp/LittleLp/Basic.lean`.

## Main definitions

* `Memℓp f p` : property that the function `f` satisfies, as appropriate, `f` finitely supported
  if `p = 0`, `Summable (fun a ↦ ‖f a‖^p)` if `0 < p < ∞`, and `BddAbove (norm '' (Set.range f))` if
  `p = ∞`.
* `lp E p` : elements of `Π i, E i` such that `Memℓp f p`. Defined as a structure bundling
  a function `Π i, E i` with a proof of `Memℓp f p`.
* `lp.inclusion`: the inclusion `lp E p → lp E q` when `p ≤ q`.

## Main results

* `Memℓp.of_exponent_ge`: For `q ≤ p`, a function which is `Memℓp` for `q` is also `Memℓp` for `p`.
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

variable {𝕜 𝕜' : Type*} {α : Type*} {E : α → Type*} {p q : ℝ≥0∞} [∀ i, NormedAddCommGroup (E i)]

/-!
### `Memℓp` predicate
-/

/-- The property that `f : Π i, E i`
* is finitely supported, if `p = 0`, or
* admits an upper bound for `Set.range (fun i ↦ ‖f i‖)`, if `p = ∞`, or
* has the series `∑' i, ‖f i‖ ^ p` be summable, if `0 < p < ∞`. -/
def Memℓp (f : Π i, E i) (p : ℝ≥0∞) : Prop :=
  if p = 0 then Set.Finite { i | f i ≠ 0 }
  else if p = ∞ then BddAbove (Set.range fun i => ‖f i‖)
  else Summable fun i => ‖f i‖ ^ p.toReal

theorem memℓp_zero_iff {f : Π i, E i} : Memℓp f 0 ↔ Set.Finite { i | f i ≠ 0 } := by
  dsimp [Memℓp]
  rw [ite_eq_left rfl]

alias ⟨Memℓp.finite_dsupport, memℓp_zero⟩ := memℓp_zero_iff

theorem memℓp_infty_iff {f : Π i, E i} : Memℓp f ∞ ↔ BddAbove (Set.range fun i => ‖f i‖) := by
  simp [Memℓp]

alias ⟨Memℓp.bddAbove, memℓp_infty⟩ := memℓp_infty_iff

theorem memℓp_gen_iff (hp : 0 < p.toReal) {f : Π i, E i} :
    Memℓp f p ↔ Summable fun i => ‖f i‖ ^ p.toReal := by
  rw [ENNReal.toReal_pos_iff] at hp
  dsimp [Memℓp]
  rw [ite_eq_right hp.1.ne', ite_eq_right hp.2.ne]

alias ⟨Memℓp.summable, Memℓp.of_summable⟩ := memℓp_gen_iff

theorem memℓp_gen {f : Π i, E i} (hf : Summable fun i => ‖f i‖ ^ p.toReal) : Memℓp f p := by
  rcases p.trichotomy with (rfl | rfl | hp)
  · apply memℓp_zero
    have H : Summable fun _ : α => (1 : ℝ) := by simpa using hf
    exact (Set.Finite.of_summable_const (by simp) H).subset (Set.subset_univ _)
  · apply memℓp_infty
    have H : Summable fun _ : α => (1 : ℝ) := by simpa using hf
    simpa using ((Set.Finite.of_summable_const (by simp) H).image fun i => ‖f i‖).bddAbove
  exact (memℓp_gen_iff hp).2 hf

theorem memℓp_gen' {C : ℝ} {f : Π i, E i} (hf : ∀ s : Finset α, ∑ i ∈ s, ‖f i‖ ^ p.toReal ≤ C) :
    Memℓp f p := by
  apply memℓp_gen
  use ⨆ s : Finset α, ∑ i ∈ s, ‖f i‖ ^ p.toReal
  apply hasSum_of_isLUB_of_nonneg
  · intro b
    positivity
  apply isLUB_ciSup
  use C
  rintro - ⟨s, rfl⟩
  exact hf s

theorem memℓp_gen_iff' {f : Π i, E i} (hp : 0 < p.toReal) :
    Memℓp f p ↔ ∀ (s : Finset α), ∑ i ∈ s, ‖f i‖ ^ p.toReal ≤ ∑' i, ‖f i‖ ^ p.toReal := by
  refine ⟨fun hf ↦ ?_, memℓp_gen'⟩
  obtain ⟨hp₁, hp₂⟩ := ENNReal.toReal_pos_iff.mp hp
  simp only [Memℓp, hp₁.ne', ↓reduceIte, hp₂.ne] at hf
  simpa [upperBounds] using isLUB_hasSum (by intro; positivity) hf.hasSum |>.1

theorem memℓp_gen_iff'' {f : Π i, E i} (hp : 0 < p.toReal) :
    Memℓp f p ↔ ∃ C, 0 ≤ C ∧ ∀ (s : Finset α), ∑ i ∈ s, ‖f i‖ ^ p.toReal ≤ C := by
  refine ⟨fun hf ↦ ?_, fun ⟨C, _, hC⟩ ↦ memℓp_gen' hC⟩
  exact ⟨_, tsum_nonneg fun i ↦ (by positivity), memℓp_gen_iff' hp |>.mp hf⟩

/-- When `α` is `Finite`, every `f : Π i, E i` satisfies `Memℓp f p`. -/
theorem Memℓp.all [Finite α] (f : Π i, E i) : Memℓp f p := by
  rcases p.trichotomy with (rfl | rfl | _h)
  · exact memℓp_zero_iff.mpr { i : α | f i ≠ 0 }.toFinite
  · exact memℓp_infty_iff.mpr (Set.Finite.bddAbove (Set.range fun i : α ↦ ‖f i‖).toFinite)
  · cases nonempty_fintype α; exact memℓp_gen ⟨Finset.univ.sum _, hasSum_fintype _⟩

theorem zero_memℓp : Memℓp (0 : Π i, E i) p := by
  rcases p.trichotomy with (rfl | rfl | hp)
  · apply memℓp_zero
    simp
  · apply memℓp_infty
    simp only [norm_zero, Pi.zero_apply]
    exact bddAbove_singleton.mono Set.range_const_subset
  · apply memℓp_gen
    simp [Real.zero_rpow hp.ne', summable_zero]

theorem zero_mem_ℓp' : Memℓp (fun i : α => (0 : E i)) p :=
  zero_memℓp

theorem memℓp_norm_iff {f : Π i, E i} :
    Memℓp (‖f ·‖) p ↔ Memℓp f p := by
  obtain (rfl | rfl | hp) := p.trichotomy
  · simp [memℓp_zero_iff]
  · simp [memℓp_infty_iff]
  · simp [memℓp_gen_iff hp]

alias ⟨Memℓp.of_norm, Memℓp.norm⟩ := memℓp_norm_iff

namespace Memℓp

theorem mono {f : Π i, E i} {g : α → ℝ}
    (hg : Memℓp g p) (hfg : ∀ i, ‖f i‖ ≤ g i) :
    Memℓp f p := by
  replace hfg (i) : ‖f i‖ ≤ ‖g i‖ := (hfg i).trans (Real.le_norm_self _)
  obtain (rfl | rfl | hp) := p.trichotomy
  · simp_rw [memℓp_zero_iff, ← norm_pos_iff] at hg ⊢
    grw [hfg]
    exact hg
  · rw [memℓp_infty_iff] at hg ⊢
    exact hg.range_mono _ hfg
  · rw [memℓp_gen_iff hp] at hg ⊢
    apply hg.of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact hfg i

/-- Often it is more convenient to use `Memℓp.mono`, where the bounding function is real-valued.
This version is provable from that one using `Memℓp.toNorm` applied to the argument with type
`Memℓp g p`. -/
theorem mono' {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] {f : Π i, E i}
    {g : Π i, F i} (hg : Memℓp g p) (hfg : ∀ i, ‖f i‖ ≤ ‖g i‖) :
    Memℓp f p :=
  hg.norm.mono hfg

lemma summable_of_one {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : α → E} (hx : Memℓp x 1) : Summable x :=
  .of_norm <| by simpa using hx.summable

@[simp]
theorem neg_iff {f : Π i, E i} : Memℓp (-f) p ↔ Memℓp f p := by
  simp [← memℓp_norm_iff]

alias ⟨of_neg, neg⟩ := neg_iff

theorem of_exponent_ge {p q : ℝ≥0∞} {f : Π i, E i} (hfq : Memℓp f q) (hpq : q ≤ p) : Memℓp f p := by
  rcases ENNReal.trichotomy₂ hpq with
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨hq, rfl⟩ | ⟨hq, _, hpq'⟩)
  · exact hfq
  · apply memℓp_infty
    obtain ⟨C, hC⟩ := (hfq.finite_dsupport.image fun i => ‖f i‖).bddAbove
    use max 0 C
    rintro x ⟨i, rfl⟩
    by_cases hi : f i = 0
    · simp [hi]
    · exact (hC ⟨i, hi, rfl⟩).trans (le_max_right _ _)
  · apply memℓp_gen
    have : ∀ i ∉ hfq.finite_dsupport.toFinset, ‖f i‖ ^ p.toReal = 0 := by
      intro i hi
      have : f i = 0 := by simpa using hi
      simp [this, Real.zero_rpow hp.ne']
    exact summable_of_ne_finset_zero this
  · exact hfq
  · apply memℓp_infty
    obtain ⟨A, hA⟩ := (hfq.summable hq).tendsto_cofinite_zero.bddAbove_range_of_cofinite
    use A ^ q.toReal⁻¹
    rintro x ⟨i, rfl⟩
    have : 0 ≤ ‖f i‖ ^ q.toReal := by positivity
    simpa [← Real.rpow_mul, mul_inv_cancel₀ hq.ne'] using
      Real.rpow_le_rpow this (hA ⟨i, rfl⟩) (inv_nonneg.mpr hq.le)
  · apply memℓp_gen
    have hf' := hfq.summable hq
    refine .of_norm_bounded_eventually hf' (@Set.Finite.subset _ { i | 1 ≤ ‖f i‖ } ?_ _ ?_)
    · have H : { x : α | 1 ≤ ‖f x‖ ^ q.toReal }.Finite := by
        simpa using hf'.tendsto_cofinite_zero.eventually_lt_const (by simp)
      exact H.subset fun i hi => Real.one_le_rpow hi hq.le
    · change ∀ i, ¬|‖f i‖ ^ p.toReal| ≤ ‖f i‖ ^ q.toReal → 1 ≤ ‖f i‖
      intro i hi
      have : 0 ≤ ‖f i‖ ^ p.toReal := by positivity
      simp only [abs_of_nonneg, this] at hi
      contrapose! hi
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hi.le hq.le hpq'

theorem add {f g : Π i, E i} (hf : Memℓp f p) (hg : Memℓp g p) : Memℓp (f + g) p := by
  rcases p.trichotomy with (rfl | rfl | hp)
  · apply memℓp_zero
    refine (hf.finite_dsupport.union hg.finite_dsupport).subset fun i => ?_
    simp only [Pi.add_apply, Ne, Set.mem_union, Set.mem_ofPred_eq]
    contrapose!
    rintro ⟨hf', hg'⟩
    simp [hf', hg']
  · apply memℓp_infty
    obtain ⟨A, hA⟩ := hf.bddAbove
    obtain ⟨B, hB⟩ := hg.bddAbove
    refine ⟨A + B, ?_⟩
    rintro a ⟨i, rfl⟩
    exact le_trans (norm_add_le _ _) (add_le_add (hA ⟨i, rfl⟩) (hB ⟨i, rfl⟩))
  apply memℓp_gen
  let C : ℝ := if p.toReal < 1 then 1 else (2 : ℝ) ^ (p.toReal - 1)
  refine .of_nonneg_of_le ?_ (fun i => ?_) (((hf.summable hp).add (hg.summable hp)).mul_left C)
  · intro; positivity
  · refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp.le).trans ?_
    dsimp only [C]
    split_ifs with h
    · simpa using! NNReal.coe_le_coe.2 (NNReal.rpow_add_le_add_rpow ‖f i‖₊ ‖g i‖₊ hp.le h.le)
    · let F : Fin 2 → ℝ≥0 := ![‖f i‖₊, ‖g i‖₊]
      simp only [not_lt] at h
      simpa [Fin.sum_univ_succ] using!
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ h fun i _ => (F i).coe_nonneg

theorem sub {f g : Π i, E i} (hf : Memℓp f p) (hg : Memℓp g p) : Memℓp (f - g) p := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem finsetSum {ι} (s : Finset ι) {f : ι → Π i, E i} (hf : ∀ i ∈ s, Memℓp (f i) p) :
    Memℓp (fun a => ∑ i ∈ s, f i a) p := by
  have : DecidableEq ι := Classical.decEq _
  revert hf
  refine Finset.induction_on s ?_ ?_
  · simp only [zero_mem_ℓp', Finset.sum_empty, imp_true_iff]
  · intro i s his ih hf
    simp only [his, Finset.sum_insert, not_false_iff]
    exact (hf i (s.mem_insert_self i)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

section IsBoundedSMul

variable [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]

theorem const_smul {f : Π i, E i} (hf : Memℓp f p) (c : 𝕜) : Memℓp (c • f) p := by
  rcases p.trichotomy with (rfl | rfl | hp)
  · apply memℓp_zero
    refine hf.finite_dsupport.subset fun i => (?_ : ¬c • f i = 0 → ¬f i = 0)
    exact not_imp_not.mpr fun hf' => hf'.symm ▸ smul_zero c
  · obtain ⟨A, hA⟩ := hf.bddAbove
    refine memℓp_infty ⟨‖c‖ * A, ?_⟩
    rintro a ⟨i, rfl⟩
    dsimp only [Pi.smul_apply]
    refine (norm_smul_le _ _).trans ?_
    gcongr
    exact hA ⟨i, rfl⟩
  · apply memℓp_gen
    dsimp only [Pi.smul_apply]
    have := (hf.summable hp).mul_left (↑(‖c‖₊ ^ p.toReal) : ℝ)
    simp_rw [← coe_nnNorm, ← NNReal.coe_rpow, ← NNReal.coe_mul, NNReal.summable_coe,
      ← NNReal.mul_rpow] at this ⊢
    refine NNReal.summable_of_le ?_ this
    intro i
    gcongr
    apply nnNorm_smul_le

theorem const_mul {f : α → 𝕜} (hf : Memℓp f p) (c : 𝕜) : Memℓp (fun x ↦ c * f x) p :=
  hf.const_smul c

end IsBoundedSMul

theorem nsmul {f : Π i, E i} (hf : Memℓp f p) (n : ℕ) : Memℓp (n • f) p :=
  (hf.norm.const_mul (n : ℝ)).mono fun i ↦ by simpa using norm_nsmul_le (n := n) (a := f i)

theorem psmul {f : Π i, E i} (hf : Memℓp f p) (n : ℕ+) : Memℓp (n • f) p :=
  nsmul_val_eq_psmul n f ▸ hf.nsmul n

theorem zsmul {f : Π i, E i} (hf : Memℓp f p) (n : ℤ) : Memℓp (n • f) p :=
  (hf.norm.const_mul ‖n‖).mono fun i ↦ by simpa using norm_zsmul_le n (f i)

section RCLike

open RCLike
open scoped ComplexConjugate

variable [RCLike 𝕜]

theorem re {f : α → 𝕜} (hf : Memℓp f p) : Memℓp (fun x ↦ re (f x)) p :=
  hf.mono' <| fun x ↦ norm_re_le_norm (f x)

theorem im {f : α → 𝕜} (hf : Memℓp f p) : Memℓp (fun x ↦ im (f x)) p :=
  hf.mono' <| fun x ↦ norm_im_le_norm (f x)

@[simp]
theorem conj_iff {f : α → 𝕜} : Memℓp (conj f) p ↔ Memℓp f p := by
  simp [← memℓp_norm_iff]

alias ⟨of_conj, _root_.Memℓp.conj⟩ := conj_iff

@[simp]
theorem ofReal_iff {f : α → ℝ} : Memℓp (fun x ↦ (f x : 𝕜)) p ↔ Memℓp f p := by
  simp [← memℓp_norm_iff]

alias ⟨_, ofReal⟩ := ofReal_iff

end RCLike

end Memℓp

/-!
### lp space

The space of elements of `Π i, E i` satisfying the predicate `Memℓp`.
-/

/-- *The (little) ℓᵖ space*: the type of functions `f : Π i, E i` such that `Memℓp f p` (i.e.,
`f` has finite `p`-norm). This is implemented as a structure bundling a function `Π i, E i` with a
proof of `Memℓp f p`.

The non-dependent version comes equipped with the notation `ℓ^p(ι, E)` in the `lp` namespace. When
`p` takes the values `0`, `1` or `2`, the notation `ℓ⁰(ι, E)`, `ℓ¹(ι, E)`, `ℓ²(ι, E)` is also
available. -/
structure lp (E : α → Type*) [∀ i, NormedAddCommGroup (E i)] (p : ℝ≥0∞) where
  /-- The underlying function of an element of `lp E p`. -/
  toFun : Π i, E i
  /-- The underlying function of an element of `lp E p` has finite `p`-norm. -/
  memℓp' : Memℓp toFun p

@[inherit_doc] scoped[lp] notation "ℓ^" p "(" ι ", " E ")" => lp (fun _ : ι ↦ E) p
/-- `ℓ⁰(ι, E)` is the space of finitely supported functions `ι → E`. In general, this should not
be used outside of the context of `ℓ^p(ι, E)` spaces, and one should instead prefer `Finsupp`
in other situations. -/
scoped[lp] notation "ℓ⁰(" ι ", " E ")" => lp (fun _ : ι ↦ E) 0
/-- `ℓ¹(ι, E)` is the space of summable functions `ι → E`. To be more precise, it is the space
of functions whose _norms_ are summable, but when `E` is complete these coincide. -/
scoped[lp] notation "ℓ¹(" ι ", " E ")" => lp (fun _ : ι ↦ E) 1
/-- `ℓ²(ι, E)` is the space of square-summable functions `ι → E`. When `E := 𝕜`, with `RCLike 𝕜`,
this is a Hilbert space. -/
scoped[lp] notation "ℓ²(" ι ", " E ")" => lp (fun _ : ι ↦ E) 2

namespace lp

instance instDFunLike : DFunLike (lp E p) α E where
  coe := toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- See {library_note}`custom simps projection`. -/
def Simps.coe {α : Type*} (E : α → Type*) [∀ i, NormedAddCommGroup (E i)] (p : ℝ≥0∞)
    (f : lp E p) : Π i, E i :=
  f

initialize_simps_projections lp (toFun → coe, as_prefix coe)

@[simp] lemma toFun_eq_coe (f : lp E p) : f.toFun = ⇑f := rfl

@[simp] lemma coe_mk (f : Π i, E i) (hf : Memℓp f p) : ⇑(⟨f, hf⟩ : lp E p) = f := rfl

@[ext]
theorem ext {f g : lp E p} (h : (f : Π i, E i) = g) : f = g :=
  DFunLike.coe_injective h

protected theorem memℓp (f : lp E p) : Memℓp f p :=
  f.memℓp'

@[simp high]
theorem mem_range_coe {f : Π i, E i} :
    f ∈ Set.range ((⇑) : lp E p → Π i, E i) ↔ Memℓp f p :=
  ⟨by rintro ⟨f, rfl⟩; exact f.memℓp, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

theorem range_coe_mono {p q : ℝ≥0∞} (hpq : q ≤ p) :
    (Set.range ((⇑) : lp E q → Π i, E i)) ⊆ (Set.range ((⇑) : lp E p → Π i, E i)) :=
  fun _ hf ↦ by simpa using Memℓp.of_exponent_ge (by simpa using hf) hpq

theorem monotone_range_coe : Monotone fun p ↦ (Set.range ((⇑) : lp E p → Π i, E i)) :=
  fun _ _ ↦ lp.range_coe_mono

/-! `lp E p` inherits the additive group structure of `Π i, E i`. -/

instance : Zero (lp E p) := ⟨⟨0, zero_memℓp⟩⟩
instance : Add (lp E p) := ⟨fun f g ↦ ⟨f + g, f.memℓp.add g.memℓp⟩⟩
instance : Neg (lp E p) := ⟨fun f ↦ ⟨-f, f.memℓp.neg⟩⟩
instance : Sub (lp E p) := ⟨fun f g ↦ ⟨f - g, f.memℓp.sub g.memℓp⟩⟩
instance instSMulPNat : SMul ℕ+ (lp E p) := ⟨fun n f ↦ ⟨n • ⇑f, f.memℓp.psmul n⟩⟩
instance instSMulNat : SMul ℕ (lp E p) := ⟨fun n f ↦ ⟨n • ⇑f, f.memℓp.nsmul n⟩⟩
instance instSMulInt : SMul ℤ (lp E p) := ⟨fun n f ↦ ⟨n • ⇑f, f.memℓp.zsmul n⟩⟩

instance : IsZeroApply (lp E p) where
instance : IsAddApply (lp E p) where
instance : IsNegApply (lp E p) where
instance : IsSubApply (lp E p) where
instance : IsSMulApply ℕ+ (lp E p) where
instance : IsSMulApply ℕ (lp E p) where
instance : IsSMulApply ℤ (lp E p) where

instance instAddCommGroup : AddCommGroup (lp E p) := fast_instance% FunLike.addCommGroup

instance instUnique [IsEmpty α] : Unique (lp E p) where
  default := 0
  uniq _ := ext <| Subsingleton.elim _ _

theorem eq_zero' [IsEmpty α] (f : lp E p) : f = 0 :=
  Subsingleton.elim f 0

variable (E p) in
@[deprecated FunLike.coe_zero +typeChanged (since := "2026-11-27")]
theorem coeFn_zero : ⇑(0 : lp E p) = 0 :=
  rfl

@[deprecated (since := "2026-11-27")] alias coeFn_neg := FunLike.coe_neg
@[deprecated (since := "2026-11-27")] alias coeFn_add := FunLike.coe_add
@[deprecated (since := "2026-11-27")] alias coeFn_sub := FunLike.coe_sub

variable (p E) in
/-- Coercion to function as an `AddMonoidHom`. -/
@[deprecated FunLike.coeAddMonoidHom +typeChanged (since := "2026-11-27")]
def coeFnAddMonoidHom : lp E p →+ (Π i, E i) :=
  FunLike.coeAddMonoidHom (lp E p)

@[deprecated FunLike.coeAddMonoidHom_apply +typeChanged (since := "2026-11-27")]
theorem coeFnAddMonoidHom_apply (x : lp E p) : coeFnAddMonoidHom E p x = ⇑x := rfl

@[deprecated FunLike.coe_sum +typeChanged (since := "2026-11-27")]
theorem coeFn_sum {ι : Type*} (f : ι → lp E p) (s : Finset ι) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  FunLike.coe_sum s f

protected theorem range_coeAddMonoidHom_mono {p q : ℝ≥0∞} (hpq : q ≤ p) :
    (FunLike.coeAddMonoidHom (lp E q)).range ≤ (FunLike.coeAddMonoidHom (lp E p)).range :=
  fun _ hf ↦ lp.range_coe_mono hpq hf

@[deprecated (since := "2026-11-27")] alias monotone := lp.range_coeAddMonoidHom_mono

protected theorem monotone_range_coeAddMonoidHom :
    Monotone fun p ↦ (FunLike.coeAddMonoidHom (lp E p)).range :=
  fun _ _ ↦ lp.range_coeAddMonoidHom_mono

section Inclusion

variable {p q r : ℝ≥0∞}

/-- The inclusion `lp E p → lp E q` when `p ≤ q`.

See also the bundled versions `lp.inclusionAddMonoidHom` and `lp.inclusionLinearMap`. -/
def inclusion (h : p ≤ q) (f : lp E p) : lp E q :=
  ⟨f, f.memℓp.of_exponent_ge h⟩

@[simp]
lemma coe_inclusion (h : p ≤ q) (f : lp E p) : ⇑(inclusion h f) = f :=
  rfl

lemma inclusion_apply (h : p ≤ q) (f : lp E p) (i : α) : inclusion h f i = f i :=
  rfl

@[simp]
lemma inclusion_self (f : lp E p) : inclusion le_rfl f = f :=
  rfl

@[simp]
lemma inclusion_inclusion (hpq : p ≤ q) (hqr : q ≤ r) (f : lp E p) :
    inclusion hqr (inclusion hpq f) = inclusion (hpq.trans hqr) f :=
  rfl

lemma inclusion_injective (h : p ≤ q) : Function.Injective (inclusion (E := E) h) :=
  fun _ _ hfg ↦ ext congr(⇑$hfg)

@[simp]
lemma inclusion_zero (h : p ≤ q) : inclusion h (0 : lp E p) = 0 :=
  rfl

@[simp]
lemma inclusion_add (h : p ≤ q) (f g : lp E p) :
    inclusion h (f + g) = inclusion h f + inclusion h g :=
  rfl

@[simp]
lemma inclusion_neg (h : p ≤ q) (f : lp E p) : inclusion h (-f) = -inclusion h f :=
  rfl

@[simp]
lemma inclusion_sub (h : p ≤ q) (f g : lp E p) :
    inclusion h (f - g) = inclusion h f - inclusion h g :=
  rfl

variable (E) in
/-- `lp.inclusion` as an additive monoid homomorphism. -/
@[simps]
def inclusionAddMonoidHom (h : p ≤ q) : lp E p →+ lp E q where
  toFun := inclusion h
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma inclusionAddMonoidHom_comp_inclusionAddMonoidHom (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusionAddMonoidHom E hqr).comp (inclusionAddMonoidHom E hpq) =
      inclusionAddMonoidHom E (hpq.trans hqr) :=
  rfl

end Inclusion

end lp
