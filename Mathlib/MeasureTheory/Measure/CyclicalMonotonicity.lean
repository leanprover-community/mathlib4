/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Kantorovich
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Cyclical monotonicity and Rockafellar's potential theorem

This file develops `c`-cyclical monotonicity for optimal transport plans and Rockafellar's
potential theorem for Euclidean cyclically monotone sets:

1. **`c`-cyclical monotonicity** (`MeasureTheory.IsCCyclicallyMonotone`, Villani Definition 5.1)
   and its necessity for finite-cost optimal couplings with continuous real-valued nonnegative
   costs (`MeasureTheory.isCCyclicallyMonotone_support_of_optimal`, Villani Theorem 5.10).
2. **Euclidean cyclical monotonicity** (`MeasureTheory.IsEuclideanCyclicallyMonotone`), its exact
   equivalence with `edist x y ^ (2 : ℝ)`-cyclical monotonicity, and **Rockafellar's potential
   theorem** (`MeasureTheory.IsEuclideanCyclicallyMonotone.exists_convex_potential`): every
   Euclidean cyclically monotone set lies in the subdifferential of a proper lower semicontinuous
   convex function `ψ : E → EReal`.

## Main definitions

* `MeasureTheory.IsCCyclicallyMonotone c Γ`: A subset `Γ ⊆ α × β` is `c`-cyclically monotone
  if no finite permutation of second coordinates decreases the sum of costs along tuples in `Γ`.
* `MeasureTheory.IsEuclideanCyclicallyMonotone Γ`: A subset `Γ ⊆ E × E` of a real inner product
  space satisfies `∑ i, inner ℝ (x i) (y (σ i)) ≤ ∑ i, inner ℝ (x i) (y i)` for all finite
  tuples in `Γ` and permutations `σ`.

## Main results

* `MeasureTheory.isCCyclicallyMonotone_of_potential`: Sufficiency of real potentials for
  `c`-cyclical monotonicity.
* `MeasureTheory.isCCyclicallyMonotone_support_of_optimal`: The support of any finite-cost optimal
  coupling for a continuous cost `c : α → β → ℝ≥0` is `c`-cyclically monotone (Villani
  Theorem 5.10).
* `MeasureTheory.isCCyclicallyMonotone_edist_rpow_two_iff`: Equivalence between
  `edist x y ^ (2 : ℝ)`-cyclical monotonicity and `IsEuclideanCyclicallyMonotone`.
* `MeasureTheory.IsEuclideanCyclicallyMonotone.exists_convex_potential`: Rockafellar's theorem
  constructing a proper lower semicontinuous convex potential `ψ : E → EReal` whose
  subdifferential contains `Γ`.

## References

* {cite "villani2009"}[C. Villani, _Optimal Transport: Old and New_], Definition 5.1 and
  Theorem 5.10
* {cite "rockafellar1970"}[R. T. Rockafellar, _Convex Analysis_], Theorem 24.8
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace MeasureTheory

section CCyclicalMonotonicity

/-- **Villani Definition 5.1**: A subset `Γ ⊆ α × β` is `c`-cyclically monotone with respect to a
cost `c : α → β → ℝ≥0∞` if for every finite family `(x i, y i) ∈ Γ` and every permutation `σ`,
`∑ i, c (x i) (y i) ≤ ∑ i, c (x i) (y (σ i))`. -/
def IsCCyclicallyMonotone {α β : Type*} (c : α → β → ℝ≥0∞) (Γ : Set (α × β)) : Prop :=
  ∀ (n : ℕ) (x : Fin n → α) (y : Fin n → β) (σ : Equiv.Perm (Fin n)),
    (∀ i, (x i, y i) ∈ Γ) → ∑ i, c (x i) (y i) ≤ ∑ i, c (x i) (y (σ i))

/-- Any subset of a `c`-cyclically monotone set is `c`-cyclically monotone. -/
lemma IsCCyclicallyMonotone.mono {α β : Type*} {c : α → β → ℝ≥0∞} {Γ₁ Γ₂ : Set (α × β)}
    (h : IsCCyclicallyMonotone c Γ₂) (hsub : Γ₁ ⊆ Γ₂) :
    IsCCyclicallyMonotone c Γ₁ :=
  fun n x y σ hmem ↦ h n x y σ fun i ↦ hsub (hmem i)

/-- The empty set is `c`-cyclically monotone for any cost `c`. -/
lemma IsCCyclicallyMonotone.empty {α β : Type*} (c : α → β → ℝ≥0∞) :
    IsCCyclicallyMonotone c ∅ := by
  intro n x y σ hmem
  cases n with
  | zero => simp
  | succ _ => exact False.elim (hmem 0)

/-- If dual potentials `φ : α → ℝ` and `ψ : β → ℝ` satisfy `φ x + ψ y ≤ c x y` everywhere (in
`EReal`) with equality on `Γ`, then `Γ` is `c`-cyclically monotone. -/
lemma isCCyclicallyMonotone_of_potential {α β : Type*} {c : α → β → ℝ≥0∞} {Γ : Set (α × β)}
    (φ : α → ℝ) (ψ : β → ℝ)
    (hle : ∀ x y, ((φ x + ψ y : ℝ) : EReal) ≤ (c x y : EReal))
    (heq : ∀ x y, (x, y) ∈ Γ → ((φ x + ψ y : ℝ) : EReal) = (c x y : EReal)) :
    IsCCyclicallyMonotone c Γ := by
  intro n x y σ hmem
  by_cases htop : ∃ i, c (x i) (y (σ i)) = ⊤
  · obtain ⟨i, hi⟩ := htop
    have hsum_top : ∑ j, c (x j) (y (σ j)) = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, hi⟩
    rw [hsum_top]
    exact le_top
  · have hfin_rhs : ∀ i, c (x i) (y (σ i)) ≠ ⊤ := not_exists.mp htop
    have hfin_lhs : ∀ i, c (x i) (y i) ≠ ⊤ := by
      intro i hi
      have h := heq (x i) (y i) (hmem i)
      rw [hi, EReal.coe_ennreal_top] at h
      exact EReal.coe_ne_top _ h
    have hsum_lhs_ne : ∑ i, c (x i) (y i) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ hfin_lhs i
    have hsum_rhs_ne : ∑ i, c (x i) (y (σ i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ hfin_rhs i
    rw [← ENNReal.toReal_le_toReal hsum_lhs_ne hsum_rhs_ne,
      ENNReal.toReal_sum fun i _ ↦ hfin_lhs i,
      ENNReal.toReal_sum fun i _ ↦ hfin_rhs i]
    have hterm_eq : ∀ i, (c (x i) (y i)).toReal = φ (x i) + ψ (y i) := by
      intro i
      have h := congrArg EReal.toReal (heq (x i) (y i) (hmem i))
      rw [EReal.toReal_coe, EReal.toReal_coe_ennreal] at h
      exact h.symm
    have hterm_le : ∀ i, φ (x i) + ψ (y (σ i)) ≤ (c (x i) (y (σ i))).toReal := by
      intro i
      have hne : (c (x i) (y (σ i)) : EReal) ≠ ⊤ :=
        mt EReal.coe_ennreal_eq_top_iff.mp (hfin_rhs i)
      have h := EReal.toReal_le_toReal (hle (x i) (y (σ i))) (EReal.coe_ne_bot _) hne
      rwa [EReal.toReal_coe, EReal.toReal_coe_ennreal] at h
    calc ∑ i, (c (x i) (y i)).toReal
        = ∑ i, (φ (x i) + ψ (y i)) := Finset.sum_congr rfl fun i _ ↦ hterm_eq i
      _ = ∑ i, φ (x i) + ∑ i, ψ (y i) := Finset.sum_add_distrib
      _ = ∑ i, φ (x i) + ∑ i, ψ (y (σ i)) := by rw [← Equiv.sum_comp σ (fun i ↦ ψ (y i))]
      _ = ∑ i, (φ (x i) + ψ (y (σ i))) := Finset.sum_add_distrib.symm
      _ ≤ ∑ i, (c (x i) (y (σ i))).toReal := Finset.sum_le_sum fun i _ ↦ hterm_le i

/-- Given a finite violation `∑ i, c (x i) (y (σ i)) < ∑ i, c (x i) (y i)` for a continuous cost
`c : α → β → ℝ≥0`, there exist open product neighborhoods `W i` of `(x i, y i)` and a uniform
positive gap `δ > 0` across `Set.pi Set.univ W`. -/
private lemma exists_open_box_gap_of_sum_lt
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    {c : α → β → ℝ≥0} (hc : Continuous (fun p : α × β ↦ c p.1 p.2))
    {n : ℕ} {x : Fin n → α} {y : Fin n → β} {σ : Equiv.Perm (Fin n)}
    (hlt : ∑ i, (c (x i) (y (σ i)) : ℝ≥0∞) < ∑ i, (c (x i) (y i) : ℝ≥0∞)) :
    ∃ (W : Fin n → Set (α × β)) (δ : ℝ≥0∞),
      (∀ i, IsOpen (W i)) ∧ (∀ i, MeasurableSet (W i)) ∧ (∀ i, (x i, y i) ∈ W i) ∧ 0 < δ ∧
      ∀ ω ∈ Set.pi Set.univ W,
        ∑ i, (c (ω i).1 (ω (σ i)).2 : ℝ≥0∞) + δ ≤ ∑ i, (c (ω i).1 (ω i).2 : ℝ≥0∞) := by
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hlt
    · exact hpos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlt_nn : ∑ i, c (x i) (y (σ i)) < ∑ i, c (x i) (y i) := by
    rw [← ENNReal.coe_lt_coe, ENNReal.ofNNReal_finsetSum, ENNReal.ofNNReal_finsetSum]
    exact hlt
  have hlt_real : ∑ i, (c (x i) (y (σ i)) : ℝ) < ∑ i, (c (x i) (y i) : ℝ) := by
    rw [← NNReal.coe_sum, ← NNReal.coe_sum]
    exact NNReal.coe_lt_coe.mpr hlt_nn
  let ε₀ : ℝ :=
    (∑ i, (c (x i) (y i) : ℝ) - ∑ i, (c (x i) (y (σ i)) : ℝ)) / (4 * (n : ℝ))
  have hε₀_pos : 0 < ε₀ := div_pos (sub_pos.mpr hlt_real) (mul_pos (by norm_num) hn_real_pos)
  have hc_real : Continuous (fun p : α × β ↦ (c p.1 p.2 : ℝ)) :=
    NNReal.continuous_coe.comp hc
  have hex₁ : ∀ i : Fin n, ∃ U₁ V₁, IsOpen U₁ ∧ IsOpen V₁ ∧ x i ∈ U₁ ∧ y i ∈ V₁ ∧
      ∀ u ∈ U₁, ∀ v ∈ V₁, (c (x i) (y i) : ℝ) - ε₀ < (c u v : ℝ) := by
    intro i
    have hopen : IsOpen {p : α × β | (c (x i) (y i) : ℝ) - ε₀ < (c p.1 p.2 : ℝ)} :=
      isOpen_lt continuous_const hc_real
    have hmem : (x i, y i) ∈ {p : α × β | (c (x i) (y i) : ℝ) - ε₀ < (c p.1 p.2 : ℝ)} := by
      change (c (x i) (y i) : ℝ) - ε₀ < (c (x i) (y i) : ℝ)
      linarith
    obtain ⟨U₁, V₁, hU₁, hV₁, hx₁, hy₁, hsub⟩ := isOpen_prod_iff.mp hopen (x i) (y i) hmem
    exact ⟨U₁, V₁, hU₁, hV₁, hx₁, hy₁, fun u hu v hv ↦ hsub (Set.mk_mem_prod hu hv)⟩
  choose U₁ V₁ hU₁_open hV₁_open hxU₁ hyV₁ hU₁V₁ using hex₁
  have hex₂ : ∀ i : Fin n, ∃ U₂ W₂, IsOpen U₂ ∧ IsOpen W₂ ∧ x i ∈ U₂ ∧ y (σ i) ∈ W₂ ∧
      ∀ u ∈ U₂, ∀ v ∈ W₂, (c u v : ℝ) < (c (x i) (y (σ i)) : ℝ) + ε₀ := by
    intro i
    have hopen : IsOpen {p : α × β | (c p.1 p.2 : ℝ) < (c (x i) (y (σ i)) : ℝ) + ε₀} :=
      isOpen_lt hc_real continuous_const
    have hmem : (x i, y (σ i)) ∈
        {p : α × β | (c p.1 p.2 : ℝ) < (c (x i) (y (σ i)) : ℝ) + ε₀} := by
      change (c (x i) (y (σ i)) : ℝ) < (c (x i) (y (σ i)) : ℝ) + ε₀
      linarith
    obtain ⟨U₂, W₂, hU₂, hW₂, hx₂, hy₂, hsub⟩ := isOpen_prod_iff.mp hopen (x i) (y (σ i)) hmem
    exact ⟨U₂, W₂, hU₂, hW₂, hx₂, hy₂, fun u hu v hv ↦ hsub (Set.mk_mem_prod hu hv)⟩
  choose U₂ W₂ hU₂_open hW₂_open hxU₂ hyW₂ hU₂W₂ using hex₂
  let U : Fin n → Set α := fun i ↦ U₁ i ∩ U₂ i
  let V : Fin n → Set β := fun j ↦ V₁ j ∩ W₂ (σ.symm j)
  let W : Fin n → Set (α × β) := fun i ↦ U i ×ˢ V i
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (hU₁_open i).inter (hU₂_open i)
  have hV_open : ∀ j, IsOpen (V j) := fun j ↦ (hV₁_open j).inter (hW₂_open (σ.symm j))
  have hxU : ∀ i, x i ∈ U i := fun i ↦ ⟨hxU₁ i, hxU₂ i⟩
  have hyV : ∀ j, y j ∈ V j := fun j ↦
    ⟨hyV₁ j, by simpa only [Equiv.apply_symm_apply] using hyW₂ (σ.symm j)⟩
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦ (hU_open i).prod (hV_open i)
  have hW_meas : ∀ i, MeasurableSet (W i) := fun i ↦
    (hU_open i).measurableSet.prod (hV_open i).measurableSet
  have hxyW : ∀ i, (x i, y i) ∈ W i := fun i ↦ ⟨hxU i, hyV i⟩
  let δ_nn : ℝ≥0 := ⟨2 * (n : ℝ) * ε₀, by positivity⟩
  have hδ_nn_pos : 0 < δ_nn := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero]
    change 0 < 2 * (n : ℝ) * ε₀
    positivity
  let δ : ℝ≥0∞ := (δ_nn : ℝ≥0∞)
  have hδ_pos : 0 < δ := ENNReal.coe_pos.mpr hδ_nn_pos
  refine ⟨W, δ, hW_open, hW_meas, hxyW, hδ_pos, fun ω hω ↦ ?_⟩
  have hωW : ∀ i,
      ((ω i).1 ∈ U₁ i ∧ (ω i).1 ∈ U₂ i) ∧ ((ω i).2 ∈ V₁ i ∧ (ω i).2 ∈ W₂ (σ.symm i)) :=
    fun i ↦ hω i (Set.mem_univ i)
  have h1 : ∀ i : Fin n, (c (x i) (y i) : ℝ) - ε₀ ≤ (c (ω i).1 (ω i).2 : ℝ) :=
    fun i ↦ (hU₁V₁ i _ (hωW i).1.1 _ (hωW i).2.1).le
  have h2 : ∀ i : Fin n, (c (ω i).1 (ω (σ i)).2 : ℝ) ≤ (c (x i) (y (σ i)) : ℝ) + ε₀ := by
    intro i
    have hv : (ω (σ i)).2 ∈ W₂ i := by
      have h := (hωW (σ i)).2.2
      rwa [Equiv.symm_apply_apply] at h
    exact (hU₂W₂ i _ (hωW i).1.2 _ hv).le
  have hsum1 : ∑ i : Fin n, ((c (x i) (y i) : ℝ) - ε₀) ≤ ∑ i, (c (ω i).1 (ω i).2 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ h1 i
  have hsum2 : ∑ i, (c (ω i).1 (ω (σ i)).2 : ℝ) ≤
      ∑ i : Fin n, ((c (x i) (y (σ i)) : ℝ) + ε₀) :=
    Finset.sum_le_sum fun i _ ↦ h2 i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1 hsum2
  have h4n : 4 * (n : ℝ) * ε₀ =
      ∑ i, (c (x i) (y i) : ℝ) - ∑ i, (c (x i) (y (σ i)) : ℝ) := by
    dsimp only [ε₀]
    exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn_real_pos.ne')
  have hreal : ∑ i, (c (ω i).1 (ω (σ i)).2 : ℝ) + (δ_nn : ℝ) ≤
      ∑ i, (c (ω i).1 (ω i).2 : ℝ) := by
    change ∑ i, (c (ω i).1 (ω (σ i)).2 : ℝ) + 2 * (n : ℝ) * ε₀ ≤
      ∑ i, (c (ω i).1 (ω i).2 : ℝ)
    linarith
  dsimp only [δ]
  rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_sum]
  exact hreal

/-- **Villani Theorem 5.10 (necessary direction)**: Let `c : α → β → ℝ≥0` be a continuous
nonnegative cost on second-countable topological spaces with open sets measurable. If a coupling
`π ∈ ProbabilityMeasure.couplings μ ν` attains a finite optimal transport cost, then the
topological support `(π : Measure (α × β)).support` is `c`-cyclically monotone. -/
theorem isCCyclicallyMonotone_support_of_optimal
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β]
    [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    {c : α → β → ℝ≥0} (hc : Continuous (fun p : α × β ↦ c p.1 p.2))
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
    {π : ProbabilityMeasure (α × β)}
    (hπ : π ∈ ProbabilityMeasure.couplings μ ν)
    (hopt : ∫⁻ p, (c p.1 p.2 : ℝ≥0∞) ∂(π : Measure (α × β)) =
      ProbabilityMeasure.optimalTransportCost (fun p ↦ (c p.1 p.2 : ℝ≥0∞)) μ ν)
    (hfin : ∫⁻ p, (c p.1 p.2 : ℝ≥0∞) ∂(π : Measure (α × β)) < ⊤) :
    IsCCyclicallyMonotone (fun x y ↦ (c x y : ℝ≥0∞)) (π : Measure (α × β)).support := by
  intro n x y σ hsupp
  by_contra hnotle
  have hlt : ∑ i, (c (x i) (y (σ i)) : ℝ≥0∞) < ∑ i, (c (x i) (y i) : ℝ≥0∞) := lt_of_not_ge hnotle
  obtain ⟨W, δ, hW_open, hW_meas, hxyW, hδ_pos, hgap⟩ :=
    exists_open_box_gap_of_sum_lt hc hlt
  let m : Fin n → ℝ≥0∞ := fun i ↦ (π : Measure (α × β)) (W i)
  have hm_pos : ∀ i, 0 < m i := fun i ↦
    (Measure.mem_support_iff_forall _).mp (hsupp i) (W i) ((hW_open i).mem_nhds (hxyW i))
  have hm_ne_top : ∀ i, m i ≠ ⊤ := fun i ↦ measure_ne_top (π : Measure (α × β)) (W i)
  let πs : Fin n → Measure (α × β) :=
    fun i ↦ (m i)⁻¹ • (π : Measure (α × β)).restrict (W i)
  have : ∀ i, IsProbabilityMeasure (πs i) := fun i ↦
    ⟨by
      simp only [πs, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel (hm_pos i).ne' (hm_ne_top i)⟩
  have : ∀ i, SigmaFinite (πs i) := fun _ ↦ inferInstance
  have hπs_W : ∀ i, πs i (W i) = 1 := fun i ↦ by
    simp only [πs, smul_apply, smul_eq_mul, Measure.restrict_apply (hW_meas i), Set.inter_self]
    exact ENNReal.inv_mul_cancel (hm_pos i).ne' (hm_ne_top i)
  let P : Measure (Fin n → α × β) := Measure.pi πs
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure πs
  have hS_meas : MeasurableSet (Set.pi Set.univ W) :=
    MeasurableSet.pi Set.countable_univ fun i _ ↦ hW_meas i
  have hPS : P (Set.pi Set.univ W) = 1 := by
    dsimp only [P]
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ ↦ hπs_W i
  have hae_S : ∀ᵐ ω ∂P, ω ∈ Set.pi Set.univ W := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hS_meas).mpr hPS
  let g : Fin n → (Fin n → α × β) → α × β := fun i ω ↦ ((ω i).1, (ω (σ i)).2)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_snd.comp (measurable_pi_apply (σ i)))
  have hπs_eq : ∀ i, P.map (Function.eval i) = πs i := fun i ↦
    (measurePreserving_eval πs i).map_eq
  let η₁ : Measure (α × β) := ∑ i : Fin n, πs i
  let η₂ : Measure (α × β) := ∑ i : Fin n, P.map (g i)
  have hη₁_fst : η₁.fst = η₂.fst := by
    dsimp only [η₁, η₂]
    rw [Measure.fst, Measure.fst, Measure.map_finset_sum' measurable_fst.aemeasurable,
      Measure.map_finset_sum' measurable_fst.aemeasurable]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_map measurable_fst (hg_meas i), ← hπs_eq i,
      Measure.map_map measurable_fst (measurable_pi_apply i)]
    rfl
  have hη₁_snd : η₁.snd = η₂.snd := by
    dsimp only [η₁, η₂]
    rw [Measure.snd, Measure.snd, Measure.map_finset_sum' measurable_snd.aemeasurable,
      Measure.map_finset_sum' measurable_snd.aemeasurable]
    have hterm : ∀ i : Fin n, (P.map (g i)).map Prod.snd = (πs (σ i)).map Prod.snd := by
      intro i
      rw [Measure.map_map measurable_snd (hg_meas i), ← hπs_eq (σ i),
        Measure.map_map measurable_snd (measurable_pi_apply (σ i))]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    exact (Equiv.sum_comp σ (fun j ↦ (πs j).map Prod.snd)).symm
  let C : ℝ≥0∞ := ∑ i : Fin n, (m i)⁻¹
  have hC_ne_top : C ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.inv_ne_top.mpr (hm_pos i).ne'
  let C' : ℝ≥0∞ := C + 1
  have hC'_ne_top : C' ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC_ne_top, ENNReal.one_ne_top⟩
  have hC'_ne_zero : C' ≠ 0 := fun h ↦ one_ne_zero (add_eq_zero.mp h).2
  let ε : ℝ≥0∞ := C'⁻¹
  have hε_pos : 0 < ε := ENNReal.inv_pos.mpr hC'_ne_top
  have hεC_le : ε * C ≤ 1 := by
    calc ε * C ≤ ε * C' := mul_le_mul_right le_self_add ε
      _ = 1 := ENNReal.inv_mul_cancel hC'_ne_zero hC'_ne_top
  have hle : ε • η₁ ≤ (π : Measure (α × β)) := by
    rw [Measure.le_iff']
    intro s
    calc (ε • η₁) s
        = ε * ∑ i : Fin n, πs i s := by simp only [η₁, smul_apply, smul_eq_mul, sum_apply]
      _ ≤ ε * ∑ i : Fin n, (m i)⁻¹ * (π : Measure (α × β)) s := by
          refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) ε
          simp only [πs, smul_apply, smul_eq_mul]
          exact mul_le_mul_right (Measure.restrict_le_self s) _
      _ = (ε * C) * (π : Measure (α × β)) s := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ 1 * (π : Measure (α × β)) s := mul_le_mul_left hεC_le _
      _ = (π : Measure (α × β)) s := one_mul _
  have hπ' : (π : Measure (α × β)).IsCoupling (μ : Measure α) (ν : Measure β) := hπ
  have : IsFiniteMeasure (ε • η₁) := isFiniteMeasure_of_le (π : Measure (α × β)) hle
  let π'm : Measure (α × β) := ((π : Measure (α × β)) - ε • η₁) + ε • η₂
  have hπ'm_coupl : π'm.IsCoupling (μ : Measure α) (ν : Measure β) := by
    constructor
    · have hcancel : ((π : Measure (α × β)) - ε • η₁ + ε • η₁).fst = (μ : Measure α) := by
        rw [Measure.sub_add_cancel_of_le hle, hπ'.fst_eq]
      rw [Measure.fst_add] at hcancel
      change (((π : Measure (α × β)) - ε • η₁) + ε • η₂).fst = (μ : Measure α)
      rw [Measure.fst_add]
      have hsmul : (ε • η₂).fst = (ε • η₁).fst := by
        rw [Measure.fst, Measure.fst, Measure.map_smul ε measurable_fst.aemeasurable,
          Measure.map_smul ε measurable_fst.aemeasurable]
        exact congrArg (ε • ·) hη₁_fst.symm
      rw [hsmul, hcancel]
    · have hcancel : ((π : Measure (α × β)) - ε • η₁ + ε • η₁).snd = (ν : Measure β) := by
        rw [Measure.sub_add_cancel_of_le hle, hπ'.snd_eq]
      rw [Measure.snd_add] at hcancel
      change (((π : Measure (α × β)) - ε • η₁) + ε • η₂).snd = (ν : Measure β)
      rw [Measure.snd_add]
      have hsmul : (ε • η₂).snd = (ε • η₁).snd := by
        rw [Measure.snd, Measure.snd, Measure.map_smul ε measurable_snd.aemeasurable,
          Measure.map_smul ε measurable_snd.aemeasurable]
        exact congrArg (ε • ·) hη₁_snd.symm
      rw [hsmul, hcancel]
  let π' : ProbabilityMeasure (α × β) := ⟨π'm, hπ'm_coupl.isProbabilityMeasure⟩
  have hπ'_mem : π' ∈ ProbabilityMeasure.couplings μ ν := hπ'm_coupl
  let f : α × β → ℝ≥0∞ := fun p ↦ (c p.1 p.2 : ℝ≥0∞)
  have hf_meas : Measurable f := (ENNReal.continuous_coe.comp hc).measurable
  have hint_η₁ : ∫⁻ p, f p ∂η₁ = ∫⁻ ω, ∑ i : Fin n, f (ω i) ∂P := by
    simp only [η₁, lintegral_finsetSum_measure]
    rw [lintegral_finsetSum (s := Finset.univ) (f := fun (i : Fin n) (ω : Fin n → α × β) ↦ f (ω i))
      fun i _ ↦ hf_meas.comp (measurable_pi_apply i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hπs_eq i, lintegral_map hf_meas (measurable_pi_apply i)]
  have hint_η₂ : ∫⁻ p, f p ∂η₂ = ∫⁻ ω, ∑ i : Fin n, f (g i ω) ∂P := by
    simp only [η₂, lintegral_finsetSum_measure]
    rw [lintegral_finsetSum (s := Finset.univ)
      (f := fun (i : Fin n) (ω : Fin n → α × β) ↦ f (g i ω))
      fun i _ ↦ hf_meas.comp (hg_meas i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_map hf_meas (hg_meas i)]
  have hint_gap : (∫⁻ p, f p ∂η₂) + δ ≤ ∫⁻ p, f p ∂η₁ := by
    rw [hint_η₁, hint_η₂]
    calc (∫⁻ ω, ∑ i : Fin n, f (g i ω) ∂P) + δ
        = (∫⁻ ω, ∑ i : Fin n, f (g i ω) ∂P) + ∫⁻ _, δ ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ ω, ((∑ i : Fin n, f (g i ω)) + δ) ∂P :=
          (lintegral_add_right _ measurable_const).symm
      _ ≤ ∫⁻ ω, ∑ i : Fin n, f (ω i) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_S] with ω hω
          exact hgap ω hω
  have hεη₁_lt_top : ε * ∫⁻ p, f p ∂η₁ < ⊤ := by
    calc ε * ∫⁻ p, f p ∂η₁
        = ∫⁻ p, f p ∂(ε • η₁) := by rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ∫⁻ p, f p ∂(π : Measure (α × β)) := lintegral_mono' hle le_rfl
      _ < ⊤ := hfin
  have hεη₂_lt : ε * ∫⁻ p, f p ∂η₂ < ε * ∫⁻ p, f p ∂η₁ := by
    have hmul : ε * ∫⁻ p, f p ∂η₂ + ε * δ ≤ ε * ∫⁻ p, f p ∂η₁ := by
      rw [← mul_add]
      exact mul_le_mul_right hint_gap ε
    have hne_top : ε * ∫⁻ p, f p ∂η₂ ≠ ⊤ :=
      ne_top_of_le_ne_top hεη₁_lt_top.ne (le_self_add.trans hmul)
    have hεδ_pos : 0 < ε * δ := ENNReal.mul_pos hε_pos.ne' hδ_pos.ne'
    exact (ENNReal.lt_add_right hne_top hεδ_pos.ne').trans_le hmul
  have hpi'_add : (∫⁻ p, f p ∂π'm) + ε * ∫⁻ p, f p ∂η₁ =
      (∫⁻ p, f p ∂(π : Measure (α × β))) + ε * ∫⁻ p, f p ∂η₂ := by
    calc (∫⁻ p, f p ∂π'm) + ε * ∫⁻ p, f p ∂η₁
        = (∫⁻ p, f p ∂((π : Measure (α × β)) - ε • η₁)) +
            ε * ∫⁻ p, f p ∂η₂ + ε * ∫⁻ p, f p ∂η₁ := by
          simp only [π'm, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      _ = ((∫⁻ p, f p ∂((π : Measure (α × β)) - ε • η₁)) +
            ε * ∫⁻ p, f p ∂η₁) + ε * ∫⁻ p, f p ∂η₂ := add_right_comm _ _ _
      _ = (∫⁻ p, f p ∂(((π : Measure (α × β)) - ε • η₁) + ε • η₁)) +
            ε * ∫⁻ p, f p ∂η₂ := by
          simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      _ = (∫⁻ p, f p ∂(π : Measure (α × β))) + ε * ∫⁻ p, f p ∂η₂ := by
          rw [Measure.sub_add_cancel_of_le hle]
  have hopt_le : ∫⁻ p, f p ∂(π : Measure (α × β)) ≤ ∫⁻ p, f p ∂π'm := by
    change ∫⁻ p, (c p.1 p.2 : ℝ≥0∞) ∂(π : Measure (α × β)) ≤ _
    rw [hopt]
    exact ProbabilityMeasure.optimalTransportCost_le hπ'_mem
  have hle_sum : (∫⁻ p, f p ∂(π : Measure (α × β))) + ε * ∫⁻ p, f p ∂η₁ ≤
      (∫⁻ p, f p ∂π'm) + ε * ∫⁻ p, f p ∂η₁ :=
    add_le_add hopt_le le_rfl
  rw [hpi'_add] at hle_sum
  exact not_lt_of_ge hle_sum (ENNReal.add_lt_add_left hfin.ne hεη₂_lt)

end CCyclicalMonotonicity

section EuclideanRockafellar

/-- A subset `Γ ⊆ E × E` of a real inner product space is (Euclidean) cyclically monotone if for
every finite family `(x i, y i) ∈ Γ` and every permutation `σ`,
`∑ i, inner ℝ (x i) (y (σ i)) ≤ ∑ i, inner ℝ (x i) (y i)`. -/
def IsEuclideanCyclicallyMonotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ : Set (E × E)) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → E) (σ : Equiv.Perm (Fin n)),
    (∀ i, (x i, y i) ∈ Γ) → ∑ i, inner ℝ (x i) (y (σ i)) ≤ ∑ i, inner ℝ (x i) (y i)

/-- On a real inner product space `E`, cyclical monotonicity with respect to the quadratic cost
`(x, y) ↦ edist x y ^ (2 : ℝ)` is equivalent to `IsEuclideanCyclicallyMonotone`. -/
theorem isCCyclicallyMonotone_edist_rpow_two_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Γ : Set (E × E)) :
    IsCCyclicallyMonotone (fun x y : E ↦ edist x y ^ (2 : ℝ)) Γ ↔
      IsEuclideanCyclicallyMonotone Γ := by
  have hterm : ∀ u v : E, edist u v ^ (2 : ℝ) = ((nnDist u v ^ 2 : ℝ≥0) : ℝ≥0∞) := fun u v ↦ by
    rw [ENNReal.rpow_two, eDist_nnDist, ENNReal.coe_pow]
  constructor
  · intro h n x y σ hmem
    have hcost := h n x y σ hmem
    simp_rw [hterm, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_pow, coe_nnDist, dist_eq_norm,
      norm_sub_sq_real] at hcost
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcost
    have hy : ∑ i : Fin n, ‖y (σ i)‖ ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ ‖y i‖ ^ 2)
    linarith
  · intro h n x y σ hmem
    have hinner := h n x y σ hmem
    simp_rw [hterm, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_pow, coe_nnDist, dist_eq_norm,
      norm_sub_sq_real]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hy : ∑ i : Fin n, ‖y (σ i)‖ ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ ‖y i‖ ^ 2)
    linarith

/-- Adding `1` to `i.castSucc` in `Fin (k + 1)` yields `i.succ`. -/
private lemma fin_castSucc_add_one {k : ℕ} (i : Fin k) :
    i.castSucc + (1 : Fin (k + 1)) = i.succ := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one']
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos m)),
      Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]

/-- Adding `1` to `Fin.last k` in `Fin (k + 1)` wraps around to `0`. -/
private lemma fin_last_add_one (k : ℕ) : Fin.last k + (1 : Fin (k + 1)) = 0 := by
  cases k with
  | zero => exact Fin.ext (by simp)
  | succ m =>
    ext
    simp only [Fin.val_add, Fin.val_last, Fin.val_zero, Fin.val_one']
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos m)), Nat.mod_self]

/-- Moving a finite real summand across an `EReal` inequality preserves equivalence. -/
private lemma ereal_add_coe_le_iff {a b : EReal} {r : ℝ} :
    a + (r : EReal) ≤ b ↔ a ≤ b + ((-r : ℝ) : EReal) := by
  cases a with
  | bot => simp
  | top =>
    cases b with
    | bot => simp
    | coe _ => simp
    | top => simp
  | coe _ =>
    cases b with
    | bot => simp
    | coe _ =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    | top => simp

/-- Cyclic-chain form of Euclidean cyclical monotonicity: along any cycle in `Γ`,
`∑ i : Fin (k + 1), inner ℝ (p i).2 ((p (i + 1)).1 - (p i).1) ≤ 0`. -/
private lemma IsEuclideanCyclicallyMonotone.cycle_sum_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Set (E × E)} (hΓ : IsEuclideanCyclicallyMonotone Γ)
    {k : ℕ} (p : Fin (k + 1) → E × E) (hp : ∀ i, p i ∈ Γ) :
    ∑ i : Fin (k + 1), inner ℝ (p i).2 ((p (i + 1)).1 - (p i).1) ≤ 0 := by
  let e : Equiv.Perm (Fin (k + 1)) := Equiv.addRight (1 : Fin (k + 1))
  have hperm : ∑ i : Fin (k + 1), inner ℝ (p i).2 (p (i + 1)).1 ≤
      ∑ i : Fin (k + 1), inner ℝ (p i).2 (p i).1 := by
    have h1 : ∑ i : Fin (k + 1), inner ℝ (p i).2 (p (i + 1)).1 =
        ∑ j : Fin (k + 1), inner ℝ (p j).1 (p (e.symm j)).2 := by
      calc ∑ i : Fin (k + 1), inner ℝ (p i).2 (p (i + 1)).1
          = ∑ i : Fin (k + 1), inner ℝ (p (e i)).1 (p i).2 :=
            Finset.sum_congr rfl fun i _ ↦ real_inner_comm (p (e i)).1 (p i).2
        _ = ∑ j : Fin (k + 1), inner ℝ (p (e (e.symm j))).1 (p (e.symm j)).2 :=
            (Equiv.sum_comp e.symm (fun i ↦ inner ℝ (p (e i)).1 (p i).2)).symm
        _ = ∑ j : Fin (k + 1), inner ℝ (p j).1 (p (e.symm j)).2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Equiv.apply_symm_apply]
    have h2 : ∑ i : Fin (k + 1), inner ℝ (p i).2 (p i).1 =
        ∑ j : Fin (k + 1), inner ℝ (p j).1 (p j).2 :=
      Finset.sum_congr rfl fun j _ ↦ real_inner_comm (p j).1 (p j).2
    rw [h1, h2]
    exact hΓ (k + 1) (fun j ↦ (p j).1) (fun j ↦ (p j).2) e.symm hp
  have hsub : ∑ i : Fin (k + 1), inner ℝ (p i).2 ((p (i + 1)).1 - (p i).1) =
      (∑ i : Fin (k + 1), inner ℝ (p i).2 (p (i + 1)).1) -
        ∑ i : Fin (k + 1), inner ℝ (p i).2 (p i).1 := by
    simp_rw [inner_sub_right]
    rw [Finset.sum_sub_distrib]
  rw [hsub]
  exact sub_nonpos.mpr hperm

/-- The affine function associated with a finite chain `p : Fin (k + 1) → E × E` in Rockafellar's
potential construction. -/
private def rockafellarChainVal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (p : Fin (k + 1) → E × E) (x : E) : ℝ :=
  (∑ i : Fin k, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1)) +
    inner ℝ (p (Fin.last k)).2 (x - (p (Fin.last k)).1)

/-- **Rockafellar's Theorem (Rockafellar 1970, Theorem 24.8)**: Every Euclidean cyclically monotone
set `Γ ⊆ E × E` is contained in the subdifferential of a proper, lower semicontinuous, convex
function `ψ : E → EReal`. -/
theorem IsEuclideanCyclicallyMonotone.exists_convex_potential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Set (E × E)} (hΓ : IsEuclideanCyclicallyMonotone Γ) :
    ∃ ψ : E → EReal,
      (∃ x₀, ψ x₀ = 0) ∧
      (∀ x, ψ x ≠ ⊥) ∧
      LowerSemicontinuous ψ ∧
      Convex ℝ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} ∧
      ∀ x y, (x, y) ∈ Γ → ∀ z : E, ψ x + (inner ℝ y (z - x) : EReal) ≤ ψ z := by
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨⟨x₀, y₀⟩, h₀⟩
  · refine ⟨fun _ ↦ 0, ⟨0, rfl⟩, fun _ ↦ EReal.zero_ne_bot, lowerSemicontinuous_const, ?_, ?_⟩
    · intro p hp q hq a b ha hb hab
      change (0 : EReal) ≤ ((a • p + b • q).2 : EReal)
      have hp' : (0 : ℝ) ≤ p.2 := by simpa only [Set.mem_ofPred_eq, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] using hp
      have hq' : (0 : ℝ) ≤ q.2 := by simpa only [Set.mem_ofPred_eq, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] using hq
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
        smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hp') (mul_nonneg hb hq')
    · intro _ _ h; exact False.elim h
  let ψ : E → EReal := fun x ↦
    ⨆ (k : ℕ) (p : Fin (k + 1) → E × E) (_ : p 0 = (x₀, y₀) ∧ ∀ i, p i ∈ Γ),
      (rockafellarChainVal k p x : EReal)
  have hle_ψ : ∀ (k : ℕ) (p : Fin (k + 1) → E × E),
      (p 0 = (x₀, y₀) ∧ ∀ i, p i ∈ Γ) → ∀ x, (rockafellarChainVal k p x : EReal) ≤ ψ x :=
    fun k p hp x ↦ le_iSup_of_le k (le_iSup_of_le p (le_iSup_of_le hp le_rfl))
  refine ⟨ψ, ⟨x₀, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hsum : rockafellarChainVal k p x₀ =
          ∑ j : Fin (k + 1), inner ℝ (p j).2 ((p (j + 1)).1 - (p j).1) := by
        rw [Fin.sum_univ_castSucc, rockafellarChainVal]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fin_castSucc_add_one]
        · rw [fin_last_add_one, hp.1]
      rw [hsum]
      exact hΓ.cycle_sum_nonpos p hp.2
    · have h0 : rockafellarChainVal 0 (fun _ ↦ (x₀, y₀)) x₀ = 0 := by
        simp [rockafellarChainVal]
      have hle := hle_ψ 0 (fun _ ↦ (x₀, y₀)) ⟨rfl, fun _ ↦ h₀⟩ x₀
      rwa [h0, EReal.coe_zero] at hle
  · intro x
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (hle_ψ 0 (fun _ ↦ (x₀, y₀)) ⟨rfl, fun _ ↦ h₀⟩ x)
  · refine lowerSemicontinuous_iSup fun k ↦ lowerSemicontinuous_iSup fun p ↦
      lowerSemicontinuous_iSup fun _ ↦ ?_
    refine Continuous.lowerSemicontinuous (EReal.continuous_coe_iff.mpr ?_)
    unfold rockafellarChainVal
    exact continuous_const.add
      (continuous_inner.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
  · rintro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ a b ha hb hab
    change ψ (a • u₁ + b • u₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
    refine iSup_le fun k ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    rw [EReal.coe_le_coe_iff]
    have hu₁ : rockafellarChainVal k p u₁ ≤ t₁ :=
      EReal.coe_le_coe_iff.mp ((hle_ψ k p hp u₁).trans h₁)
    have hu₂ : rockafellarChainVal k p u₂ ≤ t₂ :=
      EReal.coe_le_coe_iff.mp ((hle_ψ k p hp u₂).trans h₂)
    have haff : rockafellarChainVal k p (a • u₁ + b • u₂) =
        a * rockafellarChainVal k p u₁ + b * rockafellarChainVal k p u₂ := by
      unfold rockafellarChainVal
      have hsub : a • u₁ + b • u₂ - (p (Fin.last k)).1 =
          a • (u₁ - (p (Fin.last k)).1) + b • (u₂ - (p (Fin.last k)).1) := by
        calc a • u₁ + b • u₂ - (p (Fin.last k)).1
            = a • u₁ + b • u₂ - (a + b) • (p (Fin.last k)).1 := by rw [hab, one_smul]
          _ = a • (u₁ - (p (Fin.last k)).1) + b • (u₂ - (p (Fin.last k)).1) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
      rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hconst :
          ∑ i : Fin k, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1) =
          (a + b) * ∑ i : Fin k, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1) := by
        rw [hab, one_mul]
      linarith
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
  · intro x y hxy z
    rw [ereal_add_coe_le_iff]
    refine iSup_le fun k ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    rw [← ereal_add_coe_le_iff, ← EReal.coe_add]
    let p' : Fin (k + 2) → E × E := Fin.snoc p (x, y)
    have hp'0 : p' 0 = (x₀, y₀) := by
      simpa only [p', Fin.snoc_apply_zero] using hp.1
    have hp'mem : ∀ j : Fin (k + 2), p' j ∈ Γ := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [p', Fin.snoc_last] using hxy
      · simpa only [p', Fin.snoc_castSucc] using hp.2 i
    have hval : rockafellarChainVal (k + 1) p' z =
        rockafellarChainVal k p x + inner ℝ y (z - x) := by
      unfold rockafellarChainVal
      rw [Fin.sum_univ_castSucc]
      have hsum : ∑ i : Fin k,
            inner ℝ (p' i.castSucc.castSucc).2
              ((p' i.castSucc.succ).1 - (p' i.castSucc.castSucc).1) =
          ∑ i : Fin k, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : p' i.castSucc.castSucc = p i.castSucc := by
          simp only [p', Fin.snoc_castSucc]
        have h2 : p' i.castSucc.succ = p i.succ := by
          have hs : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
          rw [hs]
          simp only [p', Fin.snoc_castSucc]
        rw [h1, h2]
      have hlast1 : p' (Fin.last k).castSucc = p (Fin.last k) := by
        simp only [p', Fin.snoc_castSucc]
      have hlast2 : p' (Fin.last k).succ = (x, y) := by
        have hs : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
        rw [hs]
        simp only [p', Fin.snoc_last]
      have hlast3 : p' (Fin.last (k + 1)) = (x, y) := by
        simp only [p', Fin.snoc_last]
      rw [hsum, hlast1, hlast2, hlast3]
    rw [← hval]
    exact hle_ψ (k + 1) p' ⟨hp'0, hp'mem⟩ z

end EuclideanRockafellar

end MeasureTheory
