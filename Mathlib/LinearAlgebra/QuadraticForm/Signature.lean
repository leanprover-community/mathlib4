/-
Copyright (c) 2026 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Signature of a quadratic form

We define the signature of a quadratic form over a linearly ordered field, and show that it can be
computed from any sum-of-squares representation.

## Main results and definitions

* `QuadraticForm.sigPos`, `QuadraticForm.sigNeg`: for a quadratic form `Q`, the maximal dimension
  of a subspace on which `Q` is positive-definite (resp. negative-definite).
* `QuadraticForm.sigPos_of_equiv_weightedSumOfSquares`,
  `QuadraticForm.sigNeg_of_equiv_weightedSumOfSquares`: for any isomorphism from `Q` to a
  weighted sum of squares, `Q.sigPos` and `Q.sigNeg` are the number of positive and negative
  weights. (This is the uniqueness part of *Sylvester's law of inertia*; the existence is
  `QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared` in file
  `Mathlib.LinearAlgebra.QuadraticForm.Real`.)

## Acknowledgements

This file is based on work carried out by Sina Keller, Philipp Schumann, and Nicolas Trutmann in
the course of their studies at ETH Zürich.
-/

open Finset QuadraticMap

public noncomputable section

variable {R M M' : Type*} [AddCommGroup M] [AddCommGroup M']

section LinearOrder

variable [CommRing R] [LinearOrder R] [Module R M] (Q : QuadraticForm R M)
  [Module R M'] {Q' : QuadraticForm R M'} {V : Submodule R M}

section Equiv
variable {Q}

@[simp] lemma QuadraticMap.IsometryEquiv.map_posDef_iff (e : IsometryEquiv Q Q') :
    (Q'.restrict (V.map e.toLinearMap)).PosDef ↔ (Q.restrict V).PosDef := by
  simp [PosDef, -Submodule.mem_map_equiv]

@[simp] lemma QuadraticMap.IsometryEquiv.map_negDef_iff (e : IsometryEquiv Q Q') :
    ((-Q').restrict (V.map e.toLinearMap)).PosDef ↔ ((-Q).restrict V).PosDef := by
  simp [PosDef, -Submodule.mem_map_equiv]

end Equiv

open scoped Classical in
/-- For quadratic forms on finite-dimensional spaces, the maximal finrank of a positive-definite
subspace of `M`. (Defined as `0` if `M` is infinite-dimensional). -/
/-
Note the proof of nonemptiness needed for `max'` is a little fiddly since we are not assuming
`Nontrivial R`, and the `⊥` submodule of a module over the zero ring has finrank 1, not 0.
-/
def sigPos : ℕ := max' {r ∈ Iic (Module.finrank R M) |
    ∃ V : Submodule R M, Module.finrank R V = r ∧ (Q.restrict V).PosDef}
  ⟨Module.finrank R (⊥ : Submodule R M), by
    simp only [mem_filter, mem_Iic]
    refine ⟨?_, ⟨⊥, rfl, fun x hx' ↦ (hx' <| Subsingleton.elim x 0).elim⟩⟩
    nontriviality R
    simp [finrank_bot]⟩

lemma sigPos_le_finrank : sigPos Q ≤ Module.finrank R M := by
  classical
  exact mem_Iic.mp <| mem_of_mem_filter _ <| max'_mem _ _

/-- Defining property of `sigPos`. -/
lemma sigPos_isGreatest [Module.Finite R M] [StrongRankCondition R] : IsGreatest
    {r | ∃ V : Submodule R M, Module.finrank R V = r ∧ (Q.restrict V).PosDef} (sigPos Q) := by
  classical
  refine ⟨(mem_filter.mp <| max'_mem _ _).2, ?_⟩
  rintro - ⟨V, rfl, hV⟩
  apply le_max'
  rw [mem_filter, mem_Iic]
  exact ⟨V.finrank_le, V, rfl, hV⟩

lemma exists_finrank_eq_sigPos_and_posDef [Module.Finite R M] [StrongRankCondition R] :
    ∃ V : Submodule R M, Module.finrank R V = sigPos Q ∧ (Q.restrict V).PosDef :=
  (sigPos_isGreatest Q).1

lemma le_sigPos_of_posDef [Module.Finite R M] [StrongRankCondition R]
    {V : Submodule R M} (hV : (Q.restrict V).PosDef) :
    Module.finrank R V ≤ sigPos Q :=
  (sigPos_isGreatest Q).2 ⟨V, by tauto⟩

/-- For quadratic forms on finite-dimensional spaces, the maximal finrank of a negative-definite
subspace of `M`. (Defined as `0` if `M` is infinite-dimensional). -/
def sigNeg : ℕ := sigPos (-Q)

/-- Defining property of `sigNeg`. -/
lemma sigNeg_isGreatest [Module.Finite R M] [StrongRankCondition R] : IsGreatest
    {r | ∃ V : Submodule R M, Module.finrank R V = r ∧ ((-Q).restrict V).PosDef} (sigNeg Q) :=
  sigPos_isGreatest (-Q)

lemma exists_finrank_eq_sigNeg_and_negDef [Module.Finite R M] [StrongRankCondition R] :
    ∃ V : Submodule R M, Module.finrank R V = sigNeg Q ∧ ((-Q).restrict V).PosDef :=
  exists_finrank_eq_sigPos_and_posDef (-Q)

lemma le_sigNeg_of_negDef [Module.Finite R M] [StrongRankCondition R]
    {V : Submodule R M} (hV : ((-Q).restrict V).PosDef) :
    Module.finrank R V ≤ sigNeg Q :=
  le_sigPos_of_posDef (-Q) hV

variable {Q}

@[simp] lemma sigPos_neg : sigPos (-Q) = sigNeg Q := by rfl -- `by` needed since def not exposed

@[simp] lemma sigNeg_neg : sigNeg (-Q) = sigPos Q := by rw [← sigPos_neg, neg_neg]

set_option backward.isDefEq.respectTransparency false in
lemma QuadraticMap.Equivalent.sigPos_eq (h : Equivalent Q Q') : sigPos Q = sigPos Q' := by
  obtain ⟨e⟩ := h
  unfold sigPos
  congr! with j
  · exact e.toLinearEquiv.finrank_eq
  · apply (Submodule.orderIsoMapComap e.toLinearEquiv).exists_congr
    intro V
    refine .and ?_ (IsometryEquiv.map_posDef_iff _).symm
    rw [← (e.finrank_map_eq _)]
    rfl

lemma QuadraticMap.Equivalent.sigNeg_eq (h : Equivalent Q Q') : sigNeg Q = sigNeg Q' :=
  sigPos_eq <| match h with | ⟨e⟩ => ⟨e, by simp⟩

end LinearOrder

section Field
namespace QuadraticForm

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
  [Module 𝕜 M] {Q : QuadraticForm 𝕜 M}

/-- Key lemma for Sylvester's law of inertia: the sum of `sigPos Q` and the dimension of any
negative-semidefinite subspace is bounded above by the dimension of the whole space. -/
lemma sigPos_add_finrank_le_of_nonpos [FiniteDimensional 𝕜 M]
    {V : Subspace 𝕜 M} (hV : ∀ x ∈ V, Q x ≤ 0) :
    sigPos Q + Module.finrank 𝕜 V ≤ Module.finrank 𝕜 M := by
  obtain ⟨Vp, hr, hVp⟩ := exists_finrank_eq_sigPos_and_posDef Q
  rw [← hr]
  apply Submodule.finrank_add_finrank_le_of_disjoint
  intro W hWp hWm
  rw [le_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx'
  have := hVp ⟨x, hWp hx⟩ (by simpa using hx')
  have := hV x (hWm hx)
  grind [restrict_apply]

@[simp]
lemma sigPos_zero [FiniteDimensional 𝕜 M] : sigPos (0 : QuadraticForm 𝕜 M) = 0 := by
  apply Nat.eq_zero_of_le_zero
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (0 : QuadraticForm 𝕜 M)
  rw [← hV]
  have hbot : V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have := hpos ⟨x, hx⟩ (by simpa using hx0)
    simp at this
  simp [hbot]

@[simp]
lemma sigNeg_zero [FiniteDimensional 𝕜 M] : sigNeg (0 : QuadraticForm 𝕜 M) = 0 := by
  rw [sigNeg, neg_zero, sigPos_zero]

lemma sigPos_eq_finrank_iff_posDef [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M) :
    sigPos Q = Module.finrank 𝕜 M ↔ Q.PosDef := by
  constructor
  · intro h x hx
    obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (hV.trans h)
    have hmem : x ∈ V := htop.symm ▸ Submodule.mem_top
    exact hpos ⟨x, hmem⟩ (by simpa using hx)
  · intro hpos
    apply le_antisymm (sigPos_le_finrank Q)
    have htop : (Q.restrict (⊤ : Submodule 𝕜 M)).PosDef := fun v hv =>
      hpos v.val (by simpa using hv)
    simpa [finrank_top] using le_sigPos_of_posDef Q htop

lemma sigNeg_eq_finrank_iff_negDef [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M) :
    sigNeg Q = Module.finrank 𝕜 M ↔ (-Q).PosDef :=
  sigPos_eq_finrank_iff_posDef (-Q)

variable {ι : Type*} [Fintype ι] {w : ι → 𝕜} [IsStrictOrderedRing 𝕜]

private lemma posDef_spanSubset (s : Set ι) (hs : ∀ i ∈ s, 0 < w i) :
    (weightedSumSquares 𝕜 w).restrict (Pi.spanSubset 𝕜 s) |>.PosDef := by
  intro ⟨v, hv⟩ hv'
  rw [restrict_apply, weightedSumSquares_apply]
  apply sum_pos'
  · intro i _
    by_cases hi : i ∈ s
    · exact smul_nonneg (hs i hi).le (mul_self_nonneg _)
    · simp [Pi.mem_spanSubset_iff.mp hv i hi]
  · simp only [ne_eq, Submodule.mk_eq_zero, funext_iff, not_forall, Pi.zero_apply] at hv'
    obtain ⟨i, hi⟩ := hv'
    refine ⟨i, mem_univ _, ?_⟩
    have : i ∈ s := by
      contrapose hi
      exact Pi.mem_spanSubset_iff.mp hv i hi
    exact smul_pos (hs i this) (mul_self_pos.mpr hi)

private lemma negSemidef_spanSubset (s : Set ι) (hs : ∀ i ∈ s, w i ≤ 0) :
    ∀ x ∈ Pi.spanSubset 𝕜 s, (weightedSumSquares 𝕜 w) x ≤ 0 := by
  intro x hx
  simp only [weightedSumSquares_apply, smul_eq_mul]
  apply sum_nonpos
  intro i _
  by_cases hi : i ∈ s
  · exact mul_nonpos_of_nonpos_of_nonneg (hs i hi) (mul_self_nonneg _)
  · rw [Pi.mem_spanSubset_iff.mp hx i hi, mul_zero, mul_zero]

/-- Key lemma for Sylvester's law of inertia: compute the signature of a weighted sum of squares. -/
lemma sigPos_weightedSumSquares :
    sigPos (weightedSumSquares 𝕜 w) = {i | 0 < w i}.ncard := by
  let p : Set ι := {i | 0 < w i}
  let m : Set ι := {i | w i ≤ 0}
  convert_to sigPos _ = p.ncard
  have : p.ncard + m.ncard = Nat.card ι := by
    convert Set.ncard_add_ncard_compl p
    ext
    grind
  have : p.ncard ≤ sigPos (weightedSumSquares 𝕜 w) :=
    (sigPos_isGreatest _).2 ⟨Pi.spanSubset 𝕜 p, Pi.dim_spanSubset,
      posDef_spanSubset p (by grind)⟩
  suffices sigPos (weightedSumSquares 𝕜 w) + m.ncard ≤ Nat.card ι by lia
  simpa [Nat.card_eq_fintype_card] using
    sigPos_add_finrank_le_of_nonpos <| negSemidef_spanSubset m fun _ hi ↦ hi

lemma sigNeg_weightedSumSquares :
    sigNeg (weightedSumSquares 𝕜 w) = {i | w i < 0}.ncard := by
  simp only [sigNeg]
  convert sigPos_weightedSumSquares (w := -w) using 2
  · ext; simp
  · simp

private lemma sigPos_add_sigNeg_add_radical₁ :
    sigPos (weightedSumSquares 𝕜 w) + sigNeg (weightedSumSquares 𝕜 w) +
      Module.finrank 𝕜 (weightedSumSquares 𝕜 w).radical = Nat.card ι := by
  rw [radical_weightedSumSquares, sigPos_weightedSumSquares, sigNeg_weightedSumSquares,
    Pi.dim_spanSubset]
  calc {i | 0 < w i}.ncard + {i | w i < 0}.ncard + {i | w i = 0}.ncard
  _ = {i | 0 < w i}.ncard + {i | w i ≤ 0}.ncard := by
    rw [add_assoc, add_left_cancel_iff, ← Set.ncard_union_eq]
    · congr! 1
      ext
      grind
    · grind [disjoint_iff_ne]
  _ = Set.univ.ncard := by
    rw [← Set.ncard_union_eq]
    · congr! 1
      ext
      grind [le_iff_lt_or_eq]
    · grind [disjoint_iff_ne]
  _ = Nat.card ι := Set.ncard_univ _

lemma sigPos_add_sigNeg_add_radical [FiniteDimensional 𝕜 M] :
    sigPos Q + sigNeg Q + Module.finrank 𝕜 Q.radical = Module.finrank 𝕜 M := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w, e⟩ := Q.equivalent_weightedSumSquares
  rw [e.sigPos_eq, e.sigNeg_eq, e.rank_radical_eq]
  convert QuadraticForm.sigPos_add_sigNeg_add_radical₁ (w := w)
  exact Eq.symm (Nat.card_fin (Module.finrank 𝕜 M))

/-- Uniqueness part of *Sylvester's law of inertia* (positive part):
for any weighted sum of squares equivalent to `Q`,
the number of strictly positive weights is equal to `sigPos Q`. -/
lemma sigPos_of_equiv_weightedSumSquares (hQ : Equivalent Q (weightedSumSquares 𝕜 w)) :
    sigPos Q = {i | 0 < w i}.ncard := by
  rw [hQ.sigPos_eq]
  exact sigPos_weightedSumSquares

/-- Uniqueness part of *Sylvester's law of inertia* (negative part):
for any weighted sum of squares equivalent to `Q`,
the number of strictly negative weights is equal to `sigNeg Q`. -/
lemma sigNeg_of_equiv_weightedSumSquares (hQ : Equivalent Q (weightedSumSquares 𝕜 w)) :
    sigNeg Q = {i | w i < 0}.ncard := by
  rw [hQ.sigNeg_eq]
  exact sigNeg_weightedSumSquares

lemma sigPos_add_sigNeg_le_finrank [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M) :
    sigPos Q + sigNeg Q ≤ Module.finrank 𝕜 M := by
  have := sigPos_add_sigNeg_add_radical (Q := Q)
  omega

lemma sigPos_smul_of_pos [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M) {a : 𝕜}
    (ha : 0 < a) : sigPos (a • Q) = sigPos Q := by
  have hiff : ∀ V : Submodule 𝕜 M, ((a • Q).restrict V).PosDef ↔ (Q.restrict V).PosDef :=
    fun V => ⟨fun h v hv => pos_of_mul_pos_right (by simpa using h v hv) ha.le,
      fun h v hv => by simpa using mul_pos ha (h v hv)⟩
  apply le_antisymm
  · obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (a • Q)
    rw [← hV]
    exact le_sigPos_of_posDef Q ((hiff V).mp hpos)
  · obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hV]
    exact le_sigPos_of_posDef (a • Q) ((hiff V).mpr hpos)

lemma sigPos_smul_of_neg [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M) {a : 𝕜}
    (ha : a < 0) : sigPos (a • Q) = sigNeg Q := by
  have : a • Q = (-a) • (-Q) := by ext x; simp
  rw [this, sigPos_smul_of_pos (-Q) (neg_pos.mpr ha), sigPos_neg]

lemma sigNeg_smul_of_pos [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M) {a : 𝕜}
    (ha : 0 < a) : sigNeg (a • Q) = sigNeg Q := by
  have h : -(a • Q) = a • (-Q) := by ext x; simp
  rw [sigNeg, h, sigPos_smul_of_pos (-Q) ha, sigPos_neg]

lemma sigNeg_smul_of_neg [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M) {a : 𝕜}
    (ha : a < 0) : sigNeg (a • Q) = sigPos Q := by
  have h : -(a • Q) = a • (-Q) := by ext x; simp
  rw [sigNeg, h, sigPos_smul_of_neg (-Q) ha, sigNeg_neg]

/-- Additivity of positive signature under orthogonal direct sum `Q₁.prod Q₂`. -/
lemma sigPos_prod [Module 𝕜 M'] [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 M']
    (Q₁ : QuadraticForm 𝕜 M) (Q₂ : QuadraticForm 𝕜 M') :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w₁, ⟨e₁⟩⟩ := Q₁.equivalent_weightedSumSquares
  obtain ⟨w₂, ⟨e₂⟩⟩ := Q₂.equivalent_weightedSumSquares
  have he : (Q₁.prod Q₂).Equivalent (weightedSumSquares 𝕜 (Sum.elim w₁ w₂)) := by
    refine ⟨(e₁.prod e₂).trans
      { toLinearEquiv := (LinearEquiv.sumArrowLequivProdArrow _ _ 𝕜 𝕜).symm
        map_app' := fun p => by
          rw [QuadraticMap.prod_apply, weightedSumSquares_apply, weightedSumSquares_apply,
            weightedSumSquares_apply, Fintype.sum_sum_type]
          rfl }⟩
  rw [sigPos_of_equiv_weightedSumSquares he,
      sigPos_of_equiv_weightedSumSquares ⟨e₁⟩,
      sigPos_of_equiv_weightedSumSquares ⟨e₂⟩]
  have hset : {i : Fin (Module.finrank 𝕜 M) ⊕ Fin (Module.finrank 𝕜 M') |
      0 < Sum.elim w₁ w₂ i} =
      (Sum.inl '' {i | 0 < w₁ i}) ∪ (Sum.inr '' {j | 0 < w₂ j}) := by
    ext (i | j) <;> simp
  rw [hset,
      Set.ncard_union_eq (Set.disjoint_left.mpr
        (by rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩; cases h)),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Additivity of negative signature under orthogonal direct sum `Q₁.prod Q₂`. -/
lemma sigNeg_prod [Module 𝕜 M'] [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 M']
    (Q₁ : QuadraticForm 𝕜 M) (Q₂ : QuadraticForm 𝕜 M') :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  have hneg : -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
    ext ⟨x, y⟩; simp [QuadraticMap.prod_apply, add_comm]
  rw [sigNeg, hneg, sigPos_prod, sigPos_neg, sigPos_neg]

end QuadraticForm
