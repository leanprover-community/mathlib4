/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Yury Kudryashov
-/
module

public import Mathlib.Topology.Order.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Bounded monotone sequences converge

In this file we prove a few theorems of the form “if the range of a monotone function `f : ι → α`
admits a least upper bound `a`, then `f x` tends to `a` as `x → ∞`”, as well as version of this
statement for (conditionally) complete lattices that use `⨆ x, f x` instead of `IsLUB`.

These theorems work for linear orders with order topologies as well as their products (both in terms
of `Prod` and in terms of function types). In order to reduce code duplication, we introduce two
typeclasses (one for the property formulated above and one for the dual property), prove theorems
assuming one of these typeclasses, and provide instances for linear orders and their products.

We also prove some "inverse" results: if `f n` is a monotone sequence and `a` is its limit,
then `f n ≤ a` for all `n`.

## Tags

monotone convergence
-/

public section

open Filter Set Function
open scoped Topology

variable {X β : Type*}

/-- We say that `X` is a `SupConvergenceClass` if the following holds. Let `f : ι → X` be a
monotone function, let `a : X` be a least upper bound of `Set.range f`. Then `f x` tends to `𝓝 a`
as `x → ∞` (formally, at the filter `Filter.atTop`). We require this for `ι = (s : Set X)`,
`f = (↑)` in the definition, then prove it for any `f` in `tendsto_atTop_isLUB`.

This property holds for linear orders with order topology as well as their products. -/
class SupConvergenceClass (X : Type*) [Preorder X] [TopologicalSpace X] : Prop where
  /-- proof that a monotone function tends to `𝓝 a` as `x → ∞` -/
  tendsto_coe_atTop_isLUB :
    ∀ (a : X) (s : Set X), IsLUB s a → Tendsto ((↑) : s → X) atTop (𝓝 a)

/-- We say that `X` is an `InfConvergenceClass` if the following holds. Let `f : ι → X` be a
monotone function, let `a : X` be a greatest lower bound of `Set.range f`. Then `f x` tends to `𝓝 a`
as `x → -∞` (formally, at the filter `Filter.atBot`). We require this for `ι = (s : Set X)`,
`f = (↑)` in the definition, then prove it for any `f` in `tendsto_atBot_isGLB`.

This property holds for linear orders with order topology as well as their products. -/
class InfConvergenceClass (X : Type*) [Preorder X] [TopologicalSpace X] : Prop where
  /-- proof that a monotone function tends to `𝓝 a` as `x → -∞` -/
  tendsto_coe_atBot_isGLB :
    ∀ (a : X) (s : Set X), IsGLB s a → Tendsto ((↑) : s → X) atBot (𝓝 a)

instance OrderDual.supConvergenceClass [Preorder X] [TopologicalSpace X] [InfConvergenceClass X] :
    SupConvergenceClass Xᵒᵈ :=
  ⟨‹InfConvergenceClass X›.tendsto_coe_atBot_isGLB⟩

instance OrderDual.infConvergenceClass [Preorder X] [TopologicalSpace X] [SupConvergenceClass X] :
    InfConvergenceClass Xᵒᵈ :=
  ⟨‹SupConvergenceClass X›.tendsto_coe_atTop_isLUB⟩

-- see Note [lower instance priority]
instance (priority := 100) LinearOrder.supConvergenceClass [TopologicalSpace X] [LinearOrder X]
    [OrderTopology X] : SupConvergenceClass X := by
  refine ⟨fun a s ha => tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · rcases ha.exists_between hb with ⟨c, hcs, bc, bca⟩
    lift c to s using hcs
    exact (eventually_ge_atTop c).mono fun x hx => bc.trans_le hx
  · exact Eventually.of_forall fun x => (ha.1 x.property).trans_lt hb

-- see Note [lower instance priority]
instance (priority := 100) LinearOrder.infConvergenceClass [TopologicalSpace X] [LinearOrder X]
    [OrderTopology X] : InfConvergenceClass X :=
  show InfConvergenceClass Xᵒᵈᵒᵈ from OrderDual.infConvergenceClass

section

variable {ι : Type*} [Preorder ι] [TopologicalSpace X]

section IsLUB

variable [Preorder X] [SupConvergenceClass X] {f : ι → X} {a : X}

theorem tendsto_atTop_isLUB (h_mono : Monotone f) (ha : IsLUB (Set.range f) a) :
    Tendsto f atTop (𝓝 a) := by
  suffices Tendsto (rangeFactorization f) atTop atTop from
    (SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ ha).comp this
  exact h_mono.rangeFactorization.tendsto_atTop_atTop fun b => b.property.imp fun a ha => ha.ge

theorem tendsto_atBot_isLUB (h_anti : Antitone f) (ha : IsLUB (Set.range f) a) :
    Tendsto f atBot (𝓝 a) := by convert! tendsto_atTop_isLUB h_anti.dual_left ha using 1

end IsLUB

section IsGLB

variable [Preorder X] [InfConvergenceClass X] {f : ι → X} {a : X}

theorem tendsto_atBot_isGLB (h_mono : Monotone f) (ha : IsGLB (Set.range f) a) :
    Tendsto f atBot (𝓝 a) := by convert! tendsto_atTop_isLUB h_mono.dual ha.dual using 1

theorem tendsto_atTop_isGLB (h_anti : Antitone f) (ha : IsGLB (Set.range f) a) :
    Tendsto f atTop (𝓝 a) := by convert! tendsto_atBot_isLUB h_anti.dual ha.dual using 1

end IsGLB

section CiSup

section ConditionallyCompletePartialOrder

variable [ConditionallyCompletePartialOrderSup X] [SupConvergenceClass X] {f : ι → X}

theorem tendsto_atTop_ciSup (h_mono : Monotone f) (hbdd : BddAbove <| range f) :
    Tendsto f atTop (𝓝 (⨆ i, f i)) := by
  obtain (h | h) := eq_or_ne atTop (⊥ : Filter ι)
  · simp [h]
  · obtain ⟨h₁, h₂⟩ := Filter.atTop_neBot_iff.mp ⟨h⟩
    exact tendsto_atTop_isLUB h_mono <|
      h_mono.directed_le.directedOn_range.isLUB_csSup (Set.range_nonempty f) hbdd

theorem tendsto_atBot_ciSup (h_anti : Antitone f) (hbdd : BddAbove <| range f) :
    Tendsto f atBot (𝓝 (⨆ i, f i)) := by convert! tendsto_atTop_ciSup h_anti.dual hbdd.dual using 1

end ConditionallyCompletePartialOrder

section ConditionallyCompleteLattice

theorem tendsto_finsetSup_ciSup {ι} [ConditionallyCompleteLattice X] [OrderBot X]
    [SupConvergenceClass X] {a : ι → X} (ha : BddAbove (range a)) :
    Tendsto (fun F : Finset ι => F.sup a) atTop (𝓝 (⨆ i, a i)) := by
  simpa [ciSup_eq_ciSup_finset ha] using
    tendsto_atTop_ciSup (Finset.monotone_sup a) ha.range_finsetSup

end ConditionallyCompleteLattice

end CiSup

section CiInf

section ConditionallyCompletePartialOrder

variable [ConditionallyCompletePartialOrderInf X] [InfConvergenceClass X] {f : ι → X}

theorem tendsto_atBot_ciInf (h_mono : Monotone f) (hbdd : BddBelow <| range f) :
    Tendsto f atBot (𝓝 (⨅ i, f i)) := by convert! tendsto_atTop_ciSup h_mono.dual hbdd.dual using 1

theorem tendsto_atTop_ciInf (h_anti : Antitone f) (hbdd : BddBelow <| range f) :
    Tendsto f atTop (𝓝 (⨅ i, f i)) := by convert! tendsto_atBot_ciSup h_anti.dual hbdd.dual using 1

end ConditionallyCompletePartialOrder

section ConditionallyCompleteLattice

theorem tendsto_finsetInf_ciInf {ι} [ConditionallyCompleteLattice X] [OrderTop X]
    [InfConvergenceClass X] {a : ι → X} (ha : BddBelow (range a)) :
    Tendsto (fun F : Finset ι => F.inf a) atTop (𝓝 (⨅ i, a i)) :=
  tendsto_finsetSup_ciSup (X := Xᵒᵈ) ha

end ConditionallyCompleteLattice

end CiInf

section iSup

variable [CompleteLattice X] [SupConvergenceClass X] {f : ι → X}

theorem tendsto_atTop_iSup (h_mono : Monotone f) : Tendsto f atTop (𝓝 (⨆ i, f i)) :=
  tendsto_atTop_ciSup h_mono (OrderTop.bddAbove _)

theorem tendsto_finsetSup_iSup {ι} (a : ι → X) :
    Tendsto (fun F : Finset ι => F.sup a) atTop (𝓝 (⨆ i, a i)) :=
  tendsto_finsetSup_ciSup (OrderTop.bddAbove _)

theorem tendsto_atBot_iSup (h_anti : Antitone f) : Tendsto f atBot (𝓝 (⨆ i, f i)) :=
  tendsto_atBot_ciSup h_anti (OrderTop.bddAbove _)

end iSup

section iInf

variable [CompleteLattice X] [InfConvergenceClass X] {f : ι → X}

theorem tendsto_atBot_iInf (h_mono : Monotone f) : Tendsto f atBot (𝓝 (⨅ i, f i)) :=
  tendsto_atBot_ciInf h_mono (OrderBot.bddBelow _)

theorem tendsto_finsetInf_iInf {ι} (a : ι → X) :
    Tendsto (fun F : Finset ι => F.inf a) atTop (𝓝 (⨅ i, a i)) :=
  tendsto_finsetSup_iSup (X := Xᵒᵈ) a

theorem tendsto_atTop_iInf (h_anti : Antitone f) : Tendsto f atTop (𝓝 (⨅ i, f i)) :=
  tendsto_atTop_ciInf h_anti (OrderBot.bddBelow _)

end iInf

end

instance Prod.supConvergenceClass
    [Preorder X] [Preorder β] [TopologicalSpace X] [TopologicalSpace β]
    [SupConvergenceClass X] [SupConvergenceClass β] : SupConvergenceClass (X × β) := by
  constructor
  rintro ⟨a, b⟩ s h
  rw [isLUB_prod, ← range_domRestrict, ← range_domRestrict] at h
  have A : Tendsto (fun x : s => (x : X × β).1) atTop (𝓝 a) :=
    tendsto_atTop_isLUB (monotone_fst.domRestrict s) h.1
  have B : Tendsto (fun x : s => (x : X × β).2) atTop (𝓝 b) :=
    tendsto_atTop_isLUB (monotone_snd.domRestrict s) h.2
  exact A.prodMk_nhds B

instance [Preorder X] [Preorder β] [TopologicalSpace X] [TopologicalSpace β] [InfConvergenceClass X]
    [InfConvergenceClass β] : InfConvergenceClass (X × β) :=
  show InfConvergenceClass (Xᵒᵈ × βᵒᵈ)ᵒᵈ from OrderDual.infConvergenceClass

instance Pi.supConvergenceClass
    {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, SupConvergenceClass (X i)] : SupConvergenceClass (∀ i, X i) := by
  refine ⟨fun f s h => ?_⟩
  simp only [isLUB_pi, ← range_domRestrict] at h
  exact tendsto_pi_nhds.2 fun i => tendsto_atTop_isLUB ((monotone_eval _).domRestrict _) (h i)

instance Pi.infConvergenceClass
    {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, InfConvergenceClass (X i)] : InfConvergenceClass (∀ i, X i) :=
  show InfConvergenceClass (∀ i, (X i)ᵒᵈ)ᵒᵈ from OrderDual.infConvergenceClass

instance Pi.supConvergenceClass' {ι : Type*} [Preorder X] [TopologicalSpace X]
    [SupConvergenceClass X] : SupConvergenceClass (ι → X) :=
  supConvergenceClass

instance Pi.infConvergenceClass' {ι : Type*} [Preorder X] [TopologicalSpace X]
    [InfConvergenceClass X] : InfConvergenceClass (ι → X) :=
  Pi.infConvergenceClass

theorem tendsto_atTop_of_monotone {ι X : Type*} [Preorder ι] [TopologicalSpace X]
    [ConditionallyCompleteLinearOrder X] [OrderTopology X] {f : ι → X} (h_mono : Monotone f) :
    Tendsto f atTop atTop ∨ ∃ l, Tendsto f atTop (𝓝 l) := by
  classical
  exact if H : BddAbove (range f) then Or.inr ⟨_, tendsto_atTop_ciSup h_mono H⟩
  else Or.inl <| tendsto_atTop_atTop_of_monotone' h_mono H

theorem tendsto_atTop_of_antitone {ι X : Type*} [Preorder ι] [TopologicalSpace X]
    [ConditionallyCompleteLinearOrder X] [OrderTopology X] {f : ι → X} (h_mono : Antitone f) :
    Tendsto f atTop atBot ∨ ∃ l, Tendsto f atTop (𝓝 l) :=
  tendsto_atTop_of_monotone (X := Xᵒᵈ) h_mono

theorem tendsto_atBot_of_monotone {ι X : Type*} [Preorder ι] [TopologicalSpace X]
    [ConditionallyCompleteLinearOrder X] [OrderTopology X] {f : ι → X} (h_mono : Monotone f) :
    Tendsto f atBot atBot ∨ ∃ l, Tendsto f atBot (𝓝 l) :=
  tendsto_atTop_of_monotone (ι := ιᵒᵈ) (X := Xᵒᵈ) h_mono.dual

theorem tendsto_atBot_of_antitone {ι X : Type*} [Preorder ι] [TopologicalSpace X]
    [ConditionallyCompleteLinearOrder X] [OrderTopology X] {f : ι → X} (h_mono : Antitone f) :
    Tendsto f atBot atTop ∨ ∃ l, Tendsto f atBot (𝓝 l) :=
  tendsto_atTop_of_antitone (ι := ιᵒᵈ) (X := Xᵒᵈ) h_mono.dual

theorem tendsto_iff_tendsto_subseq_of_monotone {ι₁ ι₂ X : Type*} [SemilatticeSup ι₁] [Preorder ι₂]
    [Nonempty ι₁] [TopologicalSpace X] [ConditionallyCompleteLinearOrder X] [OrderTopology X]
    [NoMaxOrder X] {f : ι₂ → X} {φ : ι₁ → ι₂} {l : X} (hf : Monotone f)
    (hg : Tendsto φ atTop atTop) : Tendsto f atTop (𝓝 l) ↔ Tendsto (f ∘ φ) atTop (𝓝 l) := by
  constructor <;> intro h
  · exact h.comp hg
  · rcases tendsto_atTop_of_monotone hf with (h' | ⟨l', hl'⟩)
    · exact (not_tendsto_atTop_of_tendsto_nhds h (h'.comp hg)).elim
    · rwa [tendsto_nhds_unique h (hl'.comp hg)]

theorem tendsto_iff_tendsto_subseq_of_antitone {ι₁ ι₂ X : Type*} [SemilatticeSup ι₁] [Preorder ι₂]
    [Nonempty ι₁] [TopologicalSpace X] [ConditionallyCompleteLinearOrder X] [OrderTopology X]
    [NoMinOrder X] {f : ι₂ → X} {φ : ι₁ → ι₂} {l : X} (hf : Antitone f)
    (hg : Tendsto φ atTop atTop) : Tendsto f atTop (𝓝 l) ↔ Tendsto (f ∘ φ) atTop (𝓝 l) :=
  tendsto_iff_tendsto_subseq_of_monotone (X := Xᵒᵈ) hf hg

/-! The next family of results, such as `isLUB_of_tendsto_atTop` and `iSup_eq_of_tendsto`, are
converses to the standard fact that bounded monotone functions converge. They state, that if a
monotone function `f` tends to `a` along `Filter.atTop`, then that value `a` is a least upper bound
for the range of `f`.

Related theorems above (`IsLUB.isLUB_of_tendsto`, `IsGLB.isGLB_of_tendsto` etc) cover the case
when `f x` tends to `a` as `x` tends to some point `b` in the domain. -/

theorem Monotone.ge_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsDirectedOrder β] {f : β → X} {a : X} (hf : Monotone f)
    (ha : Tendsto f atTop (𝓝 a)) (b : β) :
    f b ≤ a :=
  haveI : Nonempty β := Nonempty.intro b
  _root_.ge_of_tendsto ha ((eventually_ge_atTop b).mono fun _ hxy => hf hxy)

theorem Monotone.le_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsCodirectedOrder β] {f : β → X} {a : X} (hf : Monotone f)
    (ha : Tendsto f atBot (𝓝 a)) (b : β) :
    a ≤ f b :=
  hf.dual.ge_of_tendsto ha b

theorem Antitone.le_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsDirectedOrder β] {f : β → X} {a : X} (hf : Antitone f)
    (ha : Tendsto f atTop (𝓝 a)) (b : β) :
    a ≤ f b :=
  hf.dual_right.ge_of_tendsto ha b

theorem Antitone.ge_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsCodirectedOrder β] {f : β → X} {a : X} (hf : Antitone f)
    (ha : Tendsto f atBot (𝓝 a)) (b : β) :
    f b ≤ a :=
  hf.dual_right.le_of_tendsto ha b

/- Strict versions of the above theorems. These require `b` not to be a maximal (resp. minimal)
element of `β`, which holds for every `b` when `β` has no maximal (resp. minimal) element. -/
theorem StrictMono.gt_of_tendsto_of_not_isMax [TopologicalSpace X] [Preorder X]
    [OrderClosedTopology X] [Preorder β] [IsDirectedOrder β] {f : β → X} {a : X}
    (hf : StrictMono f) (ha : Tendsto f atTop (𝓝 a)) {b : β} (hb : ¬IsMax b) :
    f b < a := by
  have : Nonempty β := ⟨b⟩
  obtain ⟨c, hbc⟩ := not_isMax_iff.mp hb
  refine (hf hbc).trans_le ?_
  by_cases hc : IsMax c
  · -- `c` is a top element, so `f c` lies in every neighbourhood of `a`
    have : pure c ≤ (atTop : Filter β) := by simp [hc.isTop.atTop_eq]
    exact ge_of_tendsto (ha.mono_left this) (eventually_pure.2 le_rfl)
  · obtain ⟨d, hcd⟩ := not_isMax_iff.mp hc
    exact ge_of_tendsto ha <| (eventually_ge_atTop d).mono fun _ hx ↦ (hf (hcd.trans_le hx)).le

theorem StrictMono.lt_of_tendsto_of_not_isMin [TopologicalSpace X] [Preorder X]
    [OrderClosedTopology X] [Preorder β] [IsCodirectedOrder β] {f : β → X} {a : X}
    (hf : StrictMono f) (ha : Tendsto f atBot (𝓝 a)) {b : β} (hb : ¬IsMin b) :
    a < f b :=
  hf.dual.gt_of_tendsto_of_not_isMax ha hb

theorem StrictAnti.lt_of_tendsto_of_not_isMax [TopologicalSpace X] [Preorder X]
    [OrderClosedTopology X] [Preorder β] [IsDirectedOrder β] {f : β → X} {a : X}
    (hf : StrictAnti f) (ha : Tendsto f atTop (𝓝 a)) {b : β} (hb : ¬IsMax b) :
    a < f b :=
  hf.dual_right.gt_of_tendsto_of_not_isMax ha hb

theorem StrictAnti.gt_of_tendsto_of_not_isMin [TopologicalSpace X] [Preorder X]
    [OrderClosedTopology X] [Preorder β] [IsCodirectedOrder β] {f : β → X} {a : X}
    (hf : StrictAnti f) (ha : Tendsto f atBot (𝓝 a)) {b : β} (hb : ¬IsMin b) :
    f b < a :=
  hf.dual_right.lt_of_tendsto_of_not_isMin ha hb

theorem StrictMono.gt_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsDirectedOrder β] [NoMaxOrder β] {f : β → X} {a : X} (hf : StrictMono f)
    (ha : Tendsto f atTop (𝓝 a)) (b : β) :
    f b < a :=
  hf.gt_of_tendsto_of_not_isMax ha (not_isMax b)

theorem StrictMono.lt_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsCodirectedOrder β] [NoMinOrder β] {f : β → X} {a : X} (hf : StrictMono f)
    (ha : Tendsto f atBot (𝓝 a)) (b : β) :
    a < f b :=
  hf.lt_of_tendsto_of_not_isMin ha (not_isMin b)

theorem StrictAnti.lt_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsDirectedOrder β] [NoMaxOrder β] {f : β → X} {a : X} (hf : StrictAnti f)
    (ha : Tendsto f atTop (𝓝 a)) (b : β) :
    a < f b :=
  hf.lt_of_tendsto_of_not_isMax ha (not_isMax b)

theorem StrictAnti.gt_of_tendsto [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsCodirectedOrder β] [NoMinOrder β] {f : β → X} {a : X} (hf : StrictAnti f)
    (ha : Tendsto f atBot (𝓝 a)) (b : β) :
    f b < a :=
  hf.gt_of_tendsto_of_not_isMin ha (not_isMin b)

theorem isLUB_of_tendsto_atTop [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsDirectedOrder β] [Nonempty β] {f : β → X} {a : X} (hf : Monotone f)
    (ha : Tendsto f atTop (𝓝 a)) : IsLUB (Set.range f) a := by
  constructor
  · rintro _ ⟨b, rfl⟩
    exact hf.ge_of_tendsto ha b
  · exact fun _ hb => le_of_tendsto' ha fun x => hb (Set.mem_range_self x)

theorem isGLB_of_tendsto_atBot [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsCodirectedOrder β] [Nonempty β] {f : β → X} {a : X} (hf : Monotone f)
    (ha : Tendsto f atBot (𝓝 a)) : IsGLB (Set.range f) a :=
  isLUB_of_tendsto_atTop (X := Xᵒᵈ) (β := βᵒᵈ) hf.dual ha

theorem isLUB_of_tendsto_atBot [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsCodirectedOrder β] [Nonempty β] {f : β → X} {a : X} (hf : Antitone f)
    (ha : Tendsto f atBot (𝓝 a)) : IsLUB (Set.range f) a :=
  isLUB_of_tendsto_atTop (X := X) (β := βᵒᵈ) hf.dual_left ha

theorem isGLB_of_tendsto_atTop [TopologicalSpace X] [Preorder X] [OrderClosedTopology X]
    [Preorder β] [IsDirectedOrder β] [Nonempty β] {f : β → X} {a : X} (hf : Antitone f)
    (ha : Tendsto f atTop (𝓝 a)) : IsGLB (Set.range f) a :=
  isGLB_of_tendsto_atBot (X := X) (β := βᵒᵈ) hf.dual_left ha

theorem iSup_eq_of_tendsto {X β} [TopologicalSpace X] [CompleteLinearOrder X] [OrderTopology X]
    [Nonempty β] [SemilatticeSup β] {f : β → X} {a : X} (hf : Monotone f) :
    Tendsto f atTop (𝓝 a) → iSup f = a :=
  tendsto_nhds_unique (tendsto_atTop_iSup hf)

theorem iInf_eq_of_tendsto {X} [TopologicalSpace X] [CompleteLinearOrder X] [OrderTopology X]
    [Nonempty β] [SemilatticeSup β] {f : β → X} {a : X} (hf : Antitone f) :
    Tendsto f atTop (𝓝 a) → iInf f = a :=
  tendsto_nhds_unique (tendsto_atTop_iInf hf)

theorem iSup_eq_iSup_subseq_of_monotone {ι₁ ι₂ α : Type*} [Preorder ι₂] [CompleteLattice α]
    {l : Filter ι₁} [l.NeBot] {f : ι₂ → α} {φ : ι₁ → ι₂} (hf : Monotone f)
    (hφ : Tendsto φ l atTop) : ⨆ i, f i = ⨆ i, f (φ i) :=
  le_antisymm
    (iSup_mono' fun i =>
      Exists.imp (fun j (hj : i ≤ φ j) => hf hj) (hφ.eventually <| eventually_ge_atTop i).exists)
    (iSup_mono' fun i => ⟨φ i, le_rfl⟩)

theorem iSup_eq_iSup_subseq_of_antitone {ι₁ ι₂ α : Type*} [Preorder ι₂] [CompleteLattice α]
    {l : Filter ι₁} [l.NeBot] {f : ι₂ → α} {φ : ι₁ → ι₂} (hf : Antitone f)
    (hφ : Tendsto φ l atBot) : ⨆ i, f i = ⨆ i, f (φ i) :=
  le_antisymm
    (iSup_mono' fun i =>
      Exists.imp (fun j (hj : φ j ≤ i) => hf hj) (hφ.eventually <| eventually_le_atBot i).exists)
    (iSup_mono' fun i => ⟨φ i, le_rfl⟩)

theorem iInf_eq_iInf_subseq_of_monotone {ι₁ ι₂ α : Type*} [Preorder ι₂] [CompleteLattice α]
    {l : Filter ι₁} [l.NeBot] {f : ι₂ → α} {φ : ι₁ → ι₂} (hf : Monotone f)
    (hφ : Tendsto φ l atBot) : ⨅ i, f i = ⨅ i, f (φ i) :=
  iSup_eq_iSup_subseq_of_monotone hf.dual hφ

theorem iInf_eq_iInf_subseq_of_antitone {ι₁ ι₂ α : Type*} [Preorder ι₂] [CompleteLattice α]
    {l : Filter ι₁} [l.NeBot] {f : ι₂ → α} {φ : ι₁ → ι₂} (hf : Antitone f)
    (hφ : Tendsto φ l atTop) : ⨅ i, f i = ⨅ i, f (φ i) :=
  iSup_eq_iSup_subseq_of_antitone hf.dual hφ
