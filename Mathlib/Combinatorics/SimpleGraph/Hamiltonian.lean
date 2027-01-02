/-
Copyright (c) 2023 Bhavik Mehta, Rishi Mehta, Linus Sommer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Rishi Mehta, Linus Sommer, Yue Sun, Snir Broshi
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Hamiltonian Graphs

In this file we introduce Hamiltonian paths, cycles and graphs.

## Main definitions

* `SimpleGraph.Walk.IsHamiltonian`: Predicate for a walk to be Hamiltonian.
* `SimpleGraph.Walk.IsHamiltonianCycle`: Predicate for a walk to be a Hamiltonian cycle.
* `SimpleGraph.IsHamiltonian`: Predicate for a graph to be Hamiltonian.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
variable {β : Type*} [DecidableEq β] {H : SimpleGraph β}
variable {a b v : α} {p : G.Walk a b} {f : G →g H}

namespace Walk

/-- A Hamiltonian path is a walk `p` that visits every vertex exactly once. Note that while
this definition doesn't contain that `p` is a path, `p.isPath` gives that. -/
def IsHamiltonian (p : G.Walk a b) : Prop := ∀ a, p.support.count a = 1

theorem isHamiltonian_map (hf : Function.Bijective f) :
    (p.map f).IsHamiltonian ↔ p.IsHamiltonian := by
  simp [IsHamiltonian, hf.surjective.forall, hf.injective]

protected alias ⟨_, IsHamiltonian.map⟩ := isHamiltonian_map

@[simp]
theorem isHamiltonian_mapLe {H} (hle : G ≤ H) : (p.mapLe hle).IsHamiltonian ↔ p.IsHamiltonian :=
  isHamiltonian_map <| Function.bijective_id

protected alias ⟨_, IsHamiltonian.mapLe⟩ := isHamiltonian_mapLe

/-- A Hamiltonian path visits every vertex. -/
@[simp] lemma IsHamiltonian.mem_support (hp : p.IsHamiltonian) (c : α) : c ∈ p.support :=
  p.support.one_le_count_iff.mp <| hp c |>.symm.le

/-- Hamiltonian paths are paths. -/
lemma IsHamiltonian.isPath (hp : p.IsHamiltonian) : p.IsPath :=
  IsPath.mk' <| List.nodup_iff_count_le_one.2 (le_of_eq <| hp ·)

/-- A path whose support contains every vertex is Hamiltonian. -/
lemma IsPath.isHamiltonian_of_mem (hp : p.IsPath) (hp' : ∀ w, w ∈ p.support) :
    p.IsHamiltonian := fun _ ↦
  le_antisymm (List.nodup_iff_count_le_one.1 hp.support_nodup _) (List.count_pos_iff.2 (hp' _))

lemma IsPath.isHamiltonian_iff (hp : p.IsPath) : p.IsHamiltonian ↔ ∀ w, w ∈ p.support :=
  ⟨(·.mem_support), hp.isHamiltonian_of_mem⟩

theorem isHamiltonian_iff_isPath_and_forall_mem_support :
    p.IsHamiltonian ↔ p.IsPath ∧ ∀ w, w ∈ p.support :=
  ⟨fun hp ↦ ⟨hp.isPath, hp.mem_support⟩, fun hp ↦ hp.left.isHamiltonian_of_mem hp.right⟩

theorem IsHamiltonian.connected (hp : p.IsHamiltonian) : G.Connected where
  preconnected u v := reachable_of_mem_support (hp.mem_support u) (hp.mem_support v)
  nonempty := ⟨a⟩

theorem IsHamiltonian.of_subsingleton [Subsingleton α] : p.IsHamiltonian := by
  intro v
  rw [nil_iff_support_eq.mp p.nil_of_subsingleton, Subsingleton.elim v a, List.count_singleton_self]

/-- If a path `p` is Hamiltonian then the graph has finitely many vertices. -/
@[instance_reducible]
protected def IsHamiltonian.fintype (hp : p.IsHamiltonian) : Fintype α where
  elems := p.support.toFinset
  complete x := List.mem_toFinset.mpr (mem_support hp x)

/-- If a path `p` is Hamiltonian then the graph has finitely many vertices. -/
protected lemma IsHamiltonian.finite (hp : p.IsHamiltonian) : Finite α := by
  have := hp.fintype; infer_instance

@[simp] lemma not_isHamiltonian_of_infinite [h : Infinite α] : ¬ p.IsHamiltonian := by
  contrapose! h; exact h.finite

section
variable [Fintype α]

/-- The support of a Hamiltonian walk is the entire vertex set. -/
lemma IsHamiltonian.toFinset_support (hp : p.IsHamiltonian) : p.support.toFinset = Finset.univ := by
  simp [eq_univ_iff_forall, hp]

omit [Fintype α] in
theorem IsHamiltonian.setOfPred_support (hp : p.IsHamiltonian) : {v | v ∈ p.support} = Set.univ :=
  Set.eq_univ_iff_forall.mpr hp.mem_support

@[deprecated (since := "2026-07-09")]
alias IsHamiltonian.setOf_support := IsHamiltonian.setOfPred_support

theorem IsHamiltonian.length_add_one_eq (hp : p.IsHamiltonian) : p.length + 1 = Fintype.card α := by
  rw [← length_support, ← List.sum_toFinset_count_eq_length, Finset.sum_congr rfl fun _ _ ↦ hp _,
    ← card_eq_sum_ones, hp.toFinset_support, card_univ]

/-- The length of a Hamiltonian path is one less than the number of vertices of the graph. -/
lemma IsHamiltonian.length_eq (hp : p.IsHamiltonian) : p.length = Fintype.card α - 1 :=
  eq_tsub_of_add_eq hp.length_add_one_eq

/-- The length of the support of a Hamiltonian path equals the number of vertices of the graph. -/
lemma IsHamiltonian.length_support (hp : p.IsHamiltonian) : p.support.length = Fintype.card α := by
  simp [hp.length_add_one_eq]

end

/-- If a path `p` is Hamiltonian, then `p.support.get` defines an equivalence between
`Fin p.support.length` and `α`. -/
@[simps!]
def IsHamiltonian.supportGetEquiv (hp : p.IsHamiltonian) : Fin p.support.length ≃ α :=
  p.support.getEquivOfForallCountEqOne hp

/-- If a path `p` is Hamiltonian, then `p.getVert` defines an equivalence between
`Fin p.support.length` and `α`. -/
@[simps]
def IsHamiltonian.getVertEquiv (hp : p.IsHamiltonian) : Fin p.support.length ≃ α where
  toFun := p.getVert ∘ Fin.val
  invFun := hp.supportGetEquiv.invFun
  left_inv := p.getVert_comp_val_eq_get_support ▸ hp.supportGetEquiv.left_inv
  right_inv := p.getVert_comp_val_eq_get_support ▸ hp.supportGetEquiv.right_inv

theorem isHamiltonian_iff_support_get_bijective : p.IsHamiltonian ↔ p.support.get.Bijective :=
  p.support.get_bijective_iff.symm

theorem IsHamiltonian.getVert_surjective (hp : p.IsHamiltonian) : p.getVert.Surjective :=
  .of_comp <| p.getVert_comp_val_eq_get_support ▸
    isHamiltonian_iff_support_get_bijective.mp hp |>.surjective

omit [DecidableEq β] in
theorem IsHamiltonian.injective_of_isPath_map (hp : p.IsHamiltonian) (h : (p.map f).IsPath) :
    Function.Injective f := by
  rw [← Set.injOn_univ, ← hp.setOfPred_support]
  exact h.injOn_support_of_isPath_map

lemma isHamiltonian_iff_isPath_and_length_eq [Fintype α] :
    p.IsHamiltonian ↔ p.IsPath ∧ p.length = Fintype.card α - 1 := by
  by_cases! h : IsEmpty α
  · exact h.elim' a
  refine ⟨fun h ↦ ⟨h.isPath, h.length_eq⟩, fun ⟨hp, h⟩ ↦ ?_⟩
  have := p.isPath_iff_injective_get_support.mp hp
  refine isHamiltonian_iff_support_get_bijective.mpr ⟨this, this.surjective_of_finite ?_⟩
  refine (Fintype.equivFinOfCardEq ?_).symm
  simp_rw [length_support, h, Nat.sub_one_add_one Fintype.card_ne_zero]

theorem isHamiltonian_iff_finite_and_isPath_and_length_eq :
    p.IsHamiltonian ↔ Finite α ∧ p.IsPath ∧ p.length = Nat.card α - 1 := by
  rcases finite_or_infinite α |>.symm with hinf | hfin
  · simp [hinf]
  cases nonempty_fintype α
  simp [isHamiltonian_iff_isPath_and_length_eq, hfin, Nat.card_eq_fintype_card]

@[simp]
theorem isHamiltonian_copy {a' b' : α} {ha : a = a'} {hb : b = b'} :
    (p.copy ha hb).IsHamiltonian ↔ p.IsHamiltonian := by
  simp [isHamiltonian_iff_finite_and_isPath_and_length_eq]

theorem IsHamiltonian.copy {a' b' : α} (ha : a = a') (hb : b = b') (h : p.IsHamiltonian) :
    (p.copy ha hb).IsHamiltonian :=
  isHamiltonian_copy.mpr h

@[simp]
theorem isHamiltonian_reverse : p.reverse.IsHamiltonian ↔ p.IsHamiltonian := by
  simp [isHamiltonian_iff_finite_and_isPath_and_length_eq]

alias ⟨_, IsHamiltonian.reverse⟩ := isHamiltonian_reverse

@[simp]
theorem isHamiltonian_transfer {H : SimpleGraph α} (h) :
    (p.transfer H h).IsHamiltonian ↔ p.IsHamiltonian := by
  simp [isHamiltonian_iff_finite_and_isPath_and_length_eq]

alias ⟨_, IsHamiltonian.transfer⟩ := isHamiltonian_transfer

theorem isHamiltonian_dropLast_iff {p : G.Walk a a} :
    p.dropLast.IsHamiltonian ↔ p.tail.IsHamiltonian := by
  simp_rw [IsHamiltonian, p.support_tail_perm_support_dropLast.count_eq]

/-- A Hamiltonian cycle is a cycle that visits every vertex once. -/
structure IsHamiltonianCycle (p : G.Walk a a) : Prop extends p.IsCycle where
  isHamiltonian_tail : p.tail.IsHamiltonian

variable {p : G.Walk a a}

lemma IsHamiltonianCycle.isCycle (hp : p.IsHamiltonianCycle) : p.IsCycle :=
  hp.toIsCycle

theorem IsHamiltonianCycle.isHamiltonian_dropLast (hp : p.IsHamiltonianCycle) :
    p.dropLast.IsHamiltonian :=
  isHamiltonian_dropLast_iff.mpr hp.isHamiltonian_tail

lemma IsHamiltonianCycle.map (hf : Bijective f)
    (hp : p.IsHamiltonianCycle) : (p.map f).IsHamiltonianCycle where
  toIsCycle := hp.isCycle.map hf.injective
  isHamiltonian_tail := by
    simp only [IsHamiltonian, hf.surjective.forall]
    intro x
    rcases p with (- | ⟨y, p⟩)
    · cases hp.ne_nil rfl
    simp only [map_cons, getVert_cons_succ, tail_cons, support_copy, support_map]
    rw [List.count_map_of_injective _ _ hf.injective]
    simpa using hp.isHamiltonian_tail x

theorem IsHamiltonianCycle.connected (hp : p.IsHamiltonianCycle) : G.Connected :=
  hp.isHamiltonian_tail.connected

/-- If a cycle `p` is Hamiltonian then the graph has finitely many vertices. -/
protected lemma IsHamiltonianCycle.finite (hp : p.IsHamiltonianCycle) : Finite α :=
  hp.isHamiltonian_tail.finite

@[simp] lemma not_isHamiltonianCycle_of_infinite [h : Infinite α] : ¬ p.IsHamiltonianCycle := by
  contrapose! h; exact h.finite

lemma isHamiltonianCycle_isCycle_and_isHamiltonian_tail :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ p.tail.IsHamiltonian :=
  ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'⟩, fun ⟨h, h'⟩ ↦ ⟨h, h'⟩⟩

lemma isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ ∀ a, (support p).tail.count a = 1 := by
  simp +contextual [isHamiltonianCycle_isCycle_and_isHamiltonian_tail,
    IsHamiltonian, support_tail_of_not_nil, IsCycle.not_nil]

/-- A Hamiltonian cycle visits every vertex. -/
lemma IsHamiltonianCycle.mem_support (hp : p.IsHamiltonianCycle) (b : α) :
    b ∈ p.support :=
  List.mem_of_mem_tail <|
    support_tail_of_not_nil p hp.toIsCycle.not_nil ▸ hp.isHamiltonian_tail.mem_support _

/-- The length of a Hamiltonian cycle is the number of vertices. -/
lemma IsHamiltonianCycle.length_eq [Fintype α] (hp : p.IsHamiltonianCycle) :
    p.length = Fintype.card α := by
  rw [← length_tail_add_one hp.not_nil, hp.isHamiltonian_tail.length_add_one_eq]

lemma IsHamiltonianCycle.count_support_self (hp : p.IsHamiltonianCycle) :
    p.support.count a = 2 := by
  rw [← cons_tail_support, List.count_cons_self,
    ← support_tail_of_not_nil _ hp.toIsCycle.not_nil, hp.isHamiltonian_tail]

lemma IsHamiltonianCycle.support_count_of_ne (hp : p.IsHamiltonianCycle) (h : a ≠ b) :
    p.support.count b = 1 := by
  rw [← cons_support_tail hp.toIsCycle.not_nil, List.count_cons_of_ne h, hp.isHamiltonian_tail]

theorem isHamiltonianCycle_iff_isCycle_and_forall_mem_support :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ ∀ v, v ∈ p.support := by
  refine ⟨fun hp ↦ ⟨hp.isCycle, hp.mem_support⟩, fun hp ↦ ⟨hp.left, ?_⟩⟩
  refine IsPath.isHamiltonian_of_mem hp.left.isPath_tail fun v ↦ ?_
  grind [cons_support_tail hp.left.not_nil, end_mem_support]

lemma isHamiltonianCycle_iff_isCycle_and_length_eq [Fintype α] :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ p.length = Fintype.card α := by
  refine ⟨fun h ↦ ⟨h.isCycle, h.length_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩⟩
  refine isHamiltonian_iff_isPath_and_length_eq.mpr ⟨h₁.isPath_tail, ?_⟩
  grind [length_tail_add_one, IsCycle.not_nil]

theorem isHamiltonianCycle_iff_isCycle_and_length_eq_natCard :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ p.length = Nat.card α := by
  cases (finite_or_infinite α).symm
  · simpa using IsCycle.not_nil
  cases nonempty_fintype α
  simp [isHamiltonianCycle_iff_isCycle_and_length_eq, Nat.card_eq_fintype_card]

@[simp]
theorem isHamiltonianCycle_copy {p : G.Walk a a} {h : a = b} :
    (p.copy h h).IsHamiltonianCycle ↔ p.IsHamiltonianCycle := by
  simp [isHamiltonianCycle_iff_isCycle_and_length_eq_natCard]

theorem IsHamiltonianCycle.copy {p : G.Walk a a} (ha : a = b) (h : p.IsHamiltonianCycle) :
    (p.copy ha ha).IsHamiltonianCycle :=
  isHamiltonianCycle_copy.mpr h

@[simp]
theorem isHamiltonianCycle_cons {h : G.Adj a b} {p : G.Walk b a} :
    (p.cons h).IsHamiltonianCycle ↔ p.IsHamiltonian ∧ s(a, b) ∉ p.edges := by
  simp [isHamiltonianCycle_isCycle_and_isHamiltonian_tail, cons_isCycle_iff]
  grind only [IsHamiltonian.isPath]

@[simp]
lemma isHamiltonianCycle_rotate (hv : v ∈ p.support) :
    (p.rotate v hv).IsHamiltonianCycle ↔ p.IsHamiltonianCycle := by
  simp [isHamiltonianCycle_iff_isCycle_and_length_eq_natCard]

protected alias ⟨IsHamiltonianCycle.of_rotate, IsHamiltonianCycle.rotate⟩ :=
  isHamiltonianCycle_rotate

theorem isHamiltonianCycle_reverse : p.reverse.IsHamiltonianCycle ↔ p.IsHamiltonianCycle := by
  simp [isHamiltonianCycle_iff_isCycle_and_length_eq_natCard]

protected alias ⟨_, IsHamiltonianCycle.reverse⟩ := isHamiltonianCycle_reverse

@[simp]
theorem isHamiltonianCycle_transfer {H : SimpleGraph α} {p : G.Walk v v} (h) :
    (p.transfer H h).IsHamiltonianCycle ↔ p.IsHamiltonianCycle := by
  simp [isHamiltonianCycle_iff_isCycle_and_length_eq_natCard]

alias ⟨_, IsHamiltonianCycle.transfer⟩ := isHamiltonianCycle_transfer

theorem isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card :
    p.IsHamiltonianCycle ↔ p.tail.IsHamiltonian ∧ 3 ≤ Nat.card α := by
  refine ⟨fun hp ↦ ⟨hp.isHamiltonian_tail, ?_⟩, fun ⟨hp, hcard⟩ ↦ ?_⟩
  · have := hp.isHamiltonian_tail.fintype
    grw [hp.three_le_length, hp.length_eq, Fintype.card_eq_nat_card]
  · rw [isHamiltonianCycle_isCycle_and_isHamiltonian_tail, isCycle_iff_isPath_tail_and_le_length]
    refine ⟨⟨hp.isPath, ?_⟩, hp⟩
    have := hp.fintype
    grind [hp.length_eq, Fintype.card_eq_nat_card, Nil.tail, length_tail_add_one]

lemma IsHamiltonianCycle.cycleGraph_cycle (n : ℕ) : (cycleGraph.cycle n).IsHamiltonianCycle :=
  isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨cycleGraph.isCycle_cycle, by simp⟩

end Walk

variable [Fintype α]

/--
A Hamiltonian graph is a graph that contains a Hamiltonian cycle.

This is equivalent to there being an Hamiltonian cycle based at each vertex.
See `IsHamiltonian.exists_isHamiltonianCycle`.

By convention, the singleton graph is considered to be Hamiltonian and the empty graph is not.
-/
def IsHamiltonian (G : SimpleGraph α) : Prop :=
  Fintype.card α ≠ 1 → ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle

lemma IsHamiltonian.exists_isHamiltonianCycle [Nontrivial α] (hG : G.IsHamiltonian) (v : α) :
    ∃ p : G.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨u, p, hp⟩ := hG Fintype.one_lt_card.ne'; exact ⟨p.rotate v <| hp.mem_support _, by simpa⟩

lemma IsHamiltonian.mono {H : SimpleGraph α} (hGH : G ≤ H) (hG : G.IsHamiltonian) :
    H.IsHamiltonian :=
  fun hα ↦ let ⟨_, p, hp⟩ := hG hα; ⟨_, p.map <| .ofLE hGH, hp.map bijective_id⟩

lemma not_isHamiltonian_of_isEmpty [IsEmpty α] : ¬G.IsHamiltonian :=
  (IsEmpty.exists_iff.mp <| · <| by simp)

theorem IsHamiltonian.nonempty (hG : G.IsHamiltonian) : Nonempty α :=
  not_isEmpty_iff.mp fun _ ↦ not_isHamiltonian_of_isEmpty hG

lemma IsHamiltonian.connected (hG : G.IsHamiltonian) : G.Connected := by
  rcases or_iff_not_imp_left.mpr hG with h | ⟨a, p, hp⟩
  · have ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
    exact .of_subsingleton
  exact hp.connected

theorem Walk.IsHamiltonianCycle.isHamiltonian {p : G.Walk v v} (hp : p.IsHamiltonianCycle) :
    G.IsHamiltonian :=
  fun _ ↦ ⟨v, p, hp⟩

lemma IsHamiltonian.of_card_eq_one (h : Fintype.card α = 1) : G.IsHamiltonian :=
  (· h |>.elim)

lemma not_isHamiltonian_of_card_eq_two (h : Fintype.card α = 2) : ¬G.IsHamiltonian := by
  intro hG
  have ⟨v, p, hp⟩ := hG <| by lia
  grind [hp.three_le_length, hp.length_eq]

@[simp]
lemma not_isHamiltonian_bot_of_card_ne_one (h : Fintype.card α ≠ 1) :
    ¬(⊥ : SimpleGraph α).IsHamiltonian := by
  intro hG
  have ⟨v, p, hp⟩ := hG h
  exact p.adj_snd hp.not_nil

lemma IsHamiltonian.of_unique [Unique α] : G.IsHamiltonian :=
  of_card_eq_one Fintype.card_unique

theorem Walk.IsHamiltonian.isHamiltonian_of_nil (hp : p.IsHamiltonian) (hnil : p.Nil) :
    G.IsHamiltonian := by
  grind [IsHamiltonian.of_card_eq_one, hp.length_support, hnil.length_eq_zero]

theorem Walk.IsHamiltonian.isHamiltonian_of_adj (hp : p.IsHamiltonian) (hadj : G.Adj a b)
    (hlen : p.length ≠ 1) : G.IsHamiltonian := by
  refine fun h ↦ ⟨b, p.cons hadj.symm, ?_⟩
  rw [isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card, tail_cons]
  simp_rw [getVert_cons_succ, isHamiltonian_copy, Nat.card_eq_fintype_card]
  lia [hp.length_eq, Fintype.card_pos_iff.mpr ⟨b⟩]

theorem isHamiltonian_iff_exists_adj_and_isHamiltonian [Nontrivial α] :
    G.IsHamiltonian ↔ ∃ (u v : α) (p : G.Walk u v), G.Adj u v ∧ p.IsHamiltonian ∧ p.length ≠ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨u, v, p, hadj, hp, hlen⟩ ↦ hp.isHamiltonian_of_adj hadj hlen⟩
  have ⟨p, hp⟩ := h.exists_isHamiltonianCycle <| Classical.arbitrary α
  refine ⟨p.snd, _, p.tail, p.adj_snd hp.not_nil |>.symm, hp.isHamiltonian_tail, ?_⟩
  lia [hp.three_le_length, p.length_tail_add_one hp.not_nil]

/-- A finite simple graph with a bridge is not hamiltonian. -/
theorem IsBridge.not_isHamiltonian {e : Sym2 α} (he : G.IsBridge e) : ¬G.IsHamiltonian := by
  induction e with | mk u v
  have := he.nontrivial
  intro hG
  obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle u
  refine hp.isHamiltonian_tail.isPath.isTrail.notMem_support_of_not_reachable
    (fun huv ↦ he <| .trans ?_ huv) he (hp.isHamiltonian_tail.mem_support v)
  apply hp.isTrail.isEdgeReachable_two <;> simp

theorem isHamiltonian_sup_edge {u v : α} :
    (G ⊔ edge u v).IsHamiltonian ↔
      G.IsHamiltonian ∨ ∃ p : G.Walk u v, p.IsHamiltonian ∧ 2 ≤ p.length := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hG ↦ ?_, fun h ↦ ?_⟩
  · have : Nontrivial α := ⟨u, v, by lia [sup_edge_self]⟩
    have hadj : ¬G.Adj u v := by lia [sup_eq_left, edge_le_iff]
    rw [← show (G ⊔ edge u v).deleteEdges {s(u, v)} = G by simpa] at hG ⊢
    have ⟨p, hp⟩ := h.exists_isHamiltonianCycle u
    by_cases! huv : s(u, v) ∉ p.edges
    · exact absurd (fun _ ↦ ⟨u, p.toDeleteEdge _ huv, by simpa⟩) hG
    wlog hv : p.penultimate = v
    · grind [hp.mem_edges_iff_snd_eq_or_penultimate_eq, p.penultimate_reverse, p.edges_reverse,
        hp.reverse]
    refine ⟨p.dropLast.copy rfl hv |>.toDeleteEdge s(u, v) ?_, ?_, ?_⟩
    · grind [Walk.edges_copy, p.edges_dropLast, p.mk_penultimate_end_eq_getLast_edges hp.not_nil,
        hp.edges_nodup, List.dropLast_concat_getLast]
    · simpa using hp.isHamiltonian_dropLast
    · simp; lia [hp.three_le_length]
  · by_cases hG : G.IsHamiltonian
    · exact hG.mono le_sup_left
    have ⟨p, hp, hlen⟩ := h.resolve_left hG
    refine hp.mapLe le_sup_left |>.isHamiltonian_of_adj ?_ <| by lia [p.length_mapLe]
    grind [hp.isPath.nil_iff_eq]

theorem isHamiltonian_iff_cycleGraph_isContained (h : 3 ≤ Fintype.card α) :
    G.IsHamiltonian ↔ cycleGraph (Fintype.card α) ⊑ G := by
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
  · obtain ⟨a, p, hp⟩ := h' (by lia)
    exact cycleGraph_isContained_iff h |>.mpr ⟨a, p, hp.isCycle, hp.length_eq⟩
  · obtain ⟨a, p, hp₁, hp₂⟩ := cycleGraph_isContained_iff h |>.mp h'
    exact fun _ ↦ ⟨a, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hp₁, hp₂⟩⟩

theorem isHamiltonian_cycleGraph {n : ℕ} (h : 3 ≤ n) : (cycleGraph n).IsHamiltonian :=
  isHamiltonian_iff_cycleGraph_isContained (by simpa) |>.mpr <| Fintype.card_fin _ ▸ IsContained.rfl

@[simp]
theorem isHamiltonian_cycleGraph_iff {n : ℕ} : (cycleGraph n).IsHamiltonian ↔ n = 1 ∨ 3 ≤ n := by
  refine ⟨fun h ↦ ?_, (·.elim (· ▸ .of_card_eq_one rfl) isHamiltonian_cycleGraph)⟩
  contrapose h
  rcases show n = 0 ∨ n = 2 by lia with rfl | rfl
  · exact not_isHamiltonian_of_isEmpty
  · exact not_isHamiltonian_of_card_eq_two rfl

theorem isHamiltonian_top (h : 3 ≤ Fintype.card α) : (completeGraph α).IsHamiltonian :=
  isHamiltonian_iff_cycleGraph_isContained h |>.mpr <|
    isContained_top_iff.mpr <| Function.Embedding.nonempty_of_card_le (by simp)

@[simp]
theorem isHamiltonian_top_iff :
    (completeGraph α).IsHamiltonian ↔ Fintype.card α = 1 ∨ 3 ≤ Fintype.card α := by
  refine ⟨fun h ↦ ?_, (·.elim .of_card_eq_one isHamiltonian_top)⟩
  contrapose h
  rcases show Fintype.card α = 0 ∨ Fintype.card α = 2 by lia with h | h
  · rw [Fintype.card_eq_zero_iff] at h
    exact not_isHamiltonian_of_isEmpty
  · exact not_isHamiltonian_of_card_eq_two h

end SimpleGraph
