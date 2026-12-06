/-
Copyright (c) 2026 Yenalda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yenalda
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Tauto

/-!
# Bipartite trees with prescribed matching sizes

Given a finite list of color-class sizes, each at most the size of either part, we construct
a bipartite tree whose edges are the union of matchings of exactly those sizes. The sum of
the sizes must be one less than the total number of vertices.
-/

public section

namespace SimpleGraph

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

private abbrev Bonds (ι : Type*) := ι → Finset (ℕ × ℕ)

private def orderedVertex (l r : ℕ) : ℕ ⊕ ℕ → Prop
  | .inl a => a < l
  | .inr b => b < r

private def bondAdj (M : Bonds ι) : (ℕ ⊕ ℕ) → (ℕ ⊕ ℕ) → Prop
  | .inl a, .inr b => ∃ i, (a,b) ∈ M i
  | .inr b, .inl a => ∃ i, (a,b) ∈ M i
  | _, _ => False

private def bondsConnect (l r : ℕ) (M : Bonds ι) : Prop :=
  ∀ x y, orderedVertex l r x → orderedVertex l r y →
    Relation.ReflTransGen (bondAdj M) x y

omit [DecidableEq ι] [Fintype ι] in
private theorem bondSymm (M : Bonds ι) {a b} (h : bondAdj M a b) : bondAdj M b a := by
  cases a <;> cases b <;> exact h

omit [Fintype ι] in
private theorem addLeaf (l r : ℕ) (M : Bonds ι) (c : ι) (n : ℕ) (hn : n < r)
    (old : bondsConnect l r M) :
    bondsConnect (l + 1) r (fun i => if i = c then insert (l,n) (M i) else M i) := by
  classical
  let N : Bonds ι := fun i => if i = c then insert (l,n) (M i) else M i
  have inc : ∀ a b, bondAdj M a b → bondAdj N a b := by
    intro a b hab
    have included (i : ι) : M i ⊆ N i := by
      by_cases hi : i = c
      · simp only [N, hi, ite_eq_left rfl]
        exact Finset.subset_insert _ _
      · simp [N, hi]
    cases a <;> cases b <;> simp only [bondAdj] at hab ⊢ <;>
      exact hab.imp (fun i hi => included i hi)
  have adjacent : bondAdj N (.inl l) (.inr n) := by
    exact ⟨c, by simp [N]⟩
  have compare : ∀ x y, orderedVertex (l+1) r x → orderedVertex l r y →
      Relation.ReflTransGen (bondAdj N) x y := by
    intro x y hx hy
    by_cases there : orderedVertex l r x
    · exact Relation.ReflTransGen.mono inc x y (old x y there hy)
    · have eq : x = Sum.inl l := by
        cases x with
        | inl a =>
          change a < l+1 at hx
          change ¬ a < l at there
          congr 1
          omega
        | inr a => exact (there hx).elim
      subst x
      exact Relation.ReflTransGen.head adjacent
        (Relation.ReflTransGen.mono inc (.inr n) y (old (.inr n) y hn hy))
  intro x y hx hy
  by_cases there : orderedVertex l r y
  · exact compare x y hx there
  · have eq : y = Sum.inl l := by
      cases y with
      | inl a =>
        change a < l+1 at hy
        change ¬ a < l at there
        congr 1
        omega
      | inr a => exact (there hy).elim
    subst y
    exact (compare x (.inr n) hx hn).tail (bondSymm N adjacent)

private def bondsFit (l r : ℕ) (sizes : ι → ℕ) (M : Bonds ι) : Prop :=
  ∀ i, (M i).card = sizes i ∧ (∀ t ∈ M i, t.1 < l ∧ t.2 < r) ∧
    Set.InjOn Prod.fst (M i : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (M i : Set (ℕ × ℕ))

omit [Fintype ι] in
/-- One step of the spanning-tree construction, with the new vertex on the
left. It attaches to a right vertex unused by the chosen color. -/
private theorem growTreeOnLeft (l r : ℕ) (sizes : ι → ℕ) (M : Bonds ι) (c : ι)
    (room : sizes c < r) (fit : bondsFit l r sizes M) (conn : bondsConnect l r M) :
    ∃ N, bondsFit (l+1) r (fun i => sizes i + if i = c then 1 else 0) N ∧
      bondsConnect (l+1) r N := by
  classical
  have hc : ((M c).image Prod.snd).card < (Finset.range r).card := by
    rw [Finset.card_image_of_injOn (fit c).2.2.2, (fit c).1, Finset.card_range]
    exact room
  obtain ⟨b, hb, unused⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hb' : b < r := Finset.mem_range.mp hb
  let N : Bonds ι := fun i => if i = c then insert (l,b) (M i) else M i
  refine ⟨N, ?_, addLeaf l r M c b hb' conn⟩
  intro i
  by_cases h : i = c
  · subst i
    have freshLeft : ∀ t ∈ M c, t.1 ≠ l := fun t ht => (fit c).2.1 t ht |>.1.ne
    have freshRight : ∀ t ∈ M c, t.2 ≠ b := by
      intro t ht eq
      apply unused
      rw [← eq]
      exact Finset.mem_image_of_mem Prod.snd ht
    have fresh : (l,b) ∉ M c := fun h => freshLeft (l,b) h rfl
    simp only [N, ite_eq_left rfl, ite_true]
    refine ⟨by rw [Finset.card_insert_of_notMem fresh, (fit c).1], ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨Nat.lt_succ_self l, hb'⟩
      · exact ⟨Nat.lt_succ_of_lt ((fit c).2.1 t ht).1, ((fit c).2.1 t ht).2⟩
    · intro x hx y hy eq
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · exact (freshLeft y hy eq.symm).elim
      · exact (freshLeft x hx eq).elim
      · exact (fit c).2.2.1 hx hy eq
    · intro x hx y hy eq
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · exact (freshRight y hy eq.symm).elim
      · exact (freshRight x hx eq).elim
      · exact (fit c).2.2.2 hx hy eq
  · simp only [N, ite_eq_right h, Nat.add_zero]
    refine ⟨(fit i).1, ?_, (fit i).2.2⟩
    intro t ht
    exact ⟨Nat.lt_succ_of_lt ((fit i).2.1 t ht).1, ((fit i).2.1 t ht).2⟩

omit [DecidableEq ι] [Fintype ι] in
/-- Swap the roles of the shores in a colored bipartite graph. -/
private theorem swapBonds (l r : ℕ) (sizes : ι → ℕ) (M : Bonds ι)
    (fit : bondsFit l r sizes M) (conn : bondsConnect l r M) :
    ∃ N, bondsFit r l sizes N ∧ bondsConnect r l N := by
  let swap : (ℕ × ℕ) ↪ (ℕ × ℕ) := (Equiv.prodComm ℕ ℕ).toEmbedding
  let N : Bonds ι := fun i => (M i).map swap
  refine ⟨N, ?_, ?_⟩
  · intro i
    refine ⟨by simpa [N] using (fit i).1, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ht
      exact ⟨((fit i).2.1 p hp).2, ((fit i).2.1 p hp).1⟩
    · intro a ha b hb eq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      exact congrArg swap ((fit i).2.2.2 hp hq eq)
    · intro a ha b hb eq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      exact congrArg swap ((fit i).2.2.1 hp hq eq)
  · intro x y hx hy
    have vertices {z} (hz : orderedVertex r l z) : orderedVertex l r z.swap := by
      cases z <;> exact hz
    have edgeLift a b (hab : bondAdj M a b) : bondAdj N a.swap b.swap := by
      cases a <;> cases b <;> simp only [bondAdj, Sum.swap] at hab ⊢ <;>
        exact hab.imp (fun i hi => Finset.mem_map.mpr ⟨_, hi, rfl⟩)
    have path := Relation.ReflTransGen.lift Sum.swap edgeLift x.swap y.swap
      (conn x.swap y.swap (vertices hx) (vertices hy))
    simpa [Function.onFun] using path

/-- A sequence of color counts with total one fewer than the number of vertices
is realized by a connected graph with each color a matching. -/
private theorem realizeTree
    (choose : ∀ l r : ℕ, ∀ e : ι → ℕ, r ≤ l → 1 < l + r →
      (∀ i, e i ≤ l ∧ e i ≤ r) → (∑ i, e i) + 1 = l + r →
      ∃ c : ι, 0 < e c ∧ ∀ i, e i - (if i = c then 1 else 0) ≤ l-1)
    (l r : ℕ) (sizes : ι → ℕ) (nonempty : 0 < l + r)
    (cap : ∀ i, sizes i ≤ l ∧ sizes i ≤ r) (count : (∑ i, sizes i) + 1 = l + r) :
    ∃ M, bondsFit l r sizes M ∧ bondsConnect l r M := by
  classical
  have main (n : ℕ) : ∀ l r : ℕ, ∀ e : ι → ℕ, l + r < n → 0 < l + r →
      (∀ i, e i ≤ l ∧ e i ≤ r) → (∑ i, e i) + 1 = l + r →
      ∃ M, bondsFit l r e M ∧ bondsConnect l r M := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro l r e hn hp caps total
      by_cases one : l + r = 1
      · have countsZero (i : ι) : e i = 0 := by
          have g := caps i
          omega
        refine ⟨fun _ => ∅, ?_, ?_⟩
        · intro i
          simp [countsZero]
        · intro x y hx hy
          have equal : x = y := by
            cases x <;> cases y <;> simp [orderedVertex] at hx hy ⊢ <;> omega
          subst y
          exact Relation.ReflTransGen.refl
      have step (a b : ℕ) (same : a+b = l + r) (ordered : b ≤ a)
          (fit : ∀ i, e i ≤ a ∧ e i ≤ b) : ∃ M, bondsFit a b e M ∧ bondsConnect a b M := by
        obtain ⟨c, hc, reduced⟩ := choose a b e ordered (by omega) fit (by omega)
        let sub (i : ι) := e i - (if i = c then 1 else 0)
        have inc (i : ι) : sub i + (if i = c then 1 else 0) = e i := by
          by_cases h : i = c <;> simp [sub, h]
          omega
        have countEq : (∑ i, sub i) + 1 = ∑ i, e i := by
          calc
            _ = ∑ i, (sub i + if i = c then 1 else 0) := by simp [Finset.sum_add_distrib]
            _ = _ := Finset.sum_congr rfl (fun i _ => inc i)
        obtain ⟨M, hM, conn⟩ := ih (a-1) b sub (by omega) (by omega)
          (fun i => ⟨reduced i, (Nat.sub_le ..).trans (fit i).2⟩) (by omega)
        have need : sub c < b := by
          have capB := (fit c).2
          simp [sub]
          omega
        obtain ⟨N, hN, connected⟩ := growTreeOnLeft (a-1) b sub M c need hM conn
        have aEq : a-1+1 = a := by omega
        have eEq : (fun i => sub i + if i = c then 1 else 0) = e := funext inc
        exact ⟨N, by simpa only [aEq, eEq] using hN, by simpa only [aEq] using connected⟩
      by_cases lr : r ≤ l
      · exact step l r rfl lr caps
      · obtain ⟨M, hM, conn⟩ := step r l (Nat.add_comm _ _) (by omega)
          (fun i => And.comm.mp (caps i))
        exact swapBonds r l e M hM conn
  exact main (l + r+1) l r sizes (by omega) nonempty cap count

private theorem chooseLeafColor (l r : ℕ) (e : ι → ℕ)
    (ordered : r ≤ l) (nontrivial : 1 < l + r)
    (cap : ∀ i, e i ≤ l ∧ e i ≤ r) (total : (∑ i, e i) + 1 = l + r) :
    ∃ c : ι, 0 < e c ∧ ∀ i, e i - (if i = c then 1 else 0) ≤ l - 1 := by
  have positive : ∃ c, 0 < e c := by
    by_contra! h
    have zero : (∑ i, e i) = 0 := Finset.sum_eq_zero fun i _ => by specialize h i; omega
    omega
  by_cases saturated : ∃ c, e c = l
  · obtain ⟨c, hc⟩ := saturated
    refine ⟨c, by omega, ?_⟩
    intro i
    by_cases eq : i = c
    · simp [eq, hc]
    · have bound : e i + e c ≤ ∑ j, e j := by
        have subset : ({i, c} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        simpa [eq] using Finset.sum_le_sum_of_subset subset (f := e)
      have ic := (cap i).1
      simp only [ite_eq_right eq, Nat.sub_zero]
      omega
  · obtain ⟨c, hc⟩ := positive
    refine ⟨c, hc, ?_⟩
    intro i
    have le := (cap i).1
    have ne : e i ≠ l := fun h => saturated ⟨i, h⟩
    have sub := Nat.sub_le (e i) (if i = c then 1 else 0)
    omega

omit [DecidableEq ι] in
/-- On bipartition sizes `l` and `r`, a connected family of matchings with prescribed
sizes exists when each fits both sides and the total is one less than the vertex count. -/
private theorem exists_connected_matchings (l r : ℕ) (sizes : ι → ℕ) (nonempty : 0 < l + r)
    (cap : ∀ i, sizes i ≤ l ∧ sizes i ≤ r) (count : (∑ i, sizes i) + 1 = l + r) :
    ∃ M, bondsFit l r sizes M ∧ bondsConnect l r M := by
  classical
  exact realizeTree chooseLeafColor l r sizes nonempty cap count

private def eraseBounds {l r : ℕ} : Fin l ⊕ Fin r → ℕ ⊕ ℕ :=
  Sum.map Fin.val Fin.val

private theorem eraseBounds_injective {l r : ℕ} :
    Function.Injective (@eraseBounds l r) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Fin.ext (Sum.inl.inj h))
    | inr b =>
      change (Sum.inl a.val : ℕ ⊕ ℕ) = Sum.inr b.val at h
      cases h
  | inr a =>
    cases b with
    | inl b =>
      change (Sum.inr a.val : ℕ ⊕ ℕ) = Sum.inl b.val at h
      cases h
    | inr b => exact congrArg Sum.inr (Fin.ext (Sum.inr.inj h))

private theorem vertexOfOrdered {l r : ℕ} {v : ℕ ⊕ ℕ} (h : orderedVertex l r v) :
    ∃ w : Fin l ⊕ Fin r, eraseBounds w = v := by
  cases v with
  | inl a => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | inr b => exact ⟨.inr ⟨b, h⟩, rfl⟩

private def graphOf (l r : ℕ) (M : Bonds ι) : SimpleGraph (Fin l ⊕ Fin r) where
  Adj a b := bondAdj M (eraseBounds a) (eraseBounds b)
  symm := ⟨fun _ _ h => bondSymm M h⟩
  loopless := ⟨by intro v; cases v <;> exact not_false⟩

omit [DecidableEq ι] [Fintype ι] in
private theorem graphOf_connected {l r : ℕ} {e : ι → ℕ} {M : Bonds ι}
    (h₀ : 0 < l + r) (hM : bondsFit l r e M) (hconn : bondsConnect l r M) :
    (graphOf l r M).Connected := by
  have nonempty : Nonempty (Fin l ⊕ Fin r) := by
    by_cases h : 0 < l
    · exact ⟨.inl ⟨0,h⟩⟩
    · exact ⟨.inr ⟨0,by omega⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, nonempty⟩
  intro x y
  have valid (v : Fin l ⊕ Fin r) : orderedVertex l r (eraseBounds v) := by
    cases v with
    | inl a => exact a.isLt
    | inr b => exact b.isLt
  have endValid {u v} (h : bondAdj M u v) : orderedVertex l r v := by
    cases u <;> cases v
    · exact h.elim
    · obtain ⟨i, hi⟩ := h
      exact ((hM i).2.1 _ hi).2
    · obtain ⟨i, hi⟩ := h
      exact ((hM i).2.1 _ hi).1
    · exact h.elim
  have liftPath {v} (h : Relation.ReflTransGen (bondAdj M) (eraseBounds x) v) :
      ∃ y', eraseBounds y' = v ∧ Relation.ReflTransGen (graphOf l r M).Adj x y' := by
    induction h with
    | refl => exact ⟨x, rfl, .refl⟩
    | tail hprev hedge ih =>
        obtain ⟨a, ha, hpath⟩ := ih
        obtain ⟨b, hb⟩ := vertexOfOrdered (endValid hedge)
        refine ⟨b, hb, hpath.tail ?_⟩
        change bondAdj M (eraseBounds a) (eraseBounds b)
        rw [ha, hb]
        exact hedge
  obtain ⟨y', he, hpath⟩ := liftPath (hconn _ _ (valid x) (valid y))
  exact (SimpleGraph.reachable_iff_reflTransGen x y).mpr
    (eraseBounds_injective he ▸ hpath)

omit [DecidableEq ι] in
private theorem graphOf_isTree {l r : ℕ} {e : ι → ℕ} {M : Bonds ι}
    (h₀ : 0 < l + r) (hM : bondsFit l r e M) (hconn : bondsConnect l r M)
    (ht : (∑ i, e i) + 1 = l + r) : (graphOf l r M).IsTree := by
  classical
  let G := graphOf l r M
  let W := Finset.univ.biUnion M
  have inW (p) (h : p ∈ W) : p.1 < l ∧ p.2 < r := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact (hM i).2.1 p hi
  let asEdge (p : W) : Sym2 (Fin l ⊕ Fin r) :=
    s(.inl ⟨p.val.1, (inW p p.property).1⟩, .inr ⟨p.val.2, (inW p p.property).2⟩)
  have cover : G.edgeFinset ⊆ W.attach.image asEdge := by
    intro z
    induction z using Sym2.inductionOn with
    | _ a b =>
      intro hz
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
      cases a with
      | inl a =>
        cases b with
        | inl b => exact False.elim hz
        | inr b =>
          obtain ⟨i, hi⟩ := hz
          have hw : ((a.val, b.val) : ℕ × ℕ) ∈ W :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
          exact Finset.mem_image.mpr ⟨⟨_,hw⟩, Finset.mem_attach _ _, rfl⟩
      | inr a =>
        cases b with
        | inl b =>
          obtain ⟨i, hi⟩ := hz
          have hw : ((b.val, a.val) : ℕ × ℕ) ∈ W :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
          exact Finset.mem_image.mpr ⟨⟨_,hw⟩, Finset.mem_attach _ _, Sym2.eq_swap⟩
        | inr b => exact False.elim hz
  have upper : G.edgeFinset.card ≤ ∑ i, e i := by
    calc
      _ ≤ (W.attach.image asEdge).card := Finset.card_le_card cover
      _ ≤ W.attach.card := Finset.card_image_le
      _ = W.card := Finset.card_attach
      _ ≤ ∑ i, (M i).card := Finset.card_biUnion_le
      _ = ∑ i, e i := Finset.sum_congr rfl (fun i _ => (hM i).1)
  have conn : G.Connected := graphOf_connected h₀ hM hconn
  have lower := conn.card_vert_le_card_edgeSet_add_one
  have vertices : Nat.card (Fin l ⊕ Fin r) = l + r := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [vertices, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at lower
  have cardEq : G.edgeFinset.card + 1 = l + r := by omega
  change G.IsTree
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩
  rw [vertices, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact cardEq

omit [DecidableEq ι] in
/-- A bipartite tree whose edges are the union of matchings of prescribed sizes exists
whenever each size fits both sides and their sum is one less than the vertex count. -/
theorem exists_isTree_with_matching_sizes (l r : ℕ) (sizes : ι → ℕ) (h₀ : 0 < l + r)
    (cap : ∀ i, sizes i ≤ l ∧ sizes i ≤ r) (count : (∑ i, sizes i) + 1 = l + r) :
    ∃ G : SimpleGraph (Fin l ⊕ Fin r), G.IsTree ∧
      G ≤ completeBipartiteGraph (Fin l) (Fin r) ∧
      ∃ M : ι → Finset (Fin l × Fin r),
        (∀ i, (M i).card = sizes i ∧ Set.InjOn Prod.fst (M i : Set (Fin l × Fin r)) ∧
          Set.InjOn Prod.snd (M i : Set (Fin l × Fin r))) ∧
        ∀ a b, G.Adj (.inl a) (.inr b) ↔ ∃ i, (a,b) ∈ M i := by
  classical
  obtain ⟨M, hM, hconn⟩ := exists_connected_matchings l r sizes h₀ cap count
  refine ⟨graphOf l r M, graphOf_isTree h₀ hM hconn count, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> first | exact h.elim | simp [completeBipartiteGraph]
  let embed (i : ι) : (M i) ↪ Fin l × Fin r :=
    ⟨fun p => (⟨p.val.1, ((hM i).2.1 p p.property).1⟩,
      ⟨p.val.2, ((hM i).2.1 p p.property).2⟩), by
        intro a b h
        apply Subtype.ext
        exact Prod.ext (congrArg (fun q => q.1.val) h) (congrArg (fun q => q.2.val) h)⟩
  let F (i : ι) := (M i).attach.map (embed i)
  have memF (i : ι) (a : Fin l) (b : Fin r) : (a,b) ∈ F i ↔ (a.val,b.val) ∈ M i := by
    constructor
    · intro hf
      obtain ⟨p, _, heq⟩ := Finset.mem_map.mp hf
      have eq : p.val = (a.val, b.val) := congrArg (Prod.map Fin.val Fin.val) heq
      exact eq ▸ p.property
    · intro h
      exact Finset.mem_map.mpr ⟨⟨_,h⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨F, ?_, ?_⟩
  · intro i
    refine ⟨by simp [F, (hM i).1], ?_, ?_⟩
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb eq
      have H := (hM i).2.2.1 ((memF i a b).mp ha) ((memF i c d).mp hb)
        (congrArg Fin.val eq)
      exact Prod.ext (Fin.ext (congrArg Prod.fst H)) (Fin.ext (congrArg Prod.snd H))
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb eq
      have H := (hM i).2.2.2 ((memF i a b).mp ha) ((memF i c d).mp hb)
        (congrArg Fin.val eq)
      exact Prod.ext (Fin.ext (congrArg Prod.fst H)) (Fin.ext (congrArg Prod.snd H))
  · intro a b
    exact exists_congr fun i => (memF i a b).symm

end SimpleGraph
