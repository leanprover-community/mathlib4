/-
Copyright (c) 2026 Immanuel Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Immanuel Albrecht
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Matroid.Transversal

/-!
# Routings and linkings in digraphs

A _routing_ from `X` to `Y` in a digraph `D` is a family of pairwise vertex-disjoint paths, one
starting at each `x ∈ X`, all ending in `Y`. It is a _linking_ onto `Y` if every `y ∈ Y` is the
end of one of the paths.

The main result is the _Linkage Lemma_ of Ingleton and Piff: on a finite vertex type, there is a
linking from `S` onto `T` if and only if `Sᶜ` is a transversal of the family `(A v)_{v ∈ Tᶜ}`,
where `A v = {v} ∪ {w | D.Adj v w}`.

## Main definitions

* `Digraph.IsRouting D X Y P`: `P x` is a path from `x` into `Y` for each `x ∈ X`, and the paths
  are pairwise vertex-disjoint.
* `Digraph.Routable D X Y`: there is a routing from `X` to `Y`.
* `Digraph.IsLinking D X Y P`, `Digraph.Linkable D X Y`: the same for linkings onto `Y`.
* `Digraph.linkageFamily D`: the family `v ↦ {v} ∪ {w | D.Adj v w}`.

## Main results

* `Digraph.linkable_iff_isTransversal`: the Linkage Lemma.

## Implementation notes

Paths are lists of vertices without repetitions in which consecutive vertices are adjacent;
this includes the one-vertex paths `[v]`. A routing from `X` is indexed by its start vertices:
it is a function `P : X → List V` on the subtype `↥X`, so `P x` is only defined for `x ∈ X`.
Since `X : Set V`, the condition `X ⊆ V` is part of the type.

## References

* {cite "ingletonpiff1973"}[A. W. Ingleton, M. J. Piff, _Gammoids and transversal matroids_]
* {cite "albrecht2018"}[I. Albrecht, _Contributions to the Problems of Recognizing and Coloring
  Gammoids_], Lemma 1.5.22
-/

@[expose] public section

open Set Function

namespace Digraph

variable {V : Type*} (D : Digraph V)

/-- `P` is a _routing_ from `X` to `Y` in `D`: for each `x ∈ X`, `P x` is a path in `D` from `x`
to a vertex of `Y`, and these paths are pairwise vertex-disjoint. -/
structure IsRouting (X Y : Set V) (P : X → List V) : Prop where
  /-- Heads match the index: the path `P x` starts at `x`. -/
  head?_eq : ∀ x, (P x).head? = some ↑x
  /-- Distinct vertices: no path visits a vertex twice. -/
  nodup : ∀ x, (P x).Nodup
  /-- Paths in `D`: consecutive vertices of `P x` are joined by an arc of `D`. -/
  isChain : ∀ x, (P x).IsChain D.Adj
  /-- Ends in `Y`: every path ends at a vertex of `Y`. -/
  exists_getLast?_eq : ∀ x, ∃ y ∈ Y, (P x).getLast? = some y
  /-- Pairwise disjoint paths: different paths share no vertex. -/
  pairwise_disjoint : Pairwise fun x x' ↦ (P x).Disjoint (P x')

/-- There is a routing from `X` to `Y` in `D`. -/
def Routable (X Y : Set V) : Prop :=
  ∃ P : X → List V, D.IsRouting X Y P

/-- `P` is a _linking_ from `X` onto `Y` in `D`: a routing from `X` to `Y` in which every vertex
of `Y` is the end of a path. -/
structure IsLinking (X Y : Set V) (P : X → List V) : Prop extends D.IsRouting X Y P where
  /-- Paths onto `Y`: every `y ∈ Y` is the end of a path. -/
  exists_getLast?_eq_of_mem : ∀ y ∈ Y, ∃ x, (P x).getLast? = some y

/-- There is a linking from `X` onto `Y` in `D`. -/
def Linkable (X Y : Set V) : Prop :=
  ∃ P : X → List V, D.IsLinking X Y P

/-- The _linkage family_ of `D`: `v ↦ {v} ∪ {w | D.Adj v w}`. A linking from `S` onto `T` exists
iff `Sᶜ` is a transversal of the subfamily indexed by `Tᶜ`
(`Digraph.linkable_iff_isTransversal`). -/
def linkageFamily (v : V) : Set V :=
  insert v {w | D.Adj v w}

variable {D} {X X' Y Y' S T : Set V} {P : X → List V}

theorem mem_linkageFamily_self (v : V) : v ∈ D.linkageFamily v :=
  mem_insert v _

/-- A routing from `X` restricts to a routing from any `X' ⊆ X`. -/
theorem IsRouting.mono (h : D.IsRouting X Y P) (hX : X' ⊆ X) (hY : Y ⊆ Y') :
    D.IsRouting X' Y' (P ∘ inclusion hX) where
  head?_eq x := h.head?_eq (inclusion hX x)
  nodup x := h.nodup (inclusion hX x)
  isChain x := h.isChain (inclusion hX x)
  exists_getLast?_eq x := by
    obtain ⟨y, hy, hlast⟩ := h.exists_getLast?_eq (inclusion hX x)
    exact ⟨y, hY hy, hlast⟩
  pairwise_disjoint _ _ hne := h.pairwise_disjoint ((inclusion_injective hX).ne hne)

theorem Routable.mono (h : D.Routable X Y) (hX : X' ⊆ X) (hY : Y ⊆ Y') : D.Routable X' Y' :=
  let ⟨_, hP⟩ := h
  ⟨_, hP.mono hX hY⟩

theorem Linkable.routable (h : D.Linkable X Y) : D.Routable X Y :=
  let ⟨P, hP⟩ := h
  ⟨P, hP.toIsRouting⟩

@[simp]
theorem routable_empty (Y : Set V) : D.Routable ∅ Y :=
  ⟨fun _ ↦ [], fun x ↦ (notMem_empty _ x.property).elim, fun x ↦ (notMem_empty _ x.property).elim,
    fun x ↦ (notMem_empty _ x.property).elim, fun x ↦ (notMem_empty _ x.property).elim,
    fun x ↦ (notMem_empty _ x.property).elim⟩

/-- Every set routes to every superset of itself, using the one-vertex paths `[x]`. -/
theorem routable_of_subset (h : X ⊆ Y) : D.Routable X Y :=
  ⟨fun x ↦ [↑x], fun _ ↦ rfl, fun _ ↦ List.nodup_singleton _, fun _ ↦ List.isChain_singleton _,
    fun x ↦ ⟨x, h x.property, rfl⟩, fun x x' hxx' ↦ by
      simpa [List.disjoint_singleton, Subtype.ext_iff, eq_comm] using hxx'⟩

/-- A routing is a linking onto the set of its end vertices. -/
theorem IsRouting.isLinking_ends (h : D.IsRouting X Y P) :
    D.IsLinking X {y | ∃ x, (P x).getLast? = some y} P where
  head?_eq := h.head?_eq
  nodup := h.nodup
  isChain := h.isChain
  exists_getLast?_eq x := by
    obtain ⟨y, -, hlast⟩ := h.exists_getLast?_eq x
    exact ⟨y, ⟨x, hlast⟩, hlast⟩
  pairwise_disjoint := h.pairwise_disjoint
  exists_getLast?_eq_of_mem _ hy := hy

theorem IsRouting.ends_subset (h : D.IsRouting X Y P) : {y | ∃ x, (P x).getLast? = some y} ⊆ Y := by
  rintro y ⟨x, hlast⟩
  obtain ⟨y', hy', hlast'⟩ := h.exists_getLast?_eq x
  rw [hlast] at hlast'
  cases hlast'
  exact hy'

/-! ### Auxiliary lemmas on lists and orbits -/

section Aux

/-- `u` immediately precedes `v` in the list `l`. -/
private def Pred (l : List V) (u v : V) : Prop :=
  ∃ i, ∃ h : i + 1 < l.length, l[i] = u ∧ l[i + 1] = v

private theorem Pred.mem_left {l : List V} {u v : V} (h : Pred l u v) : u ∈ l := by
  obtain ⟨i, hi, rfl, -⟩ := h
  exact List.getElem_mem _

private theorem Pred.mem_right {l : List V} {u v : V} (h : Pred l u v) : v ∈ l := by
  obtain ⟨i, hi, -, rfl⟩ := h
  exact List.getElem_mem _

private theorem Pred.rel {R : V → V → Prop} {l : List V} {u v : V} (hl : l.IsChain R)
    (h : Pred l u v) : R u v := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact List.isChain_iff_getElem.mp hl i hi

private theorem Pred.left_unique {l : List V} (hl : l.Nodup) {u u' v : V} (h : Pred l u v)
    (h' : Pred l u' v) : u = u' := by
  obtain ⟨i, hi, rfl, hv⟩ := h
  obtain ⟨j, hj, rfl, rfl⟩ := h'
  have : i + 1 = j + 1 := (hl.getElem_inj_iff).mp hv
  obtain rfl : i = j := by omega
  rfl

private theorem Pred.right_unique {l : List V} (hl : l.Nodup) {u v v' : V} (h : Pred l u v)
    (h' : Pred l u v') : v = v' := by
  obtain ⟨i, hi, hu, rfl⟩ := h
  obtain ⟨j, hj, rfl, rfl⟩ := h'
  obtain rfl : i = j := (hl.getElem_inj_iff).mp hu
  rfl

private theorem exists_pred {l : List V} {v : V} (hv : v ∈ l) (hhead : l.head? ≠ some v) :
    ∃ u, Pred l u v := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  cases j with
  | zero => exact absurd (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj]) hhead
  | succ i => exact ⟨l[i], i, hj, rfl, rfl⟩

private theorem Pred.not_getLast? {l : List V} (hl : l.Nodup) {u v : V} (h : Pred l u v)
    (hlast : l.getLast? = some u) : False := by
  obtain ⟨i, hi, rfl, -⟩ := h
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj,
    hl.getElem_inj_iff] at hlast
  omega

private theorem mem_of_getLast? {l : List V} {a : V} (h : l.getLast? = some a) : a ∈ l := by
  rw [List.getLast?_eq_getElem?] at h
  exact List.mem_of_getElem? h

/-- If `g` maps `A` injectively into `B` and `x, y ∉ B`, then orbit points `g^[i] x = g^[j] y`
(staying in `A` before) coincide only if `i = j` and `x = y`. -/
private theorem iterate_eq_iterate {g : V → V} {A B : Set V} (hinj : InjOn g A)
    (hmaps : MapsTo g A B) {x y : V} (hx : x ∉ B) (hy : y ∉ B) :
    ∀ i j : ℕ, (∀ m < i, g^[m] x ∈ A) → (∀ m < j, g^[m] y ∈ A) →
      g^[i] x = g^[j] y → i = j ∧ x = y
  | 0, 0, _, _, h => ⟨rfl, h⟩
  | 0, j + 1, _, hj, h => by
    refine (hx ?_).elim
    rw [show x = g^[0] x from rfl, h, iterate_succ_apply']
    exact hmaps (hj j j.lt_succ_self)
  | i + 1, 0, hi, _, h => by
    refine (hy ?_).elim
    rw [show y = g^[0] y from rfl, ← h, iterate_succ_apply']
    exact hmaps (hi i i.lt_succ_self)
  | i + 1, j + 1, hi, hj, h => by
    rw [iterate_succ_apply', iterate_succ_apply'] at h
    have := iterate_eq_iterate hinj hmaps hx hy i j (fun m hm ↦ hi m (by omega))
      (fun m hm ↦ hj m (by omega)) (hinj (hi i (by omega)) (hj j (by omega)) h)
    exact ⟨by rw [this.1], this.2⟩

private theorem exists_iterate_notMem [Finite V] {g : V → V} {A B : Set V} (hinj : InjOn g A)
    (hmaps : MapsTo g A B) {x : V} (hx : x ∉ B) : ∃ n, g^[n] x ∉ A := by
  by_contra! h
  apply not_injective_infinite_finite (fun n : ℕ ↦ g^[n] x)
  intro i j hij
  exact (iterate_eq_iterate hinj hmaps hx hx i j (fun m _ ↦ h m) (fun m _ ↦ h m) hij).1

/-- The path `x, g x, g^[2] x, …, g^[k] x`. -/
private def orbitPath (g : V → V) (x : V) (k : ℕ) : List V :=
  (List.range (k + 1)).map (fun i ↦ g^[i] x)

private theorem mem_orbitPath {g : V → V} {x v : V} {k : ℕ} :
    v ∈ orbitPath g x k ↔ ∃ i ≤ k, g^[i] x = v := by
  simp only [orbitPath, List.mem_map, List.mem_range, Nat.lt_succ_iff]

private theorem orbitPath_getLast? (g : V → V) (x : V) (k : ℕ) :
    (orbitPath g x k).getLast? = some (g^[k] x) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [orbitPath])]
  simp only [orbitPath, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range, Nat.add_sub_cancel]

private theorem orbitPath_spec {g : V → V} {A B : Set V} (hinj : InjOn g A)
    (hmaps : MapsTo g A B) (hadj : ∀ u ∈ A, g u = u ∨ D.Adj u (g u)) {x : V} (hx : x ∉ B)
    {k : ℕ} (hk : ∀ m < k, g^[m] x ∈ A) :
    (orbitPath g x k).head? = some x ∧ (orbitPath g x k).Nodup ∧
      (orbitPath g x k).IsChain D.Adj := by
  refine ⟨by simp [orbitPath, List.head?_eq_getElem?], ?_, ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj h ↦ ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    exact (iterate_eq_iterate hinj hmaps hx hx i j (fun m hm ↦ hk m (by omega))
      (fun m hm ↦ hk m (by omega)) h).1
  · refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    simp only [orbitPath, List.length_map, List.length_range] at hi
    simp only [orbitPath, List.getElem_map, List.getElem_range]
    rcases hadj _ (hk i (by omega)) with h | h
    · rw [← iterate_succ_apply' g i x] at h
      have := (iterate_eq_iterate hinj hmaps hx hx (i + 1) i (fun m hm ↦ hk m (by omega))
        (fun m hm ↦ hk m (by omega)) h).1
      omega
    · rwa [iterate_succ_apply']

private theorem bijOn_of_ncard_eq [Finite V] {f : V → V} {P I : Set V} (hinj : InjOn f P)
    (hmaps : MapsTo f P I) (h : P.ncard = I.ncard) : BijOn f P I := by
  refine ⟨hmaps, hinj, ?_⟩
  have himg : f '' P = I :=
    eq_of_subset_of_ncard_le (image_subset_iff.mpr hmaps) (by rw [hinj.ncard_image, h])
  rw [← himg]
  exact surjOn_image f P

end Aux

/-! ### The Linkage Lemma -/

/-- A linking from `S` onto `T` yields the transversal `Sᶜ` of `(D.linkageFamily v)_{v ∈ Tᶜ}`:
map each vertex off `S` to its predecessor on its path, or to itself if it is on no path. -/
theorem IsLinking.isTransversal [Finite V] {P : S → List V} (h : D.IsLinking S T P) :
    Sᶜ.IsTransversal D.linkageFamily Tᶜ := by
  classical
  have hdisj : ∀ s s' : S, ∀ v, v ∈ P s → v ∈ P s' → s = s' := by
    intro s s' v hv hv'
    by_contra hne
    exact h.pairwise_disjoint hne hv hv'
  /- `σ v` is the predecessor of `v` on its path, if it has one -/
  let Q : V → Prop := fun v ↦ ∃ u, ∃ s : S, Pred (P s) u v
  let σ : V → V := fun v ↦ if hQ : Q v then hQ.choose else v
  have hσ : ∀ v u (s : S), Pred (P s) u v → σ v = u := by
    intro v u s hp
    have hQ : Q v := ⟨u, s, hp⟩
    obtain ⟨s', hp'⟩ := hQ.choose_spec
    obtain rfl : s' = s := hdisj s' s v hp'.mem_right hp.mem_right
    simp only [σ, hQ, ↓reduceDIte]
    exact hp'.left_unique (h.nodup s') hp
  have hσ' : ∀ v, ¬ Q v → σ v = v := fun v hQ ↦ by simp only [σ, hQ, ↓reduceDIte]
  /- a vertex off `S` on some path has a predecessor -/
  have hQ_of_mem : ∀ v ∉ S, ∀ s : S, v ∈ P s → Q v := by
    intro v hv s hvs
    obtain ⟨u, hu⟩ := exists_pred hvs (by
      rw [h.head?_eq s]
      intro h'
      exact hv (Option.some_inj.mp h' ▸ s.property))
    exact ⟨u, s, hu⟩
  have hmem : ∀ v, v ∈ D.linkageFamily (σ v) := by
    intro v
    by_cases hQ : Q v
    · obtain ⟨u, s, hp⟩ := hQ
      rw [hσ v u s hp]
      exact mem_insert_of_mem _ (hp.rel (h.isChain s))
    · rw [hσ' v hQ]
      exact mem_linkageFamily_self v
  have hmaps : MapsTo σ Sᶜ Tᶜ := by
    intro v hv hvT
    by_cases hQ : Q v
    · obtain ⟨u, s, hp⟩ := hQ
      rw [hσ v u s hp] at hvT
      obtain ⟨s', hlast⟩ := h.exists_getLast?_eq_of_mem u hvT
      obtain rfl := hdisj s s' u hp.mem_left (mem_of_getLast? hlast)
      exact hp.not_getLast? (h.nodup s) hlast
    · rw [hσ' v hQ] at hvT
      obtain ⟨s', hlast⟩ := h.exists_getLast?_eq_of_mem v hvT
      exact hQ (hQ_of_mem v hv s' (mem_of_getLast? hlast))
  have hinj : InjOn σ Sᶜ := by
    intro v hv w hw hvw
    by_cases hQv : Q v <;> by_cases hQw : Q w
    · obtain ⟨u, s, hp⟩ := hQv
      obtain ⟨u', s', hp'⟩ := hQw
      rw [hσ v u s hp, hσ w u' s' hp'] at hvw
      subst hvw
      obtain rfl := hdisj s s' u hp.mem_left hp'.mem_left
      exact hp.right_unique (h.nodup s) hp'
    · obtain ⟨u, s, hp⟩ := hQv
      rw [hσ v u s hp, hσ' w hQw] at hvw
      subst hvw
      exact absurd (hQ_of_mem u hw s hp.mem_left) hQw
    · obtain ⟨u, s, hp⟩ := hQw
      rw [hσ' v hQv, hσ w u s hp] at hvw
      subst hvw
      exact absurd (hQ_of_mem v hv s hp.mem_left) hQv
    · rwa [hσ' v hQv, hσ' w hQw] at hvw
  /- `|S| = |T|` via the end vertices of the paths, hence `|Sᶜ| = |Tᶜ|` -/
  have hST : S.ncard = T.ncard := by
    choose e he hlast using h.exists_getLast?_eq
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_eq_of_bijective (fun s ↦ (⟨e s, he s⟩ : T))
      ⟨fun s s' hss' ↦ ?_, fun t ↦ ?_⟩
    · have hss' : e s = e s' := congrArg Subtype.val hss'
      refine hdisj s s' (e s) (mem_of_getLast? (hlast s)) ?_
      rw [hss']
      exact mem_of_getLast? (hlast s')
    · obtain ⟨s, hs⟩ := h.exists_getLast?_eq_of_mem t t.property
      exact ⟨s, Subtype.ext (Option.some_inj.mp ((hlast s).symm.trans hs))⟩
  have hcard : Sᶜ.ncard = Tᶜ.ncard := by rw [ncard_compl, ncard_compl, hST]
  exact .of_bijOn (bijOn_of_ncard_eq hinj hmaps hcard) fun p _ ↦ hmem p

/-- A transversal `Sᶜ` of `(D.linkageFamily v)_{v ∈ Tᶜ}`, given by a bijection `σ : Sᶜ → Tᶜ`,
yields a linking from `S` onto `T`: the path from `s ∈ S` is `s, σ⁻¹ s, σ⁻¹ (σ⁻¹ s), …`, up to
the first vertex in `T`. -/
theorem linkable_of_isTransversal [Finite V] (h : Sᶜ.IsTransversal D.linkageFamily Tᶜ) :
    D.Linkable S T := by
  classical
  obtain ⟨f, hbij, hmem⟩ := h.exists_bijOn id
  /- `τ = σ⁻¹ : Tᶜ → Sᶜ` -/
  let τ : V → V := fun u ↦ if hu : ∃ v ∈ Sᶜ, f v = u then hu.choose else u
  have hτ : ∀ u ∈ Tᶜ, τ u ∈ Sᶜ ∧ f (τ u) = u := by
    intro u hu
    have hu' : ∃ v ∈ Sᶜ, f v = u := hbij.surjOn hu
    simp only [τ, hu', ↓reduceDIte]
    exact hu'.choose_spec
  have hτf : ∀ v ∈ Sᶜ, τ (f v) = v := by
    intro v hv
    have hv' : ∃ v' ∈ Sᶜ, f v' = f v := ⟨v, hv, rfl⟩
    simp only [τ, hv', ↓reduceDIte]
    exact hbij.injOn hv'.choose_spec.1 hv hv'.choose_spec.2
  have hτmaps : MapsTo τ Tᶜ Sᶜ := fun u hu ↦ (hτ u hu).1
  have hτinj : InjOn τ Tᶜ := fun u hu u' hu' huu' ↦ by
    rw [← (hτ u hu).2, ← (hτ u' hu').2, huu']
  have hτadj : ∀ u ∈ Tᶜ, τ u = u ∨ D.Adj u (τ u) := by
    intro u hu
    have := hmem (τ u) (hτ u hu).1
    rwa [(hτ u hu).2, linkageFamily, mem_insert_iff, mem_ofPred_eq] at this
  /- each orbit of `τ` starting in `S` reaches `T` -/
  have hex : ∀ s ∈ S, ∃ n, τ^[n] s ∉ Tᶜ := fun s hs ↦
    exists_iterate_notMem hτinj hτmaps (by simpa using hs)
  let P : S → List V := fun s ↦ orbitPath τ s (Nat.find (hex s s.property))
  have hk : ∀ s : S, ∀ m < Nat.find (hex s s.property), τ^[m] s ∈ Tᶜ :=
    fun s m hm ↦ not_not.mp (Nat.find_min (hex s s.property) hm)
  have hspec : ∀ s : S, (P s).head? = some ↑s ∧ (P s).Nodup ∧ (P s).IsChain D.Adj :=
    fun s ↦ orbitPath_spec hτinj hτmaps hτadj (by simp) (hk s)
  refine ⟨P,
    { head?_eq := fun s ↦ (hspec s).1
      nodup := fun s ↦ (hspec s).2.1
      isChain := fun s ↦ (hspec s).2.2
      exists_getLast?_eq := fun s ↦ ⟨τ^[Nat.find (hex s s.property)] s,
        by simpa using Nat.find_spec (hex s s.property), orbitPath_getLast? _ _ _⟩
      pairwise_disjoint := ?_
      exists_getLast?_eq_of_mem := ?_ }⟩
  · intro s s' hne v hv hv'
    obtain ⟨i, hi, rfl⟩ := mem_orbitPath.mp hv
    obtain ⟨j, hj, hij⟩ := mem_orbitPath.mp hv'
    exact hne (Subtype.ext (iterate_eq_iterate hτinj hτmaps (by simp)
      (by simp) i j (fun m hm ↦ hk s m (by omega)) (fun m hm ↦ hk s' m (by omega))
      hij.symm).2)
  · /- follow `σ` backwards from `t` until hitting `S` -/
    intro t ht
    obtain ⟨m, hm_out, hm_in⟩ : ∃ m, f^[m] t ∉ Sᶜ ∧ ∀ i < m, f^[i] t ∈ Sᶜ := by
      have hexf : ∃ n, f^[n] t ∉ Sᶜ :=
        exists_iterate_notMem hbij.injOn hbij.mapsTo (by simpa using ht)
      exact ⟨Nat.find hexf, Nat.find_spec hexf, fun i hi ↦ not_not.mp (Nat.find_min hexf hi)⟩
    have hs : f^[m] t ∈ S := by simpa using hm_out
    set s := f^[m] t
    have horb : ∀ i ≤ m, τ^[i] s = f^[m - i] t := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [iterate_succ_apply', ih (by omega), show m - i = (m - (i + 1)) + 1 by omega,
          iterate_succ_apply', hτf _ (hm_in _ (by omega))]
    have hkm : Nat.find (hex s hs) = m := by
      refine le_antisymm (Nat.find_min' _ (by rw [horb m le_rfl, Nat.sub_self]; simpa using ht))
        (not_lt.mp fun hlt ↦ Nat.find_spec (hex s hs) ?_)
      rw [horb _ hlt.le, show m - Nat.find (hex s hs) = (m - Nat.find (hex s hs) - 1) + 1 by
        omega, iterate_succ_apply']
      exact hbij.mapsTo (hm_in _ (by omega))
    refine ⟨⟨s, hs⟩, ?_⟩
    change (orbitPath τ s (Nat.find (hex s hs))).getLast? = some t
    rw [orbitPath_getLast?, hkm, horb m le_rfl, Nat.sub_self, iterate_zero_apply]

/-- **Linkage Lemma** (Ingleton–Piff): on a finite vertex type, there is a linking from `S` onto
`T` if and only if `Sᶜ` is a transversal of the family `(D.linkageFamily v)_{v ∈ Tᶜ}`. -/
theorem linkable_iff_isTransversal [Finite V] :
    D.Linkable S T ↔ Sᶜ.IsTransversal D.linkageFamily Tᶜ :=
  ⟨fun ⟨_, hP⟩ ↦ hP.isTransversal, linkable_of_isTransversal⟩

end Digraph
