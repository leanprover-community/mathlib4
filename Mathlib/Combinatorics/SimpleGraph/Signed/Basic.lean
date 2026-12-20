/-
Copyright (c) 2026 Takuya Nemoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Takuya Nemoto
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Signed simple graphs and structural balance

This file introduces signed simple graphs, where the sign of an edge is encoded
by a Boolean parity: `false` means positive and `true` means negative.  The
parity of a walk is the xor of the parities of its edges, so it is `false`
exactly when the product of the signs along the walk is positive.

The main result is the structural balance characterization: a signed simple
graph is balanced, meaning every closed walk has positive sign product, if and
only if its vertices can be labelled by Booleans so that positive edges join
equal labels and negative edges join different labels.

## Main definitions

* `SimpleGraph.Signed`: a simple graph equipped with a symmetric edge-sign
  parity.
* `SimpleGraph.Signed.Walk.signParity`: the xor of edge-sign parities along a
  walk.
* `SimpleGraph.Signed.Balanced`: every closed walk has parity `false`.
* `SimpleGraph.Signed.HasBalancedPartition`: a Boolean labelling compatible
  with all edge signs.

## Main results

* `SimpleGraph.Signed.balanced_iff_hasBalancedPartition`

## References

* {cite "Harary1953"}[F. Harary, _On the notion of balance of a signed graph_]
* {cite "CartwrightHarary1956"}[D. Cartwright and F. Harary,
  _Structural balance: a generalization of Heider's theory_]
-/

@[expose] public section

namespace SimpleGraph

universe u

variable {V : Type u}

/-- A signed simple graph.  The sign parity of an edge is `false` for a
positive edge and `true` for a negative edge.  Values away from edges are
irrelevant; symmetry is required only on edges. -/
structure Signed (V : Type u) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The sign parity of a pair of vertices: `false` is positive and `true`
  is negative. -/
  sign : V → V → Bool
  /-- Edge-sign parity is symmetric on edges. -/
  sign_symm : ∀ {u v : V}, graph.Adj u v → sign v u = sign u v

namespace Signed

variable (S : Signed V)

namespace Walk

/-- The sign parity of a walk in a signed simple graph, defined as the xor of
the sign parities of its edges. -/
def signParity {u v : V} : S.graph.Walk u v → Bool
  | @SimpleGraph.Walk.nil _ _ _ => false
  | @SimpleGraph.Walk.cons _ _ u v _ h p => S.sign u v ^^ signParity p

@[simp]
theorem signParity_nil {v : V} :
    signParity S (SimpleGraph.Walk.nil : S.graph.Walk v v) = false :=
  rfl

@[simp]
theorem signParity_cons {u v w : V} (h : S.graph.Adj u v)
    (p : S.graph.Walk v w) :
    signParity S (SimpleGraph.Walk.cons h p) =
      (S.sign u v ^^ signParity S p) :=
  rfl

theorem signParity_append {u v w : V} (p : S.graph.Walk u v)
    (q : S.graph.Walk v w) :
    signParity S (p.append q) = (signParity S p ^^ signParity S q) := by
  induction p with
  | nil => simp [signParity]
  | cons h p ih =>
      simp only [SimpleGraph.Walk.cons_append, signParity_cons, ih]
      cases S.sign _ _ <;> cases signParity S p <;> cases signParity S q <;> rfl

private theorem signParity_reverseAux {u v w : V} (p : S.graph.Walk u v)
    (q : S.graph.Walk u w) :
    signParity S (p.reverseAux q) = (signParity S p ^^ signParity S q) := by
  induction p generalizing w with
  | nil => simp [SimpleGraph.Walk.reverseAux, signParity]
  | cons h p ih =>
      rw [SimpleGraph.Walk.reverseAux, ih, signParity_cons, signParity_cons,
        S.sign_symm h]
      cases S.sign _ _ <;> cases signParity S p <;> cases signParity S q <;> rfl

theorem signParity_reverse {u v : V} (p : S.graph.Walk u v) :
    signParity S p.reverse = signParity S p := by
  rw [SimpleGraph.Walk.reverse, signParity_reverseAux]
  cases signParity S p <;> rfl

end Walk

/-- A signed simple graph is balanced if every closed walk has positive sign
product, encoded by sign parity `false`. -/
def Balanced : Prop :=
  ∀ (v : V) (p : S.graph.Walk v v), Walk.signParity S p = false

/-- A signed simple graph has a balanced partition if vertices can be labelled
by Booleans so that the sign parity of every edge is the xor of its endpoint
labels.  Thus positive edges join equal labels and negative edges join
different labels. -/
def HasBalancedPartition : Prop :=
  ∃ f : V → Bool, ∀ {u v : V}, S.graph.Adj u v → S.sign u v = (f u ^^ f v)

private theorem signParity_eq_xor_of_partition (f : V → Bool)
    (hf : ∀ {u v : V}, S.graph.Adj u v → S.sign u v = (f u ^^ f v))
    {u v : V} (p : S.graph.Walk u v) :
    Walk.signParity S p = (f u ^^ f v) := by
  induction p with
  | nil => cases f _ <;> rfl
  | cons h p ih =>
      rw [Walk.signParity_cons, hf h, ih]
      cases f _ <;> cases f _ <;> cases f _ <;> rfl

theorem balanced_of_hasBalancedPartition (h : S.HasBalancedPartition) :
    S.Balanced := by
  obtain ⟨f, hf⟩ := h
  intro v p
  rw [signParity_eq_xor_of_partition S f hf p]
  cases f v <;> rfl

private noncomputable def componentRoot (v : V) : V :=
  Classical.choose (Quot.exists_rep (S.graph.connectedComponentMk v))

private theorem connectedComponentMk_componentRoot (v : V) :
    S.graph.connectedComponentMk (componentRoot S v) =
      S.graph.connectedComponentMk v :=
  Classical.choose_spec (Quot.exists_rep (S.graph.connectedComponentMk v))

private theorem reachable_componentRoot (v : V) :
    S.graph.Reachable (componentRoot S v) v :=
  SimpleGraph.ConnectedComponent.exact
    (connectedComponentMk_componentRoot S v)

private theorem componentRoot_eq_of_adj {u v : V} (h : S.graph.Adj u v) :
    componentRoot S u = componentRoot S v := by
  exact congrArg (fun c => Classical.choose (Quot.exists_rep c))
    (SimpleGraph.ConnectedComponent.sound h.reachable)

theorem hasBalancedPartition_of_balanced (hbal : S.Balanced) :
    S.HasBalancedPartition := by
  classical
  let p : ∀ v : V, S.graph.Walk (componentRoot S v) v :=
    fun v => Classical.choice (reachable_componentRoot S v)
  refine ⟨fun v => Walk.signParity S (p v), ?_⟩
  intro u v hadj
  have hroot : componentRoot S u = componentRoot S v :=
    componentRoot_eq_of_adj S hadj
  let q : S.graph.Walk (componentRoot S u) (componentRoot S u) :=
    ((p u).append hadj.toWalk).append ((hroot.symm ▸ p v).reverse)
  have hcast : Walk.signParity S (hroot.symm ▸ p v) =
      Walk.signParity S (p v) := by
    have key : ∀ {a b : V} (h : a = b) (w : S.graph.Walk a v),
        Walk.signParity S (h ▸ w) = Walk.signParity S w := by
      intro a b h w
      cases h
      rfl
    exact key hroot.symm (p v)
  have hclosed := hbal (componentRoot S u) q
  simp only [q, Walk.signParity_append, Walk.signParity_reverse, hcast] at hclosed
  have hedge : Walk.signParity S hadj.toWalk = S.sign u v := by
    simp [Walk.signParity]
  rw [hedge] at hclosed
  cases ha : Walk.signParity S (p u) <;> cases hb : Walk.signParity S (p v) <;>
    cases hc : S.sign u v <;> simp [ha, hb, hc] at hclosed ⊢

/-- The structural balance characterization for signed simple graphs:
balance of all closed walks is equivalent to the existence of a compatible
Boolean labelling of the vertices. -/
theorem balanced_iff_hasBalancedPartition :
    S.Balanced ↔ S.HasBalancedPartition :=
  ⟨hasBalancedPartition_of_balanced S, balanced_of_hasBalancedPartition S⟩

end Signed

end SimpleGraph
