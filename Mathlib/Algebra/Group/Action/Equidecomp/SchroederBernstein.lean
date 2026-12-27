/-
Copyright (c) 2026 Adrien Coye de Brunélis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Coye de Brunélis
-/
module

public import Mathlib.Algebra.Group.Action.Equidecomp
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Schröder–Bernstein for equidecompositions

If `A` is equidecomposable with a subset of `B` and `B` is equidecomposable with a subset of `A`,
then `A` and `B` are equidecomposable. This is the Banach–Schröder–Bernstein theorem, one of the
standard steps in the proof of the Banach–Tarski paradox.

## Main definitions

* `Equidecomp.ofEquiv`: an equidecomposition built from a bijection `A ≃ B` that moves each point
  by an element of a fixed finite set.

## Main results

* `Equidecomp.schroeder_bernstein`: the Schröder–Bernstein theorem for equidecompositions. The
  resulting equidecomposition only uses the motions of the first equidecomposition and the
  inverses of the motions of the second.

## Implementation notes

The proof applies `Function.Embedding.schroeder_bernstein_of_rel` to the relation "the second
point is obtained from the first by one of finitely many motions". This avoids the usual
argument through the partition of `A` into the pieces moved by each group element.
-/

public section

variable {X G : Type*}

open Function Set Pointwise

namespace Equidecomp

section SMul

variable [SMul G X]

/-- An equidecomposition of `A` with `B` built from a bijection `e : A ≃ B` together with a finite
set `S` of group elements such that each `e a` is obtained from `a` by an element of `S`.
Outside of `A` and `B`, the function and its inverse are the identity. -/
@[expose] noncomputable def ofEquiv {A B : Set X} (e : A ≃ B) (S : Finset G)
    (h : ∀ a : A, ∃ g ∈ S, (e a : X) = g • (a : X)) : Equidecomp X G := by
  classical
  exact
  { source := A
    target := B
    toFun := fun x ↦ if hx : x ∈ A then e ⟨x, hx⟩ else x
    invFun := fun y ↦ if hy : y ∈ B then e.symm ⟨y, hy⟩ else y
    map_source' := fun {x} hx ↦ by simp [hx]
    map_target' := fun {y} hy ↦ by simp [hy]
    left_inv' := fun {x} hx ↦ by simp [hx]
    right_inv' := fun {y} hy ↦ by simp [hy]
    isDecompOn' := ⟨S, fun x hx ↦ by simpa [hx] using h ⟨x, hx⟩⟩ }

variable {A B : Set X} (e : A ≃ B) (S : Finset G) (h : ∀ a : A, ∃ g ∈ S, (e a : X) = g • (a : X))

@[simp]
theorem source_ofEquiv : (ofEquiv e S h).source = A := rfl

@[simp]
theorem target_ofEquiv : (ofEquiv e S h).target = B := rfl

theorem ofEquiv_apply {x : X} (hx : x ∈ A) : ofEquiv e S h x = e ⟨x, hx⟩ := by
  classical
  simp [ofEquiv, hx]

theorem isDecompOn_ofEquiv : IsDecompOn (ofEquiv e S h) A S := by
  intro x hx
  rw [ofEquiv_apply e S h hx]
  exact h ⟨x, hx⟩

end SMul

section Group

variable [Group G] [MulAction G X]

open scoped Classical in
/-- **Schröder–Bernstein theorem for equidecompositions**: if `A` is equidecomposable with a
subset of `B` and `B` is equidecomposable with a subset of `A`, then `A` and `B` are
equidecomposable. The resulting equidecomposition only uses motions of `f` and inverses of
motions of `g`. -/
theorem schroeder_bernstein {A B : Set X} (f g : Equidecomp X G)
    (hfA : f.source = A) (hfB : f.target ⊆ B) (hgB : g.source = B) (hgA : g.target ⊆ A) :
    ∃ e : Equidecomp X G, e.source = A ∧ e.target = B ∧
      IsDecompOn e A (f.witness ∪ g.witness⁻¹) := by
  subst hfA hgB
  let f' : f.source → g.source := fun a ↦ ⟨f a, hfB (f.map_source a.property)⟩
  let g' : g.source → f.source := fun b ↦ ⟨g b, hgA (g.map_source b.property)⟩
  have hf' : Injective f' := fun a b hab ↦
    Subtype.ext <| f.injOn a.property b.property (congrArg Subtype.val hab)
  have hg' : Injective g' := fun a b hab ↦
    Subtype.ext <| g.injOn a.property b.property (congrArg Subtype.val hab)
  let R : f.source → g.source → Prop := fun a b ↦
    ∃ s ∈ f.witness ∪ g.witness⁻¹, (b : X) = s • (a : X)
  obtain ⟨k, hk, hR⟩ := Embedding.schroeder_bernstein_of_rel hf' hg' R
    (fun a ↦ by
      obtain ⟨s, hs, hfa⟩ := f.isDecompOn a a.property
      exact ⟨s, Finset.mem_union_left _ hs, hfa⟩)
    (fun b ↦ by
      obtain ⟨t, ht, hgb⟩ := g.isDecompOn b b.property
      refine ⟨t⁻¹, Finset.mem_union_right _ (Finset.inv_mem_inv ht), ?_⟩
      change (b : X) = t⁻¹ • g b
      rw [hgb, inv_smul_smul])
  exact ⟨ofEquiv (Equiv.ofBijective k hk) _ hR, rfl, rfl, isDecompOn_ofEquiv _ _ _⟩

end Group

end Equidecomp
