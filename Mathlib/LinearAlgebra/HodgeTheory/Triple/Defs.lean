/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.ModularLattice.OppModulo

/-!
# Mixed Hodge triples

A complex mixed Hodge structure on a complex vector space `VC` consists of an increasing weight
filtration `W` and two decreasing filtrations `F`, `F''` such that on each graded piece
$\mathrm{gr}^W_k = W_k / W_{k-1}$ the filtrations induced by `F` and `F''` are `k`-opposed: the
images of $F^p \cap W_k$ and $F''^{k+1-p} \cap W_k$ are complementary. For a mixed Hodge
structure over a field `K → ℝ`, `F''` is the complex conjugate of `F`.

This file states these axioms for three plain functions `W F F'' : ℤ → α` with values in a
bounded lattice, the typical case being `α = Submodule ℂ VC`. Theorems about mixed Hodge
structures that only depend on the three filtrations are proved at this level and shared by
the complex and real versions (`IsComplexMixedHodge`, `IsMixedHodge`).

## Main definitions

* `IsMixedHodgeTriple WC F F''` : the axioms of a complex mixed Hodge structure.
* `deligneI WC F F'' p q` : Deligne's subspace $I^{p,q}$.
* `IsTripleHom WC F F'' WC' F' F''' f` : a `ℂ`-linear map respecting all three filtrations.

## Main statements

* `IsMixedHodgeTriple.symm` : the axioms are symmetric in `F` and `F''`.
* `IsMixedHodgeTriple.exists_F_eq_bot`, `IsMixedHodgeTriple.exists_F''_eq_bot` : `F` and `F''`
  are separated. These are consequences of the axioms, not part of them.

## References

* [P. Deligne, *Théorie de Hodge II*, §1.2][deligne_hodge2]
* [C. Peters, J. Steenbrink, *Mixed Hodge Structures*, Chapter 3][peters_steenbrink2008]

The formalization follows the earlier formalization of mixed Hodge structures in the Tau Ceti
project (`TauCeti.Hodge.MixedHodgeStructure`); in particular the formula for `deligneI` is
its `deligneSplitting`.
-/

public section

/-- If a monotone `ℤ`-indexed family satisfies `f k₀ = ⊥` and `f k₁ = ⊤`, and `X` satisfies
`X ≤ f k → X ≤ f (k - 1)` for all `k ≤ k₁`, then `X = ⊥`. -/
private theorem Monotone.eq_bot_of_le_sub_one {α : Type*} [PartialOrder α] [BoundedOrder α]
    {f : ℤ → α} (hf : Monotone f) {k₀ k₁ : ℤ} (hk₀ : f k₀ = ⊥) (hk₁ : f k₁ = ⊤) {X : α}
    (step : ∀ k ≤ k₁, X ≤ f k → X ≤ f (k - 1)) : X = ⊥ := by
  have key (k : ℤ) : k ≤ k₁ → X ≤ f k := by
    induction k using Int.inductionOn' (b := k₁) with
    | zero => simp [hk₁]
    | succ k hk _ => omega
    | pred k hk ih => exact fun _ ↦ step k hk (ih hk)
  exact le_bot_iff.1 (hk₀ ▸ (key _ (min_le_right k₀ k₁)).trans (hf (min_le_left _ _)))

/-! ### Mixed Hodge triples -/

/-- The axioms of a **complex mixed Hodge structure** for three filtrations `WC F F'' : ℤ → α`
([Deligne, *Théorie de Hodge II*, §1.2 and §2.3][deligne_hodge2]): `WC` is increasing and `F`,
`F''` are decreasing, `WC` reaches `⊥` and `⊤`, `F` and `F''` reach `⊤`, and on each graded piece
`WC k / WC (k - 1)` the filtrations `F p` and `F'' (k + 1 - p)` are opposed. -/
structure IsMixedHodgeTriple {α : Type*} [Lattice α] [BoundedOrder α] (WC F F'' : ℤ → α) :
    Prop where
  /-- The weight filtration is increasing. -/
  monotone_W : Monotone WC
  /-- The Hodge filtration is decreasing. -/
  antitone_F : Antitone F
  /-- The opposite filtration is decreasing. -/
  antitone_F'' : Antitone F''
  /-- The weight filtration is separated. -/
  exists_W_eq_bot : ∃ k, WC k = ⊥
  /-- The weight filtration is exhaustive. -/
  exists_W_eq_top : ∃ k, WC k = ⊤
  /-- The Hodge filtration is exhaustive. -/
  exists_F_eq_top : ∃ p, F p = ⊤
  /-- The opposite filtration is exhaustive. -/
  exists_F''_eq_top : ∃ p, F'' p = ⊤
  /-- On the graded piece `WC k / WC (k - 1)`, `F p` and `F'' (k + 1 - p)` are opposed. -/
  gr_opposed (k p : ℤ) :
    IsOppModulo (WC (k - 1)) (WC k) (F p ⊓ WC k) (F'' (k + 1 - p) ⊓ WC k)

namespace IsMixedHodgeTriple

variable {α : Type*} [Lattice α] [BoundedOrder α] {WC F F'' : ℤ → α}

theorem W_sub_one_le (h : IsMixedHodgeTriple WC F F'') (k : ℤ) : WC (k - 1) ≤ WC k :=
  h.monotone_W (Int.sub_le_self k zero_le_one)

/-- The axioms of a mixed Hodge triple are symmetric in `F` and `F''`. -/
theorem symm (h : IsMixedHodgeTriple WC F F'') : IsMixedHodgeTriple WC F'' F where
  monotone_W := h.monotone_W
  antitone_F := h.antitone_F''
  antitone_F'' := h.antitone_F
  exists_W_eq_bot := h.exists_W_eq_bot
  exists_W_eq_top := h.exists_W_eq_top
  exists_F_eq_top := h.exists_F''_eq_top
  exists_F''_eq_top := h.exists_F_eq_top
  gr_opposed k p := by
    simpa [sub_sub_cancel] using (h.gr_opposed k (k + 1 - p)).symm

theorem comm : IsMixedHodgeTriple WC F F'' ↔ IsMixedHodgeTriple WC F'' F := ⟨symm, symm⟩

/-- The Hodge filtration of a mixed Hodge triple is separated. -/
theorem exists_F_eq_bot (h : IsMixedHodgeTriple WC F F'') : ∃ p, F p = ⊥ := by
  obtain ⟨k₁, hk₁⟩ := h.exists_W_eq_top
  obtain ⟨k₀, hk₀⟩ := h.exists_W_eq_bot
  obtain ⟨q, hq⟩ := h.exists_F''_eq_top
  -- Below `k₁`, the opposite filtration is `⊤` at the index paired with `k₁ + 1 - q`, so
  -- `F (k₁ + 1 - q)` drops one weight step at a time.
  refine ⟨k₁ + 1 - q, h.monotone_W.eq_bot_of_le_sub_one hk₀ hk₁ fun k hk hX ↦ ?_⟩
  have hopp := h.gr_opposed k (k₁ + 1 - q)
  have hT : F'' (k + 1 - (k₁ + 1 - q)) = ⊤ := top_unique (hq ▸ h.antitone_F'' (by omega))
  rw [inf_eq_left.2 hX, hT, top_inf_eq] at hopp
  exact hopp.le_of_right_top

/-- The opposite filtration of a mixed Hodge triple is separated. -/
theorem exists_F''_eq_bot (h : IsMixedHodgeTriple WC F F'') : ∃ p, F'' p = ⊥ :=
  h.symm.exists_F_eq_bot

end IsMixedHodgeTriple

/-! ### Deligne splitting -/

/-- **Deligne's subspace $I^{p,q}$** of a triple `(WC, F, F'')`
([Deligne, *Théorie de Hodge II*, 1.2.8][deligne_hodge2];
[Peters–Steenbrink, *Mixed Hodge Structures*, Lemma–Definition 3.4][peters_steenbrink2008]):

$$I^{p,q} = F^p \cap W_{p+q} \cap
  \Big(F''^q \cap W_{p+q} + \sum_{j \geq 1} F''^{q-j} \cap W_{p+q-j-1}\Big).$$

The sum over `j ≥ 1` is written as a supremum over `j : ℕ`, with `j + 1` in place of `j`. -/
def deligneI {α : Type*} [CompleteLattice α] (WC F F'' : ℤ → α) (p q : ℤ) : α :=
  F p ⊓ WC (p + q) ⊓
    (F'' q ⊓ WC (p + q) ⊔ ⨆ j : ℕ, F'' (q - (j + 1)) ⊓ WC (p + q - j - 2))

theorem deligneI_def {α : Type*} [CompleteLattice α] (WC F F'' : ℤ → α) (p q : ℤ) :
    deligneI WC F F'' p q = F p ⊓ WC (p + q) ⊓
      (F'' q ⊓ WC (p + q) ⊔ ⨆ j : ℕ, F'' (q - (j + 1)) ⊓ WC (p + q - j - 2)) := (rfl)

/-! ### Morphisms of triples -/

/-- A **morphism of triples**: a `ℂ`-linear map `f : VC →ₗ[ℂ] VC'` that respects the three
filtrations. -/
structure IsTripleHom {VC VC' : Type*} [AddCommGroup VC] [Module ℂ VC] [AddCommGroup VC']
    [Module ℂ VC'] (WC F F'' : ℤ → Submodule ℂ VC) (WC' F' F''' : ℤ → Submodule ℂ VC')
    (f : VC →ₗ[ℂ] VC') : Prop where
  /-- `f` respects the weight filtrations. -/
  map_W_le (k : ℤ) : (WC k).map f ≤ WC' k
  /-- `f` respects the Hodge filtrations. -/
  map_F_le (p : ℤ) : (F p).map f ≤ F' p
  /-- `f` respects the opposite filtrations. -/
  map_F''_le (p : ℤ) : (F'' p).map f ≤ F''' p

end
