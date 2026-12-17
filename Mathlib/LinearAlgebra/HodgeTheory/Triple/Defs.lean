/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.ModularLattice.OppModulo
public import Mathlib.Order.Monotone.Defs

import Mathlib.Tactic.Linarith

/-!
# Layer 0: the term-level core of mixed Hodge theory

This file defines the **term-level** (layer 0) heart of the mixed Hodge structure framework.
Everything here is about three plain functions `WC F F'' : ℤ → Submodule ℂ VC`; there are
no typeclasses for the filtrations, no coefficient field `K`, and no conjugation.  Lemmas that
only need a modular lattice are stated in that generality.

The two main front ends (layer 1a and 1b) both reduce to assertions about a single
`IsMixedHodgeTriple`, so all structural theorems (Deligne splitting, strictness, constructions)
are proved here **once** and inherited by both.

## Main definitions

* `IsMixedHodgeTriple WC F F''` : the axioms of a complex mixed Hodge structure at the
  function level.
* `deligneI WC F F'' p q` : Deligne's `I^{p,q}` splitting subspace.
* `IsTripleHom WC F F'' WC' F' F''' f` : a `ℂ`-linear map respecting all three filtrations.

## Main statements (to be proved in sibling files)

* `IsOppModulo.iff_isCompl_mkQ` (in `OppModulo` for submodules): bridge to quotient complements.
* `IsMixedHodgeTriple.F_bot` : separatedness of `F` (derived, not an axiom).
* `IsMixedHodgeTriple.F''_bot` : separatedness of `F''` (derived).
* `IsMixedHodgeTriple.isInternal_deligneI` : the `I^{p,q}` are an internal direct sum.
-/

@[expose] public section

variable {VC : Type*} [AddCommGroup VC] [Module ℂ VC]

/-! ### IsOppModulo for submodules -/

/-- The specialization of `IsOppModulo` to submodules: we unfold `Submodule.map mkQ`
into the spanning and separation conditions. -/
theorem IsOppModulo.iff_isCompl_mkQ {B T X Y : Submodule ℂ VC} (hBT : B ≤ T)
    (hXB : B ≤ X) (hXT : X ≤ T) (hYB : B ≤ Y) (hYT : Y ≤ T) :
    IsOppModulo B T X Y ↔
      IsCompl ((X.comap T.subtype).map (B.comap T.subtype).mkQ)
              ((Y.comap T.subtype).map (B.comap T.subtype).mkQ) := by
  set B' := B.comap T.subtype
  set X' := X.comap T.subtype
  set Y' := Y.comap T.subtype
  set q := B'.mkQ
  have hB'X' : B' ≤ X' := Submodule.comap_mono hXB
  have hB'Y' : B' ≤ Y' := Submodule.comap_mono hYB
  have hTsubinj : Function.Injective T.subtype := T.subtype_injective
  rw [IsOppModulo, sup_eq_left.mpr hXB, sup_eq_left.mpr hYB,
      sup_eq_left.mpr (hXB.trans le_sup_left)]
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  have hmX : X'.map T.subtype = X := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hXT]
  have hmY : Y'.map T.subtype = Y := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hYT]
  have hmB : B'.map T.subtype = B := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hBT]
  have hmtop : (⊤ : Submodule ℂ T).map T.subtype = T := by
    rw [Submodule.map_top]; exact Submodule.range_subtype T
  have hsup : X'.map q ⊔ Y'.map q = ⊤ ↔ X ⊔ Y = T := by
    rw [← Submodule.map_sup, Submodule.map_mkQ_eq_top,
        show B' ⊔ (X' ⊔ Y') = X' ⊔ Y' from sup_eq_right.mpr (hB'X'.trans le_sup_left)]
    constructor
    · intro h
      have := congr_arg (Submodule.map T.subtype) h
      rwa [Submodule.map_sup, hmX, hmY, hmtop] at this
    · intro h
      exact Submodule.map_injective_of_injective hTsubinj
        (by rw [Submodule.map_sup, hmX, hmY, hmtop, h])
  have hinf : X'.map q ⊓ Y'.map q = ⊥ ↔ X ⊓ Y = B := by
    have hmeet : X'.map q ⊓ Y'.map q = (X' ⊓ Y').map q := by
      apply le_antisymm
      · intro c hc
        simp only [Submodule.mem_inf, Submodule.mem_map] at hc ⊢
        obtain ⟨⟨x, hxX', hqxc⟩, y, hyY', hqyc⟩ := hc
        have hxy_B' : x - y ∈ B' := by
          rw [← Submodule.ker_mkQ B', LinearMap.mem_ker, map_sub, hqxc, hqyc, sub_self]
        have hxY' : x ∈ Y' := by
          have key : y + (x - y) ∈ Y' := Y'.add_mem hyY' (hB'Y' hxy_B')
          rwa [add_comm y (x - y), sub_add_cancel] at key
        exact ⟨x, ⟨hxX', hxY'⟩, hqxc⟩
      · exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    rw [hmeet, ← LinearMap.le_ker_iff_map, Submodule.ker_mkQ,
        show X' ⊓ Y' ≤ B' ↔ X' ⊓ Y' = B' from
          ⟨fun h => le_antisymm h (le_inf hB'X' hB'Y'), le_of_eq⟩]
    constructor
    · intro h
      have := congr_arg (Submodule.map T.subtype) h
      rwa [Submodule.map_inf T.subtype hTsubinj, hmX, hmY, hmB] at this
    · intro h
      rw [show X' ⊓ Y' = (X ⊓ Y).comap T.subtype from
            (Submodule.comap_inf X Y T.subtype).symm, h]
  constructor
  · rintro ⟨hspan, hsep⟩; exact ⟨hinf.mpr hsep, hsup.mpr hspan⟩
  · rintro ⟨hinf_eq, hcod⟩; exact ⟨hsup.mp hcod, hinf.mp hinf_eq⟩

/-! ### IsMixedHodgeTriple -/

/-- A **complex mixed Hodge structure** at the term level: three filtrations
`WC F F'' : ℤ → Submodule ℂ VC` satisfying the opposition axioms.

This is the layer-0 core; both layer-1a and layer-1b front ends reduce to it. -/
structure IsMixedHodgeTriple (WC F F'' : ℤ → Submodule ℂ VC) : Prop where
  /-- The weight filtration is increasing. -/
  monotone_W : Monotone WC
  /-- The Hodge filtration is decreasing. -/
  antitone_F : Antitone F
  /-- The opposite filtration is decreasing. -/
  antitone_F'' : Antitone F''
  /-- The weight filtration reaches `⊥`. -/
  W_bot : ∃ k : ℤ, WC k = ⊥
  /-- The weight filtration reaches `⊤`. -/
  W_top : ∃ k : ℤ, WC k = ⊤
  /-- The Hodge filtration is exhaustive. -/
  F_top : ∃ p : ℤ, F p = ⊤
  /-- The opposite filtration is exhaustive. -/
  F''_top : ∃ p : ℤ, F'' p = ⊤
  /-- **Graded opposition**: on each graded piece `gr^W_k = WC k / WC (k-1)`,
  the images of `F^p ∩ WC k` and `F''^{k+1-p} ∩ WC k` are complementary.
  (`F_bot` and `F''_bot` are derived theorems, not axioms.) -/
  gr_opposed (k p : ℤ) :
    IsOppModulo (WC (k - 1)) (WC k) (F p ⊓ WC k) (F'' (k + 1 - p) ⊓ WC k)

namespace IsMixedHodgeTriple

variable {WC F F'' : ℤ → Submodule ℂ VC}

/-- `WC (k-1) ≤ WC k` for all `k`. -/
theorem W_le (h : IsMixedHodgeTriple WC F F'') (k : ℤ) : WC (k - 1) ≤ WC k :=
  h.monotone_W (by linarith)

/-- The Hodge filtration is **separated**: there exists `p` with `F p = ⊥`.
(Derived from `gr_opposed`, `W_bot`, `W_top`, and `F''_top`; not an axiom.)

**Proof**: Take `p_star = k₁ + 1 - q'` where `WC k₁ = ⊤` and `F'' q' = ⊤`.
For large `p`, `F''(k+1-p) = ⊤` (since `F''` is antitone), so `gr_opposed k p_star` forces
`F p_star ≤ WC(k-1)` whenever `F p_star ≤ WC k` (the opposing element is `WC k` itself,
so the separation condition gives `F p_star ⊔ WC(k-1) = WC(k-1)` ← `IsOppModulo.X_le_B_of_Y_eq_T`).
Iterating from `k₁` down to `k₀`, we obtain `F p_star ≤ WC k₀ = ⊥`. -/
theorem F_bot (h : IsMixedHodgeTriple WC F F'') : ∃ p : ℤ, F p = ⊥ := by
  obtain ⟨k₁, hk₁⟩ := h.W_top
  obtain ⟨k₀, hk₀⟩ := h.W_bot
  obtain ⟨q', hq'⟩ := h.F''_top
  set p_star := k₁ + 1 - q'
  use p_star
  apply le_antisymm _ bot_le
  -- Induction: for all m : ℕ, F p_star ≤ WC (k₁ - ↑m)
  suffices h_ind : ∀ m : ℕ, F p_star ≤ WC (k₁ - ↑m) by
    calc F p_star
        ≤ WC (k₁ - ↑((k₁ - k₀).toNat)) := h_ind _
      _ ≤ WC k₀ := h.monotone_W (by linarith [Int.self_le_toNat (k₁ - k₀)])
      _ = ⊥ := hk₀
  intro m
  induction m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero]
    rw [hk₁]; exact le_top
  | succ n ih =>
    -- F'' at the opposition index equals ⊤: F''(q' - ↑n) = ⊤
    have hF''_top : F'' (q' - ↑n) = ⊤ :=
      le_antisymm le_top (hq' ▸ h.antitone_F'' (by linarith [Int.natCast_nonneg n]))
    -- The opposing element: F''((k₁-↑n)+1-p_star) ⊓ WC(k₁-↑n) = WC(k₁-↑n)
    have hcalc : (k₁ - ↑n) + 1 - p_star = q' - ↑n := by ring
    have hF''_eq : F'' ((k₁ - ↑n) + 1 - p_star) = ⊤ := by rw [hcalc]; exact hF''_top
    have hF''_inf : F'' ((k₁ - ↑n) + 1 - p_star) ⊓ WC (k₁ - ↑n) = WC (k₁ - ↑n) := by
      simp [hF''_eq]
    -- The X component simplifies via the inductive hypothesis
    have hFW : F p_star ⊓ WC (k₁ - ↑n) = F p_star := inf_eq_left.mpr ih
    -- Get the opposition at (k₁ - ↑n, p_star) and simplify
    have hopp := h.gr_opposed (k₁ - ↑n) p_star
    rw [hF''_inf, hFW] at hopp
    -- hopp : IsOppModulo (WC(k₁-↑n-1)) (WC(k₁-↑n)) (F p_star) (WC(k₁-↑n))
    -- Rewrite the goal: k₁ - ↑(n+1) = k₁ - ↑n - 1
    have hcastn : k₁ - ↑(n + 1) = k₁ - ↑n - 1 := by push_cast; ring
    rw [hcastn]
    exact IsOppModulo.X_le_B_of_Y_eq_T hopp ih

/-- The opposite filtration is **separated**: there exists `p` with `F'' p = ⊥`.
(Derived from `gr_opposed`, `W_bot`, `W_top`, and `F_top`; not an axiom.)

**Proof**: Symmetric to `F_bot`. Take `q_star = k₁ + 1 - p'` where `WC k₁ = ⊤` and `F p' = ⊤`.
For large `p`, `F(p'-↑n) = ⊤` (antitone), so `gr_opposed k (p'-↑n)` forces
`F'' q_star ≤ WC(k-1)` whenever `F'' q_star ≤ WC k`. -/
theorem F''_bot (h : IsMixedHodgeTriple WC F F'') : ∃ p : ℤ, F'' p = ⊥ := by
  obtain ⟨k₁, hk₁⟩ := h.W_top
  obtain ⟨k₀, hk₀⟩ := h.W_bot
  obtain ⟨p', hp'⟩ := h.F_top
  set q_star := k₁ + 1 - p'
  use q_star
  apply le_antisymm _ bot_le
  suffices h_ind : ∀ m : ℕ, F'' q_star ≤ WC (k₁ - ↑m) by
    calc F'' q_star
        ≤ WC (k₁ - ↑((k₁ - k₀).toNat)) := h_ind _
      _ ≤ WC k₀ := h.monotone_W (by linarith [Int.self_le_toNat (k₁ - k₀)])
      _ = ⊥ := hk₀
  intro m
  induction m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero]
    rw [hk₁]; exact le_top
  | succ n ih =>
    -- F at the opposition index equals ⊤: F(p' - ↑n) = ⊤
    have hF_top : F (p' - ↑n) = ⊤ :=
      le_antisymm le_top (hp' ▸ h.antitone_F (by linarith [Int.natCast_nonneg n]))
    -- The opposing element: F(p'-↑n) ⊓ WC(k₁-↑n) = WC(k₁-↑n)
    have hFW : F (p' - ↑n) ⊓ WC (k₁ - ↑n) = WC (k₁ - ↑n) := by simp [hF_top]
    -- The Y component: (k₁-↑n)+1-(p'-↑n) = q_star
    have hqeq : (k₁ - ↑n) + 1 - (p' - ↑n) = q_star := by ring
    -- The Y component simplifies via the inductive hypothesis
    have hF''W : F'' q_star ⊓ WC (k₁ - ↑n) = F'' q_star := inf_eq_left.mpr ih
    -- Get the opposition at (k₁ - ↑n, p' - ↑n) and simplify
    have hopp := h.gr_opposed (k₁ - ↑n) (p' - ↑n)
    rw [hFW, hqeq, hF''W] at hopp
    -- hopp : IsOppModulo (WC(k₁-↑n-1)) (WC(k₁-↑n)) (WC(k₁-↑n)) (F'' q_star)
    -- Rewrite the goal: k₁ - ↑(n+1) = k₁ - ↑n - 1
    have hcastn : k₁ - ↑(n + 1) = k₁ - ↑n - 1 := by push_cast; ring
    rw [hcastn]
    exact IsOppModulo.X_le_B_of_Y_eq_T hopp.symm ih

end IsMixedHodgeTriple

/-! ### Deligne splitting -/

/-- **Deligne's `I^{p,q}` splitting subspace** for a triple `(WC, F, F'')`.

`I^{p,q} = F^p ∩ W_{p+q} ∩ (F''^q ∩ W_{p+q} + ∑_{j≥1} F''^{q-j} ∩ W_{p+q-j-1})`

The sum over `j : ℕ` with `j ≥ 1` is encoded as the sum over `j : ℕ` shifted by 1. -/
noncomputable def deligneI (WC F F'' : ℤ → Submodule ℂ VC) (p q : ℤ) : Submodule ℂ VC :=
  F p ⊓ WC (p + q) ⊓
    (F'' q ⊓ WC (p + q) ⊔
      ⨆ j : ℕ, F'' (q - (↑j + 1)) ⊓ WC (p + q - ↑j - 2))

/-! ### Triple morphisms -/

/-- A **triple homomorphism**: a `ℂ`-linear map `f : VC →ₗ[ℂ] VC'` that respects
all three filtrations.  Strictness (i.e., `f (F^p ∩ WC^k) = f(VC) ∩ F'^p ∩ WC'^k`) is a
theorem proved from these axioms in a sibling file. -/
structure IsTripleHom {VC' : Type*} [AddCommGroup VC'] [Module ℂ VC']
    (WC F F'' : ℤ → Submodule ℂ VC)
    (WC' F' F''' : ℤ → Submodule ℂ VC')
    (f : VC →ₗ[ℂ] VC') : Prop where
  /-- `f` sends `WC k` into `WC' k`. -/
  map_W : ∀ k : ℤ, Submodule.map f (WC k) ≤ WC' k
  /-- `f` sends `F p` into `F' p`. -/
  map_F : ∀ p : ℤ, Submodule.map f (F p) ≤ F' p
  /-- `f` sends `F'' p` into `F''' p`. -/
  map_F'' : ∀ p : ℤ, Submodule.map f (F'' p) ≤ F''' p

end
