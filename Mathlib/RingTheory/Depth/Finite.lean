/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.KrullDimension.Regular

/-!
# The depth of a finite module over a Noetherian local ring is finite

We bound the depth of a finite module by the dimension of its support, and deduce that the depth
of a nontrivial finite module over a Noetherian local ring is finite.

## Main results

* `Ideal.depth_le_supportDim`: for a finite module `M` over a Noetherian ring `R` and an ideal
  `I` of `R` with `IM < M`, `I.depth M ≤ dim M`.
* `IsLocalRing.depth_le_ringKrullDim`: for a nontrivial finite module `M` over a Noetherian local
  ring `R`, `depth M ≤ dim R`.
* `IsLocalRing.depth_ne_top`: for such `M`, `depth M` is finite.
-/

public section

open IsLocalRing Module

universe u v

variable {R : Type u} [CommRing R] [Small.{v} R]

lemma Ideal.depth_le_supportDim [IsNoetherianRing R] (I : Ideal R)
    (M : ModuleCat.{v} R) [Module.Finite R M]
    (smul_lt : I • (⊤ : Submodule R M) < ⊤) : I.depth M ≤ supportDim R M := by
  have : Nontrivial M := (Submodule.nontrivial_iff R).mp ⟨_, _, smul_lt.ne⟩
  rw [Ideal.depth_eq_sSup_length_isRegular I M smul_lt,
    ← WithBot.le_unbot_iff (supportDim_ne_bot_of_nontrivial R M), sSup_le_iff]
  intro l ⟨rs, reg, mem, len⟩
  rw [← len, WithBot.le_unbot_iff, ENat.WithBot.coe_eq_natCast, ← zero_add (rs.length : WithBot ℕ∞)]
  have : Nontrivial (M ⧸ ofList rs • (⊤ : Submodule R M)) := reg.quot_ofList_smul_nontrivial ⊤
  exact (add_le_add_left (supportDim_nonneg_of_nontrivial R _) _).trans
    (supportDim_quotient_add_length_le_of_isWeaklyRegular rs reg.toIsWeaklyRegular)

theorem IsLocalRing.depth_le_supportDim [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M ≤ Module.supportDim R M :=
  Ideal.depth_le_supportDim _ M ((Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (maximalIdeal_le_jacobson (Module.annihilator R M))).lt_top')

theorem IsLocalRing.depth_le_ringKrullDim [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M ≤ ringKrullDim R :=
  (depth_le_supportDim M).trans (Module.supportDim_le_ringKrullDim R M)

theorem IsLocalRing.depth_ne_top [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M ≠ ⊤ :=
  WithBot.coe_inj.not.mp (ne_top_mono (depth_le_ringKrullDim M) ringKrullDim_ne_top)
