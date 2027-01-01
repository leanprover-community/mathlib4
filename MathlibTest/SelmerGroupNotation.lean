/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

import Mathlib.RingTheory.DedekindDomain.SelmerGroup

set_option doc.verso true
set_option doc.verso.suggestions false

/-! Tests for the notation `K⟮S, n⟯` for `IsDedekindDomain.selmerGroup`. -/

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (S S' : Set (IsDedekindDomain.HeightOneSpectrum R)) (n : ℕ)

/-! The Selmer group should pretty print as `K⟮S, n⟯`, but only when the notation's scope is open. -/

/-- info: IsDedekindDomain.selmerGroup : Subgroup (Units.ModPow K n) -/
#guard_msgs in
#check IsDedekindDomain.selmerGroup (K := K) (S := S) (n := n)

open scoped IsDedekindDomain

/-- info: K⟮S, n⟯ : Subgroup (Units.ModPow K n) -/
#guard_msgs in
#check IsDedekindDomain.selmerGroup (K := K) (S := S) (n := n)

open IsDedekindDomain

/-- info: K⟮S, n⟯ : Subgroup (Units.ModPow K n) -/
#guard_msgs in
#check K⟮S, n⟯

/-! This should also work for arguments that are not variables. A field that is not an atom is
printed in parentheses, so that the output can be read back. -/

/--
info: (FractionRing R)⟮S ∪ S', n + 1⟯ : Subgroup (Units.ModPow (FractionRing R) (n + 1))
-/
#guard_msgs in
#check (FractionRing R)⟮S ∪ S', n + 1⟯

/-! The notation should pretty print as an argument, before a projection and as a type. -/

/-- info: K⟮S, n⟯.subtype : ↥K⟮S, n⟯ →* Units.ModPow K n -/
#guard_msgs in
#check Subgroup.subtype K⟮S, n⟯

/-- info: K⟮S, n⟯.subtype : ↥K⟮S, n⟯ →* Units.ModPow K n -/
#guard_msgs in
#check K⟮S, n⟯.subtype

/-- info: fun x => ↑x : ↥K⟮S, n⟯ → Units.ModPow K n -/
#guard_msgs in
#check fun x : ↥K⟮S, n⟯ ↦ (x : Units.ModPow K n)

/-! It should show in the statement of a theorem. -/

/-- info: selmerGroup.monotone : S ⊆ S' → K⟮S, n⟯ ≤ K⟮S', n⟯ -/
#guard_msgs in
#check selmerGroup.monotone (K := K) (S := S) (S' := S') (n := n)

/-! `K⟮S, n⟯` should not pretty print when `pp.notation` is set to false or `pp.explicit` is set to
true. -/

set_option pp.notation false in
/-- info: selmerGroup : Subgroup (Units.ModPow K n) -/
#guard_msgs in
#check K⟮S, n⟯

set_option pp.explicit true in
/-- info: @selmerGroup R -/
#guard_msgs (substring := true) in
#check K⟮S, n⟯
