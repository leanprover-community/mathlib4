/-
Copyright (c) 2021 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Submonoid.DistribMulAction
public import Mathlib.GroupTheory.Subgroup.Center

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Actions by `Subgroup`s

These are just copies of the definitions about `Submonoid` starting from `Submonoid.mulAction`.

## Tags

subgroup, subgroups
-/

public section

namespace Subgroup
variable {G α β : Type*} [Group G]

/-- This shortcut instance provides a speedup. It takes any `MulAction S α`, not only the one
coming from `MulAction G α`, so that an action of `S` in the local context is still the one used. -/
@[to_additive /-- This shortcut instance provides a speedup. It takes any `AddAction S α`, not only
the one coming from `AddAction G α`, so that an action of `S` in the local context is still the one
used. -/]
instance smul (S : Subgroup G) [MulAction S α] : SMul S α :=
  ‹MulAction S α›.toSMul

/-- The pointwise action of a subgroup on sets, `Set.smulSet`. This shortcut instance is found
before `Subgroup.smul`, which on `Set α` would first look for an action of `G`. -/
@[expose, to_additive (attr := instance_reducible) /-- The pointwise action of an additive
subgroup on sets, `Set.vaddSet`. This shortcut instance is found before `AddSubgroup.vadd`, which
on `Set α` would first look for an action of `G`. -/]
protected def smulSet {S : Subgroup G} [SMul S α] : SMul S (Set α) :=
  Set.smulSet

scoped[Pointwise] attribute [instance] Subgroup.smulSet AddSubgroup.vaddSet

section MulAction
variable [MulAction G α] {S : Subgroup G}

/-- This shortcut instance provides a speedup. -/
@[to_additive /-- This shortcut instance provides a speedup. -/]
instance : MulAction S α := inferInstance

@[to_additive] lemma smul_def (g : S) (m : α) : g • m = (g : G) • m := rfl

@[to_additive (attr := simp)]
lemma mk_smul (g : G) (hg : g ∈ S) (a : α) : (⟨g, hg⟩ : S) • a = g • a := rfl

end MulAction

@[to_additive]
instance smulCommClass_left [MulAction G β] [SMul α β] [SMulCommClass G α β] (S : Subgroup G) :
    SMulCommClass S α β :=
  S.toSubmonoid.smulCommClass_left

@[to_additive]
instance smulCommClass_right [SMul α β] [MulAction G β] [SMulCommClass α G β] (S : Subgroup G) :
    SMulCommClass α S β :=
  S.toSubmonoid.smulCommClass_right

/-- Note that this provides `IsScalarTower S G G` which is needed by `smul_mul_assoc`. -/
@[to_additive]
instance [SMul α β] [MulAction G α] [MulAction G β] [IsScalarTower G α β] (S : Subgroup G) :
    IsScalarTower S α β :=
  inferInstanceAs (IsScalarTower S.toSubmonoid α β)

@[to_additive]
instance [MulAction G α] [FaithfulSMul G α] (S : Subgroup G) : FaithfulSMul S α :=
  inferInstanceAs (FaithfulSMul S.toSubmonoid α)

/-- The action by a subgroup is the action by the underlying group. -/
instance [AddMonoid α] [DistribMulAction G α] (S : Subgroup G) : DistribMulAction S α :=
  inferInstanceAs (DistribMulAction S.toSubmonoid α)

/-- The action by a subgroup is the action by the underlying group. -/
instance [Monoid α] [MulDistribMulAction G α] (S : Subgroup G) : MulDistribMulAction S α :=
  inferInstanceAs (MulDistribMulAction S.toSubmonoid α)

/-- The center of a group acts commutatively on that group. -/
instance center.smulCommClass_left : SMulCommClass (center G) G G :=
  Submonoid.center.smulCommClass_left

/-- The center of a group acts commutatively on that group. -/
instance center.smulCommClass_right : SMulCommClass G (center G) G :=
  Submonoid.center.smulCommClass_right

end Subgroup

open MonoidHom in
lemma MonoidWithZeroHom.comap_mker {M N P : Type*} [MulZeroOneClass M] [MulZeroOneClass N]
    [MulZeroOneClass P] (g : N →*₀ P) (f : M →*₀ N) :
    Submonoid.comap f (mker g) = mker (g.comp f) := rfl
