/-
Copyright (c) 2019 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Nicolò Cavalleri
-/
module

public import Mathlib.Algebra.Algebra.FunLike
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Algebraic structures over continuous functions

In this file we define instances of algebraic structures over the type `ContinuousMap X β`
(denoted `C(X, β)`) of *bundled* continuous maps from `X` to `β`. For example, `C(X, β)`
is a group when `β` is a group, a ring when `β` is a ring, etc.

For each type of algebraic structure, we also define an appropriate subobject of `X → β`
with carrier `{ f : X → β | Continuous f }`. For example, when `β` is a group, a subgroup
`continuousSubgroup X β` of `X → β` is constructed with carrier `{ f : X → β | Continuous f }`.

Note that, rather than using the derived algebraic structures on these subobjects
(for example, when `β` is a group, the derived group structure on `continuousSubgroup X β`),
one should use `C(X, β)` with the appropriate instance of the structure.
-/

@[expose] public section

assert_not_exists StoneCech

--attribute [elab_without_expected_type] Continuous.comp

namespace ContinuousFunctions

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : { f : X → Y | Continuous f }}

instance : CoeFun { f : X → Y | Continuous f } fun _ => X → Y :=
  ⟨Subtype.val⟩

end ContinuousFunctions

namespace ContinuousMap

variable {X : Type*} {β : Type*} {γ : Type*}
variable [TopologicalSpace X] [TopologicalSpace β] [TopologicalSpace γ]

/-! ## `mul` and `add` -/

@[to_additive]
instance instMul [Mul β] [ContinuousMul β] : Mul C(X, β) :=
  ⟨fun f g => ⟨f * g, continuous_mul.comp (f.continuous.prodMk g.continuous :)⟩⟩

@[to_additive]
instance [Mul β] [ContinuousMul β] : IsMulApply C(X, β) where

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias coe_mul := FunLike.coe_mul

@[to_additive (attr := deprecated (since := "2026-11-29"))] protected alias mul_apply := mul_apply

@[to_additive (attr := simp)]
theorem mul_comp [Mul γ] [ContinuousMul γ] (f₁ f₂ : C(β, γ)) (g : C(X, β)) :
    (f₁ * f₂).comp g = f₁.comp g * f₂.comp g :=
  rfl

/-! ## `one` -/

@[to_additive]
instance [One β] : One C(X, β) :=
  ⟨const X 1⟩

@[to_additive]
instance [One β] : IsOneApply C(X, β) where

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias coe_one := FunLike.coe_one

@[to_additive (attr := deprecated (since := "2026-11-29"))] protected alias one_apply := one_apply

@[to_additive (attr := simp)]
theorem one_comp [One γ] (g : C(X, β)) : (1 : C(β, γ)).comp g = 1 :=
  rfl

@[to_additive (attr := simp)]
theorem comp_one [One β] (g : C(β, γ)) : g.comp (1 : C(X, β)) = const X (g 1) := rfl

@[to_additive (attr := simp)]
theorem const_one [One β] : const X (1 : β) = 1 := rfl

/-! ## `Nat.cast` -/

instance [NatCast β] : NatCast C(X, β) :=
  ⟨fun n => ContinuousMap.const _ n⟩

instance [NatCast β] : IsNatCastApply C(X, β) where

@[deprecated (since := "2026-11-29")] alias coe_natCast := FunLike.coe_natCast

@[deprecated (since := "2026-11-29")] alias natCast_apply := natCast_apply_eq_const

/-! ## `Int.cast` -/

instance [IntCast β] : IntCast C(X, β) :=
  ⟨fun n => ContinuousMap.const _ n⟩

instance [IntCast β] : IsIntCastApply C(X, β) where

@[deprecated (since := "2026-11-29")] alias coe_intCast := FunLike.coe_intCast

@[deprecated (since := "2026-11-29")] alias intCast_apply := intCast_apply_eq_const

/-! ## `nsmul` and `pow` -/

@[to_additive]
instance instPPow [Semigroup β] [ContinuousMul β] : Pow C(X, β) ℕ+ :=
  ⟨fun f n => ⟨(⇑f) ^ n, f.continuous.ppow n⟩⟩

@[to_additive]
instance [Semigroup β] [ContinuousMul β] : IsPowApply ℕ+ C(X, β) where

@[to_additive]
instance instPow [Monoid β] [ContinuousMul β] : Pow C(X, β) ℕ :=
  ⟨fun f n => ⟨(⇑f) ^ n, f.continuous.pow n⟩⟩

@[to_additive]
instance [Monoid β] [ContinuousMul β] : IsPowApply ℕ C(X, β) where

@[to_additive (attr := deprecated (since := "2026-11-29")) (reorder := f n)] alias coe_pow :=
  FunLike.coe_pow

@[to_additive (attr := deprecated (since := "2026-11-29"))] protected alias pow_apply := pow_apply

@[to_additive]
theorem pow_comp [Monoid γ] [ContinuousMul γ] (f : C(β, γ)) (n : ℕ) (g : C(X, β)) :
    (f ^ n).comp g = f.comp g ^ n :=
  rfl

-- Don't make `nsmul_comp` simp as the linter complains it's redundant w.r.t. `smul_comp`
attribute [simp] pow_comp

/-! ## `inv` and `neg` -/

@[to_additive]
instance [Inv β] [ContinuousInv β] : Inv C(X, β) where inv f := ⟨f⁻¹, f.continuous.inv⟩

@[to_additive]
instance [Inv β] [ContinuousInv β] : IsInvApply C(X, β) where

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias coe_inv := FunLike.coe_inv

@[to_additive (attr := deprecated (since := "2026-11-29"))] protected alias inv_apply := inv_apply

@[to_additive (attr := simp)]
theorem inv_comp [Inv γ] [ContinuousInv γ] (f : C(β, γ)) (g : C(X, β)) :
    f⁻¹.comp g = (f.comp g)⁻¹ :=
  rfl

/-! ## `div` and `sub` -/

@[to_additive]
instance [Div β] [ContinuousDiv β] : Div C(X, β) where
  div f g := ⟨f / g, f.continuous.div' g.continuous⟩

@[to_additive]
instance [Div β] [ContinuousDiv β] : IsDivApply C(X, β) where

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias coe_div := FunLike.coe_div

@[to_additive (attr := deprecated (since := "2026-11-29"))] protected alias div_apply := div_apply

@[to_additive (attr := simp)]
theorem div_comp [Div γ] [ContinuousDiv γ] (f g : C(β, γ)) (h : C(X, β)) :
    (f / g).comp h = f.comp h / g.comp h :=
  rfl

/-! ## `zpow` and `zsmul` -/

@[to_additive]
instance instZPow [Group β] [IsTopologicalGroup β] : Pow C(X, β) ℤ where
  pow f z := ⟨(⇑f) ^ z, f.continuous.zpow z⟩

@[to_additive]
instance [Group β] [IsTopologicalGroup β] : IsPowApply ℤ C(X, β) where

@[to_additive (attr := deprecated (since := "2026-11-29")) (reorder := f n)] alias coe_zpow :=
  FunLike.coe_pow

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias zpow_apply := pow_apply

@[to_additive]
theorem zpow_comp [Group γ] [IsTopologicalGroup γ] (f : C(β, γ)) (z : ℤ) (g : C(X, β)) :
    (f ^ z).comp g = f.comp g ^ z :=
  rfl

-- Don't make `zsmul_comp` simp as the linter complains it's redundant w.r.t. `smul_comp`
attribute [simp] zpow_comp

end ContinuousMap

section GroupStructure

/-!
## Group structure

In this section we show that continuous functions valued in a topological group inherit
the structure of a group.
-/

section Subtype

/-- The `Submonoid` of continuous maps `X → β`. -/
@[to_additive /-- The `AddSubmonoid` of continuous maps `X → β`. -/]
def continuousSubmonoid (X : Type*) (β : Type*) [TopologicalSpace X] [TopologicalSpace β]
    [MulOneClass β] [ContinuousMul β] : Submonoid (X → β) where
  carrier := { f : X → β | Continuous f }
  one_mem' := @continuous_const _ _ _ _ 1
  mul_mem' fc gc := fc.mul gc

/-- The subgroup of continuous maps `X → β`. -/
@[to_additive /-- The `AddSubgroup` of continuous maps `X → β`. -/]
def continuousSubgroup (X : Type*) (β : Type*) [TopologicalSpace X] [TopologicalSpace β] [Group β]
    [IsTopologicalGroup β] : Subgroup (X → β) :=
  { continuousSubmonoid X β with inv_mem' := fun fc => Continuous.inv fc }

end Subtype

namespace ContinuousMap

variable {X β : Type*} [TopologicalSpace X] [TopologicalSpace β]

@[to_additive]
instance [Semigroup β] [ContinuousMul β] : Semigroup C(X, β) := fast_instance% FunLike.semigroup

@[to_additive]
instance [CommSemigroup β] [ContinuousMul β] : CommSemigroup C(X, β) := fast_instance%
  FunLike.commSemigroup

@[to_additive]
instance [MulOneClass β] [ContinuousMul β] : MulOneClass C(X, β) := fast_instance%
  FunLike.mulOneClass

instance [MulZeroClass β] [ContinuousMul β] : MulZeroClass C(X, β) := fast_instance%
  FunLike.mulZeroClass

instance [SemigroupWithZero β] [ContinuousMul β] : SemigroupWithZero C(X, β) := fast_instance%
  FunLike.semigroupWithZero

@[to_additive]
instance [Monoid β] [ContinuousMul β] : Monoid C(X, β) := fast_instance% FunLike.monoid

instance [MonoidWithZero β] [ContinuousMul β] : MonoidWithZero C(X, β) := fast_instance%
  FunLike.monoidWithZero

@[to_additive]
instance [CommMonoid β] [ContinuousMul β] : CommMonoid C(X, β) := fast_instance% FunLike.commMonoid

instance [CommMonoidWithZero β] [ContinuousMul β] : CommMonoidWithZero C(X, β) := fast_instance%
  FunLike.commMonoidWithZero

@[to_additive]
instance [LocallyCompactSpace X] [Mul β] [ContinuousMul β] : ContinuousMul C(X, β) :=
  ⟨by
    refine continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun x : (C(X, β) × C(X, β)) × X => x.fst.fst x.snd :=
      continuous_eval.comp (continuous_fst.prodMap continuous_id)
    have h2 : Continuous fun x : (C(X, β) × C(X, β)) × X => x.fst.snd x.snd :=
      continuous_eval.comp (continuous_snd.prodMap continuous_id)
    exact h1.mul h2⟩

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias coeFnMonoidHom :=
  FunLike.coeMonoidHom

variable (X) in
/-- Composition on the left by a (continuous) homomorphism of topological monoids, as a
`MonoidHom`. Similar to `MonoidHom.compLeft`. -/
@[to_additive (attr := simps)
/-- Composition on the left by a (continuous) homomorphism of topological `AddMonoid`s, as an
`AddMonoidHom`. Similar to `AddMonoidHom.comp_left`. -/]
protected def _root_.MonoidHom.compLeftContinuous {γ : Type*} [Monoid β] [ContinuousMul β]
    [TopologicalSpace γ] [Monoid γ] [ContinuousMul γ] (g : β →* γ) (hg : Continuous g) :
    C(X, β) →* C(X, γ) where
  toFun f := (⟨g, hg⟩ : C(β, γ)).comp f
  map_one' := ext fun _ => g.map_one
  map_mul' _ _ := ext fun _ => g.map_mul _ _

/-- Composition on the right as a `MonoidHom`. Similar to `MonoidHom.compHom'`. -/
@[to_additive (attr := simps)
      /-- Composition on the right as an `AddMonoidHom`. Similar to `AddMonoidHom.compHom'`. -/]
def compMonoidHom' {γ : Type*} [TopologicalSpace γ] [MulOneClass γ] [ContinuousMul γ]
    (g : C(X, β)) : C(β, γ) →* C(X, γ) where
  toFun f := f.comp g
  map_one' := one_comp g
  map_mul' f₁ f₂ := mul_comp f₁ f₂ g

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias coe_prod := FunLike.coe_prod

@[to_additive (attr := deprecated (since := "2026-11-29"))] protected alias prod_apply := prod_apply

@[to_additive]
instance [Group β] [IsTopologicalGroup β] : Group C(X, β) := fast_instance% FunLike.group

@[to_additive]
instance instCommGroupContinuousMap [CommGroup β] [IsTopologicalGroup β] :
    CommGroup C(X, β) := fast_instance% FunLike.commGroup

@[to_additive]
instance [CommGroup β] [IsTopologicalGroup β] : IsTopologicalGroup C(X, β) where
  continuous_mul := by
    let : UniformSpace β := IsTopologicalGroup.rightUniformSpace β
    have : IsUniformGroup β := isUniformGroup_of_commGroup
    rw [continuous_iff_continuousAt]
    rintro ⟨f, g⟩
    rw [ContinuousAt, tendsto_iff_forall_isCompact_tendstoUniformlyOn, nhds_prod_eq]
    exact fun K hK =>
      uniformContinuous_mul.comp_tendstoUniformlyOn
        ((tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp Filter.tendsto_id K hK).prodMk
          (tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp Filter.tendsto_id K hK))
  continuous_inv := by
    let : UniformSpace β := IsTopologicalGroup.rightUniformSpace β
    have : IsUniformGroup β := isUniformGroup_of_commGroup
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    exact fun K hK =>
      uniformContinuous_inv.comp_tendstoUniformlyOn
        (tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp Filter.tendsto_id K hK)

@[to_additive (attr := deprecated hasProd_apply +typeChanged (since := "2026-11-30"))]
protected theorem hasProd_apply {γ : Type*} [CommMonoid β] [ContinuousMul β]
    {f : γ → C(X, β)} {g : C(X, β)} {L : SummationFilter γ} (hf : HasProd f g L) (x : X) :
    HasProd (fun i : γ => f i x) (g x) L :=
  hf.map (FunLike.evalMonoidHom C(X, β) x) (continuous_eval_const x)

@[to_additive (attr := deprecated multipliable_apply +typeChanged (since := "2026-11-30"))]
protected theorem multipliable_apply [CommMonoid β] [ContinuousMul β] {γ : Type*} {f : γ → C(X, β)}
    {L : SummationFilter γ} (hf : Multipliable f L) (x : X) : Multipliable (fun i : γ ↦ f i x) L :=
  (hasProd_apply hf.hasProd x).multipliable

@[to_additive (attr := deprecated tprod_apply +typeChanged (since := "2026-11-30"))]
protected theorem tprod_apply [T2Space β] [CommMonoid β] [ContinuousMul β] {γ : Type*}
    {f : γ → C(X, β)} {L : SummationFilter γ} (hf : Multipliable f L) [L.NeBot] (x : X) :
    ∏'[L] i : γ, f i x = (∏'[L] i : γ, f i) x :=
  (hasProd_apply hf.hasProd x).tprod_eq

end ContinuousMap

end GroupStructure

section RingStructure

/-!
## Ring structure

In this section we show that continuous functions valued in a topological semiring `R` inherit
the structure of a ring.
-/

section Subtype

/-- The subsemiring of continuous maps `X → β`. -/
def continuousSubsemiring (X : Type*) (R : Type*) [TopologicalSpace X] [TopologicalSpace R]
    [NonAssocSemiring R] [IsTopologicalSemiring R] : Subsemiring (X → R) :=
  { continuousAddSubmonoid X R, continuousSubmonoid X R with }

/-- The subring of continuous maps `X → β`. -/
def continuousSubring (X : Type*) (R : Type*) [TopologicalSpace X] [TopologicalSpace R] [Ring R]
    [IsTopologicalRing R] : Subring (X → R) :=
  { continuousAddSubgroup X R, continuousSubsemiring X R with }

end Subtype

namespace ContinuousMap

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [NonUnitalNonAssocSemiring β] [IsTopologicalSemiring β] : NonUnitalNonAssocSemiring C(X, β) :=
  fast_instance% FunLike.nonUnitalNonAssocSemiring

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [NonUnitalSemiring β]
    [IsTopologicalSemiring β] : NonUnitalSemiring C(X, β) := fast_instance%
  FunLike.nonUnitalSemiring

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [AddMonoidWithOne β]
    [ContinuousAdd β] : AddMonoidWithOne C(X, β) := fast_instance% FunLike.addMonoidWithOne

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [NonAssocSemiring β]
    [IsTopologicalSemiring β] : NonAssocSemiring C(X, β) := fast_instance% FunLike.nonAssocSemiring

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [Semiring β]
    [IsTopologicalSemiring β] : Semiring C(X, β) := fast_instance% FunLike.semiring

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [NonUnitalNonAssocRing β] [IsTopologicalRing β] : NonUnitalNonAssocRing C(X, β) :=
  fast_instance% FunLike.nonUnitalNonAssocRing

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [NonUnitalRing β]
    [IsTopologicalRing β] : NonUnitalRing C(X, β) := fast_instance% FunLike.nonUnitalRing

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [NonAssocRing β]
    [IsTopologicalRing β] : NonAssocRing C(X, β) := fast_instance% FunLike.nonAssocRing

instance instRing {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [Ring β]
    [IsTopologicalRing β] : Ring C(X, β) := fast_instance% FunLike.ring

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [NonUnitalCommSemiring β] [IsTopologicalSemiring β] : NonUnitalCommSemiring C(X, β) :=
  fast_instance% FunLike.nonUnitalCommSemiring

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [CommSemiring β]
    [IsTopologicalSemiring β] : CommSemiring C(X, β) := fast_instance% FunLike.commSemiring

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [NonUnitalCommRing β]
    [IsTopologicalRing β] : NonUnitalCommRing C(X, β) := fast_instance% FunLike.nonUnitalCommRing

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [CommRing β]
    [IsTopologicalRing β] : CommRing C(X, β) := fast_instance% FunLike.commRing

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [LocallyCompactSpace X]
    [NonUnitalSemiring β] [IsTopologicalSemiring β] : IsTopologicalSemiring C(X, β) where

instance {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [LocallyCompactSpace X]
    [NonUnitalRing β] [IsTopologicalRing β] : IsTopologicalRing C(X, β) where

/-- Composition on the left by a (continuous) homomorphism of topological semirings, as a
`RingHom`.  Similar to `RingHom.compLeft`. -/
@[simps!]
protected def _root_.RingHom.compLeftContinuous (X : Type*) {β : Type*} {γ : Type*}
    [TopologicalSpace X]
    [TopologicalSpace β] [Semiring β] [IsTopologicalSemiring β] [TopologicalSpace γ] [Semiring γ]
    [IsTopologicalSemiring γ] (g : β →+* γ) (hg : Continuous g) : C(X, β) →+* C(X, γ) :=
  { g.toMonoidHom.compLeftContinuous X hg, g.toAddMonoidHom.compLeftContinuous X hg with }

/-- Coercion to a function as a `RingHom`. -/
@[deprecated FunLike.coeRingHom +typeChanged (since := "2026-11-29")]
def coeFnRingHom {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β] [Semiring β]
    [IsTopologicalSemiring β] : C(X, β) →+* X → β :=
  { FunLike.coeMonoidHom C(X, β), FunLike.coeAddMonoidHom C(X, β) with }

@[deprecated FunLike.coeRingHom_apply +typeChanged (since := "2026-11-29")]
lemma coeFnRingHom_apply {X : Type*} {β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [Semiring β] [IsTopologicalSemiring β] (f : C(X, β)) (a : X) :
  coeFnRingHom f a = f a := rfl

end ContinuousMap

end RingStructure

section ModuleStructure

/-!
## Module structure

In this section we show that continuous functions valued in a topological module `M` over a
topological semiring `R` inherit the structure of a module.
-/

section Subtype

variable (X : Type*) [TopologicalSpace X]
variable (R : Type*) [Semiring R]
variable (M : Type*) [TopologicalSpace M] [AddCommGroup M]
variable [Module R M] [ContinuousConstSMul R M] [IsTopologicalAddGroup M]

/-- The `R`-submodule of continuous maps `X → M`. -/
def continuousSubmodule : Submodule R (X → M) :=
  { continuousAddSubgroup X M with
    carrier := { f : X → M | Continuous f }
    smul_mem' := fun c _ hf => hf.const_smul c }

end Subtype

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R R₁ : Type*} {M : Type*}
  [TopologicalSpace M] {M₂ : Type*} [TopologicalSpace M₂]

@[to_additive]
instance instSMul [SMul R M] [ContinuousConstSMul R M] : SMul R C(X, M) :=
  ⟨fun r f => ⟨r • ⇑f, f.continuous.const_smul r⟩⟩

@[to_additive]
instance [SMul R M] [ContinuousConstSMul R M] : IsSMulApply R C(X, M) where

@[to_additive (attr := deprecated (since := "2026-11-29"))] alias coe_smul := FunLike.coe_smul

@[to_additive (attr := deprecated (since := "2026-11-29"))] protected alias smul_apply := smul_apply

@[to_additive]
instance [SMul R M] [ContinuousConstSMul R M] : ContinuousConstSMul R C(X, M) where
  continuous_const_smul r := continuous_postcomp ⟨_, continuous_const_smul r⟩

@[to_additive]
instance [TopologicalSpace R] [SMul R M] [ContinuousSMul R M] :
    ContinuousSMul R C(X, M) :=
  ⟨(continuous_postcomp ⟨_, continuous_smul⟩).comp continuous_prodMk_const⟩

@[to_additive (attr := simp)]
theorem smul_comp [SMul R M] [ContinuousConstSMul R M] (r : R) (f : C(Y, M)) (g : C(X, Y)) :
    (r • f).comp g = r • f.comp g :=
  rfl

@[to_additive]
instance [SMul R M] [ContinuousConstSMul R M] [SMul R₁ M] [ContinuousConstSMul R₁ M]
    [SMulCommClass R R₁ M] : SMulCommClass R R₁ C(X, M) := FunLike.smulCommClass

instance [SMul R M] [ContinuousConstSMul R M] [SMul R₁ M] [ContinuousConstSMul R₁ M] [SMul R R₁]
    [IsScalarTower R R₁ M] : IsScalarTower R R₁ C(X, M) := FunLike.isScalarTower

instance [SMul R M] [SMul Rᵐᵒᵖ M] [ContinuousConstSMul R M] [IsCentralScalar R M] :
    IsCentralScalar R C(X, M) := FunLike.isCentralScalar

instance [SMul R M] [ContinuousConstSMul R M] [Mul M] [ContinuousMul M] [IsScalarTower R M M] :
    IsScalarTower R C(X, M) C(X, M) where
  smul_assoc _ _ _ := ext fun _ => smul_mul_assoc ..

instance [SMul R M] [ContinuousConstSMul R M] [Mul M] [ContinuousMul M] [SMulCommClass R M M] :
    SMulCommClass R C(X, M) C(X, M) where
  smul_comm _ _ _ := ext fun _ => (mul_smul_comm ..).symm

instance [SMul R M] [ContinuousConstSMul R M] [Mul M] [ContinuousMul M] [SMulCommClass M R M] :
    SMulCommClass C(X, M) R C(X, M) where
  smul_comm _ _ _ := ext fun _ => smul_comm (_ : M) ..

instance [Monoid R] [MulAction R M] [ContinuousConstSMul R M] : MulAction R C(X, M) :=
  fast_instance% FunLike.mulAction

instance [Monoid R] [AddMonoid M] [DistribMulAction R M] [ContinuousAdd M]
    [ContinuousConstSMul R M] : DistribMulAction R C(X, M) := fast_instance%
  FunLike.distribMulAction

variable [Semiring R] [AddCommMonoid M] [AddCommMonoid M₂]
variable [ContinuousAdd M] [Module R M] [ContinuousConstSMul R M]
variable [ContinuousAdd M₂] [Module R M₂] [ContinuousConstSMul R M₂]

instance module : Module R C(X, M) := fast_instance% FunLike.module

variable (R)

set_option fun_prop.projDefaultTransparency true in
/-- Composition on the left by a continuous linear map, as a `ContinuousLinearMap`.
Similar to `LinearMap.compLeft`. -/
@[simps]
protected def _root_.ContinuousLinearMap.compLeftContinuous (X : Type*) [TopologicalSpace X]
    (g : M →L[R] M₂) : C(X, M) →L[R] C(X, M₂) where
  __ := g.toLinearMap.toAddMonoidHom.compLeftContinuous X g.continuous
  map_smul' := fun c _ => ext fun _ => g.map_smul' c _

/-- The constant map `x ↦ y ↦ x` as a `ContinuousLinearMap`. -/
@[simps!]
def _root_.ContinuousLinearMap.const (X : Type*) [TopologicalSpace X] : M →L[R] C(X, M) where
  toFun m := .const X m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercion to a function as a `LinearMap`. -/
@[deprecated FunLike.coeLinearMap +typeChanged (since := "2026-11-29")]
def coeFnLinearMap : C(X, M) →ₗ[R] X → M :=
  { FunLike.coeAddMonoidHom C(X, M) with
    map_smul' := FunLike.coe_smul }

@[deprecated FunLike.coeLinearMap_apply +typeChanged (since := "2026-11-29")]
lemma coeFnLinearMap_apply (f : C(X, M)) (a : X) : coeFnLinearMap R f a = f a := rfl

/-- Coercion to a function as a `ContinuousLinearMap`. -/
@[simps! apply]
def coeFnCLM : C(X, M) →L[R] X → M where
  __ := FunLike.coeLinearMap R C(X, M)
  cont := continuous_coeFun

@[simp]
lemma toLinearMap_coeFnCLM :
    (coeFnCLM R (X := X) (M := M)).toLinearMap = FunLike.coeLinearMap R C(X, M) := rfl

variable (M) in
/-- Composition on the right by a continuous map, as a `ContinuousLinearMap`. -/
@[simps]
def compCLM (f : C(X, Y)) : C(Y, M) →L[R] C(X, M) where
  toFun g := g.comp f
  map_add' _ _ := add_comp _ _ f
  map_smul' _ _ := smul_comp _ _ f

/-- Evaluation at a point, as a continuous linear map. -/
@[simps apply]
def evalCLM (x : X) : C(X, M) →L[R] M where
  toFun f := f x
  map_add' _ _ := add_apply _ _ x
  map_smul' _ _ := smul_apply _ _ x

end ContinuousMap

end ModuleStructure

section AlgebraStructure

/-!
## Algebra structure

In this section we show that continuous functions valued in a topological algebra `A` over a ring
`R` inherit the structure of an algebra. Note that the hypothesis that `A` is a topological algebra
is obtained by requiring that `A` be both a `ContinuousSMul` and a `IsTopologicalSemiring`. -/

section Subtype

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommSemiring R] {A : Type*}
  [TopologicalSpace A] [Semiring A] [Algebra R A] [IsTopologicalSemiring A]

/-- The `R`-subalgebra of continuous maps `X → A`. -/
def continuousSubalgebra : Subalgebra R (X → A) :=
  { continuousSubsemiring X A with
    carrier := { f : X → A | Continuous f }
    algebraMap_mem' := fun r => (continuous_const : Continuous fun _ : X => algebraMap R A r) }

end Subtype

section ContinuousMap

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommSemiring R] {A : Type*}
  [TopologicalSpace A] [Semiring A] [Algebra R A] [IsTopologicalSemiring A] {A₂ : Type*}
  [TopologicalSpace A₂] [Semiring A₂] [Algebra R A₂] [IsTopologicalSemiring A₂]

/-- Continuous constant functions as a `RingHom`. -/
def ContinuousMap.C : R →+* C(X, A) where
  toFun := fun c : R => ⟨fun _ : X => (algebraMap R A) c, continuous_const⟩
  map_one' := by ext _; exact (algebraMap R A).map_one
  map_mul' c₁ c₂ := by ext _; exact (algebraMap R A).map_mul _ _
  map_zero' := by ext _; exact (algebraMap R A).map_zero
  map_add' c₁ c₂ := by ext _; exact (algebraMap R A).map_add _ _

@[simp]
theorem ContinuousMap.C_apply (r : R) (a : X) : ContinuousMap.C r a = algebraMap R A r :=
  rfl

instance ContinuousMap.algebra : Algebra R C(X, A) where
  algebraMap := ContinuousMap.C
  commutes' c f := by ext x; exact Algebra.commutes' _ _
  smul_def' c f := by ext x; exact Algebra.smul_def' _ _

variable (R)

/-- Composition on the left by a (continuous) homomorphism of topological `R`-algebras, as an
`AlgHom`. Similar to `AlgHom.compLeft`. -/
@[simps!]
protected def AlgHom.compLeftContinuous {X : Type*} [TopologicalSpace X] (g : A →ₐ[R] A₂)
    (hg : Continuous g) : C(X, A) →ₐ[R] C(X, A₂) :=
  { g.toRingHom.compLeftContinuous X hg with
    commutes' := fun _ => ContinuousMap.ext fun _ => g.commutes' _ }

variable (A)

/-- Precomposition of functions into a topological semiring by a continuous map is an algebra
homomorphism. -/
@[simps]
def ContinuousMap.compRightAlgHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(Y, A) →ₐ[R] C(X, A) where
  toFun g := g.comp f
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  commutes' _ := ext fun _ ↦ rfl

theorem ContinuousMap.compRightAlgHom_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : Continuous (compRightAlgHom R A f) :=
  continuous_precomp f

variable {A}

/-- Coercion to a function as an `AlgHom`. -/
@[deprecated FunLike.coeAlgHom +typeChanged (since := "2026-11-29")]
def ContinuousMap.coeFnAlgHom : C(X, A) →ₐ[R] X → A :=
  { (ContinuousMap.coeFnRingHom : C(X, A) →+* _) with
    commutes' := fun _ => rfl }

@[deprecated FunLike.coeAlgHom +typeChanged (since := "2026-11-29")]
lemma ContinuousMap.coeFnAlgHom_apply (f : C(X, A)) (a : X) : coeFnAlgHom R f a = f a := rfl

variable {R}

/-- A version of `Set.SeparatesPoints` for subalgebras of the continuous functions,
used for stating the Stone-Weierstrass theorem.
-/
abbrev Subalgebra.SeparatesPoints (s : Subalgebra R C(X, A)) : Prop :=
  Set.SeparatesPoints ((fun f : C(X, A) => (f : X → A)) '' (s : Set C(X, A)))

theorem Subalgebra.separatesPoints_monotone :
    Monotone fun s : Subalgebra R C(X, A) => s.SeparatesPoints := fun s s' r h x y n => by
  obtain ⟨f, m, w⟩ := h n
  rcases m with ⟨f, ⟨m, rfl⟩⟩
  exact ⟨_, ⟨f, ⟨r m, rfl⟩⟩, w⟩

@[deprecated algebraMap_apply +typeChanged (since := "2026-11-29")]
protected theorem ContinuousMap.algebraMap_apply (k : R) (a : X) :
    algebraMap R C(X, A) k a = k • (1 : A) := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

variable {𝕜 : Type*} [TopologicalSpace 𝕜]
variable (s : Set C(X, 𝕜)) (f : s) (x : X)

/--
A set of continuous maps "separates points strongly"
if for each pair of distinct points there is a function with specified values on them.

We give a slightly unusual formulation, where the specified values are given by some
function `v`, and we ask `f x = v x ∧ f y = v y`. This avoids needing a hypothesis `x ≠ y`.

In fact, this definition would work perfectly well for a set of non-continuous functions,
but as the only current use case is in the Stone-Weierstrass theorem,
writing it this way avoids having to deal with casts inside the set.
(This may need to change if we do Stone-Weierstrass on non-compact spaces,
where the functions would be continuous functions vanishing at infinity.)
-/
def Set.SeparatesPointsStrongly (s : Set C(X, 𝕜)) : Prop :=
  ∀ (v : X → 𝕜) (x y : X), ∃ f ∈ s, (f x : 𝕜) = v x ∧ f y = v y

variable [Field 𝕜] [IsTopologicalRing 𝕜]

/--
Working in continuous functions into a topological field,
a subalgebra of functions that separates points also separates points strongly.

By the hypothesis, we can find a function `f` so `f x ≠ f y`.
By an affine transformation in the field we can arrange so that `f x = a` and `f x = b`.
-/
theorem Subalgebra.SeparatesPoints.strongly {s : Subalgebra 𝕜 C(X, 𝕜)} (h : s.SeparatesPoints) :
    (s : Set C(X, 𝕜)).SeparatesPointsStrongly := fun v x y => by
  by_cases n : x = y
  · subst n
    exact ⟨_, (v x • (1 : s) : s).prop, mul_one _, mul_one _⟩
  obtain ⟨-, ⟨f, hf, rfl⟩, hxy⟩ := h n
  replace hxy : f x - f y ≠ 0 := sub_ne_zero_of_ne hxy
  let a := v x
  let b := v y
  let f' : s :=
    ((b - a) * (f x - f y)⁻¹) • (algebraMap _ s (f x) - (⟨f, hf⟩ : s)) + algebraMap _ s a
  refine ⟨f', f'.prop, ?_, ?_⟩
  · simp [a, b, f']
  · simp [a, b, f', inv_mul_cancel_right₀ hxy]

end ContinuousMap

instance ContinuousMap.subsingleton_subalgebra (X : Type*) [TopologicalSpace X] (R : Type*)
    [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] [Subsingleton X] :
    Subsingleton (Subalgebra R C(X, R)) :=
  ⟨fun s₁ s₂ => by
    cases isEmpty_or_nonempty X
    · have : Subsingleton C(X, R) := DFunLike.coe_injective.subsingleton
      subsingleton
    · inhabit X
      ext f
      have h : f = algebraMap R C(X, R) (f default) := by
        ext x'
        simp only [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        congr
        simp [eq_iff_true_of_subsingleton]
      rw [h]
      simp⟩

end AlgebraStructure

section ModuleOverContinuousFunctions

/-!
## Structure as module over scalar functions

If `M` is a module over `R`, then we show that the space of continuous functions from `X` to `M`
is naturally a module over the ring of continuous functions from `X` to `R`. -/

namespace ContinuousMap

variable
  {X : Type*} [TopologicalSpace X]
  {R : Type*} [Semiring R] [TopologicalSpace R]
  {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M] [ContinuousSMul R M]

instance instSMul' : SMul C(X, R) C(X, M) :=
  ⟨fun f g => ⟨fun x => f x • g x, by fun_prop⟩⟩

/-- Coercion to a function for a scalar-valued continuous map multiplying a vector-valued one
(as opposed to `ContinuousMap.coe_smul` which is multiplication by a constant scalar). -/
@[simp] lemma coe_smul' (f : C(X, R)) (g : C(X, M)) :
    ⇑(f • g) = ⇑f • ⇑g :=
  rfl

/-- Evaluation of a scalar-valued continuous map multiplying a vector-valued one
(as opposed to `ContinuousMap.smul_apply` which is multiplication by a constant scalar). -/
-- (this doesn't need to be @[simp] since it can be derived from `coe_smul'` and `Pi.smul_apply'`)
lemma smul_apply' (f : C(X, R)) (g : C(X, M)) (x : X) :
    (f • g) x = f x • g x :=
  rfl

instance module' [IsTopologicalSemiring R] [ContinuousAdd M] :
    Module C(X, R) C(X, M) where
  smul_add c f g := by ext x; exact smul_add (c x) (f x) (g x)
  add_smul c₁ c₂ f := by ext x; exact add_smul (c₁ x) (c₂ x) (f x)
  mul_smul c₁ c₂ f := by ext x; exact mul_smul (c₁ x) (c₂ x) (f x)
  one_smul f := by ext x; exact one_smul R (f x)
  zero_smul f := by ext x; exact zero_smul _ _
  smul_zero r := by ext x; exact smul_zero _

end ContinuousMap

end ModuleOverContinuousFunctions

/-! ## Evaluation as a bundled map -/

variable {X : Type*} (S R : Type*) [TopologicalSpace X] [CommSemiring S] [CommSemiring R]
variable [Algebra S R] [TopologicalSpace R] [IsTopologicalSemiring R]

/-- Evaluation of continuous maps at a point, bundled as an algebra homomorphism. -/
@[simps]
def ContinuousMap.evalAlgHom (x : X) : C(X, R) →ₐ[S] R where
  toFun f := f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

section curry

namespace ContinuousMap

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

@[to_additive (attr := simp)]
lemma curry_mul_apply [Mul Z] [ContinuousMul Z] (f g : C(X × Y, Z)) (x : X) :
    (f * g).curry x = f.curry x * g.curry x :=
  rfl

@[to_additive (attr := simp)]
lemma curry_div_apply [Div Z] [ContinuousDiv Z] (f g : C(X × Y, Z)) (x : X) :
    (f / g).curry x = f.curry x / g.curry x :=
  rfl

@[to_additive (attr := simp)]
lemma curry_smul_apply {R : Type*} [SMul R Z] [ContinuousConstSMul R Z]
    (f : C(X × Y, Z)) (r : R) (x : X) :
    (r • f).curry x = r • f.curry x :=
  rfl

@[to_additive (attr := simp)]
lemma curry_inv_apply [Inv Z] [ContinuousInv Z] (f : C(X × Y, Z)) (x : X) :
    (f⁻¹).curry x = (f.curry x)⁻¹ :=
  rfl

@[to_additive, simp]
lemma curry_pow_apply [Monoid Z] [ContinuousMul Z]
    (f : C(X × Y, Z)) (n : ℕ) (x : X) :
    (f ^ n).curry x = (f.curry x) ^ n :=
  rfl

@[to_additive, simp]
lemma curry_zpow_apply [Group Z] [IsTopologicalGroup Z]
    (f : C(X × Y, Z)) (n : ℤ) (x : X) :
    (f ^ n).curry x = (f.curry x) ^ n :=
  rfl

end ContinuousMap

end curry
