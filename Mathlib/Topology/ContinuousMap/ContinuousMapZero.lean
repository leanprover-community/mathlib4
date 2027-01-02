/-
Copyright (c) 2024 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Star.ZeroHom
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuous maps sending zero to zero

This is the type of continuous maps from `X` to `R` such that `(0 : X) ↦ (0 : R)` for which we
provide the scoped notation `C(X, R)₀`.  We provide this as a dedicated type solely for the
non-unital continuous functional calculus, as using various terms of type `Ideal C(X, R)` were
overly burdensome on type class synthesis.

Of course, one could generalize to maps between pointed topological spaces, but that goes beyond
the purpose of this type.
-/

@[expose] public section

assert_not_exists StarOrderedRing

open Function Set Topology

/-- The type of continuous maps which map zero to zero.

Note that one should never use the structure projection `ContinuousMapZero.toContinuousMap` and
instead favor the coercion `(↑) : C(X, R)₀ → C(X, R)` available from the instance of
`ContinuousMapClass`. All the instances on `C(X, R)₀` from `C(X, R)` passes through this coercion,
not the structure projection. Of course, the two are definitionally equal, but not reducibly so. -/
structure ContinuousMapZero (X R : Type*) [Zero X] [Zero R] [TopologicalSpace X]
    [TopologicalSpace R] extends C(X, R), ZeroHom X R where

namespace ContinuousMapZero

attribute [nolint docBlame] toZeroHom

@[inherit_doc]
scoped notation "C(" X ", " R ")₀" => ContinuousMapZero X R

section Basic

variable {X Y R : Type*} [Zero X] [Zero Y] [Zero R]
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace R]

@[macro_inline]
instance instFunLike : FunLike C(X, R)₀ X R where
  coe f := f.toFun
  coe_injective _ _ h := congr(⟨⟨$h, _⟩, _⟩)

instance instContinuousMapClass : ContinuousMapClass C(X, R)₀ X R where
  map_continuous f := f.continuous

instance instZeroHomClass : ZeroHomClass C(X, R)₀ X R where
  map_zero f := f.map_zero'

/-- not marked as an instance because it would be a bad one in general, but it can
be useful when working with `ContinuousMapZero` and the non-unital continuous
functional calculus. -/
@[instance_reducible]
def _root_.Set.zeroOfFactMem {X : Type*} [Zero X] (s : Set X) [Fact (0 ∈ s)] :
    Zero s where
  zero := ⟨0, Fact.out⟩

scoped[ContinuousMapZero] attribute [instance] Set.zeroOfFactMem

@[ext]
lemma ext {f g : C(X, R)₀} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp]
lemma coe_mk {f : C(X, R)} {h0 : f 0 = 0} : ⇑(mk f h0) = f := rfl

@[simp]
lemma coe_toContinuousMap (f : C(X, R)₀) : ⇑f.toContinuousMap = f := rfl

lemma toContinuousMap_injective : Injective (toContinuousMap : C(X, R)₀ → C(X, R)) :=
  fun _ _ h ↦ congr(.mk $h _)

lemma toZeroHom_injective : Injective (toZeroHom : C(X, R)₀ → ZeroHom X R) :=
  fun _ _ h ↦ ext fun x ↦ congr($h x)

lemma range_toContinuousMap :
    range (toContinuousMap : C(X, R)₀ → C(X, R)) = {f : C(X, R) | f 0 = 0} :=
  Set.ext fun f ↦ ⟨fun ⟨f', hf'⟩ ↦ hf' ▸ map_zero f', fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

lemma range_toZeroHom :
    range (toZeroHom : C(X, R)₀ → ZeroHom X R) = {f : ZeroHom X R | Continuous f} :=
  Set.ext fun f ↦ ⟨fun ⟨f', hf'⟩ ↦ hf' ▸ f'.continuous, fun hf ↦ ⟨⟨⟨f, hf⟩, f.map_zero⟩, rfl⟩⟩

/-- Composition of continuous maps which map zero to zero. -/
def comp (g : C(Y, R)₀) (f : C(X, Y)₀) : C(X, R)₀ where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  __ := g.toZeroHom.comp f.toZeroHom

@[simp]
lemma comp_apply (g : C(Y, R)₀) (f : C(X, Y)₀) (x : X) : g.comp f x = g (f x) := rfl

@[simp]
theorem coe_comp (g : C(Y, R)₀) (f : C(X, Y)₀) : g.comp f = g ∘ f := rfl

@[simp]
lemma toContinuousMap_comp (g : C(Y, R)₀) (f : C(X, Y)₀) :
    (g.comp f).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap :=
  rfl

@[simp]
lemma toZeroHom_comp (g : C(Y, R)₀) (f : C(X, Y)₀) :
    (g.comp f).toZeroHom = g.toZeroHom.comp f.toZeroHom :=
  rfl

instance instPartialOrder [PartialOrder R] : PartialOrder C(X, R)₀ := fast_instance%
  .lift _ DFunLike.coe_injective

lemma le_def [PartialOrder R] (f g : C(X, R)₀) : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

protected instance instTopologicalSpace : TopologicalSpace C(X, R)₀ := fast_instance%
  TopologicalSpace.induced (toContinuousMap : C(X, R)₀ → C(X, R)) inferInstance

lemma isEmbedding_toContinuousMap : IsEmbedding (toContinuousMap : C(X, R)₀ → C(X, R)) where
  eq_induced := rfl
  injective _ _ h := ext fun x ↦ congr($h x)

instance [T0Space R] : T0Space C(X, R)₀ := isEmbedding_toContinuousMap.t0Space
instance [R0Space R] : R0Space C(X, R)₀ := isEmbedding_toContinuousMap.r0Space
instance [T1Space R] : T1Space C(X, R)₀ := isEmbedding_toContinuousMap.t1Space
instance [R1Space R] : R1Space C(X, R)₀ := isEmbedding_toContinuousMap.r1Space
instance [T2Space R] : T2Space C(X, R)₀ := isEmbedding_toContinuousMap.t2Space
instance [RegularSpace R] : RegularSpace C(X, R)₀ := isEmbedding_toContinuousMap.regularSpace
instance [T3Space R] : T3Space C(X, R)₀ := isEmbedding_toContinuousMap.t3Space

instance instContinuousEvalConst : ContinuousEvalConst C(X, R)₀ X R :=
  .of_continuous_forget isEmbedding_toContinuousMap.continuous

instance instContinuousEval [LocallyCompactPair X R] : ContinuousEval C(X, R)₀ X R :=
  .of_continuous_forget isEmbedding_toContinuousMap.continuous

lemma isClosedEmbedding_toContinuousMap [T1Space R] :
    IsClosedEmbedding (toContinuousMap : C(X, R)₀ → C(X, R)) where
  toIsEmbedding := isEmbedding_toContinuousMap
  isClosed_range := by
    rw [range_toContinuousMap]
    exact isClosed_singleton.preimage <| continuous_eval_const 0

@[fun_prop]
lemma continuous_precomp (f : C(X, Y)₀) : Continuous fun g : C(Y, R)₀ ↦ g.comp f := by
  rw [continuous_induced_rng]
  change Continuous fun g : C(Y, R)₀ ↦ g.toContinuousMap.comp f.toContinuousMap
  fun_prop

theorem postcomp_injective (g : C(Y, R)₀) (hg : Injective g) :
    Injective (g.comp : C(X, Y)₀ → C(X, R)₀) :=
  fun _ _ h ↦ ext fun x ↦ hg congr($h x)

@[fun_prop]
theorem continuous_postcomp (g : C(Y, R)₀) : Continuous (g.comp : C(X, Y)₀ → C(X, R)₀) := by
  rw [ContinuousMapZero.isEmbedding_toContinuousMap.continuous_iff]
  exact g.toContinuousMap.continuous_postcomp |>.comp <|
    ContinuousMapZero.isEmbedding_toContinuousMap.continuous

/-- The identity function as an element of `C(s, R)₀` when `0 ∈ (s : Set R)`. -/
@[simps!]
protected def id (s : Set R) [Fact (0 ∈ s)] : C(s, R)₀ :=
  ⟨.restrict s (.id R), rfl⟩

@[simp]
lemma toContinuousMap_id {s : Set R} [Fact (0 ∈ s)] :
    (ContinuousMapZero.id s).toContinuousMap = .restrict s (.id R) :=
  rfl

/-- `ZeroHom`s on a discrete space `X` are equivalent to elements of `C(X, R)₀`. -/
def ofZeroHom [DiscreteTopology X] : ZeroHom X R ≃ C(X, R)₀ where
  toFun f := { f with }
  invFun f := f.toZeroHom

@[simp]
lemma coe_ofZeroHom [DiscreteTopology X] (f : ZeroHom X R) : ⇑(ofZeroHom f) = f :=
  rfl

@[simp]
lemma coe_ofZeroHom_symm [DiscreteTopology X] (f : C(X, R)₀) : ⇑(ofZeroHom.symm f) = f :=
  rfl

@[simp]
lemma ofZeroHom_symm [DiscreteTopology X] (f : C(X, R)₀) : ofZeroHom.symm f = f.toZeroHom :=
  rfl

end Basic

section mkD

variable {X R : Type*} [Zero R]
variable [TopologicalSpace X] [TopologicalSpace R]

open scoped Classical in
/--
Interpret `f : α → β` as an element of `C(α, β)₀`, falling back to the default value
`default : C(α, β)₀` if `f` is not continuous or does not map `0` to `0`.
This is mainly intended to be used for `C(α, β)₀`-valued integration. For example, if a family of
functions `f : ι → α → β` satisfies that `f i` is continuous and maps `0` to `0` for almost every
`i`, you can write the `C(α, β)₀`-valued integral "`∫ i, f i`" as
`∫ i, ContinuousMapZero.mkD (f i) 0`.
-/
noncomputable def mkD [Zero X] (f : X → R) (default : C(X, R)₀) : C(X, R)₀ :=
  if h : Continuous f ∧ f 0 = 0 then ⟨⟨_, h.1⟩, h.2⟩ else default

lemma mkD_of_continuous [Zero X] {f : X → R} {g : C(X, R)₀} (hf : Continuous f) (hf₀ : f 0 = 0) :
    mkD f g = ⟨⟨f, hf⟩, hf₀⟩ := by
  simp [mkD, And.intro hf hf₀, ↓reduceDIte]

lemma mkD_of_not_continuous [Zero X] {f : X → R} {g : C(X, R)₀} (hf : ¬ Continuous f) :
    mkD f g = g := by
  simp [mkD, not_and_of_not_left _ hf, ↓reduceDIte]

lemma mkD_of_not_zero [Zero X] {f : X → R} {g : C(X, R)₀} (hf : f 0 ≠ 0) :
    mkD f g = g := by
  simp [mkD, not_and_of_not_right _ hf, ↓reduceDIte]

lemma mkD_apply_of_continuous [Zero X] {f : X → R} {g : C(X, R)₀} {x : X}
    (hf : Continuous f) (hf₀ : f 0 = 0) :
    mkD f g x = f x := by
  rw [mkD_of_continuous hf hf₀, coe_mk, ContinuousMap.coe_mk]

lemma mkD_of_continuousOn {s : Set X} [Zero s] {f : X → R} {g : C(s, R)₀}
    (hf : ContinuousOn f s) (hf₀ : f (0 : s) = 0) :
    mkD (s.domRestrict f) g = ⟨⟨s.domRestrict f, hf.domRestrict⟩, hf₀⟩ :=
  mkD_of_continuous hf.domRestrict hf₀

lemma mkD_of_not_continuousOn {s : Set X} [Zero s] {f : X → R} {g : C(s, R)₀}
    (hf : ¬ ContinuousOn f s) :
    mkD (s.domRestrict f) g = g := by
  rw [continuousOn_iff_continuous_domRestrict] at hf
  exact mkD_of_not_continuous hf

grind_pattern ContinuousMapZero.mkD_of_not_continuousOn => mkD (s.domRestrict f) g where
  guard ¬ ContinuousOn f s

set_option backward.isDefEq.respectTransparency false in
lemma mkD_apply_of_continuousOn {s : Set X} [Zero s] {f : X → R} {g : C(s, R)₀} {x : s}
    (hf : ContinuousOn f s) (hf₀ : f (0 : s) = 0) :
    mkD (s.domRestrict f) g x = f x := by
  rw [mkD_of_continuousOn hf hf₀, coe_mk, ContinuousMap.coe_mk, domRestrict_apply]

open ContinuousMap in
/-- Link between `ContinuousMapZero.mkD` and `ContinuousMap.mkD`. -/
lemma mkD_eq_mkD_of_map_zero [Zero X] (f : X → R) (g : C(X, R)₀) (f_zero : f 0 = 0) :
    (mkD f g).toContinuousMap = ContinuousMap.mkD f g.toContinuousMap := by
  ext
  by_cases f_cont : Continuous f <;>
    simp [*, ContinuousMap.mkD_of_continuous, mkD_of_continuous, mkD_of_not_continuous,
      ContinuousMap.mkD_of_not_continuous]

lemma mkD_eq_self [Zero X] {f g : C(X, R)₀} : mkD f g = f :=
  mkD_of_continuous f.continuous (map_zero f)

end mkD

section Algebra

variable {X R : Type*} [Zero X] [TopologicalSpace X]
variable [TopologicalSpace R]

instance instZero [Zero R] : Zero C(X, R)₀ where
  zero := ⟨0, rfl⟩

instance [Zero R] : IsZeroApply C(X, R)₀ where

@[deprecated FunLike.coe_zero +typeChanged (since := "2026-10-26")]
protected lemma coe_zero [Zero R] : ⇑(0 : C(X, R)₀) = 0 := rfl

instance instAdd [AddZeroClass R] [ContinuousAdd R] : Add C(X, R)₀ where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by simp⟩

instance [AddZeroClass R] [ContinuousAdd R] : IsAddApply C(X, R)₀ where

@[deprecated FunLike.coe_add +typeChanged (since := "2026-10-26")]
protected lemma coe_add [AddZeroClass R] [ContinuousAdd R] (f g : C(X, R)₀) :
  ⇑(f + g) = f + g := rfl

instance instNeg [NegZeroClass R] [ContinuousNeg R] : Neg C(X, R)₀ where
  neg f := ⟨- f.toContinuousMap, by simp⟩

instance [NegZeroClass R] [ContinuousNeg R] : IsNegApply C(X, R)₀ where

@[deprecated FunLike.coe_neg +typeChanged (since := "2026-10-26")]
protected lemma coe_neg [NegZeroClass R] [ContinuousNeg R] (f : C(X, R)₀) : ⇑(-f) = -f := rfl

instance instSub [SubNegZeroMonoid R] [ContinuousSub R] : Sub C(X, R)₀ where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, by simp⟩

instance [SubNegZeroMonoid R] [ContinuousSub R] : IsSubApply C(X, R)₀ where

@[deprecated FunLike.coe_sub +typeChanged (since := "2026-10-26")]
protected lemma coe_sub [SubNegZeroMonoid R] [ContinuousSub R] (f g : C(X, R)₀) :
    ⇑(f - g) = f - g := rfl

instance instMul [MulZeroClass R] [ContinuousMul R] : Mul C(X, R)₀ where
  mul f g := ⟨f.toContinuousMap * g.toContinuousMap, by simp⟩

instance [MulZeroClass R] [ContinuousMul R] : IsMulApply C(X, R)₀ where

@[deprecated FunLike.coe_mul +typeChanged (since := "2026-10-26")]
protected lemma coe_mul [MulZeroClass R] [ContinuousMul R] (f g : C(X, R)₀) :
    ⇑(f * g) = f * g := rfl

instance instSMul {M : Type*} [Zero R] [SMulZeroClass M R] [ContinuousConstSMul M R] :
    SMul M C(X, R)₀ where
  smul m f := ⟨m • f.toContinuousMap, by simp⟩

instance {M : Type*} [Zero R] [SMulZeroClass M R] [ContinuousConstSMul M R] :
    IsSMulApply M C(X, R)₀ where

@[deprecated FunLike.coe_smul +typeChanged (since := "2026-10-26")]
protected lemma coe_smul {M : Type*} [Zero R] [SMulZeroClass M R] [ContinuousConstSMul M R]
    (m : M) (f : C(X, R)₀) : ⇑(m • f) = m • f := rfl

@[simp]
lemma ofZeroHom_zero [DiscreteTopology X] [Zero R] : ofZeroHom (0 : ZeroHom X R) = 0 :=
  rfl

@[simp]
lemma ofZeroHom_add [DiscreteTopology X] [AddZeroClass R] [ContinuousAdd R] (f g : ZeroHom X R) :
    ofZeroHom (f + g) = ofZeroHom f + ofZeroHom g :=
  rfl

@[simp]
lemma ofZeroHom_mul [DiscreteTopology X] [MulZeroClass R] [ContinuousMul R] (f g : ZeroHom X R) :
    ofZeroHom (f * g) = ofZeroHom f * ofZeroHom g :=
  rfl

@[simp]
lemma ofZeroHom_smul [DiscreteTopology X] {M : Type*} [Zero R] [SMulZeroClass M R]
    [ContinuousConstSMul M R] (m : M) (f : ZeroHom X R) : ofZeroHom (m • f) = m • ofZeroHom f :=
  rfl

section AddCommMonoid

variable [AddCommMonoid R] [ContinuousAdd R]

instance instAddCommMonoid : AddCommMonoid C(X, R)₀ := fast_instance% FunLike.addCommMonoid

instance instModule {M : Type*} [Semiring M] [Module M R] [ContinuousConstSMul M R] :
    Module M C(X, R)₀ := fast_instance% FunLike.module

instance instSMulCommClass {M N : Type*} [SMulZeroClass M R] [ContinuousConstSMul M R]
    [SMulZeroClass N R] [ContinuousConstSMul N R] [SMulCommClass M N R] :
    SMulCommClass M N C(X, R)₀ := FunLike.smulCommClass

instance instIsScalarTower {M N : Type*} [SMulZeroClass M R] [ContinuousConstSMul M R]
    [SMulZeroClass N R] [ContinuousConstSMul N R] [SMul M N] [IsScalarTower M N R] :
    IsScalarTower M N C(X, R)₀ := FunLike.isScalarTower

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup R] [IsTopologicalAddGroup R]

instance instAddCommGroup : AddCommGroup C(X, R)₀ := fast_instance% FunLike.addCommGroup

end AddCommGroup

section Semiring

variable [CommSemiring R] [IsTopologicalSemiring R]

instance instNonUnitalCommSemiring : NonUnitalCommSemiring C(X, R)₀ :=
  fast_instance% FunLike.nonUnitalCommSemiring

instance instSMulCommClass' {M : Type*} [SMulZeroClass M R] [SMulCommClass M R R]
    [ContinuousConstSMul M R] : SMulCommClass M C(X, R)₀ C(X, R)₀ := FunLike.smulCommClassSelf

instance instIsScalarTower' {M : Type*} [SMulZeroClass M R] [IsScalarTower M R R]
    [ContinuousConstSMul M R] : IsScalarTower M C(X, R)₀ C(X, R)₀ := FunLike.isScalarTowerSelf

instance instStar [Star R] [StarRing R] [ContinuousStar R] : Star C(X, R)₀ where
  star f := ⟨star f.toContinuousMap, by simp⟩

instance instStarRing [Star R] [StarRing R] [ContinuousStar R] : StarRing C(X, R)₀ where
  star_involutive _ := ext fun _ ↦ star_star _
  star_mul _ _ := ext fun _ ↦ star_mul ..
  star_add _ _ := ext fun _ ↦ star_add ..

instance instStarModule [Star R] [StarRing R] {M : Type*} [SMulZeroClass M R]
    [ContinuousConstSMul M R] [Star M] [StarModule M R] [ContinuousStar R] :
    StarModule M C(X, R)₀ where
  star_smul r f := ext fun x ↦ star_smul r (f x)

@[simp] lemma coe_star {R : Type*} [TopologicalSpace R] [CommSemiring R] [Star R] [StarRing R]
    [ContinuousStar R] (f : C(X, R)₀) :
    ⇑(star f) = star ⇑f := rfl

@[simp]
lemma ofZeroHom_star {R : Type*} [TopologicalSpace R] [CommSemiring R]
    [DiscreteTopology X] [Star R] [StarRing R] [ContinuousStar R]
    (f : ZeroHom X R) : ofZeroHom (star f) = star (ofZeroHom f) :=
  rfl

instance [Star R] [StarRing R] [ContinuousStar R] [TrivialStar R] : TrivialStar C(X, R)₀ where
  star_trivial _ := DFunLike.ext _ _ fun _ ↦ star_trivial _

instance instCanLift : CanLift C(X, R) C(X, R)₀ toContinuousMap (fun f ↦ f 0 = 0) where
  prf f hf := ⟨⟨f, hf⟩, rfl⟩

/-- The coercion `C(X, R)₀ → C(X, R)` bundled as a non-unital star algebra homomorphism. -/
def toContinuousMapHom [Star R] [StarRing R] [ContinuousStar R] : C(X, R)₀ →⋆ₙₐ[R] C(X, R) where
  toFun f := f.toContinuousMap
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[deprecated "This is proved by `simp`" (since := "2026-10-06")]
lemma toContinuousMapHom_apply_apply [Star R] [StarRing R] [ContinuousStar R] (f : C(X, R)₀)
    (a : X) : (toContinuousMapHom f) a = f a :=
  rfl

@[simp] lemma coe_toContinuousMapHom [Star R] [StarRing R] [ContinuousStar R] :
    ⇑(toContinuousMapHom (X := X) (R := R)) = toContinuousMap :=
  rfl

/-- The coercion `C(X, R)₀ → C(X, R)` bundled as a continuous linear map. -/
@[simps]
def toContinuousMapCLM (M : Type*) [Semiring M] [Module M R] [ContinuousConstSMul M R] :
    C(X, R)₀ →L[M] C(X, R) where
  toFun f := f.toContinuousMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toContinuousMapCLM_apply_apply (M : Type*) [Semiring M] [Module M R] [ContinuousConstSMul M R]
    (f : C(X, R)₀) (x : X) : f.toContinuousMapCLM M x = f x := rfl

/-- The evaluation at a point, as a continuous linear map from `C(X, R)₀` to `R`. -/
def evalCLM (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 R] [ContinuousConstSMul 𝕜 R] (x : X) :
    C(X, R)₀ →L[𝕜] R :=
  (ContinuousMap.evalCLM 𝕜 x).comp (toContinuousMapCLM 𝕜)

@[simp]
lemma evalCLM_apply {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 R] [ContinuousConstSMul 𝕜 R]
    (x : X) (f : C(X, R)₀) : evalCLM 𝕜 x f = f x := rfl

/-- Coercion to a function as an `AddMonoidHom`. Similar to `ContinuousMap.coeFnAddMonoidHom`. -/
@[deprecated FunLike.coeAddMonoidHom +typeChanged (since := "2026-10-27")]
def coeFnAddMonoidHom : C(X, R)₀ →+ X → R where
  toFun f := f
  map_zero' := FunLike.coe_zero
  map_add' f g := by simp

@[deprecated FunLike.coeAddMonoidHom_apply +typeChanged (since := "2026-10-27")]
lemma coeFnAddMonoidHom_apply (f : C(X, R)₀) : coeFnAddMonoidHom f = f := rfl

@[deprecated FunLike.coe_sum +typeChanged (since := "2026-10-26")]
lemma coe_sum {ι : Type*} (s : Finset ι)
    (f : ι → C(X, R)₀) : ⇑(s.sum f) = s.sum (fun i => ⇑(f i)) :=
  map_sum coeFnAddMonoidHom f s

end Semiring

section Ring

variable {X R : Type*} [Zero X] [TopologicalSpace X]
variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

instance instNonUnitalCommRing : NonUnitalCommRing C(X, R)₀ :=
  fast_instance% FunLike.nonUnitalCommRing

instance : ContinuousNeg C(X, R)₀ where
  continuous_neg := by
    rw [continuous_induced_rng]
    exact continuous_neg.comp continuous_induced_dom

end Ring

section OfFun

variable [DiscreteTopology X] [DecidableEq X]
variable [CommSemiring R] [IsTopologicalSemiring R] [Star R] [StarRing R] [ContinuousStar R]

variable (R) in
/-- A function `f : X → R` on a discrete space `X`, as an element of `C(X, R)₀` by setting its
value at `0` to `0`, bundled as a non-unital star algebra homomorphism.

Since `C(X, R)₀` is designed to be used only with the non-unital continuous functional calculus,
we only provide the bundling as a `NonUnitalStarAlgHom`. -/
noncomputable def ofFun : (X → R) →⋆ₙₐ[R] C(X, R)₀ where
  toFun f := ofZeroHom (ZeroHom.ofFun f)
  map_smul' c f := by simp
  map_zero' := by simp
  map_add' f g := by simp
  map_mul' f g := by simp
  map_star' f := by simp

@[simp]
lemma ofFun_apply (f : X → R) (x : X) :
    ofFun R f x = Function.update f 0 0 x :=
  rfl

end OfFun

end Algebra

section UniformSpace

variable {X R : Type*} [Zero X] [TopologicalSpace X]
variable [Zero R] [UniformSpace R]

protected instance instUniformSpace : UniformSpace C(X, R)₀ :=
  fast_instance% .comap toContinuousMap inferInstance

lemma isUniformEmbedding_toContinuousMap :
    IsUniformEmbedding (toContinuousMap : C(X, R)₀ → C(X, R)) where
  comap_uniformity := rfl
  injective _ _ h := ext fun x ↦ congr($h x)

instance [T1Space R] [CompleteSpace C(X, R)] : CompleteSpace C(X, R)₀ :=
  completeSpace_iff_isComplete_range isUniformEmbedding_toContinuousMap.isUniformInducing
    |>.mpr isClosedEmbedding_toContinuousMap.isClosed_range.isComplete

lemma isUniformEmbedding_comp {Y : Type*} [UniformSpace Y] [Zero Y] (g : C(Y, R)₀)
    (hg : IsUniformEmbedding g) : IsUniformEmbedding (g.comp · : C(X, Y)₀ → C(X, R)₀) :=
  isUniformEmbedding_toContinuousMap.of_comp_iff.mp <|
    ContinuousMap.isUniformEmbedding_comp g.toContinuousMap hg |>.comp
      isUniformEmbedding_toContinuousMap

/-- The uniform equivalence `C(X, R)₀ ≃ᵤ C(Y, R)₀` induced by a homeomorphism of the domains
sending `0 : X` to `0 : Y`. -/
def _root_.UniformEquiv.arrowCongrLeft₀ {Y : Type*} [TopologicalSpace Y] [Zero Y] (f : X ≃ₜ Y)
    (hf : f 0 = 0) : C(X, R)₀ ≃ᵤ C(Y, R)₀ where
  toFun g := g.comp ⟨f.symm.toContinuousMap, (f.eq_symm_apply.eq ▸ hf).symm⟩
  invFun g := g.comp ⟨f.toContinuousMap, hf⟩
  left_inv g := ext fun _ ↦ congrArg g <| f.left_inv _
  right_inv g := ext fun _ ↦ congrArg g <| f.right_inv _
  uniformContinuous_toFun := isUniformEmbedding_toContinuousMap.uniformContinuous_iff.mpr <|
    ContinuousMap.uniformContinuous_comp_left f.symm.toContinuousMap |>.comp
    isUniformEmbedding_toContinuousMap.uniformContinuous
  uniformContinuous_invFun := isUniformEmbedding_toContinuousMap.uniformContinuous_iff.mpr <|
    ContinuousMap.uniformContinuous_comp_left f.toContinuousMap |>.comp
    isUniformEmbedding_toContinuousMap.uniformContinuous

end UniformSpace

section CompHoms

variable {X Y M R S : Type*} [Zero X] [Zero Y] [CommSemiring M]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace R] [TopologicalSpace S]
  [CommSemiring R] [Star R] [StarRing R] [IsTopologicalSemiring R] [ContinuousStar R]
  [CommSemiring S] [Star S] [StarRing S] [IsTopologicalSemiring S] [ContinuousStar S]
  [Module M R] [Module M S] [ContinuousConstSMul M R] [ContinuousConstSMul M S]

variable (R) in
/-- The functor `C(·, R)₀` from topological spaces with zero (and `ContinuousMapZero` maps) to
non-unital star algebras. -/
@[simps]
def nonUnitalStarAlgHomPrecomp (f : C(X, Y)₀) : C(Y, R)₀ →⋆ₙₐ[R] C(X, R)₀ where
  toFun g := g.comp f
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

@[deprecated (since := "2026-12-21")]
alias nonUnitalStarAlgHom_precomp := nonUnitalStarAlgHomPrecomp

@[deprecated (since := "2026-12-21")]
alias nonUnitalStarAlgHom_precomp_apply := nonUnitalStarAlgHomPrecomp_apply

variable (X) in
/-- The functor `C(X, ·)₀` from non-unital topological star algebras (with non-unital continuous
star homomorphisms) to non-unital star algebras. -/
@[simps apply]
def nonUnitalStarAlgHomPostcomp (φ : R →⋆ₙₐ[M] S) (hφ : Continuous φ) :
    C(X, R)₀ →⋆ₙₐ[M] C(X, S)₀ where
  toFun := .comp ⟨⟨φ, hφ⟩, by simp⟩
  map_zero' := ext <| by simp
  map_add' _ _ := ext <| by simp
  map_mul' _ _ := ext <| by simp
  map_star' _ := ext <| by simp [map_star]
  map_smul' r f := ext <| by simp

@[deprecated (since := "2026-12-21")]
alias nonUnitalStarAlgHom_postcomp := nonUnitalStarAlgHomPostcomp

@[deprecated (since := "2026-12-21")]
alias nonUnitalStarAlgHom_postcomp_apply := nonUnitalStarAlgHomPostcomp_apply

variable (R) in
/-- Precomposition with a homeomorphism of the domains sending `0 : X` to `0 : Y` as a star
algebra equivalence between `C(Y, R)₀` and `C(X, R)₀`. -/
@[simps!]
def starAlgEquivPrecomp (f : X ≃ₜ Y) (hf : f 0 = 0) :
    C(Y, R)₀ ≃⋆ₐ[R] C(X, R)₀ :=
  .ofNonUnitalStarAlgHom
    (nonUnitalStarAlgHomPrecomp R ⟨f.toContinuousMap, by simpa⟩)
    (nonUnitalStarAlgHomPrecomp R ⟨f.symm.toContinuousMap, by simpa using congr(f.symm $hf.symm)⟩)
    (by ext; simp) (by ext; simp)

end CompHoms

section Norm

variable {α : Type*} {𝕜 : Type*} {R : Type*} [TopologicalSpace α] [CompactSpace α] [Zero α]

noncomputable instance [MetricSpace R] [Zero R] : MetricSpace C(α, R)₀ :=
  ContinuousMapZero.isUniformEmbedding_toContinuousMap.comapMetricSpace _

lemma isometry_toContinuousMap [MetricSpace R] [Zero R] :
    Isometry (toContinuousMap : C(α, R)₀ → C(α, R)) :=
  fun _ _ ↦ rfl

noncomputable instance [NormedAddCommGroup R] : Norm C(α, R)₀ where
  norm f := ‖f.toContinuousMap‖

lemma norm_def [NormedAddCommGroup R] (f : C(α, R)₀) : ‖f‖ = ‖f.toContinuousMap‖ :=
  rfl

noncomputable instance [NormedAddCommGroup R] : NormedAddCommGroup C(α, R)₀ where
  dist_eq f g := NormedAddGroup.dist_eq f.toContinuousMap g.toContinuousMap

noncomputable instance [NormedCommRing R] : NonUnitalNormedCommRing C(α, R)₀ where
  dist_eq f g := NormedAddGroup.dist_eq f.toContinuousMap g.toContinuousMap
  norm_mul_le f g := norm_mul_le f.toContinuousMap g.toContinuousMap
  mul_comm f g := mul_comm f g

noncomputable instance [NormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R] :
    NormedSpace 𝕜 C(α, R)₀ where
  norm_smul_le r f := norm_smul_le r f.toContinuousMap

instance [NormedCommRing R] [Star R] [StarRing R] [CStarRing R] : CStarRing C(α, R)₀ where
  norm_mul_self_le f := CStarRing.norm_mul_self_le f.toContinuousMap

end Norm

end ContinuousMapZero

namespace ContinuousMap

open scoped ContinuousMapZero

variable {X R : Type*} [TopologicalSpace X] [Zero X] [TopologicalSpace R]
variable [AddCommGroup R] [IsTopologicalAddGroup R]

/-- This is the canonical retraction of the coercion `C(X, R)₀ → C(X, R)` given by
`fun g x ↦ g x - g 0`. -/
def toContinuousMapZero (g : C(X, R)) : C(X, R)₀ where
  toContinuousMap := g - const X (g 0)
  map_zero' := by simp

@[simp]
lemma toContinuousMapZero_apply (g : C(X, R)) (x : X) : g.toContinuousMapZero x = g x - g 0 := rfl

@[simp]
lemma toContinuousMap_toContinuousMapZero (g : C(X, R)) :
    g.toContinuousMapZero.toContinuousMap = g - const X (g 0) :=
  rfl

@[deprecated (since := "2026-11-27")] alias ofClass_toContinuousMapZero :=
  toContinuousMap_toContinuousMapZero

@[deprecated (since := "2026-11-24")] alias coe_toContinuousMapZero :=
  toContinuousMap_toContinuousMapZero

@[simp]
lemma toContinuousMapZero_const (r : R) : (const X r).toContinuousMapZero = 0 := by ext; simp

@[simp]
lemma toContinuousMapZero_zero : (0 : C(X, R)).toContinuousMapZero = 0 := by ext; simp

@[simp]
lemma toContinuousMapZero_add (f g : C(X, R)) :
    (f + g).toContinuousMapZero = f.toContinuousMapZero + g.toContinuousMapZero := by
  ext; simp [add_sub_add_comm]

@[simp]
lemma toContinuousMapZero_neg (f : C(X, R)) :
    (-f).toContinuousMapZero = -f.toContinuousMapZero := by
  ext; simp [neg_add_eq_sub]

@[simp]
lemma toContinuousMapZero_sub (f g : C(X, R)) :
    (f - g).toContinuousMapZero = f.toContinuousMapZero - g.toContinuousMapZero := by
  ext; simp [sub_sub_sub_comm]

@[simp]
lemma toContinuousMapZero_smul {M : Type*} [DistribSMul M R] [ContinuousConstSMul M R]
    (m : M) (f : C(X, R)) :
    (m • f).toContinuousMapZero = m • f.toContinuousMapZero := by
  ext; simp [smul_sub]

@[simp]
lemma toContinuousMapZero_toContinuousMap (f : C(X, R)₀) :
    f.toContinuousMap.toContinuousMapZero = f := by
  ext; simp

@[deprecated (since := "2026-11-27")] alias toContinuousMapZero_coe :=
  toContinuousMapZero_toContinuousMap

lemma toContinuousMapZero_surjective :
    Function.Surjective (toContinuousMapZero (X := X) (R := R)) :=
  fun f ↦ ⟨f.toContinuousMap, toContinuousMapZero_toContinuousMap f⟩

@[fun_prop]
lemma continuous_toContinuousMapZero :
    Continuous (toContinuousMapZero : C(X, R) → C(X, R)₀) := by
  rw [ContinuousMapZero.isEmbedding_toContinuousMap.continuous_iff]
  exact continuous_id.sub <| continuous_const'.comp <| continuous_eval_const 0

end ContinuousMap
