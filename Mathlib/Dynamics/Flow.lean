/-
Copyright (c) 2020 Jean Lo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean Lo
-/
module

public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.Order.Monoid.Canonical.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Flows and invariant sets

This file defines a flow on a topological space `X` by a topological
monoid `τ` as a continuous monoid-action of `τ` on `X`. Anticipating the
cases where `τ` is one of `ℕ`, `ℤ`, `ℝ⁺`, or `ℝ`, we use additive
notation for the monoids, though the definition does not require
commutativity.

A subset `s` of `X` is invariant under a family of maps `ϕₜ : X → X`
if `ϕₜ s ⊆ s` for all `t`. In many cases `ϕ` will be a flow on
`X`. For the cases where `ϕ` is a flow by an ordered (additive,
commutative) monoid, we additionally define forward invariance, where
`t` ranges over those elements which are nonnegative.

Additionally, we define such constructions as the (forward) orbit, a
semiconjugacy between flows, a factor of a flow, the restriction of a
flow onto an invariant subset, and the time-reversal of a flow by a group.
-/

@[expose] public section

open Set Function

variable {τ X : Type*}

/-!
## Invariant sets
-/
section Invariant

/-- A set `s ⊆ X` is invariant under `ϕ : τ → X → X` if `ϕ t s ⊆ s` for all `t` in `τ`. -/
def IsInvariant (ϕ : τ → X → X) (s : Set X) : Prop :=
  ∀ t, MapsTo (ϕ t) s s

variable (ϕ : τ → X → X) (s : Set X)

theorem isInvariant_iff_image : IsInvariant ϕ s ↔ ∀ t, ϕ t '' s ⊆ s := by
  simp_rw [IsInvariant, mapsTo_iff_image_subset]

/-- A set `s ⊆ X` is forward-invariant under `ϕ : τ → X → X` if `ϕ t s ⊆ s` for all `t ≥ 0`. -/
def IsForwardInvariant [Preorder τ] [Zero τ] (ϕ : τ → X → X) (s : Set X) : Prop :=
  ∀ ⦃t⦄, 0 ≤ t → MapsTo (ϕ t) s s

theorem IsInvariant.isForwardInvariant [Preorder τ] [Zero τ] {ϕ : τ → X → X} {s : Set X}
    (h : IsInvariant ϕ s) : IsForwardInvariant ϕ s := fun t _ht => h t

/-- If `τ` has `0` as a bottom element, then the notions `IsForwardInvariant` and `IsInvariant` are
equivalent. -/
theorem IsForwardInvariant.isInvariant [Preorder τ] [Zero τ] [IsBotZeroClass τ]
    {ϕ : τ → X → X} {s : Set X} (h : IsForwardInvariant ϕ s) : IsInvariant ϕ s :=
  fun _ => h zero_le

/-- If `τ` has `0` as a bottom element, then the notions `IsForwardInvariant` and `IsInvariant` are
equivalent. -/
theorem isForwardInvariant_iff_isInvariant [Preorder τ] [Zero τ] [IsBotZeroClass τ]
    {ϕ : τ → X → X} {s : Set X} : IsForwardInvariant ϕ s ↔ IsInvariant ϕ s :=
  ⟨IsForwardInvariant.isInvariant, IsInvariant.isForwardInvariant⟩

end Invariant

/-!
## Flows
-/

variable (τ X) in
/-- A flow on a topological space `X` by an additive topological
monoid `τ` is a continuous monoid action of `τ` on `X`. -/
structure Flow [TopologicalSpace τ] [TopologicalSpace X] [AddZero τ] where
  /-- The map `τ → X → X` underlying a flow of `τ` on `X`. -/
  toFun : τ → X → X
  cont' : Continuous (uncurry toFun)
  map_add' : ∀ t₁ t₂ x, toFun (t₁ + t₂) x = toFun t₁ (toFun t₂ x)
  map_zero' : ∀ x, toFun 0 x = x

namespace Flow

variable [TopologicalSpace τ] [TopologicalSpace X]

section AddZero

variable [AddZero τ] (ϕ : Flow τ X)

instance : CoeFun (Flow τ X) fun _ => τ → X → X := ⟨Flow.toFun⟩

variable (τ X) in
/-- The identity map as a constant flow. -/
protected def id : Flow τ X where
  toFun _ := id
  cont' := continuous_snd
  map_add' _ _ _ := rfl
  map_zero' _ := rfl

@[simp]
theorem id_apply (t : τ) : Flow.id τ X t = id := rfl

instance : Inhabited (Flow τ X) :=
  ⟨Flow.id τ X⟩

@[ext]
theorem ext : ∀ {ϕ₁ ϕ₂ : Flow τ X}, (∀ t x, ϕ₁ t x = ϕ₂ t x) → ϕ₁ = ϕ₂
  | ⟨f₁, _, _, _⟩, ⟨f₂, _, _, _⟩, h => by
    congr
    funext
    exact h _ _

@[continuity, fun_prop]
protected theorem continuous {Y : Type*} [TopologicalSpace Y] {t : Y → τ} (ht : Continuous t)
    {f : Y → X} (hf : Continuous f) : Continuous fun x => ϕ (t x) (f x) :=
  ϕ.cont'.comp (ht.prodMk hf)

alias _root_.Continuous.flow := Flow.continuous

@[continuity, fun_prop]
theorem continuous_toFun (t : τ) : Continuous (ϕ.toFun t) := by
  fun_prop

theorem map_add (t₁ t₂ : τ) (x : X) : ϕ (t₁ + t₂) x = ϕ t₁ (ϕ t₂ x) := ϕ.map_add' _ _ _

@[simp]
theorem map_zero : ϕ 0 = id := funext ϕ.map_zero'

theorem map_zero_apply (x : X) : ϕ 0 x = x := ϕ.map_zero' x

/-- Iterations of a continuous function from a topological space `X`
to itself defines a semiflow by `ℕ` on `X`. -/
def fromIter {g : X → X} (h : Continuous g) : Flow ℕ X where
  toFun n := g^[n]
  cont' := continuous_prod_of_discrete_left.mpr h.iterate
  map_add' := iterate_add_apply _
  map_zero' _x := rfl

@[simp]
theorem fromIter_apply {g : X → X} (h : Continuous g) (n : ℕ) (x : X) :
    fromIter h n x = g^[n] x := rfl

/-- The discrete flow `ℤ → X → X` induced by a homeomorphism `f : X → X`. -/
protected def _root_.Homeomorph.flow (f : X ≃ₜ X) : Flow ℤ X where
  toFun n x := (f ^ n) x
  cont' := by
    rw [continuous_prod_of_discrete_left]
    intro n
    simp only [Function.uncurry_apply_pair]
    fun_prop
  map_add' n₁ n₂ := by simp [← Homeomorph.mul_apply, zpow_add]
  map_zero' x := by simp

@[simp]
theorem _root_.Homeomorph.flow_apply {f : X ≃ₜ X} {n : ℤ} {x : X} :
    f.flow n x = (f ^ n) x := by rfl

variable (X) in
@[simp]
theorem _root_.Homeomorph.one_flow : (1 : X ≃ₜ X).flow = Flow.id ℤ X := by
  ext; simp

@[simp]
theorem _root_.Homeomorph.inv_flow {f : X ≃ₜ X} {n : ℤ} : f⁻¹.flow n = f.flow (-n) := by
  ext; simp

/-- Restriction of a flow onto an invariant set. -/
def restrict {s : Set X} (h : IsInvariant ϕ s) : Flow τ s where
  toFun t := (h t).restrict _ _ _
  cont' := Continuous.subtype_mk (by fun_prop) _
  map_add' _ _ _ := Subtype.ext (map_add _ _ _ _)
  map_zero' _ := Subtype.ext (map_zero_apply _ _)

@[simp]
theorem coe_restrict_apply {s : Set X} (h : IsInvariant ϕ s) (t : τ) (x : s) :
    restrict ϕ h t x = ϕ t x := rfl

end AddZero

section AddMonoid

variable [AddMonoid τ] (ϕ : Flow τ X)

/-- Convert a flow to an additive monoid action. -/
@[instance_reducible]
def toAddAction : AddAction τ X where
  vadd := ϕ
  add_vadd := ϕ.map_add'
  zero_vadd := ϕ.map_zero'

/-- Restrict a flow by `τ` to a flow by an additive submonoid of `τ`. -/
def restrictAddSubmonoid (S : AddSubmonoid τ) : Flow S X where
  toFun t x := ϕ t x
  cont' := by fun_prop
  map_add' t₁ t₂ x := ϕ.map_add' t₁ t₂ x
  map_zero' := ϕ.map_zero'

theorem restrictAddSubmonoid_apply (S : AddSubmonoid τ) (t : S) (x : X) :
    restrictAddSubmonoid ϕ S t x = ϕ t x := rfl

section Orbit

/-- The orbit of a point under a flow. -/
def orbit (x : X) : Set X := @AddAction.orbit _ _ ϕ.toAddAction.toVAdd x

theorem orbit_eq_range (x : X) : orbit ϕ x = Set.range (fun t => ϕ t x) := rfl

theorem mem_orbit_iff {x₁ x₂ : X} : x₂ ∈ orbit ϕ x₁ ↔ ∃ t : τ, ϕ t x₁ = x₂ := Iff.rfl

theorem mem_orbit (x : X) (t : τ) : ϕ t x ∈ orbit ϕ x :=
  @AddAction.mem_orbit _ _ ϕ.toAddAction.toVAdd x t

theorem mem_orbit_self (x : X) : x ∈ orbit ϕ x := ϕ.toAddAction.mem_orbit_self x

theorem nonempty_orbit (x : X) : Set.Nonempty (orbit ϕ x) := ϕ.toAddAction.nonempty_orbit x

theorem mem_orbit_of_mem_orbit {x₁ x₂ : X} (t : τ) (h : x₂ ∈ orbit ϕ x₁) : ϕ t x₂ ∈ orbit ϕ x₁ :=
  ϕ.toAddAction.mem_orbit_of_mem_orbit t h

/-- The orbit of a point under a flow `ϕ` is invariant under `ϕ`. -/
theorem isInvariant_orbit (x : X) : IsInvariant ϕ (orbit ϕ x) :=
  fun t _ => ϕ.toAddAction.mem_orbit_of_mem_orbit t

theorem orbit_restrict (s : Set X) (hs : IsInvariant ϕ s) (x : s) :
    orbit (ϕ.restrict hs) x = Subtype.val ⁻¹' orbit ϕ x :=
  Set.ext (fun x => by simp [orbit_eq_range, Subtype.ext_iff])

variable [Preorder τ] [AddLeftMono τ]

/-- Restrict a flow by `τ` to a flow by the additive submonoid of nonnegative elements of `τ`. -/
def restrictNonneg : Flow (AddSubmonoid.nonneg τ) X := ϕ.restrictAddSubmonoid (.nonneg τ)

/-- The forward orbit of a point under a flow. -/
def forwardOrbit (x : X) : Set X := orbit ϕ.restrictNonneg x

theorem forwardOrbit_eq_range_nonneg (x : X) :
    forwardOrbit ϕ x = Set.range (fun t : {t : τ // 0 ≤ t} => ϕ t x) := rfl

/-- The forward orbit of a point under a flow `ϕ` is forward-invariant under `ϕ`. -/
theorem isForwardInvariant_forwardOrbit (x : X) : IsForwardInvariant ϕ (forwardOrbit ϕ x) :=
  fun t h => IsInvariant.isForwardInvariant (isInvariant_orbit ϕ.restrictNonneg x) (t := ⟨t, h⟩) h

/-- The forward orbit of a point `x` is contained in the orbit of `x`. -/
theorem forwardOrbit_subset_orbit (x : X) : forwardOrbit ϕ x ⊆ orbit ϕ x :=
  ϕ.toAddAction.orbit_addSubmonoid_subset (AddSubmonoid.nonneg τ) x

theorem mem_orbit_of_mem_forwardOrbit {x₁ x₂ : X} (h : x₁ ∈ forwardOrbit ϕ x₂) : x₁ ∈ orbit ϕ x₂ :=
  ϕ.forwardOrbit_subset_orbit x₂ h

end Orbit

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (ψ : Flow τ Y) (χ : Flow τ Z)

/-- Given flows `ϕ` by `τ` on `X` and `ψ` by `τ` on `Y`, a function `π : X → Y` is called a
_semiconjugacy_ from `ϕ` to `ψ` if `π` is continuous and surjective, and `π ∘ (ϕ t) = (ψ t) ∘ π` for
all `t : τ`. -/
structure IsSemiconjugacy (π : X → Y) (ϕ : Flow τ X) (ψ : Flow τ Y) : Prop where
  cont : Continuous π
  surj : Function.Surjective π
  semiconj : ∀ t, Function.Semiconj π (ϕ t) (ψ t)

/-- The composition of semiconjugacies is a semiconjugacy. -/
theorem IsSemiconjugacy.comp {π : X → Y} {ρ : Y → Z}
    (h₁ : IsSemiconjugacy π ϕ ψ) (h₂ : IsSemiconjugacy ρ ψ χ) : IsSemiconjugacy (ρ ∘ π) ϕ χ :=
  ⟨h₂.cont.comp h₁.cont, h₂.surj.comp h₁.surj, fun t => (h₂.semiconj t).comp_left (h₁.semiconj t)⟩

/-- The identity is a semiconjugacy from `ϕ` to `ψ` if and only if `ϕ` and `ψ` are equal. -/
theorem isSemiconjugacy_id_iff_eq (ϕ ψ : Flow τ X) : IsSemiconjugacy id ϕ ψ ↔ ϕ = ψ :=
  ⟨fun h => ext h.semiconj, fun h => h.recOn ⟨continuous_id, surjective_id, fun _ => .id_left⟩⟩

/-- A flow `ψ` is called a _factor_ of `ϕ` if there exists a semiconjugacy from `ϕ` to `ψ`. -/
def IsFactorOf (ψ : Flow τ Y) (ϕ : Flow τ X) : Prop := ∃ π : X → Y, IsSemiconjugacy π ϕ ψ

theorem IsSemiconjugacy.isFactorOf {π : X → Y} (h : IsSemiconjugacy π ϕ ψ) : IsFactorOf ψ ϕ :=
  ⟨π, h⟩

/-- Transitivity of factors of flows. -/
theorem IsFactorOf.trans (h₁ : IsFactorOf ϕ ψ) (h₂ : IsFactorOf ψ χ) : IsFactorOf ϕ χ :=
  h₁.elim fun π hπ => h₂.elim fun ρ hρ => ⟨π ∘ ρ, hρ.comp χ ψ ϕ hπ⟩

/-- Every flow is a factor of itself. -/
theorem IsFactorOf.self : IsFactorOf ϕ ϕ := ⟨id, (isSemiconjugacy_id_iff_eq ϕ ϕ).mpr rfl⟩

end AddMonoid

section AddGroup

variable [AddGroup τ] (ϕ : Flow τ X)

/-- The map `ϕ t` as a homeomorphism. -/
def toHomeomorph (t : τ) : (X ≃ₜ X) where
  toFun := ϕ t
  invFun := ϕ (-t)
  left_inv x := by simp [← map_add]
  right_inv x := by simp [← map_add]

@[simp]
theorem toHomeomorph_apply (t : τ) (x : X) : ϕ.toHomeomorph t x = ϕ t x := rfl

@[simp]
theorem toHomeomorph_symm_apply (t : τ) (x : X) : (ϕ.toHomeomorph t).symm x = ϕ (-t) x := rfl

@[simp]
theorem _root_.Homeomorph.toHomeomorph_flow_eq {f : X ≃ₜ X} {n : ℤ} :
    f.flow.toHomeomorph n = f ^ n := by
  ext; simp

theorem isInvariant_iff_image_eq (s : Set X) : IsInvariant ϕ s ↔ ∀ t, ϕ t '' s = s :=
  (isInvariant_iff_image _ _).trans
    (Iff.intro
      (fun h t => Subset.antisymm (h t) fun _ hx => ⟨_, h (-t) ⟨_, hx, rfl⟩, by simp [← map_add]⟩)
      fun h t => by rw [h t])

theorem image_eq_preimage_symm (t : τ) (s : Set X) : ϕ t '' s = ϕ (-t) ⁻¹' s :=
  (ϕ.toHomeomorph t).toEquiv.image_eq_preimage_symm s

end AddGroup

section SubtractionCommMonoid

variable [SubtractionCommMonoid τ] [ContinuousNeg τ] (ϕ : Flow τ X)

/-- The time-reversal of a flow `ϕ` by a (commutative, additive) group
is defined `ϕ.reverse t x = ϕ (-t) x`. -/
def reverse : Flow τ X where
  toFun t := ϕ (-t)
  cont' := by fun_prop
  map_add' _ _ _ := by rw [neg_add, map_add]
  map_zero' _ := by rw [neg_zero, map_zero_apply]

@[simp]
theorem reverse_apply (t : τ) (x : X) : ϕ.reverse t x = ϕ (-t) x := rfl

end SubtractionCommMonoid

end Flow
