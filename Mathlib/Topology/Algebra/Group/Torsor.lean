/-
Copyright (c) 2025 Attila Gáspár. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attila Gáspár
-/
module

public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Topology.Algebra.MulAction

import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Topological torsors of groups

This file defines topological torsors of additive and multiplicative groups, that is, torsors where
`+ᵥ` and `-ᵥ` resp. `•` and `/ₛ` are continuous.

We also prove `IsPreconnected.eqOn_of_locally_unique_smul`,
a uniqueness theorem for torsor-valued functions on a preconnected set.
-/

@[expose] public section

open scoped Topology

section Torsor

/-- A topological torsor over a topological additive group is a torsor where `+ᵥ` and `-ᵥ` are
continuous. -/
class IsTopologicalAddTorsor {V : Type*} [AddGroup V] [TopologicalSpace V]
    (P : Type*) [AddTorsor V P] [TopologicalSpace P] extends ContinuousVAdd V P where
  continuous_vsub : Continuous (fun x : P × P => x.1 -ᵥ x.2)

/-- A topological torsor over a topological group is a torsor where `•` and `/ₛ` are continuous. -/
@[to_additive]
class IsTopologicalTorsor {V : Type*} [Group V] [TopologicalSpace V]
    (P : Type*) [Torsor V P] [TopologicalSpace P] extends ContinuousSMul V P where
  continuous_sdiv : Continuous (fun x : P × P => x.1 /ₛ x.2)

variable {V P X : Type*} [Group V] [TopologicalSpace V] [Torsor V P] [TopologicalSpace P]

export IsTopologicalAddTorsor (continuous_vsub)

export IsTopologicalTorsor (continuous_sdiv)

attribute [fun_prop] continuous_vsub continuous_sdiv

variable [IsTopologicalTorsor P]

@[to_additive]
theorem Filter.Tendsto.sdiv {l : Filter X} {f g : X → P} {x y : P} (hf : Tendsto f l (𝓝 x))
    (hg : Tendsto g l (𝓝 y)) : Tendsto (f /ₛ g) l (𝓝 (x /ₛ y)) :=
  (continuous_sdiv.tendsto (x, y)).comp (hf.prodMk_nhds hg)

variable [TopologicalSpace X]

@[to_additive (attr := fun_prop)]
theorem Continuous.sdiv {f g : X → P} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x /ₛ g x) :=
  continuous_sdiv.comp₂ hf hg

@[to_additive (attr := fun_prop)]
nonrec theorem ContinuousAt.sdiv {f g : X → P} {x : X} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) :
    ContinuousAt (fun x ↦ f x /ₛ g x) x :=
  hf.sdiv hg

@[to_additive (attr := fun_prop)]
nonrec theorem ContinuousWithinAt.sdiv {f g : X → P} {x : X} {s : Set X}
    (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x) :
    ContinuousWithinAt (fun x ↦ f x /ₛ g x) s x :=
  hf.sdiv hg

@[to_additive (attr := fun_prop)]
theorem ContinuousOn.sdiv {f g : X → P} {s : Set X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ f x /ₛ g x) s := fun x hx ↦
  (hf x hx).sdiv (hg x hx)

include P in
variable (V P) in
/-- The underlying group of a topological torsor is a topological group. This is not an instance, as
`P` cannot be inferred. -/
@[to_additive /-- The underlying group of a topological additive torsor is a topological additive
group. This is not an instance, as `P` cannot be inferred. -/]
theorem IsTopologicalTorsor.to_isTopologicalGroup : IsTopologicalGroup V where
  continuous_mul := by
    have ⟨p⟩ : Nonempty P := inferInstance
    conv =>
      enter [1, x]
      equals (x.1 • x.2 • p) /ₛ p => rw [smul_smul, smul_sdiv]
    fun_prop
  continuous_inv := by
    have ⟨p⟩ : Nonempty P := inferInstance
    conv =>
      enter [1, v]
      equals p /ₛ (v • p) => rw [sdiv_smul_eq_sdiv_div, sdiv_self, one_div]
    fun_prop

/-- The map `v ↦ v • p` as a homeomorphism between `V` and `P`. -/
@[to_additive (attr := simps!) /-- The map `v ↦ v +ᵥ p` as a homeomorphism between `V` and `P`. -/]
def Homeomorph.smulConst (p : P) : V ≃ₜ P where
  __ := Equiv.smulConst p

set_option fun_prop.projDefaultTransparency true in
/-- The map `p' ↦ p /ₛ p'` as a homeomorphism: `Equiv.constSDiv` as a homeomorphism -/
@[to_additive (attr := simps!)
/-- The map `p' ↦ p -ᵥ p'` as a homeomorphism: `Equiv.constVSub` as a homeomorphism -/]
def Homeomorph.constSDiv (p : P) : P ≃ₜ V where
  toEquiv := Equiv.constSDiv p
  continuous_invFun := by
    have := IsTopologicalTorsor.to_isTopologicalGroup V P
    fun_prop

@[to_additive]
instance (priority := 100) IsTopologicalTorsor.t0Space [T0Space V] : T0Space P :=
  have ⟨p⟩ : Nonempty P := inferInstance
  (Homeomorph.smulConst p).t0Space

@[to_additive]
instance (priority := 100) IsTopologicalTorsor.regularSpace : RegularSpace P :=
  have ⟨p⟩ : Nonempty P := inferInstance
  have := IsTopologicalTorsor.to_isTopologicalGroup V P
  (Homeomorph.smulConst p).symm.isInducing.regularSpace

/-- `Equiv.pointReflection` as a homeomorphism -/
def Homeomorph.pointReflection {V P : Type*} [AddGroup V] [TopologicalSpace V] [AddTorsor V P]
    [TopologicalSpace P] [IsTopologicalAddTorsor P] (p : P) : P ≃ₜ P :=
  (Homeomorph.constVSub p).trans (Homeomorph.vaddConst p)

@[simp]
lemma Homeomorph.coe_pointReflection {V P : Type*} [AddGroup V] [TopologicalSpace V] [AddTorsor V P]
    [TopologicalSpace P] [IsTopologicalAddTorsor P] (p : P) :
    (Homeomorph.pointReflection p : P → P) = Equiv.pointReflection p := rfl

end Torsor

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[to_additive]
instance : IsTopologicalTorsor G where
  continuous_sdiv := by simp only [sdiv_eq_div]; fun_prop

end Group

section Prod

variable
  {V W P Q : Type*}
  [CommGroup V] [TopologicalSpace V]
  [Torsor V P] [TopologicalSpace P] [IsTopologicalTorsor P]
  [CommGroup W] [TopologicalSpace W]
  [Torsor W Q] [TopologicalSpace Q] [IsTopologicalTorsor Q]

@[to_additive instIsTopologicalAddTorsorProd]
instance instIsTopologicalTorsorProd : IsTopologicalTorsor (P × Q) where
  continuous_smul := Continuous.prodMk (by fun_prop) (by fun_prop)
  continuous_sdiv := Continuous.prodMk (by fun_prop) (by fun_prop)

end Prod

section Pi

variable
  {ι : Type*} {V P : ι → Type*}
  [∀ i, CommGroup (V i)] [∀ i, TopologicalSpace (V i)]
  [∀ i, Torsor (V i) (P i)] [∀ i, TopologicalSpace (P i)] [∀ i, IsTopologicalTorsor (P i)]

@[to_additive]
instance : IsTopologicalTorsor ((i : ι) → P i) where
  continuous_smul := continuous_pi <| by simp only [Pi.smul_apply']; fun_prop
  continuous_sdiv := continuous_pi <| by simp only [Pi.sdiv_apply]; fun_prop

end Pi

section LocallyUnique

open Filter Set

/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `P` is a torsor over a group `G`. Suppose that

- if `p f x` holds, then `p (c • f) x` holds for all `c : G`;
- if two functions satisfy `p` near `x` and are equal at `x`, then they are equal near `x`.

If two functions satisfy `p` on a preconnected open set and are equal at one point of this set,
then they are equal on the whole set. -/
@[to_additive
/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `P` is an additive torsor over an additive group `G`. Suppose that

- if `p f x` holds, then `p (c +ᵥ f) x` holds for all `c : G`;
- if two functions satisfy `p` near `x` and are equal at `x`, then they are equal near `x`.

If two functions satisfy `p` on a preconnected open set and are equal at one point of this set,
then they are equal on the whole set. -/]
theorem IsPreconnected.eqOn_of_locally_unique_smul {X G P : Type*}
    [TopologicalSpace X] [Group G] [Torsor G P]
    {p : (X → P) → X → Prop} {U : Set X} (hU : IsPreconnected U) (hUo : IsOpen U)
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {f g : X → P} (hf : ∀ x ∈ U, p f x) (hg : ∀ x ∈ U, p g x) {x : X} (hx : x ∈ U)
    (hfg : f x = g x) : EqOn f g U := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have hcont : ContinuousOn (fun y ↦ f y /ₛ g y) U := by
    intro z hz
    have hUz := hUo.mem_nhds hz
    have key : f =ᶠ[𝓝 z] ((f z /ₛ g z) • g) :=
      hunique (mem_of_superset hUz hf) (mem_of_superset hUz fun y hy ↦ hsmul _ (hg y hy)) (by simp)
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := f z /ₛ g z)).congr ?_
    filter_upwards [key] with y hy
    rw [hy, Pi.smul_apply, smul_sdiv]
  intro y hy
  rw [← sdiv_eq_one_iff_eq (G := G), hU.constant hcont hy hx, hfg, sdiv_self]

end LocallyUnique
