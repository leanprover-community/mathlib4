/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected

import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Gluing local solutions on a simply connected set

Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a topological space and `P` is a torsor over a group `G`.
We think about `p f x` as "`f` solves a certain equation at `x`".
The motivating example is `p f x = HasFDerivAt f (ω x) x`, where `ω` is a closed 1-form,
e.g., `ω = f(z) dz` for a holomorphic function `f` on an open simply connected domain in `ℂ`.
In this example, the codomain of `f` is an additive group acting on itself by translations,
but the file is written for multiplicative torsors in case someone needs this generality.
Suppose that

- `p f x` depends only on the germ of `f` at `x`;
- if `f` is a solution at `x`, then so is `c • f` for all `c : G`;
- a solution near `x` is uniquely determined, near `x`, by its value at `x`.

The main result of this file is `IsSimplyConnected.exists_forall_mem_of_smul`.
It says that for an open simply connected set `s` in a locally path connected space,
if there exists a solution near each point of `s`,
then there exists a single function `h : X → P` that is a solution at all points of `s`.

## Generalizations

In fact, we prove a more general result,
see `exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_smul`.
It generalizes the theorem above in two directions.

- We allow a set `t` of singularities.
  We assume that `s \ t` is open, each `x ∈ s` has arbitrarily small open neighborhoods `W`
  such that `W \ t` is connected, and for each `x ∈ s`, including `x ∈ t`,
  there exists a function that is a solution at all points of `tᶜ` near `x`.
  Then we find a function that is a solution on `s \ t`.
  Note that `s \ t` does not have to be simply connected.

  For 1-forms, this means that `ω` may have singularities,
  as long as it is locally exact on the set of nonsingular points,
  including punctured neighborhoods of the singularities.

- Instead of assuming that `s` is simply connected,
  we consider a continuous map `g : Y → X` that takes values in `s`,
  where `Y` is a simply connected locally path connected space.
  Then we find a function `h : Y → P` that locally has the form `f ∘ g`,
  where `f` is a local solution.

  The main example is the projection `g` of the universal covering
  of a domain `s` that is not simply connected.

The theorem about an open simply connected set corresponds to `t = ∅` and `g = id`
(formally, `g` is the inclusion of `s` into `X`).
We also provide versions that use only one of these two generalizations:

- `IsSimplyConnected.exists_forall_mem_diff_of_smul` deals with an open simply connected set `s`
  and a set `t` of singularities;
- `exists_forall_exists_eventuallyEq_comp_of_smul` deals with a map `g : Y → X`
  and no singularities.

## Implementation details

The proof applies the lifting property of covering maps
to the etale space of the sheaf that sends `U` to the set of solutions on `U \ t`.
The sheaf and its etale space are private to this file,
and the main theorems are stated in terms of functions `X → P`.

In order to allow `X` and `P` to live in different universes,
we define the sheaf on `ULift X`, and its sections take values in `ULift P`.
-/

open CategoryTheory Filter Function Opposite Set TopologicalSpace
open scoped Topology

universe u v

variable {X : Type u} {P : Type v} [TopologicalSpace X] {p : (X → P) → X → Prop}

namespace LocalSections

variable {t : Set X}

theorem up_preimage_mem_nhds {U : Opens (TopCat.of (ULift.{v} X))} {x : X}
    (hx : ULift.up x ∈ U) : ULift.up ⁻¹' (U : Set (ULift.{v} X)) ∈ 𝓝 x :=
  (U.isOpen.preimage continuous_uliftUp).mem_nhds hx

theorem isOpen_diff_of_subset {s W : Set X} (hst : IsOpen (s \ t)) (hW : IsOpen W) (hWs : W ⊆ s) :
    IsOpen (W \ t) := by
  rw [← inter_eq_left.mpr hWs, inter_sdiff_assoc]
  exact hW.inter hst

/-- The type of values at `x` of a function defined away from `t`.
It is a singleton, if `x ∈ t`, and is equivalent to `P` otherwise. -/
abbrev Fiber (P : Type v) (t : Set X) (x : TopCat.of (ULift.{v} X)) : Type (max u v) :=
  x.down ∉ t → ULift.{u} P

section Presheaf

variable [Nonempty P]

/-- Interpret a function defined on `U \ t`, where `U` is an open subset of `ULift X`,
as a function on `X`, extending it by an arbitrary constant. -/
noncomputable def extendArbitrary {U : Opens (TopCat.of (ULift.{v} X))}
    (f : ∀ x : U, Fiber P t x) : X → P :=
  extend (fun x : {x : U // x.val.down ∉ t} ↦ x.val.val.down) (fun x ↦ (f x.val x.property).down)
    fun _ ↦ Classical.arbitrary P

theorem extendArbitrary_apply {U : Opens (TopCat.of (ULift.{v} X))} (f : ∀ x : U, Fiber P t x)
    {x : X} (hx : ULift.up x ∈ U) (hxt : x ∉ t) :
    extendArbitrary f x = (f ⟨⟨x⟩, hx⟩ hxt).down :=
  (ULift.down_injective.comp <| Subtype.val_injective.comp Subtype.val_injective).extend_apply
    _ _ (⟨⟨⟨x⟩, hx⟩, hxt⟩ : {x : U // x.val.down ∉ t})

theorem extendArbitrary_of_mem {U : Opens (TopCat.of (ULift.{v} X))} (f : ∀ x : U, Fiber P t x)
    {x : X} (hxt : x ∈ t) : extendArbitrary f x = Classical.arbitrary P :=
  extend_apply' _ _ _ <| by rintro ⟨y, rfl⟩; exact y.property hxt

theorem extendArbitrary_restrict {U V : Opens (TopCat.of (ULift.{v} X))} (hVU : V ≤ U)
    (f : ∀ x : U, Fiber P t x) {x : X} (hx : ULift.up x ∈ V) :
    extendArbitrary (fun y : V ↦ f ⟨y.val, hVU y.property⟩) x = extendArbitrary f x := by
  by_cases hxt : x ∈ t
  · rw [extendArbitrary_of_mem _ hxt, extendArbitrary_of_mem _ hxt]
  · rw [extendArbitrary_apply _ hx hxt, extendArbitrary_apply _ (hVU hx) hxt]

theorem extendArbitrary_restrict_eventuallyEq {U V : Opens (TopCat.of (ULift.{v} X))} (hVU : V ≤ U)
    (f : ∀ x : U, Fiber P t x) {x : X} (hx : ULift.up x ∈ V) :
    extendArbitrary (fun y : V ↦ f ⟨y.val, hVU y.property⟩) =ᶠ[𝓝 x] extendArbitrary f :=
  mem_of_superset (up_preimage_mem_nhds hx) fun _ hy ↦ extendArbitrary_restrict hVU f hy

/-- The local predicate on functions defined on `U \ t`, where `U` is an open subset of `X`,
saying that the function satisfies `p` at every point of its domain. -/
def localPredicate (p : (X → P) → X → Prop) (t : Set X)
    (hcongr : ∀ ⦃f g : X → P⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x) :
    TopCat.LocalPredicate (Fiber P t) where
  pred {U} f := ∀ x, ULift.up x ∈ U → x ∉ t → p (extendArbitrary f) x
  res {_ _} i f hf x hx hxt :=
    hcongr (extendArbitrary_restrict_eventuallyEq i.le f hx).symm (hf x (i.le hx) hxt)
  locality {_} f hf x hx hxt := by
    rcases hf ⟨⟨x⟩, hx⟩ with ⟨V, hxV, i, hV⟩
    exact hcongr (extendArbitrary_restrict_eventuallyEq i.le f hxV) (hV x hxV hxt)

variable {hcongr : ∀ ⦃f g : X → P⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x}

variable (p t hcongr) in
/-- The sheaf of local solutions defined away from `t`. -/
abbrev presheaf : TopCat.Presheaf (Type (max u v)) (TopCat.of (ULift.{v} X)) :=
  (TopCat.subsheafToTypes (localPredicate p t hcongr)).presheaf

/-- A function that satisfies `p` on `U \ t` defines a section of the sheaf of local solutions. -/
def mkSection {U : Opens (TopCat.of (ULift.{v} X))} (f : X → P)
    (hU : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    (hf : ∀ x, ULift.up x ∈ U → x ∉ t → p f x) :
    (presheaf p t hcongr).obj (op U) :=
  ⟨fun x _ ↦ ⟨f x.val.down⟩, fun x hx hxt ↦ by
    refine hcongr ?_ (hf x hx hxt)
    filter_upwards [hU.mem_nhds ⟨hx, hxt⟩] with y hy
    exact (extendArbitrary_apply (P := P) (U := U) (t := t)
      (fun z _ ↦ ⟨f z.val.down⟩) hy.1 hy.2).symm⟩

theorem extendArbitrary_mkSection {U : Opens (TopCat.of (ULift.{v} X))} {f : X → P}
    (hU : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    (hf : ∀ x, ULift.up x ∈ U → x ∉ t → p f x) :
    EqOn (extendArbitrary (mkSection (hcongr := hcongr) f hU hf).val) f
      (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t) :=
  fun _ hx ↦ extendArbitrary_apply _ hx.1 hx.2

/-- Restricting a section to a smaller open set doesn't change its values on this set. -/
theorem extendArbitrary_map {U V : Opens (TopCat.of (ULift.{v} X))} (i : V ⟶ U)
    (σ : (presheaf p t hcongr).obj (op U)) {x : X} (hx : ULift.up x ∈ V) :
    extendArbitrary ((presheaf p t hcongr).map i.op σ).val x = extendArbitrary σ.val x :=
  extendArbitrary_restrict i.le σ.val hx

/-- Two sections over `U` are equal, if they are equal as functions on `U \ t`. -/
theorem section_ext {U : Opens (TopCat.of (ULift.{v} X))}
    {σ₁ σ₂ : (presheaf p t hcongr).obj (op U)}
    (h : EqOn (extendArbitrary σ₁.val) (extendArbitrary σ₂.val)
      (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t)) : σ₁ = σ₂ := by
  refine Subtype.ext <| funext fun y ↦ funext fun hyt ↦ ULift.down_injective ?_
  exact (extendArbitrary_apply σ₁.val y.property hyt).symm.trans <|
    (h ⟨y.property, hyt⟩).trans (extendArbitrary_apply σ₂.val y.property hyt)

open scoped Classical in
/-- The value of a germ of a solution at its base point,
or an arbitrary value if the base point belongs to `t`. -/
noncomputable def germValue (γ : (presheaf p t hcongr).EtaleSpace) : P :=
  if h : γ.base.down ∉ t then
    (TopCat.stalkToFiber (localPredicate p t hcongr) _ γ.germ h).down
  else Classical.arbitrary P

theorem germValue_eq_extendArbitrary {γ : (presheaf p t hcongr).EtaleSpace}
    {U : Opens (TopCat.of (ULift.{v} X))} (hU : γ.base ∈ U)
    {σ : (presheaf p t hcongr).obj (op U)} (hσ : γ.germ = (presheaf p t hcongr).germ U _ hU σ)
    (ht : γ.base.down ∉ t) : germValue γ = extendArbitrary σ.val γ.base.down := by
  rw [germValue, dite_eq_left ht, hσ, TopCat.stalkToFiber_germ]
  exact (extendArbitrary_apply σ.val hU ht).symm

end Presheaf

section Torsor

variable {G : Type*} [Group G] [Torsor G P]
  {hcongr : ∀ ⦃f g : X → P⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x}

/-- If `U \ t` is a preconnected open set and `W \ t` is nonempty
for arbitrarily small neighborhoods `W` of `x ∈ U`,
then a solution on `U \ t` is uniquely determined by its germ at `x`. -/
@[to_additive]
theorem injective_germ_smul
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f ·) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {U : Opens (TopCat.of (ULift.{v} X))}
    (hUt : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    (hUc : IsPreconnected (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    (x : TopCat.of (ULift.{v} X)) (hx : x ∈ U)
    (hne : ∀ V ∈ 𝓝 x.down, (V \ t).Nonempty) :
    Injective ((presheaf p t hcongr).germ U x hx) := by
  intro σ₁ σ₂ hσ
  rcases (presheaf p t hcongr).germ_eq x hx hx σ₁ σ₂ hσ with ⟨V, hxV, i, j, hV⟩
  rcases hne _ (up_preimage_mem_nhds hxV) with ⟨z, hzV, hzt⟩
  refine section_ext <| hUc.eqOn_of_locally_unique_smul hUt hsmul hunique
    (fun y hy ↦ σ₁.property y hy.1 hy.2) (fun y hy ↦ σ₂.property y hy.1 hy.2)
    ⟨i.le hzV, hzt⟩ ?_
  rw [← extendArbitrary_map i σ₁ hzV, hV, extendArbitrary_map j σ₂ hzV]

/-- If there exists a solution on an open set `U \ t`
and `x ∈ U` has arbitrarily small neighborhoods `W` such that `W \ t` is connected,
then every germ of a solution at `x` extends to a solution on `U \ t`. -/
@[to_additive]
theorem surjective_germ_smul
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f ·) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {U : Opens (TopCat.of (ULift.{v} X))}
    (hUt : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    {f : X → P} (hf : ∀ x, ULift.up x ∈ U → x ∉ t → p f x)
    (x : TopCat.of (ULift.{v} X)) (hx : x ∈ U)
    (hconn : ∀ V ∈ 𝓝 x.down, ∃ W ⊆ V, IsOpen W ∧ x.down ∈ W ∧ IsConnected (W \ t)) :
    Surjective ((presheaf p t hcongr).germ U x hx) := by
  intro γ
  rcases (presheaf p t hcongr).exists_le_germ_eq γ hx with ⟨V, hVU, hxV, σ, rfl⟩
  rcases hconn _ (up_preimage_mem_nhds hxV) with ⟨W, hWV, hWo, hxW, hWc⟩
  rcases hWc.nonempty with ⟨z, hz⟩
  set c : G := extendArbitrary σ.val z /ₛ f z
  have key : EqOn (c • f ·) (extendArbitrary σ.val) (W \ t) :=
    hWc.isPreconnected.eqOn_of_locally_unique_smul
      (isOpen_diff_of_subset hUt hWo fun y hy ↦ hVU (hWV hy)) hsmul hunique
      (fun y hy ↦ hsmul c (hf y (hVU (hWV hy.1)) hy.2))
      (fun y hy ↦ σ.property y (hWV hy.1) hy.2) hz (by simp [c])
  refine ⟨mkSection (c • f ·) hUt fun y hy hyt ↦ hsmul c (hf y hy hyt), ?_⟩
  let W' : Opens (TopCat.of (ULift.{v} X)) :=
    ⟨ULift.down ⁻¹' W, hWo.preimage continuous_uliftDown⟩
  have hW'V : W' ≤ V := fun y hy ↦ hWV hy
  refine TopCat.Presheaf.germ_ext _ W' hxW (homOfLE (hW'V.trans hVU)) (homOfLE hW'V) ?_
  refine section_ext fun y hy ↦ ?_
  rw [extendArbitrary_map _ _ hy.1, extendArbitrary_map _ _ hy.1,
    extendArbitrary_mkSection _ _ ⟨hVU (hW'V hy.1), hy.2⟩]
  exact key hy

/-- Each point of `s` has a neighborhood `U` such that there exists a solution on `U \ t`,
and every germ of a solution at a point of `U` extends to a unique solution on `U \ t`. -/
@[to_additive]
theorem exists_opens_bijective_germ_smul
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f ·) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {s : Set X} (hs : IsOpen s) (hst : IsOpen (s \ t))
    (hconn : ∀ x ∈ s, ∀ V ∈ 𝓝 x, ∃ W ⊆ V, IsOpen W ∧ x ∈ W ∧ IsConnected (W \ t))
    (x : TopCat.of (ULift.{v} X)) (hx : x.down ∈ s)
    (hexists : ∃ f, ∀ᶠ y in 𝓝[tᶜ] x.down, p f y) :
    ∃ U : Opens (TopCat.of (ULift.{v} X)), x ∈ U ∧ Nonempty ((presheaf p t hcongr).obj (op U)) ∧
      ∀ y (hy : y ∈ U), Bijective ((presheaf p t hcongr).germ U y hy) := by
  rcases hexists with ⟨f, hf⟩
  rw [eventually_nhdsWithin_iff] at hf
  rcases hconn x.down hx _ (inter_mem hf (hs.mem_nhds hx)) with ⟨W, hW, hWo, hxW, hWc⟩
  have hWt : IsOpen (W \ t) := isOpen_diff_of_subset hst hWo fun y hy ↦ (hW hy).2
  have hfW : ∀ y ∈ W, y ∉ t → p f y := fun y hy hyt ↦ (hW hy).1 hyt
  refine ⟨⟨ULift.down ⁻¹' W, hWo.preimage continuous_uliftDown⟩, hxW, ⟨mkSection f hWt hfW⟩,
    fun y hy ↦ ⟨?_, ?_⟩⟩
  · refine injective_germ_smul hsmul hunique hWt hWc.isPreconnected y hy fun V hV ↦ ?_
    rcases hconn y.down (hW hy).2 V hV with ⟨W', hW'V, -, -, hW'c⟩
    exact hW'c.nonempty.mono <| sdiff_subset_sdiff_left hW'V
  · exact surjective_germ_smul hsmul hunique hWt hfW y hy (hconn y.down (hW hy).2)

end Torsor

end LocalSections

open LocalSections in
/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a topological space and `P` is a torsor over a group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hsmul`: if `f` is a solution at `x`, then so is `c • f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`.

Let `s` be an open set, let `t` be a set (of singularities) such that

- `hst`: `s \ t` is an open set;
- `hconn`: each point `x ∈ s` has arbitrarily small open neighborhoods `W`
  such that `W \ t` is connected;
- `hexists`: for each `x ∈ s`, including `x ∈ t`, there exists a function
  that is a solution at all points of `tᶜ` near `x`.

Let `g : Y → X` be a continuous map from a simply connected locally path connected space
that takes values in `s`.
Then there exists a function `h : Y → P` that locally has the form `f ∘ g` away from `g ⁻¹' t`,
where `f` is a local solution. -/
@[to_additive
/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a topological space and `P` is an additive torsor over an additive group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hvadd`: if `f` is a solution at `x`, then so is `c +ᵥ f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`.

Let `s` be an open set, let `t` be a set (of singularities) such that

- `hst`: `s \ t` is an open set;
- `hconn`: each point `x ∈ s` has arbitrarily small open neighborhoods `W`
  such that `W \ t` is connected;
- `hexists`: for each `x ∈ s`, including `x ∈ t`, there exists a function
  that is a solution at all points of `tᶜ` near `x`.

Let `g : Y → X` be a continuous map from a simply connected locally path connected space
that takes values in `s`.
Then there exists a function `h : Y → P` that locally has the form `f ∘ g` away from `g ⁻¹' t`,
where `f` is a local solution. -/]
public theorem exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_smul
    {G Y : Type*} [Group G] [Torsor G P]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hcongr : ∀ ⦃f g : X → P⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x)
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f ·) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {s t : Set X} (hs : IsOpen s) (hst : IsOpen (s \ t))
    (hconn : ∀ x ∈ s, ∀ V ∈ 𝓝 x, ∃ W ⊆ V, IsOpen W ∧ x ∈ W ∧ IsConnected (W \ t))
    (hexists : ∀ x ∈ s, ∃ f, ∀ᶠ y in 𝓝[tᶜ] x, p f y)
    {g : Y → X} (hg : Continuous g) (hgs : ∀ a, g a ∈ s) :
    ∃ h : Y → P, ∀ a, ∃ f : X → P,
      (∀ᶠ x in 𝓝[tᶜ] (g a), p f x) ∧ h =ᶠ[𝓝[g ⁻¹' tᶜ] a] f ∘ g := by
  have hbij (x : TopCat.of (ULift.{v} X)) (hx : x.down ∈ s) :=
    exists_opens_bijective_germ_smul (hcongr := hcongr) hsmul hunique hs hst hconn x hx
      (hexists x.down hx)
  have hcov : IsCoveringMapOn
      (TopCat.Presheaf.EtaleSpace.base : (presheaf p t hcongr).EtaleSpace → _)
      (ULift.down ⁻¹' s) :=
    TopCat.Presheaf.EtaleSpace.isCoveringMapOn_base fun x hx ↦
      (hbij x hx).imp fun _ hU ↦ ⟨hU.1, hU.2.2⟩
  inhabit Y
  rcases hbij ⟨g default⟩ (hgs default) with ⟨U, hU, ⟨σ₀⟩, -⟩
  let g' : C(Y, TopCat.of (ULift.{v} X)) := ⟨fun x ↦ ⟨g x⟩, continuous_uliftUp.comp hg⟩
  rcases hcov.existsUnique_continuousMap_lifts g' (a₀ := default)
    (e₀ := ⟨⟨g default⟩, (presheaf p t hcongr).germ U _ hU σ₀⟩) rfl hgs |>.exists with ⟨γ, -, hγ⟩
  have hγ' (a : Y) : (γ a).base.down = g a := congr(($hγ a).down)
  refine ⟨germValue ∘ γ, fun a ↦ ?_⟩
  rcases TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto (map_continuousAt γ a)
    with ⟨W, hW, σ, hσ⟩
  refine ⟨extendArbitrary σ.val, ?_, ?_⟩
  · rw [← hγ' a, eventually_nhdsWithin_iff]
    exact mem_of_superset (up_preimage_mem_nhds hW) fun y hy hyt ↦ σ.property y hy hyt
  · rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hσ]
    rintro b ⟨hbW, hb⟩ hbt
    rw [comp_apply, comp_apply, ← hγ' b]
    exact germValue_eq_extendArbitrary hbW hb (by rwa [hγ' b])

/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a locally connected space and `P` is a torsor over a group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hsmul`: if `f` is a solution at `x`, then so is `c • f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`;
- `hexists`: for each `x ∈ s`, there exists a solution near `x`.

Let `g : Y → X` be a continuous map from a simply connected locally path connected space
that takes values in `s`.
Then there exists a function `h : Y → P` that locally has the form `f ∘ g`,
where `f` is a local solution.

See also `exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_smul`
for a version that allows singularities. -/
@[to_additive
/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a locally connected space and `P` is an additive torsor over an additive group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hvadd`: if `f` is a solution at `x`, then so is `c +ᵥ f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`;
- `hexists`: for each `x ∈ s`, there exists a solution near `x`.

Let `g : Y → X` be a continuous map from a simply connected locally path connected space
that takes values in `s`.
Then there exists a function `h : Y → P` that locally has the form `f ∘ g`,
where `f` is a local solution.

See also `exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_vadd`
for a version that allows singularities. -/]
public theorem exists_forall_exists_eventuallyEq_comp_of_smul [LocallyConnectedSpace X]
    {G Y : Type*} [Group G] [Torsor G P]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hcongr : ∀ ⦃f g : X → P⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x)
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f ·) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {s : Set X} (hexists : ∀ x ∈ s, ∃ f, ∀ᶠ y in 𝓝 x, p f y)
    {g : Y → X} (hg : Continuous g) (hgs : ∀ a, g a ∈ s) :
    ∃ h : Y → P, ∀ a, ∃ f : X → P, (∀ᶠ x in 𝓝 (g a), p f x) ∧ h =ᶠ[𝓝 a] f ∘ g := by
  have hso : IsOpen {x | ∃ f, ∀ᶠ y in 𝓝 x, p f y} :=
    isOpen_iff_mem_nhds.mpr fun x ⟨f, hf⟩ ↦ hf.eventually_nhds.mono fun y hy ↦ ⟨f, hy⟩
  simpa using exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_smul (t := ∅) hcongr hsmul
    hunique hso (by simpa using hso)
    (fun x _ V hV ↦ by
      simpa [and_comm] using (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hV)
    (fun x hx ↦ by simpa using hx) hg fun a ↦ hexists _ (hgs a)

/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a locally path connected space and `P` is a torsor over a group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hsmul`: if `f` is a solution at `x`, then so is `c • f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`.

Let `s` be an open simply connected set, let `t` be a set (of singularities) such that

- `hst`: `s \ t` is an open set;
- `hconn`: each point `x ∈ s` has arbitrarily small open neighborhoods `W`
  such that `W \ t` is connected;
- `hexists`: for each `x ∈ s`, including `x ∈ t`, there exists a function
  that is a solution at all points of `tᶜ` near `x`.

Then there exists a function that is a solution at all points of `s \ t`.

For `t = ∅`, see `IsSimplyConnected.exists_forall_mem_of_smul`. -/
@[to_additive
/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a locally path connected space
and `P` is an additive torsor over an additive group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hvadd`: if `f` is a solution at `x`, then so is `c +ᵥ f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`.

Let `s` be an open simply connected set, let `t` be a set (of singularities) such that

- `hst`: `s \ t` is an open set;
- `hconn`: each point `x ∈ s` has arbitrarily small open neighborhoods `W`
  such that `W \ t` is connected;
- `hexists`: for each `x ∈ s`, including `x ∈ t`, there exists a function
  that is a solution at all points of `tᶜ` near `x`.

Then there exists a function that is a solution at all points of `s \ t`.

For `t = ∅`, see `IsSimplyConnected.exists_forall_mem_of_vadd`. -/]
public theorem IsSimplyConnected.exists_forall_mem_diff_of_smul [LocallyPathConnectedSpace X]
    {G : Type*} [Group G] [Torsor G P] {s t : Set X} (hsc : IsSimplyConnected s)
    (hcongr : ∀ ⦃f g : X → P⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x)
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f ·) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    (hs : IsOpen s) (hst : IsOpen (s \ t))
    (hconn : ∀ x ∈ s, ∀ V ∈ 𝓝 x, ∃ W ⊆ V, IsOpen W ∧ x ∈ W ∧ IsConnected (W \ t))
    (hexists : ∀ x ∈ s, ∃ f, ∀ᶠ y in 𝓝[tᶜ] x, p f y) :
    ∃ f : X → P, ∀ x ∈ s \ t, p f x := by
  have := hsc.simplyConnectedSpace
  have := hs.locallyPathConnectedSpace
  rcases exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_smul hcongr hsmul hunique hs hst
    hconn hexists continuous_subtypeVal (Subtype.property : ∀ a : s, a.val ∈ s) with ⟨h, hh⟩
  have : Nonempty P := (hh ⟨_, hsc.nonempty.some_mem⟩).nonempty.map (· hsc.nonempty.some)
  refine ⟨extend Subtype.val h fun _ ↦ Classical.arbitrary P, fun x hx ↦ ?_⟩
  rcases hh ⟨x, hx.1⟩ with ⟨f, hf, hhf⟩
  have ht : tᶜ ∈ 𝓝 x := mem_of_superset (hst.mem_nhds hx) fun _ ↦ And.right
  rw [nhdsWithin_eq_nhds.mpr ht] at hf
  rw [nhdsWithin_eq_nhds.mpr (continuous_subtypeVal.continuousAt ht)] at hhf
  refine hcongr ?_ hf.self_of_nhds
  rw [EventuallyEq, ← hs.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx.1⟩, eventually_map]
  filter_upwards [hhf] with y hy
  rw [Subtype.val_injective.extend_apply, hy, comp_apply]

/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a locally path connected space and `P` is a torsor over a group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hsmul`: if `f` is a solution at `x`, then so is `c • f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`.

Let `s` be an open simply connected set.
If for each `x ∈ s`, there exists a solution near `x`,
then there exists a function that is a solution at all points of `s`.

See also `IsSimplyConnected.exists_forall_mem_diff_of_smul` for a version that allows singularities,
`exists_forall_exists_eventuallyEq_comp_of_smul`
for a version about a map from a simply connected space,
and `exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_smul` for a common generalization. -/
@[to_additive
/-- Consider a property `p f x` of functions `f : X → P` at points `x : X`,
where `X` is a locally path connected space
and `P` is an additive torsor over an additive group `G`.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hvadd`: if `f` is a solution at `x`, then so is `c +ᵥ f` for all `c : G`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`.

Let `s` be an open simply connected set.
If for each `x ∈ s`, there exists a solution near `x`,
then there exists a function that is a solution at all points of `s`.

See also `IsSimplyConnected.exists_forall_mem_diff_of_vadd` for a version that allows singularities,
`exists_forall_exists_eventuallyEq_comp_of_vadd`
for a version about a map from a simply connected space,
and `exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_vadd` for a common generalization. -/]
public theorem IsSimplyConnected.exists_forall_mem_of_smul [LocallyPathConnectedSpace X]
    {G : Type*} [Group G] [Torsor G P] {s : Set X} (hsc : IsSimplyConnected s)
    (hcongr : ∀ ⦃f g : X → P⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x)
    (hsmul : ∀ ⦃f : X → P⦄ ⦃x⦄ (c : G), p f x → p (c • f ·) x)
    (hunique : ∀ ⦃f g : X → P⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    (hs : IsOpen s) (hexists : ∀ x ∈ s, ∃ f, ∀ᶠ y in 𝓝 x, p f y) :
    ∃ f : X → P, ∀ x ∈ s, p f x := by
  simpa using hsc.exists_forall_mem_diff_of_smul (t := ∅) hcongr hsmul hunique hs
    (by simpa using hs)
    (fun x _ V hV ↦ by
      simpa [and_comm] using (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hV)
    (by simpa using hexists)
