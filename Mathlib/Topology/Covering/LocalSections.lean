/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected

import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Gluing local solutions along a map from a simply connected space

Consider a property `p f x` of functions `f : X → F` at points `x : X`,
where `X` is a topological space and `F` is an additive group.
We think about `p f x` as "`f` solves a certain equation at `x`".
The motivating example is `p f x = HasFDerivAt f (ω x) x`, where `ω` is a closed 1-form.
Suppose that

- `p f x` depends only on the germ of `f` at `x`;
- if `f` is a solution at `x`, then so is `c + f`;
- a solution near `x` is uniquely determined, near `x`, by its value at `x`.

Let `s` be an open set, let `t` be a set of singularities such that `s \ t` is open and
each `x ∈ s` has arbitrarily small open neighborhoods `W` such that `W \ t` is connected.
Suppose that for each `x ∈ s`, including `x ∈ t`,
there exists a function that is a solution at all points of `tᶜ` near `x`.

Let `g : A → X` be a continuous map from a simply connected locally path connected space
that takes values in `s`.
In `exists_forall_exists_eventuallyEq_nhdsWithin_comp`,
we show that there exists a function `G : A → F`
that locally has the form `f ∘ g` away from `g ⁻¹' t`, where `f` is a local solution.
Note that `g ⁻¹' tᶜ` does not have to be simply connected.

In `exists_forall_exists_eventuallyEq_comp`, we specialize this theorem to `t = ∅`.

## Implementation details

The proof applies the lifting property of covering maps
to the etale space of the sheaf that sends `U` to the set of solutions on `U \ t`.
The sheaf and its etale space are private to this file,
and the main theorems are stated in terms of functions `X → F`.

In order to allow `X` and `F` to live in different universes,
we define the sheaf on `ULift X`, and its sections take values in `ULift F`.
-/

open CategoryTheory Filter Function Opposite Set TopologicalSpace
open scoped Topology

universe u v

variable {X : Type u} {F : Type v} [TopologicalSpace X] [AddGroup F] {p : (X → F) → X → Prop}

/-- Consider a property `p f x` of functions `f : X → F` at points `x : X` such that

- `p f x` depends only on the germ of `f` at `x`;
- if `p f x` holds, then `p (c + f ·) x` holds for all `c`;
- if two functions satisfy `p` near `x` and are equal at `x`, then they are equal near `x`.

If two functions satisfy `p` on a preconnected open set and are equal at one point of this set,
then they are equal on the whole set. -/
public theorem IsPreconnected.eqOn_of_locally_unique {U : Set X} (hU : IsPreconnected U)
    (hUo : IsOpen U)
    (hadd : ∀ ⦃f : X → F⦄ ⦃x⦄ (c : F), p f x → p (c + f ·) x)
    (hunique : ∀ ⦃f g : X → F⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {f g : X → F} (hf : ∀ x ∈ U, p f x) (hg : ∀ x ∈ U, p g x) {x : X} (hx : x ∈ U)
    (hfg : f x = g x) : EqOn f g U := by
  let _ : TopologicalSpace F := ⊥
  have _ : DiscreteTopology F := ⟨rfl⟩
  have hcont : ContinuousOn (fun y ↦ f y - g y) U := by
    intro z hz
    have hUz := hUo.mem_nhds hz
    have key : f =ᶠ[𝓝 z] (f z - g z + g ·) :=
      hunique (mem_of_superset hUz hf) (mem_of_superset hUz fun y hy ↦ hadd _ (hg y hy)) (by simp)
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := f z - g z)).congr ?_
    filter_upwards [key] with y hy
    simp [hy]
  intro y hy
  have := hU.constant hcont hy hx
  simpa [hfg, sub_eq_zero] using this

namespace LocalSections

variable {t : Set X}

/-- The type of values at `x` of a function defined away from `t`.
It is a singleton, if `x ∈ t`, and is equivalent to `F` otherwise. -/
abbrev Fiber (F : Type v) (t : Set X) (x : TopCat.of (ULift.{v} X)) : Type (max u v) :=
  x.down ∉ t → ULift.{u} F

open scoped Classical in
/-- Interpret a function defined on `U \ t`, where `U` is an open subset of `ULift X`,
as a function on `X`, extending it by zero. -/
noncomputable def extendZero {U : Opens (TopCat.of (ULift.{v} X))} (f : ∀ x : U, Fiber F t x)
    (x : X) : F :=
  if h : ULift.up x ∈ U ∧ x ∉ t then (f ⟨⟨x⟩, h.1⟩ h.2).down else 0

theorem extendZero_apply {U : Opens (TopCat.of (ULift.{v} X))} (f : ∀ x : U, Fiber F t x)
    {x : X} (hx : ULift.up x ∈ U) (hxt : x ∉ t) :
    extendZero f x = (f ⟨⟨x⟩, hx⟩ hxt).down :=
  dite_eq_left ⟨hx, hxt⟩

theorem extendZero_restrict {U V : Opens (TopCat.of (ULift.{v} X))} (hVU : V ≤ U)
    (f : ∀ x : U, Fiber F t x) {x : X} (hx : ULift.up x ∈ V) :
    extendZero (fun y : V ↦ f ⟨y.val, hVU y.property⟩) x = extendZero f x := by
  by_cases hxt : x ∈ t
  · simp [extendZero, hxt]
  · rw [extendZero_apply _ hx hxt, extendZero_apply _ (hVU hx) hxt]

theorem up_preimage_mem_nhds {U : Opens (TopCat.of (ULift.{v} X))} {x : X}
    (hx : ULift.up x ∈ U) : ULift.up ⁻¹' (U : Set (ULift.{v} X)) ∈ 𝓝 x :=
  (U.isOpen.preimage continuous_uliftUp).mem_nhds hx

theorem extendZero_restrict_eventuallyEq {U V : Opens (TopCat.of (ULift.{v} X))} (hVU : V ≤ U)
    (f : ∀ x : U, Fiber F t x) {x : X} (hx : ULift.up x ∈ V) :
    extendZero (fun y : V ↦ f ⟨y.val, hVU y.property⟩) =ᶠ[𝓝 x] extendZero f :=
  mem_of_superset (up_preimage_mem_nhds hx) fun _ hy ↦ extendZero_restrict hVU f hy

/-- The local predicate on functions defined on `U \ t`, where `U` is an open subset of `X`,
saying that the function satisfies `p` at every point of its domain. -/
def localPredicate (p : (X → F) → X → Prop) (t : Set X)
    (hcongr : ∀ ⦃f g : X → F⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x) :
    TopCat.LocalPredicate (Fiber F t) where
  pred {U} f := ∀ x, ULift.up x ∈ U → x ∉ t → p (extendZero f) x
  res {_ _} i f hf x hx hxt :=
    hcongr (extendZero_restrict_eventuallyEq i.le f hx).symm (hf x (i.le hx) hxt)
  locality {_} f hf x hx hxt := by
    rcases hf ⟨⟨x⟩, hx⟩ with ⟨V, hxV, i, hV⟩
    exact hcongr (extendZero_restrict_eventuallyEq i.le f hxV) (hV x hxV hxt)

variable {hcongr : ∀ ⦃f g : X → F⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x}

variable (p t hcongr) in
/-- The sheaf of local solutions defined away from `t`. -/
abbrev presheaf : TopCat.Presheaf (Type (max u v)) (TopCat.of (ULift.{v} X)) :=
  (TopCat.subsheafToTypes (localPredicate p t hcongr)).presheaf

/-- A function that satisfies `p` on `U \ t` defines a section of the sheaf of local solutions. -/
def mkSection {U : Opens (TopCat.of (ULift.{v} X))} (f : X → F)
    (hU : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    (hf : ∀ x, ULift.up x ∈ U → x ∉ t → p f x) :
    (presheaf p t hcongr).obj (op U) :=
  ⟨fun x _ ↦ ⟨f x.val.down⟩, fun x hx hxt ↦ by
    refine hcongr ?_ (hf x hx hxt)
    filter_upwards [hU.mem_nhds ⟨hx, hxt⟩] with y hy
    exact (extendZero_apply (F := F) (U := U) (t := t) (fun z _ ↦ ⟨f z.val.down⟩) hy.1 hy.2).symm⟩

/-- If `U` is an open set such that `U \ t` is preconnected,
there exists a solution on `U \ t`, and each point of `U` has arbitrarily small neighborhoods `W`
such that `W \ t` is connected,
then every germ of a solution at a point of `U` extends to a unique solution on `U \ t`. -/
theorem bijective_germ
    (hadd : ∀ ⦃f : X → F⦄ ⦃x⦄ (c : F), p f x → p (c + f ·) x)
    (hunique : ∀ ⦃f g : X → F⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {U : Opens (TopCat.of (ULift.{v} X))}
    (hUt : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    (hUc : IsPreconnected (ULift.up ⁻¹' (U : Set (ULift.{v} X)) \ t))
    (hconn : ∀ x, ULift.up x ∈ U → ∀ V ∈ 𝓝 x, ∃ W ⊆ V, IsOpen W ∧ x ∈ W ∧ IsConnected (W \ t))
    {f : X → F} (hf : ∀ x, ULift.up x ∈ U → x ∉ t → p f x)
    (x : TopCat.of (ULift.{v} X)) (hx : x ∈ U) :
    Bijective ((presheaf p t hcongr).germ U x hx) := by
  constructor
  · intro s₁ s₂ hs
    rcases (presheaf p t hcongr).germ_eq x hx hx s₁ s₂ hs with ⟨V, hxV, i, j, hV⟩
    rcases hconn x.down hx _ (up_preimage_mem_nhds hxV) with ⟨W, hWV, -, -, ⟨z, hzW, hzt⟩, -⟩
    have hzV : ULift.up z ∈ V := hWV hzW
    have hz : s₁.val ⟨⟨z⟩, i.le hzV⟩ hzt = s₂.val ⟨⟨z⟩, j.le hzV⟩ hzt :=
      congrFun (congrFun (congrArg Subtype.val hV) ⟨⟨z⟩, hzV⟩) hzt
    have key := hUc.eqOn_of_locally_unique hUt hadd hunique
      (fun y hy ↦ s₁.property y hy.1 hy.2) (fun y hy ↦ s₂.property y hy.1 hy.2)
      ⟨i.le hzV, hzt⟩ ((extendZero_apply s₁.val (i.le hzV) hzt).trans <|
        congr(($hz).down).trans (extendZero_apply s₂.val (j.le hzV) hzt).symm)
    refine Subtype.ext <| funext fun y ↦ funext fun hyt ↦ ULift.down_injective ?_
    exact (extendZero_apply s₁.val y.property hyt).symm.trans <|
      (key ⟨y.property, hyt⟩).trans (extendZero_apply s₂.val y.property hyt)
  · intro γ
    rcases (presheaf p t hcongr).exists_le_germ_eq γ hx with ⟨V, hVU, hxV, σ, rfl⟩
    rcases hconn x.down hx _ (up_preimage_mem_nhds hxV) with ⟨W, hWV, hWo, hxW, hWc⟩
    rcases hWc.nonempty with ⟨z, hz⟩
    have hWt : IsOpen (W \ t) := by
      convert hWo.inter hUt using 1
      ext y
      exact ⟨fun hy ↦ ⟨hy.1, hVU (hWV hy.1), hy.2⟩, fun hy ↦ ⟨hy.1, hy.2.2⟩⟩
    set c : F := extendZero σ.val z - f z
    have key : EqOn (c + f ·) (extendZero σ.val) (W \ t) :=
      hWc.isPreconnected.eqOn_of_locally_unique hWt hadd hunique
        (fun y hy ↦ hadd c (hf y (hVU (hWV hy.1)) hy.2))
        (fun y hy ↦ σ.property y (hWV hy.1) hy.2) hz (by simp [c])
    refine ⟨mkSection (c + f ·) hUt fun y hy hyt ↦ hadd c (hf y hy hyt), ?_⟩
    let W' : Opens (TopCat.of (ULift.{v} X)) :=
      ⟨ULift.down ⁻¹' W, hWo.preimage continuous_uliftDown⟩
    have hW'V : W' ≤ V := fun y hy ↦ hWV hy
    refine TopCat.Presheaf.germ_ext _ W' hxW (homOfLE (hW'V.trans hVU)) (homOfLE hW'V) ?_
    refine Subtype.ext <| funext fun y ↦ funext fun hyt ↦ ULift.down_injective ?_
    exact (key ⟨y.property, hyt⟩).trans (extendZero_apply σ.val (hW'V y.property) hyt)

end LocalSections

open LocalSections in
/-- Consider a property `p f x` of functions `f : X → F` at points `x : X`,
where `X` is a topological space and `F` is an additive group.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hadd`: if `f` is a solution at `x`, then so is `c + f`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`.

Let `s` be an open set, let `t` be a set (of singularities) such that

- `hst`: `s \ t` is an open set;
- `hconn`: each point `x ∈ s` has arbitrarily small open neighborhoods `W`
  such that `W \ t` is connected;
- `hexists`: for each `x ∈ s`, including `x ∈ t`, there exists a function
  that is a solution at all points of `tᶜ` near `x`.

Let `g : A → X` be a continuous map from a simply connected locally path connected space
that takes values in `s`.
Then there exists a function `G : A → F` that locally has the form `f ∘ g` away from `g ⁻¹' t`,
where `f` is a local solution. -/
public theorem exists_forall_exists_eventuallyEq_nhdsWithin_comp
    {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hcongr : ∀ ⦃f g : X → F⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x)
    (hadd : ∀ ⦃f : X → F⦄ ⦃x⦄ (c : F), p f x → p (c + f ·) x)
    (hunique : ∀ ⦃f g : X → F⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {s t : Set X} (hs : IsOpen s) (hst : IsOpen (s \ t))
    (hconn : ∀ x ∈ s, ∀ V ∈ 𝓝 x, ∃ W ⊆ V, IsOpen W ∧ x ∈ W ∧ IsConnected (W \ t))
    (hexists : ∀ x ∈ s, ∃ f, ∀ᶠ y in 𝓝[tᶜ] x, p f y)
    {g : A → X} (hg : Continuous g) (hgs : ∀ a, g a ∈ s) :
    ∃ G : A → F, ∀ a, ∃ f : X → F,
      (∀ᶠ x in 𝓝[tᶜ] (g a), p f x) ∧ G =ᶠ[𝓝[g ⁻¹' tᶜ] a] f ∘ g := by
  have hbij (x : TopCat.of (ULift.{v} X)) (hx : x.down ∈ s) :
      ∃ U : Opens (TopCat.of (ULift.{v} X)), x ∈ U ∧
        ∀ y (hy : y ∈ U), Bijective ((presheaf p t hcongr).germ U y hy) := by
    rcases hexists x.down hx with ⟨f, hf⟩
    rw [eventually_nhdsWithin_iff] at hf
    rcases hconn x.down hx _ (inter_mem hf (hs.mem_nhds hx)) with ⟨W, hW, hWo, hxW, hWc⟩
    have hWt : IsOpen (W \ t) := by
      convert hWo.inter hst using 1
      ext y
      exact ⟨fun hy ↦ ⟨hy.1, (hW hy.1).2, hy.2⟩, fun hy ↦ ⟨hy.1, hy.2.2⟩⟩
    exact ⟨⟨ULift.down ⁻¹' W, hWo.preimage continuous_uliftDown⟩, hxW,
      bijective_germ hadd hunique hWt hWc.isPreconnected (fun y hy ↦ hconn y (hW hy).2)
        fun y hy hyt ↦ (hW hy).1 hyt⟩
  have hcov : IsCoveringMapOn
      (TopCat.Presheaf.EtaleSpace.base : (presheaf p t hcongr).EtaleSpace → _)
      (ULift.down ⁻¹' s) :=
    TopCat.Presheaf.EtaleSpace.isCoveringMapOn_base hbij
  inhabit A
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : (presheaf p t hcongr).EtaleSpace, γ₀.base = ⟨g default⟩ := by
    rcases hexists _ (hgs default) with ⟨f, hf⟩
    rw [eventually_nhdsWithin_iff] at hf
    rcases mem_nhds_iff.mp (inter_mem hf (hs.mem_nhds (hgs default))) with ⟨W, hW, hWo, hxW⟩
    have hWt : IsOpen (W \ t) := by
      convert hWo.inter hst using 1
      ext y
      exact ⟨fun hy ↦ ⟨hy.1, (hW hy.1).2, hy.2⟩, fun hy ↦ ⟨hy.1, hy.2.2⟩⟩
    let W' : Opens (TopCat.of (ULift.{v} X)) :=
      ⟨ULift.down ⁻¹' W, hWo.preimage continuous_uliftDown⟩
    exact ⟨⟨⟨g default⟩, (presheaf p t hcongr).germ W' _ hxW <|
      mkSection f hWt fun y hy hyt ↦ (hW hy).1 hyt⟩, rfl⟩
  let g' : C(A, TopCat.of (ULift.{v} X)) := ⟨fun x ↦ ⟨g x⟩, continuous_uliftUp.comp hg⟩
  rcases hcov.existsUnique_continuousMap_lifts g' (e₀ := γ₀) (a₀ := default) hγ₀ hgs |>.exists
    with ⟨γ, -, hγ⟩
  have hγ' (a : A) : (γ a).base.down = g a := congr(($hγ a).down)
  classical
  refine ⟨fun a ↦ if h : (γ a).base.down ∉ t then
    (TopCat.stalkToFiber (localPredicate p t hcongr) _ (γ a).germ h).down else 0, fun a ↦ ?_⟩
  rcases TopCat.Presheaf.exists_germ_eq _ (γ a).germ with ⟨W, hW, σ, hσ⟩
  refine ⟨extendZero σ.val, ?_, ?_⟩
  · rw [← hγ' a, eventually_nhdsWithin_iff]
    exact mem_of_superset (up_preimage_mem_nhds hW) fun y hy hyt ↦ σ.property y hy hyt
  · rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [(map_continuousAt γ a).eventually ((γ a).eventually_nhds hW σ hσ)]
    rintro b ⟨hbW, hb⟩ hbt
    have hbt' : (γ b).base.down ∉ t := by rwa [hγ' b]
    rw [dite_eq_left hbt', hb, TopCat.stalkToFiber_germ, comp_apply, ← hγ' b]
    exact (extendZero_apply σ.val hbW hbt').symm

/-- Consider a property `p f x` of functions `f : X → F` at points `x : X`,
where `X` is a locally connected space and `F` is an additive group.
We say that `f` is a solution at `x` if `p f x` holds. Suppose that

- `hcongr`: `p f x` depends only on the germ of `f` at `x`;
- `hadd`: if `f` is a solution at `x`, then so is `c + f`;
- `hunique`: if two functions are solutions near `x` and are equal at `x`,
  then they are equal near `x`;
- `hexists`: for each `x ∈ s`, there exists a solution near `x`.

Let `g : A → X` be a continuous map from a simply connected locally path connected space
that takes values in `s`.
Then there exists a function `G : A → F` that locally has the form `f ∘ g`,
where `f` is a local solution.

See also `exists_forall_exists_eventuallyEq_nhdsWithin_comp`
for a version that allows singularities. -/
public theorem exists_forall_exists_eventuallyEq_comp [LocallyConnectedSpace X]
    {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hcongr : ∀ ⦃f g : X → F⦄ ⦃x⦄, f =ᶠ[𝓝 x] g → p f x → p g x)
    (hadd : ∀ ⦃f : X → F⦄ ⦃x⦄ (c : F), p f x → p (c + f ·) x)
    (hunique : ∀ ⦃f g : X → F⦄ ⦃x⦄, (∀ᶠ y in 𝓝 x, p f y) → (∀ᶠ y in 𝓝 x, p g y) →
      f x = g x → f =ᶠ[𝓝 x] g)
    {s : Set X} (hexists : ∀ x ∈ s, ∃ f, ∀ᶠ y in 𝓝 x, p f y)
    {g : A → X} (hg : Continuous g) (hgs : ∀ a, g a ∈ s) :
    ∃ G : A → F, ∀ a, ∃ f : X → F, (∀ᶠ x in 𝓝 (g a), p f x) ∧ G =ᶠ[𝓝 a] f ∘ g := by
  have hso : IsOpen {x | ∃ f, ∀ᶠ y in 𝓝 x, p f y} :=
    isOpen_iff_mem_nhds.mpr fun x ⟨f, hf⟩ ↦ hf.eventually_nhds.mono fun y hy ↦ ⟨f, hy⟩
  simpa using exists_forall_exists_eventuallyEq_nhdsWithin_comp (t := ∅) hcongr hadd hunique hso
    (by simpa using hso)
    (fun x _ V hV ↦ by
      rcases mem_nhds_iff.mp hV with ⟨V', hV'V, hV'o, hxV'⟩
      refine ⟨connectedComponentIn V' x, (connectedComponentIn_subset _ _).trans hV'V,
        hV'o.connectedComponentIn, mem_connectedComponentIn hxV', ?_⟩
      simpa using isConnected_connectedComponentIn_iff.mpr hxV')
    (fun x hx ↦ by simpa using hx) hg fun a ↦ hexists _ (hgs a)
