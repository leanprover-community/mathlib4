/-
Copyright (c) 2025 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Michael Rothgang
-/
module

public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.SecToFun

/-!
# Supporting lemmas for CovariantDerivative.Basic trivialization stuff

TODO: PR all this to appropriate places.

-/

@[expose] public noncomputable section

/-- Term elaborator hunting down defeq abuse. -/
macro "with_reducible%" x:term : term => `(by with_reducible exact $x)

open Topology

open scoped Bundle Manifold ContDiff

section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

@[simp]
lemma tangentSpaceCast_symm_apply (x y : M) (u : TangentSpace% y) :
    (tangentSpaceCast I x y).symm u = tangentSpaceCast I y x u := rfl

@[simp]
lemma tangentSpaceCast_self (x : M) :
    tangentSpaceCast I x x = .refl _ _ := rfl

open NormedSpace in
@[simp]
lemma fromTangentSpace_symm_fromTangentSpace
    (e e' : E) (u : TangentSpace 𝓘(𝕜, E) e') : with_reducible%
    (fromTangentSpace (𝕜 := 𝕜) e).symm ((fromTangentSpace (𝕜 := 𝕜) e') u) = tangentSpaceCast
    𝓘(𝕜, E) e' e u :=
  rfl

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

def equivTangentSpaceProd (p : M × M') -- #47639
    : TangentSpace% p ≃L[𝕜] TangentSpace% p.1 × TangentSpace% p.2 :=
  ContinuousLinearEquiv.refl ..

-- TODO: redefine `equivTangentBundleProd` using the above declaration. See #47639

theorem mfderiv_snd' {x : M × M'} : -- #47639
    mfderiv% (@Prod.snd M M') x =
      (.snd 𝕜 (TangentSpace% x.1) (TangentSpace% x.2)) ∘L equivTangentSpaceProd I I' x :=
  (hasMFDerivAt_snd x).mfderiv

-- TODO: fix `mfderiv_prodMk` as in the following statement. See #47639
section
variable
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] (I'' : ModelWithCorners 𝕜 E'' H'')
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

variable {I I' I''}
lemma mfderiv_prodMk' {x : M} {f : M → M'} {g : M → M''} -- #47639
    (hf : MDiffAt f x) (hg : MDiffAt g x) :
    (mfderiv% fun x ↦ (f x, g x)) x
    = (equivTangentSpaceProd I' I'' (f x, g x)).symm ∘L (mfderiv% f x).prod (mfderiv% g x) :=
  mfderiv_prodMk hf hg
end

lemma mfderiv_of_eq (f : M → M') {x y : M} (h : x = y) :
    mfderiv% f y ∘L (tangentSpaceCast I x y).toContinuousLinearMap =
    (tangentSpaceCast I' (f x) (f y)).toContinuousLinearMap ∘L mfderiv% f x := by
  subst h
  rfl

@[simp]
lemma tangentSpaceCast_comp_symm (x y : M) : (tangentSpaceCast I x y).trans (tangentSpaceCast I y x)
= .refl _ (TangentSpace% x) := rfl
end

namespace Bundle.Trivialization

section to_trivialization
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  -- `F` model fiber
  (n : WithTop ℕ∞)
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]

variable (e : Trivialization F (π F V)) [MemTrivializationAtlas e]

lemma mdifferentiableAt'
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {x : M} (hx : x ∈ e.baseSet) (v : V x) :
    MDiffAt e v :=
  e.mdifferentiableAt (IB := I) (e.coe_mem_source.mpr hx)

open NormedSpace

variable (I)

def tangentSpaceEquiv (v : TotalSpace F V)
    : TangentSpace (I.prod 𝓘(𝕜, F)) (e v) ≃L[𝕜] TangentSpace I v.proj × F :=
  (equivTangentSpaceProd I 𝓘(𝕜, F) (e v)
     |>.trans <|
   (tangentSpaceCast I (e v).1 v.proj
     |>.prodCongr <|
    fromTangentSpace (e v).2)
  )

/-- The derivative of the trivialization `e` at `v`, seen as a continuous linear
map into $T_{π(v)}M × F$ rather than $T_{e(v)}(M × F)$, by post-composing by the suitable
continuous linear equivalence.
Note: this takes a junk value if `v` is not in the source of `e` since the
`tangentSpaceCast` is meaningless in this case (see `Bundle.Trivialization.coe_fst`).
-/
def deriv (v : TotalSpace F V) : TangentSpace% v →L[𝕜] TangentSpace% v.proj × F :=
  (e.tangentSpaceEquiv I v).toContinuousLinearMap ∘L (mfderiv% e v)


/-- Casting the tangent space at `e (e.symm v)` into the one at `v`.
This has a junk value if `v` is not in `e.source`. -/
def invFunCast (v : TotalSpace F V)
    : TangentSpace% (e.toOpenPartialHomeomorph.symm (e v)) ≃L[𝕜] TangentSpace% v :=
  tangentSpaceCast (I.prod 𝓘(𝕜, F)) (e.toOpenPartialHomeomorph.symm (e v)) v

omit [(x : M) → AddCommGroup (V x)]
     [(x : M) → TopologicalSpace (V x)] [FiberBundle F V] [MemTrivializationAtlas e] in
lemma symm_comp_self {v} (hv : v ∈ e.source) :
      e.toOpenPartialHomeomorph.symm ∘ e =ᶠ[𝓝 v] id := by
    have : ∀ᶠ v' in 𝓝 v, v' ∈ e.source :=
      e.open_source.eventually_mem hv
    apply this.mono fun v' hv' ↦ ?_
    simp only [Function.comp_apply, hv', symm_apply_apply, id_eq]

@[simp]
lemma mfderiv_symm_comp_self
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v} (hv : v ∈ e.source) :
    e.invFunCast I v ∘L mfderiv% e.toOpenPartialHomeomorph.symm (e v) ∘L mfderiv% e v
    = .id _ (TangentSpace% v) := by
  have hv'' : e v ∈ e.target := e.map_source hv -- FIXME: inlining this give a different type to D₁
  have D₁ := e.mdifferentiableAt_symm I hv''
  have D₂ : MDiffAt e v := e.mdifferentiableAt _ hv
  simp [← mfderiv_comp v D₁ D₂, (e.symm_comp_self hv).mfderiv_eq]
  rfl

omit [(x : M) → AddCommGroup (V x)]
     [(x : M) → TopologicalSpace (V x)] [FiberBundle F V] [MemTrivializationAtlas e] in
lemma self_comp_symm {v} (hv : v ∈ e.source) :
      e ∘ e.toOpenPartialHomeomorph.symm =ᶠ[𝓝 (e v)] id := by
    have : ∀ᶠ y in 𝓝 (e v), y ∈ e.target :=
      e.open_target.eventually_mem (e.map_source hv)
    apply this.mono fun v' hv' ↦ ?_
    simp [hv']

@[simp]
lemma mfderiv_invFunCast
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source) :
    mfderiv% e v ∘L (e.invFunCast I v).toContinuousLinearMap ∘L
    mfderiv% e.toOpenPartialHomeomorph.symm (e v) = .id _ (TangentSpace% (e v))  := by
  unfold invFunCast
  have D₁ := e.mdifferentiableAt_symm I (e.map_source hv)
  have D₂ := e.mdifferentiableAt I hv
  rw [← e.symm_apply_apply hv] at D₂
  rw [← ContinuousLinearMap.comp_assoc,
      mfderiv_of_eq (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) e (e.symm_apply_apply hv),
      ContinuousLinearMap.comp_assoc, ← mfderiv_comp (e v) D₂ D₁, (e.self_comp_symm hv).mfderiv_eq]
  simp

/-- The derivative of the inverse of the trivialization `e` at `v`, seen as a continuous linear
map from $T_{π(v)}M × F$ rather than $T_{e(v)}(M × F)$, by composing by the suitable
continuous linear equivalences.
Note: this takes a junk value if `v` is not in the source of `e` since the
`tangentSpaceCast` is meaningless in this case (see `Bundle.Trivialization.coe_fst`).
-/
def derivInv (v : TotalSpace F V) :
    TangentSpace% v.proj × F →L[𝕜] TangentSpace% v :=
  (e.invFunCast I v).toContinuousLinearMap
  ∘L
  (mfderiv% e.toOpenPartialHomeomorph.symm (e v))
  ∘L
  (e.tangentSpaceEquiv I v).symm.toContinuousLinearMap

variable {I}

omit [(x : M) → Module 𝕜 (V x)] [(x : M) → AddCommGroup (V x)] [MemTrivializationAtlas e] in
lemma derivInv_congr {v v' : TotalSpace F V} (h : v' = v) :
    e.derivInv I v'
    = (tangentSpaceCast (I.prod 𝓘(𝕜, F)) v v').toContinuousLinearMap ∘L (e.derivInv I v)
      ∘L (tangentSpaceCast I v'.proj v.proj).toContinuousLinearMap.prodMap (.id 𝕜 F) := by
  subst h
  rfl

@[simp]
lemma derivInv_deriv
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source) :
    (e.derivInv I v) ∘L (e.deriv I v) = .id 𝕜 _ := by
  simp [deriv, derivInv, ← e.mfderiv_symm_comp_self I hv]
  rfl

@[simp]
lemma derivInv_deriv_apply
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source)
    (u : TangentSpace% v) :
    (e.derivInv I v (e.deriv I v u)) = u :=
  show ((e.derivInv I v) ∘L (e.deriv I v)) u = u by simp [hv]

@[simp]
lemma mfderiv_proj_fst_deriv
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source)
    (u : TangentSpace% v) :
    mfderiv (I.prod 𝓘(𝕜, F)) I TotalSpace.proj v u = (e.deriv I v u).1 := by
  rw [(e.fst_comp_eventuallyEq ((mem_source e).mp hv)).symm.mfderiv_eq,
    mfderiv_comp v mdifferentiableAt_fst (e.mdifferentiableAt I hv)]
  simp
  rfl

@[simp]
lemma mfderiv_proj_derivInv_apply
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source)
    (u : TangentSpace% v.proj) (f : F) :
    mfderiv (I.prod 𝓘(𝕜, F)) I TotalSpace.proj v (e.derivInv I v (u, f)) = u := by
  have D₁ := e.mdifferentiableAt_symm I (e.map_source hv)
  have diff : MDiffAt (TotalSpace.proj : TotalSpace F V → M) v :=
    mdifferentiableAt_proj _
  have eq : e.toOpenPartialHomeomorph.symm (e v) = v := by simp [hv]
  rw [← eq] at diff
  have := mfderiv_comp (e v) diff D₁
  have C : (TotalSpace.proj ∘ e.toOpenPartialHomeomorph.symm) =ᶠ[𝓝 (e v)] Prod.fst := by
    have := e.baseSet_prod_univ_mem_nhds ((mem_source e).1 hv)
    filter_upwards [e.baseSet_prod_univ_mem_nhds ((mem_source e).1 hv)] with ⟨x, f⟩ ⟨hx, hf⟩
    simp [hx]
  rw [C.mfderiv_eq, eq] at this
  have := congr($this (u, f)).symm
  simpa

@[simp]
lemma deriv_derivInv
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source) :
    (e.deriv I v) ∘L (e.derivInv I v) = .id 𝕜 ((TangentSpace% v.proj × F)) := by
  unfold deriv derivInv
  rw [ContinuousLinearMap.comp_assoc]
  conv =>
    enter [1, 2]
    simp only [← ContinuousLinearMap.comp_assoc, e.mfderiv_invFunCast I hv]
  simp

@[simp]
lemma deriv_derivInv_apply
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source)
    (u : TangentSpace% v.proj × F) :
    e.deriv I v (e.derivInv I v u) = u :=
  show ((e.deriv I v) ∘L (e.derivInv I v)) u = u by simp [hv]

lemma bijective_deriv
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {v : TotalSpace F V} (hv : v ∈ e.source) :
    Function.Bijective (e.deriv I v) := by
  refine Function.bijective_iff_has_inverse.mpr ?_
  use e.derivInv I v
  constructor
  all_goals { intro u; simp [hv] }

variable
    {s : M → F} {x : M} (hs : MDiffAt s x)
    (hx : x ∈ e.baseSet)

lemma mfderiv_total_funToSec
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {s : M → F} {x : M} (hs : MDiffAt s x)
    (hx : x ∈ e.baseSet) :
    mfderiv% (T% (e.funToSec s)) x =
      e.derivInv I (e.funToSec s x) ∘L .prod (.id 𝕜 <| TangentSpace% x) (d% s x) := by
  set v := TotalSpace.mk' F x (e.funToSec s x)
  ext u
  suffices (mfderiv% (T% (e.funToSec s)) x) u =
    tangentSpaceCast (I.prod 𝓘(𝕜, F)) (e.toOpenPartialHomeomorph.symm (e v)) v
    (mfderiv% e.toOpenPartialHomeomorph.symm (e v)
      <| equivTangentSpaceProd I 𝓘(𝕜, F) (e v) |>.symm
           ((tangentSpaceCast I x (e v).1) u,
           tangentSpaceCast 𝓘(𝕜, F) (s x) (e v).2 <| mfderiv% s x u)) by
    simpa [derivInv, invFunCast, tangentSpaceEquiv]
  have D₁ : MDiffAt (fun x ↦ (x, s x)) x := mdifferentiableAt_id.prodMk hs
  have D₂ : MDiffAt (e.toOpenPartialHomeomorph.symm) (x, s x) :=
    mdifferentiableAt_symm I e <| (mk_mem_target e).mpr hx
  rw [(e.totalSpace_mk_funToSec hx s).mfderiv_eq, mfderiv_comp x D₂ D₁]
  simp [dsimp% mfderiv_prodMk' mdifferentiableAt_id hs]
  congr 3 <;> simp [v, hx]

lemma mvfderiv_secToFun
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {σ : (x : M) → V x} {x : M} (hσ : MDiffAt (T% σ) x) (hx : x ∈ e.baseSet) :
    d% (e.secToFun σ) x =
      .snd 𝕜 (TangentSpace% x) F ∘L (e.deriv I (σ x)) ∘L (mfderiv% T%σ x) := by
  ext u
  suffices mfderiv% (Prod.snd ∘ e ∘ T% σ) x u
    = (equivTangentSpaceProd I 𝓘(𝕜, F) (e ⟨x, σ x⟩)
                                       (mfderiv% e ⟨x, σ x⟩ (mfderiv% (T% σ) x u))).2 by
    simpa [e.secToFun_eq_comp, mvfderiv, deriv, tangentSpaceEquiv]
  rw [mfderiv_comp x
        mdifferentiableAt_snd ((e.mdifferentiableAt I <| (coe_mem_source e).mpr hx).comp x hσ),
      mfderiv_comp x (e.mdifferentiableAt I <| (coe_mem_source e).mpr hx) hσ,
      mfderiv_snd'] -- that last lemma won’t be needed if #47639 gets merged
  simp

omit [(x : M) → Module 𝕜 (V x)] [(x : M) → AddCommGroup (V x)] in
@[simp]
lemma mfderiv_proj_comp_section
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt T%σ x) :
    (mfderiv (I.prod 𝓘(𝕜, F)) I TotalSpace.proj ⟨x, σ x⟩) ∘L (mfderiv% (T% σ) x) = .id 𝕜
    (TangentSpace% x) := by
  rw [← mfderiv_comp x (mdifferentiableAt_proj V) hσ, show TotalSpace.proj ∘ (T% σ) = id from rfl,
      mfderiv_id]

omit [(x : M) → Module 𝕜 (V x)] [(x : M) → AddCommGroup (V x)] in
@[simp]
lemma mfderiv_proj_comp_section_apply
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt T%σ x) (u : TangentSpace% x) :
    mfderiv (I.prod 𝓘(𝕜, F)) I TotalSpace.proj ⟨x, σ x⟩ (mfderiv% (T% σ) x u) = u :=
  congr($(mfderiv_proj_comp_section hσ) u)

lemma deriv_comp_mfderiv_section
    [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt T%σ x)
    (u : TangentSpace% x) (hx : x ∈ e.baseSet) :
    e.deriv I (σ x) ((mfderiv% T%σ x) u) = (u, d% (e.secToFun σ) x u) := by
  suffices deriv I e ⟨x, σ x⟩ (mfderiv% (T% σ) x u)
           = (u, (deriv I e ⟨x, σ x⟩ (mfderiv% (T% σ) x u)).2) by
    simpa [e.mvfderiv_secToFun hσ hx]
  ext
  · rw [← mfderiv_proj_fst_deriv _ ((coe_mem_source e).mpr hx),
        mfderiv_proj_comp_section_apply hσ u]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

@[simp]
theorem _root_.Bundle.Trivial.mdifferentiableAt_iff (σ : (x : E) → Trivial E E' x) (e : E) :
    MDiffAt (T% σ) e ↔ DifferentiableAt 𝕜 σ e := by
  simp [mdifferentiableAt_totalSpace, mdifferentiableAt_iff_differentiableAt]

-- unused but we need all combinations at some point.
@[simp]
theorem _root_.Bundle.Trivial.contMDiffOn_iff
    {σ : (x : E) → Trivial E E' x} {s : Set E} :
    ContMDiffOn 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, E')) n (T% σ) s ↔ ContDiffOn 𝕜 n σ s := by
  sorry

end to_trivialization
end Bundle.Trivialization

section
@[simp]
lemma Bundle.TotalSpace.proj_mk' {B : Type*} {F : Type*} {E : B → Type*} (b : B) (e : E b) :
    proj (TotalSpace.mk' F b e) = b := rfl
end
