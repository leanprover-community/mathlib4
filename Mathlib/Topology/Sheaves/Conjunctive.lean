/-
Copyright (c) 2026 Koen Bresters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Koen Bresters
-/

module

public import Mathlib.Logic.Function.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Sheaves.Sheafify

import Mathlib.Topology.ShrinkingLemma

/-!
# Conjunctivity of presheaves with respect to an open cover

We define a presheaf to be conjunctive with respect to an open cover if families of sections
on the cover satisfy not-necessairily unique gluing.

## Main definition

* `TopCat.Pressheaf.IsConjunctive`: A presheaf is conjunctive with respect to a cover if it
  satisfies not-necessarily-unique gluing forfamilies of sections on that cover.

## Main results

* `TopCat.Presheaf.toSheafify_app_top_surjective`: For a presheaf on a paracompact Hausdorff space,
  conjunctive with respect to global open covers, the comparison map to its sheafification is
  surjective on global sections.
-/

noncomputable section

open TopCat TopCat.Presheaf CategoryTheory Functor
  TopologicalSpace TopologicalSpace.Opens Opposite Limits Function


open scoped AlgebraicGeometry

universe u v x

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]


namespace TopCat

namespace Presheaf

section Definition

variable {X : TopCat.{v}} (F : Presheaf C X)

/-- A presheaf is conjunctive with respect to a cover if it satisfies not-necessarily-unique gluing
for families of sections on that cover. -/
public def IsConjunctive ⦃ι : Type v⦄ (U : ι → Opens X) : Prop :=
  ∀ (sf : ∀ i : ι, ToType (F.obj (op (U i)))),
  IsCompatible F U sf → ∃ s : ToType (F.obj (op (iSup U))), IsGluing F U sf s

end Definition

section ParacompactHausdorff

variable {X : TopCat.{v}} [HasSheafify (Opens.grothendieckTopology X) C]
variable [Limits.HasColimits C] [Limits.HasLimits C]
variable [Limits.PreservesFilteredColimits (forget C)] [ReflectsIsomorphisms (forget C)]
variable [PreservesLimits (forget C)]

variable {F : Presheaf C X}
variable [ParacompactSpace X]

private lemma exists_section_presentation_locally_finite (t : CC (F.sheafify.obj (op ⊤))) :
    ∃ pres : Sheafify.SectionPresentation t, LocallyFinite pres.V_sets := by
  rcases Sheafify.existsSectionPresentation t with ⟨pres⟩
  rcases precise_refinement pres.V_sets pres.V_sets_open pres.V_sets_cover with
    ⟨W_sets, ⟨W_sets_open, W_sets_cover, W_loc_fin, W_le⟩⟩
  let W : pres.α → Opens X := fun a => ⟨W_sets a, W_sets_open a⟩
  let s' := fun a => (pres.s a) |_ₗ W a ⟪W_le a⟫
  refine ⟨⟨pres.α, W, ?_, s', ?_⟩, W_loc_fin⟩
  · rw [← Opens.coe_eq_univ, Opens.coe_iSup]
    exact W_sets_cover
  intro a
  calc
    t |_ W a = t |_ pres.V a |_ₗ W a ⟪W_le a⟫ :=
      (restrict_restrict _ _ _).symm
    _ = (toSheafify F).app _ (pres.s a) |_ₗ W a ⟪W_le a⟫ := by congr 1; apply pres.t_restrict
    _ = (toSheafify F).app _ (s' a) := (map_restrict _ _ _).symm

variable [T2Space X]

/--
For a presheaf on a paracompact Hausdorff space, conjunctive with respect to global open covers, the
comparison map to its sheafification is surjective on global sections.

This proof follows [bredon1997] Theorem 6.2.
-/
public lemma surjective_toSheafify_app_top
    (F_conjunctive : ∀ (ι : Type v) (U : ι → Opens X), iSup U = ⊤ → IsConjunctive F U)
    (subsingleton_on_bot : Subsingleton (CC (F.obj (op ⊥)))) :
    Surjective ((toSheafify F).app (op ⊤)) := by
  classical
  intro t
  rcases exists_section_presentation_locally_finite t with ⟨pres, V_loc_fin⟩
  let α := pres.α
  let V := pres.V
  let V_sets := pres.V_sets
  let sf := pres.s
  -- apply the shrinking lemma and use it to construct the I-sets
  rcases exists_iUnion_eq_closure_subset pres.V_sets_open V_loc_fin.point_finite pres.V_sets_cover
    with ⟨W_sets, W_sets_cover, W_open, W_closure_le⟩
  let W : α → Opens X := fun a => ⟨W_sets a, W_open a⟩
  let I : X → Set α := fun x => { a | x ∈ closure (W a) }
  have I_fin : ∀ x, Finite (I x) := by
    intro x
    apply (V_loc_fin.point_finite x).subset
    intro a hx
    exact W_closure_le a hx
  -- define open neighbourhoods B x and D x
  have : ∀ x, ∃ B ⊆ ⋂ a, ⋂ (_ : x ∉ closure (W a)), (closure (W a : Set X))ᶜ, IsOpen B ∧ x ∈ B := by
    intro x
    rw [← mem_nhds_iff]
    exact V_loc_fin.subset W_closure_le |>.iInter_compl_mem_nhds (fun _ => isClosed_closure) x
  choose B B_subset B_open_nhd using this
  have : ∀ x, ∃ (D : Opens X) (D_le : ∀ a ∈ I x, D ≤ V a) (D_mem: x ∈ D),
    ∀ a (ha : a ∈ I x) b (hb : b ∈ I x),
    sf a |_ₗ D ⟪D_le a ha⟫ = sf b |_ₗ D ⟪D_le b hb⟫ := by
    intro x
    choose D D_mem D_le D_prop using germ_eq_finite F
      (fun (a_I : I x) => V a_I.val) x
      (fun a_I => a_I.prop |> W_closure_le a_I.val)
      (fun a_I => sf a_I.val)
      (fun a_I b_I => pres.s_germ_eq a_I.val b_I.val x
        (W_closure_le a_I a_I.prop) (W_closure_le b_I b_I.prop))
    refine ⟨D, ?_, ?_, ?_⟩
    · intro a ha; exact (D_le ⟨a, ha⟩).down.down
    · exact D_mem
    · intro a ha b hb; exact D_prop ⟨a, ha⟩ ⟨b, hb⟩
  choose D D_le D_mem D_restrict using this
  -- define N x as the intersection of B x and D x and prove basic properties
  let N : X → Opens X := fun x => ⟨B x, (B_open_nhd x).1⟩ ⊓ D x
  have N_mem : ∀ x, x ∈ N x := by
    intro x; exact Set.mem_inter (B_open_nhd x |>.right) (D_mem x)
  have N_le_V : ∀x, ∀a ∈ I x, N x ≤ V a := fun x a ha => inf_le_right.trans (D_le x a ha)
  have N_opens_sup : iSup N = ⊤ := by
    rw [← Opens.coe_eq_univ, Opens.coe_iSup, Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iUnion]
    use x; exact N_mem x
  -- prove the corollary of N x being a subset of B x
  have N_I_le : ∀x, ∀y ∈ N x, I y ⊆ I x := by
    intro x y hy a ha
    by_contra hx
    have := by calc
      (N x : Set X) ⊆ B x := Set.inter_subset_left
      _ ⊆ ⋂ a, ⋂ (_ : x ∉ closure (W a)), (closure (W a))ᶜ := B_subset x
      _ ⊆ ⋂ (_ : x ∉ closure (W a)), (closure (W a))ᶜ := Set.iInter_subset _ _
      _ ⊆ (closure (W a))ᶜ := Set.iInter_subset _ hx
    have : y ∈ (closure (W a))ᶜ := this hy
    contradiction
  -- prove the corollary of N x being a subset of D x
  have N_s_agree : ∀x, ∀a (ha : a ∈ I x), ∀ b (hb : b ∈ I x),
    sf a |_ₗ N x ⟪N_le_V x a ha⟫ = sf b |_ₗ N x ⟪N_le_V x b hb⟫ := by
    intro x a ha b hb
    have : N x ≤ V a := N_le_V x a ha
    have : N x ≤ V b := N_le_V x b hb
    have : D x ≤ V a := D_le x a ha
    have : D x ≤ V b := D_le x b hb
    change sf a |_ N x = sf b |_ N x
    calc
      sf a |_ N x = sf a |_ D x |_ N x := by symm; apply restrict_restrict
      _ = sf b |_ D x |_ N x := by congr 1; exact D_restrict x a ha b hb
      _ = sf b |_ N x := by apply restrict_restrict
  -- contruct a compatible family from N_opens
  have I_non_empty : ∀ x, ∃ a, a ∈ I x := by
    intro x
    rcases Set.iUnion_eq_univ_iff.mp W_sets_cover x with ⟨a, ha⟩
    use a, subset_closure ha
  choose a_chosen a_chosen_mem using fun x => I_non_empty x
  let s_on_N : (x : X) → CC (F.obj (op (N x))) := fun x =>
    sf (a_chosen x) |_ₗ N x ⟪N_le_V x (a_chosen x) (a_chosen_mem x)⟫
  have : F.IsCompatible N s_on_N := by
    intro x y
    let Nxy := N x ⊓ N y
    change s_on_N x |_ Nxy = s_on_N y |_ Nxy
    by_cases h : Nxy = ⊥
    · rw! [h]
      apply subsingleton_on_bot.elim
    simp_rw [← Opens.coe_eq_empty, ← Set.nonempty_iff_ne_empty] at h
    obtain ⟨z, hz⟩ := h
    obtain ⟨a, ha⟩ := I_non_empty z
    rw [SetLike.mem_coe, Opens.mem_inf] at hz
    have a_mem_Ix := (N_I_le x z hz.1) ha
    have a_mem_Iy := (N_I_le y z hz.2) ha
    have : N x ≤ V (a_chosen x) := N_le_V x (a_chosen x) (a_chosen_mem x)
    have : N x ≤ V a := N_le_V x a a_mem_Ix
    have : N y ≤ V a := N_le_V y a a_mem_Iy
    have : N y ≤ V (a_chosen y) := N_le_V y (a_chosen y) (a_chosen_mem y)
    calc
      s_on_N x |_ Nxy = sf (a_chosen x) |_ Nxy := by apply restrict_restrict
      _ = sf (a_chosen x) |_ N x |_ Nxy := by symm; apply restrict_restrict
      _ = sf a |_ N x |_ Nxy := by congr 1; exact N_s_agree _ _ (a_chosen_mem x) _ a_mem_Ix
      _ = sf a |_ Nxy := by apply restrict_restrict
      _ = sf a |_ N y |_ Nxy := by symm; apply restrict_restrict
      _ = sf (a_chosen y) |_ N y |_ Nxy := by
        congr 1; symm; exact N_s_agree _ _ (a_chosen_mem y) _ a_mem_Iy
      _ = sf (a_chosen y) |_ Nxy := by apply restrict_restrict
      _ = s_on_N y |_ Nxy := by symm; apply restrict_restrict
  -- apply the conjunctivity assumption on F to obtain a global section of F and claim it is an
  -- inverse image of t
  rcases (F_conjunctive X N N_opens_sup s_on_N this) with s_with_glueing
  simp only [IsGluing] at s_with_glueing
  rw! (castMode := all) [N_opens_sup] at s_with_glueing
  obtain ⟨s, s_glueing⟩ := s_with_glueing
  use s
  --  prove it is an inverse image of t
  have := Sheaf.eq_of_locally_eq (⟨sheafify F, sheafifyIsSheaf F⟩) N
  rw! (castMode := all) [N_opens_sup] at this
  apply this (((toSheafify F).app (op ⊤)) s) t
  intro x
  change (toSheafify F).app (op ⊤) s |_ N x = t |_ N x
  have : N x ≤ V (a_chosen x) := N_le_V x (a_chosen x) (a_chosen_mem x)
  calc
    _ = ((toSheafify F).app (op (N x))) (s |_ N x) := (map_restrict _ _ _).symm
    _ = ((toSheafify F).app (op (N x))) (s_on_N x) := by congr 1; apply s_glueing x
    _ = ((toSheafify F).app (op (N x))) (sf (a_chosen x) |_ N x) := by rfl
    _ = ((toSheafify F).app (op (V (a_chosen x)))) (sf (a_chosen x)) |_ N x := map_restrict _ _ _
    _ = t |_V (a_chosen x) |_ N x := by congr 1; symm; exact pres.t_restrict (a_chosen x)
    _ = t |_ N x := restrict_restrict _ _ _

end ParacompactHausdorff

end Presheaf

end TopCat
