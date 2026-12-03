/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Topology.Sheaves.LocalPredicate

import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Sheafification of presheaves on topological spaces

This file introduces short-hands for sheafification of sheaves on topological spaces, and proves
properties specific to this case.
-/

@[expose] public section

assert_not_exists CommRingCat


universe v u

noncomputable section

open TopCat Opposite TopologicalSpace CategoryTheory

variable {X : TopCat.{v}}

namespace TopCat.Presheaf

section

variable {C : Type u} [Category.{v} C] [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- The sheafification of a presheaf on a topological space as a presheaf. -/
def sheafify (F : Presheaf C X) : Presheaf C X :=
  (CategoryTheory.sheafify (Opens.grothendieckTopology X) F)

lemma sheafifyIsSheaf (F : Presheaf C X) : IsSheaf (sheafify F) :=
  CategoryTheory.Presheaf.sheafify_isSheaf _ F

/-- The comparison morphism from a presheaf to its sheafification. -/
def toSheafify (F : Presheaf C X) : F ⟶ F.sheafify :=
  (CategoryTheory.toSheafify (Opens.grothendieckTopology X) F)

end

section ToDeprecate

variable (F : Presheaf (Type v) X)

namespace Sheafify

/--
The prelocal predicate on functions into the stalks, asserting that the function is equal to a germ.
-/
@[deprecated "Intermediate to deprecated definition of `sheafify`." (since := "2026-12-03")]
def isGerm : PrelocalPredicate fun x => F.stalk x where
  pred {U} f := ∃ g : F.obj (op U), ∀ x : U, f x = F.germ U x.1 x.2 g
  res := fun i _ ⟨g, p⟩ => ⟨F.map i.op g, fun x ↦ (p (i x)).trans (F.germ_res_apply i x x.2 g).symm⟩

/-- The local predicate on functions into the stalks,
asserting that the function is locally equal to a germ.
-/
@[deprecated "Intermediate to deprecated definition of `sheafify`." (since := "2026-12-03")]
def isLocallyGerm : LocalPredicate fun x => F.stalk x :=
  (isGerm F).sheafify

end Sheafify

/-- The sheafification of a `Type`-valued presheaf, defined as the functions into the stalks which
are locally equal to germs.
-/
@[deprecated "Use `sheafify` instead, which is derived from the general site-theoretic definition."
(since := "2026-12-03")]
def sheafify' : Sheaf (Type v) X :=
  subsheafToTypes (Sheafify.isLocallyGerm F)

/-- The morphism from a presheaf to its sheafification,
sending each section to its germs.
(This forms the unit of the adjunction.)
-/
@[deprecated "Use `toSheafify` instead, which is derived from the general site-theoretic
definition." (since := "2026-12-03")]
def toSheafify' : F ⟶ F.sheafify'.1 where
  app U := ↾fun f ↦ ⟨fun x => F.germ _ x x.2 f, PrelocalPredicate.sheafifyOf
    ⟨f, fun x => rfl⟩⟩
  naturality U U' f := by
    ext x
    apply Subtype.ext -- Porting note (https://github.com/leanprover-community/mathlib4/issues/11041): Added `apply`
    ext ⟨u, m⟩
    exact germ_res_apply F f.unop u m x

/-- The natural morphism from the stalk of the sheafification to the original stalk.
In `sheafifyStalkIso` we show this is an isomorphism.
-/
@[deprecated "Use `(stalkFunctor C p₀).map (toSheafify 𝓕)` instead." (since := "2026-12-03")]
def stalkToFiber (x : X) : F.sheafify'.presheaf.stalk x ⟶ F.stalk x :=
  TopCat.stalkToFiber (Sheafify.isLocallyGerm F) x

@[deprecated "This theorem is deprecated in favour of `stalkFunctor_map_unit_toSheafify_isIso`."
(since := "2026-12-03")]
theorem stalkToFiber_surjective (x : X) : Function.Surjective (F.stalkToFiber x) := by
  apply TopCat.stalkToFiber_surjective
  intro t
  obtain ⟨U, m, s, rfl⟩ := F.exists_germ_eq t
  use ⟨U, m⟩
  fconstructor
  · exact fun y => F.germ _ _ y.2 s
  · exact ⟨PrelocalPredicate.sheafifyOf ⟨s, fun _ => rfl⟩, rfl⟩

@[deprecated "This theorem is deprecated in favour of `stalkFunctor_map_unit_toSheafify_isIso`."
(since := "2026-12-03")]
theorem stalkToFiber_injective (x : X) : Function.Injective (F.stalkToFiber x) := by
  apply TopCat.stalkToFiber_injective
  intro U V fU hU fV hV e
  rcases hU ⟨x, U.2⟩ with ⟨U', mU, iU, gU, wU⟩
  rcases hV ⟨x, V.2⟩ with ⟨V', mV, iV, gV, wV⟩
  have wUx := wU ⟨x, mU⟩
  dsimp at wUx; rw [wUx] at e; clear wUx
  have wVx := wV ⟨x, mV⟩
  dsimp at wVx; rw [wVx] at e; clear wVx
  rcases F.germ_eq x mU mV gU gV e with ⟨W, mW, iU', iV', (e' : F.map iU'.op gU = F.map iV'.op gV)⟩
  use ⟨W ⊓ (U' ⊓ V'), ⟨mW, mU, mV⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · change W ⊓ (U' ⊓ V') ⟶ U.val
    exact Opens.infLERight _ _ ≫ Opens.infLELeft _ _ ≫ iU
  · change W ⊓ (U' ⊓ V') ⟶ V.val
    exact Opens.infLERight _ _ ≫ Opens.infLERight _ _ ≫ iV
  · intro w
    specialize wU ⟨w.1, w.2.2.1⟩
    specialize wV ⟨w.1, w.2.2.2⟩
    refine wU.trans <| .trans ?_ wV.symm
    rw [← F.germ_res iU' w w.2.1, ← F.germ_res iV' w w.2.1,
      CategoryTheory.types_comp_apply, CategoryTheory.types_comp_apply, e']

/-- The isomorphism between a stalk of the sheafification and the original stalk.
-/
@[deprecated "This theorem is deprecated in favour of `stalkFunctor_map_unit_toSheafify_isIso`."
(since := "2026-12-03")]
def sheafifyStalkIso (x : X) : F.sheafify'.presheaf.stalk x ≅ F.stalk x :=
  (Equiv.ofBijective _ ⟨stalkToFiber_injective _ _, stalkToFiber_surjective _ _⟩).toIso

end ToDeprecate

section StalkFunctorIso

variable (p₀ : X) (C : Type u) [Category.{v} C] [Limits.HasColimits C]
  [Limits.HasTerminal C] (𝓕 : Presheaf C X) [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- Given a presheaf `𝓕`, the induced map on stalks of `CategoryTheory.toSheafify`, `𝓕ₓ ⟶ 𝓕⁺ₓ`,
is an isomorphism -/
theorem stalkFunctor_map_unit_toSheafify_isIso :
    IsIso ((stalkFunctor C p₀).map (toSheafify 𝓕)) := by
  classical
  exact Adjunction.isIso_map_unit_of_isLeftAdjoint_comp (sheafificationAdjunction _ C)
    (skyscraperSheafForgetAdjunction p₀)

end StalkFunctorIso

section

variable {C : Type u} [Category.{v} C] [Limits.HasColimits C] [Limits.HasTerminal C]
  [HasWeakSheafify (Opens.grothendieckTopology X) C]
  {FC : C → C → Type*} {CC : C → Type v} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC]

theorem germ_eq_of_sheafify_eq {F : Presheaf C X} {U : Opens X} (x : X) (x_mem : x ∈ U)
    {s t : CC (F.obj (op U))} (h : F.toSheafify.app (op U) s = F.toSheafify.app (op U) t) :
    germ F U x x_mem s = germ F U x x_mem t := by
  have : IsIso ((stalkFunctor C x).map F.toSheafify) := stalkFunctor_map_unit_toSheafify_isIso x C F
  apply (ConcreteCategory.bijective_of_isIso ((stalkFunctor C x).map F.toSheafify)).left
  simp only [stalkFunctor_map_germ_apply]
  congr 1
end

section

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]

variable [HasSheafify (Opens.grothendieckTopology X) C]

open scoped AlgebraicGeometry

namespace Sheafify

/-- A presentation of a section of a sheafification using a family of sections of the original
presheaf. -/
structure SectionPresentation {F : Presheaf C X} {U : Opens X}
  (t : CC ((sheafify F).obj (op U))) where
  /-- Index type for the open cover. -/
  α : Type v
  /-- The open cover. -/
  V : α → Set X
  /-- Each set in the open cover is open. -/
  V_open : ∀ a, IsOpen (V a)
  /-- The open cover covers U. -/
  V_cover : ⋃ a, V a = U.carrier
  /-- A section on each open of the open cover -/
  s : (a : α) → CC (F.obj (op ⟨V a, V_open a⟩))
  /-- The image of each s a in the sheafification is the restriction of t. -/
  t_restrict : ∀ a, t |_ₗ ⟨V a, V_open a⟩ ⟪by
    change V a ≤ U.carrier
    rw[← V_cover]
    intro a
    apply Set.subset_iUnion
    ⟫ = (toSheafify F).app _ (s a)

lemma SectionPresentation.V_le {F : Presheaf C X} {U : Opens X} {t : CC ((sheafify F).obj (op U))}
    (pres : SectionPresentation t) : ∀ a, pres.V a ≤ U := by
  rw [Opens.coe_mk, ← pres.V_cover]
  exact fun a => Set.subset_iUnion _ _

/-- The open cover as a family of `Opens`. -/
def SectionPresentation.V_opens {F : Presheaf C X} {U : Opens X} {t : CC ((sheafify F).obj (op U))}
    (pres : SectionPresentation t) : pres.α → Opens X :=
  fun a => ⟨pres.V a, pres.V_open a⟩

variable [Limits.HasColimits C] [Limits.HasLimits C]

lemma SectionPresentation.s_germ_eq {F : Presheaf C X} {U : Opens X}
    {t : CC ((sheafify F).obj (op U))} (pres : SectionPresentation t) (a b : pres.α)
    (x : X) (x_mem_Va : x ∈ pres.V a) (x_mem_Vb : x ∈ pres.V b) :
    F.germ (pres.V_opens a) x x_mem_Va (pres.s a) = F.germ (pres.V_opens b) x x_mem_Vb (pres.s b)
    := by
  let Vab := pres.V_opens a ⊓ pres.V_opens b
  have x_mem_Vab : x ∈ Vab := Opens.mem_inf.mpr ⟨x_mem_Va, x_mem_Vb⟩
  have : Vab ≤ U := inf_le_left.trans (pres.V_le a)
  have : pres.V_opens a ≤ U := pres.V_le a
  have : pres.V_opens b ≤ U := pres.V_le b
  have : ((toSheafify F).app (op Vab)) (pres.s a |_ Vab)
    = ((toSheafify F).app (op Vab)) (pres.s b |_ Vab) := by
      calc
        _ = ((toSheafify F).app (op (pres.V_opens a))) (pres.s a) |_ Vab := by apply map_restrict
        _ = t |_ pres.V_opens a |_ Vab := by congr 1; symm; apply pres.t_restrict
        _ = t |_ pres.V_opens b |_ Vab := by simp only [restrict_restrict]
        _ = ((toSheafify F).app (op (pres.V_opens b))) (pres.s b) |_ Vab := by
          congr 1; apply pres.t_restrict
        _ = ((toSheafify F).app (op Vab)) (pres.s b |_ Vab) := by symm; apply map_restrict
  have : F.germ Vab x x_mem_Vab (pres.s a |_ Vab) = F.germ Vab x x_mem_Vab (pres.s b |_ Vab)
    := germ_eq_of_sheafify_eq x x_mem_Vab this
  simp only [restrict, germ_res_apply] at this
  assumption

variable [(forget C).ReflectsIsomorphisms]
  [Limits.PreservesFilteredColimits (forget C)] [Limits.PreservesLimits (forget C)]

instance existsSectionPresentation {F : Presheaf C X} {U : Opens X}
    (t : CC ((sheafify F).obj (op U))) : Nonempty (Sheafify.SectionPresentation t) := by
  have : ∀ (V t'), ∀ x ∈ V, ∃ (W : _) (_ : W ≤ V),
         (∃ s, (toSheafify F).app _ s = t' |_ W) ∧ x ∈ W := by
    rw [← isLocallySurjective_iff, IsLocallySurjective]
    apply Presheaf.isLocallySurjective_toSheafify' (Opens.grothendieckTopology X) F
  choose W W_le hW using this U t
  have x_mem := fun x hx ↦ (hW x hx).2
  choose s hs using fun x hx ↦ (hW x hx).1
  refine ⟨?α, ?V, ?V_open, ?V_cover, ?s, ?t_restrict⟩
  · exact U.carrier.Elem
  · exact fun ⟨x, hx⟩ => W x hx
  · intro a; apply Opens.isOpen
  · ext x
    rw [Set.mem_iUnion]
    simp only [Opens.carrier_eq_coe, SetLike.coe_sort_coe, SetLike.mem_coe, Subtype.exists]
    constructor
    · rintro ⟨y, ⟨y_mem, hx⟩⟩
      exact (W_le y _) hx
    · intro hx
      exact ⟨x, ⟨hx, x_mem x hx⟩⟩
  · exact fun ⟨x, hx⟩ => s x hx
  · exact fun ⟨x, hx⟩ => (hs x hx).symm

end Sheafify

end

end TopCat.Presheaf
