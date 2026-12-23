/-
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yaël Dillies
-/
module

public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Sets.Opens

/-!
# Closed sets

We define a few types of closed sets in a topological space.

## Main Definitions

For a topological space `X`,

* `TopologicalSpace.Closeds X`: The type of closed sets.
* `TopologicalSpace.Clopens X`: The type of clopen sets.
-/

@[expose] public section

open Order OrderDual Set Topology

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace TopologicalSpace

/-! ### Closed sets -/

/-- The type of closed subsets of a topological space. -/
structure Closeds (X : Type*) [TopologicalSpace X] where
  /-- the carrier set, i.e. the points in this set -/
  carrier : Set X
  isClosed' : IsClosed carrier

namespace Closeds

instance : SetLike (Closeds X) X where
  coe := Closeds.carrier
  coe_injective s t h := by cases s; cases t; congr

instance : PartialOrder (Closeds X) := fast_instance% .ofSetLike (Closeds X)

instance : CanLift (Set X) (Closeds X) (↑) IsClosed where
  prf s hs := ⟨⟨s, hs⟩, rfl⟩

theorem isClosed (s : Closeds X) : IsClosed (s : Set X) :=
  s.isClosed'

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : Closeds X) : Set X := s

initialize_simps_projections Closeds (carrier → coe, as_prefix coe)

@[simp]
lemma carrier_eq_coe (s : Closeds X) : s.carrier = (s : Set X) := rfl

@[ext]
protected theorem ext {s t : Closeds X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Set X) (h) : (mk s h : Set X) = s :=
  rfl

@[simp]
lemma mem_mk {s : Set X} {hs : IsClosed s} {x : X} : x ∈ (⟨s, hs⟩ : Closeds X) ↔ x ∈ s :=
  .rfl

/-- The closure of a set, as an element of `TopologicalSpace.Closeds`. -/
@[simps]
protected def closure (s : Set X) : Closeds X :=
  ⟨closure s, isClosed_closure⟩

@[simp]
theorem mem_closure {s : Set X} {x : X} : x ∈ Closeds.closure s ↔ x ∈ closure s := .rfl

theorem gc : GaloisConnection Closeds.closure ((↑) : Closeds X → Set X) := fun _ U =>
  ⟨subset_closure.trans, fun h => closure_minimal h U.isClosed⟩

@[simp]
lemma closure_le {s : Set X} {t : Closeds X} : .closure s ≤ t ↔ s ⊆ t :=
  t.isClosed.closure_subset_iff

/-- The Galois insertion between sets and closeds. -/
def gi : GaloisInsertion (@Closeds.closure X _) (↑) where
  choice s hs := ⟨s, closure_eq_iff_isClosed.1 <| hs.antisymm subset_closure⟩
  gc := gc
  le_l_u _ := subset_closure
  choice_eq _s hs := SetLike.coe_injective <| subset_closure.antisymm hs

instance instCompleteLattice : CompleteLattice (Closeds X) :=
  fast_instance% CompleteLattice.copy
    (GaloisInsertion.liftCompleteLattice gi)
    -- le
    _ rfl
    -- top
    ⟨univ, isClosed_univ⟩ rfl
    -- bot
    ⟨∅, isClosed_empty⟩ (SetLike.coe_injective closure_empty.symm)
    -- sup
    (fun s t => ⟨s ∪ t, s.isClosed'.union t.isClosed'⟩)
    (funext fun s => funext fun t =>
      SetLike.coe_injective (s.isClosed'.union t.isClosed').closure_eq.symm)
    -- inf
    (fun s t => ⟨s ∩ t, s.isClosed'.inter t.isClosed'⟩) rfl
    -- sSup
    _ rfl
    -- sInf
    (fun S => ⟨⋂ s ∈ S, ↑s, isClosed_biInter fun s _ => s.isClosed'⟩)
    (funext fun _ => SetLike.coe_injective sInf_image.symm)

/-- The type of closed sets is inhabited, with default element the empty set. -/
instance : Inhabited (Closeds X) :=
  ⟨⊥⟩

@[simp, norm_cast]
theorem coe_sup (s t : Closeds X) : (↑(s ⊔ t) : Set X) = ↑s ∪ ↑t := by
  rfl

instance : IsMemSup (Closeds X) X where

@[simp, norm_cast]
theorem coe_inf (s t : Closeds X) : (↑(s ⊓ t) : Set X) = ↑s ∩ ↑t :=
  rfl

instance : IsMemInf (Closeds X) X where

@[simp, norm_cast]
theorem coe_top : (↑(⊤ : Closeds X) : Set X) = univ :=
  rfl

@[simp, norm_cast]
theorem coe_eq_univ {s : Closeds X} : (s : Set X) = univ ↔ s = ⊤ :=
  SetLike.coe_injective.eq_iff' rfl

@[simp, norm_cast]
theorem coe_bot : (↑(⊥ : Closeds X) : Set X) = ∅ :=
  rfl

@[simp, norm_cast]
theorem coe_eq_empty {s : Closeds X} : (s : Set X) = ∅ ↔ s = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

theorem coe_nonempty {s : Closeds X} : (s : Set X).Nonempty ↔ s ≠ ⊥ := by
  simp [← ne_empty_iff_nonempty]

@[simp, norm_cast]
theorem coe_sInf {S : Set (Closeds X)} : (↑(sInf S) : Set X) = ⋂ i ∈ S, ↑i :=
  rfl

@[simp]
lemma coe_sSup {S : Set (Closeds X)} : ((sSup S : Closeds X) : Set X) =
    closure (⋃₀ ((↑) '' S)) := by rfl

@[simp, norm_cast]
theorem coe_finset_sup (f : ι → Closeds X) (s : Finset ι) :
    (↑(s.sup f) : Set X) = s.sup ((↑) ∘ f) :=
  map_finset_sup (⟨⟨(↑), coe_sup⟩, coe_bot⟩ : SupBotHom (Closeds X) (Set X)) _ _

@[simp, norm_cast]
theorem coe_finset_inf (f : ι → Closeds X) (s : Finset ι) :
    (↑(s.inf f) : Set X) = s.inf ((↑) ∘ f) :=
  map_finset_inf (⟨⟨(↑), coe_inf⟩, coe_top⟩ : InfTopHom (Closeds X) (Set X)) _ _

@[simp]
theorem mem_sInf {S : Set (Closeds X)} {x : X} : x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s := mem_iInter₂

@[simp]
theorem mem_iInf {ι} {x : X} {s : ι → Closeds X} : x ∈ iInf s ↔ ∀ i, x ∈ s i := by simp [iInf]

@[simp, norm_cast]
theorem coe_iInf {ι} (s : ι → Closeds X) : ((⨅ i, s i : Closeds X) : Set X) = ⋂ i, s i := by
  ext; simp

theorem iInf_def {ι} (s : ι → Closeds X) :
    ⨅ i, s i = ⟨⋂ i, s i, isClosed_iInter fun i => (s i).isClosed'⟩ := by ext1; simp

@[simp]
theorem iInf_mk {ι} (s : ι → Set X) (h : ∀ i, IsClosed (s i)) :
    (⨅ i, ⟨s i, h i⟩ : Closeds X) = ⟨⋂ i, s i, isClosed_iInter h⟩ :=
  iInf_def _

instance instCoframe : Coframe (Closeds X) := fast_instance% .ofMinimalAxioms {
  iInf_sup_le_sup_sInf a s :=
    (SetLike.coe_injective <| by simp only [coe_sup, coe_iInf, coe_sInf, Set.union_iInter₂]).le }

@[simps]
instance [T1Space X] : Singleton X (Closeds X) where
  singleton x := ⟨{x}, isClosed_singleton⟩

@[simp]
theorem mk_singleton [T1Space X] {x : X} :
    (⟨{x}, isClosed_singleton⟩ : Closeds X) = {x} :=
  rfl

@[simp] lemma mem_singleton [T1Space X] {a b : X} : a ∈ ({b} : Closeds X) ↔ a = b := Iff.rfl

theorem singleton_injective [T1Space X] : Function.Injective ({·} : X → Closeds X) :=
  .of_comp (f := SetLike.coe) Set.singleton_injective

@[simp]
theorem singleton_inj [T1Space X] {x y : X} : ({x} : Closeds X) = {y} ↔ x = y :=
  singleton_injective.eq_iff

/-- The preimage of a closed set under a continuous map. -/
@[simps]
def preimage (s : Closeds Y) {f : X → Y} (hf : Continuous f) : Closeds X :=
  ⟨f ⁻¹' s, s.isClosed.preimage hf⟩

instance : SProd (Closeds X) (Closeds Y) (Closeds (X × Y)) where
  sprod s t := ⟨s ×ˢ t, s.isClosed.prod t.isClosed⟩

@[simp]
theorem coe_prod (s : Closeds X) (t : Closeds Y) :
    (s ×ˢ t : Closeds (X × Y)) = (s : Set X) ×ˢ (t : Set Y) :=
  rfl

@[simp]
theorem mem_prod {s : Closeds X} {t : Closeds Y} {x : X × Y} : x ∈ s ×ˢ t ↔ x.1 ∈ s ∧ x.2 ∈ t :=
  Iff.rfl

@[simp]
theorem singleton_prod_singleton [T1Space X] [T1Space Y] (x : X) (y : Y) :
    ({x} ×ˢ {y} : Closeds (X × Y)) = {(x, y)} :=
  Closeds.ext Set.singleton_prod_singleton

end Closeds

/-- The complement of a closed set as an open set. -/
@[simps]
def Closeds.compl (s : Closeds X) : Opens X :=
  ⟨sᶜ, s.isClosed'.isOpen_compl⟩

/-- The complement of an open set as a closed set. -/
@[simps]
def Opens.compl (s : Opens X) : Closeds X :=
  ⟨sᶜ, s.is_open'.isClosed_compl⟩

nonrec theorem Closeds.compl_compl (s : Closeds X) : s.compl.compl = s :=
  Closeds.ext (compl_compl (s : Set X))

nonrec theorem Opens.compl_compl (s : Opens X) : s.compl.compl = s :=
  Opens.ext (compl_compl (s : Set X))

theorem Closeds.compl_bijective : Function.Bijective (@Closeds.compl X _) :=
  Function.bijective_iff_has_inverse.mpr ⟨Opens.compl, Closeds.compl_compl, Opens.compl_compl⟩

theorem Opens.compl_bijective : Function.Bijective (@Opens.compl X _) :=
  Function.bijective_iff_has_inverse.mpr ⟨Closeds.compl, Opens.compl_compl, Closeds.compl_compl⟩

variable (X)

/-- `TopologicalSpace.Closeds.compl` as an `OrderIso` to the order dual of
`TopologicalSpace.Opens X`. -/
@[simps]
def Closeds.complOrderIso : Closeds X ≃o (Opens X)ᵒᵈ where
  toFun := OrderDual.toDual ∘ Closeds.compl
  invFun := Opens.compl ∘ OrderDual.ofDual
  left_inv s := by simp [Closeds.compl_compl]
  right_inv s := by simp [Opens.compl_compl]
  map_rel_iff' := (@OrderDual.toDual_le_toDual (Opens X)).trans compl_subset_compl

/-- `TopologicalSpace.Opens.compl` as an `OrderIso` to the order dual of
`TopologicalSpace.Closeds X`. -/
@[simps]
def Opens.complOrderIso : Opens X ≃o (Closeds X)ᵒᵈ where
  toFun := OrderDual.toDual ∘ Opens.compl
  invFun := Closeds.compl ∘ OrderDual.ofDual
  left_inv s := by simp [Opens.compl_compl]
  right_inv s := by simp [Closeds.compl_compl]
  map_rel_iff' := (@OrderDual.toDual_le_toDual (Closeds X)).trans compl_subset_compl

variable {X}

lemma Closeds.coe_eq_singleton_of_isAtom [T0Space X] {s : Closeds X} (hs : IsAtom s) :
    ∃ a, (s : Set X) = {a} := by
  refine minimal_nonempty_closed_eq_singleton s.isClosed' (coe_nonempty.2 hs.1)
    fun t hts ht ht' ↦ ?_
  lift t to Closeds X using ht'
  exact SetLike.coe_injective.eq_iff.2 <| (hs.le_iff_eq <| coe_nonempty.1 ht).1 hts

@[simp, norm_cast] lemma Closeds.isAtom_coe [T1Space X] {s : Closeds X} :
    IsAtom (s : Set X) ↔ IsAtom s :=
  Closeds.gi.isAtom_iff' rfl
    (fun t ht ↦ by obtain ⟨x, rfl⟩ := Set.isAtom_iff.1 ht; exact closure_singleton) s

/-- in a `T1Space`, atoms of `TopologicalSpace.Closeds X` are precisely the singletons. -/
theorem Closeds.isAtom_iff [T1Space X] {s : Closeds X} :
    IsAtom s ↔ ∃ x, s = {x} := by
  simp [← Closeds.isAtom_coe, Set.isAtom_iff, SetLike.ext_iff, Set.ext_iff]

/-- in a `T1Space`, coatoms of `TopologicalSpace.Opens X` are precisely complements of singletons:
`({x} : Closeds X).compl`. -/
theorem Opens.isCoatom_iff [T1Space X] {s : Opens X} :
    IsCoatom s ↔ ∃ x, s = ({x} : Closeds X).compl := by
  rw [← s.compl_compl, ← isAtom_dual_iff_isCoatom]
  change IsAtom (Closeds.complOrderIso X s.compl) ↔ _
  simp only [(Closeds.complOrderIso X).isAtom_iff, Closeds.isAtom_iff,
    Closeds.compl_bijective.injective.eq_iff]

/-! ### Clopen sets -/

/-- The type of clopen sets of a topological space. -/
structure Clopens (X : Type*) [TopologicalSpace X] where
  /-- the carrier set, i.e. the points in this set -/
  carrier : Set X
  isClopen' : IsClopen carrier

namespace Clopens

instance : SetLike (Clopens X) X where
  coe s := s.carrier
  coe_injective s t h := by cases s; cases t; congr

instance : PartialOrder (Clopens X) := fast_instance% .ofSetLike (Clopens X)

theorem isClopen (s : Clopens X) : IsClopen (s : Set X) :=
  s.isClopen'

lemma isOpen (s : Clopens X) : IsOpen (s : Set X) := s.isClopen.isOpen

lemma isClosed (s : Clopens X) : IsClosed (s : Set X) := s.isClopen.isClosed

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : Clopens X) : Set X := s

initialize_simps_projections Clopens (carrier → coe, as_prefix coe)

/-- Reinterpret a clopen as an open. -/
@[simps] def toOpens (s : Clopens X) : Opens X := ⟨s, s.isOpen⟩

/-- Reinterpret a clopen as a closed. -/
@[simps] def toCloseds (s : Clopens X) : Closeds X := ⟨s, s.isClosed⟩

@[ext]
protected theorem ext {s t : Clopens X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Set X) (h) : (mk s h : Set X) = s :=
  rfl

@[simp] lemma mem_mk {s : Set X} {x h} : x ∈ mk s h ↔ x ∈ s := .rfl

instance : Max (Clopens X) := ⟨fun s t => ⟨s ∪ t, s.isClopen.union t.isClopen⟩⟩
instance : Min (Clopens X) := ⟨fun s t => ⟨s ∩ t, s.isClopen.inter t.isClopen⟩⟩
instance : Top (Clopens X) := ⟨⟨⊤, isClopen_univ⟩⟩
instance : Bot (Clopens X) := ⟨⟨⊥, isClopen_empty⟩⟩
instance : SDiff (Clopens X) := ⟨fun s t => ⟨s \ t, s.isClopen.diff t.isClopen⟩⟩
instance : HImp (Clopens X) where himp s t := ⟨s ⇨ t, s.isClopen.himp t.isClopen⟩
instance : Compl (Clopens X) := ⟨fun s => ⟨sᶜ, s.isClopen.compl⟩⟩

instance : IsMemInf (Clopens X) X where

instance : IsMemSup (Clopens X) X where

@[simp, norm_cast] lemma coe_sup (s t : Clopens X) : ↑(s ⊔ t) = (s ∪ t : Set X) := rfl
@[simp, norm_cast] lemma coe_inf (s t : Clopens X) : ↑(s ⊓ t) = (s ∩ t : Set X) := rfl
@[simp, norm_cast] lemma coe_top : (↑(⊤ : Clopens X) : Set X) = univ := rfl
@[simp, norm_cast] lemma coe_bot : (↑(⊥ : Clopens X) : Set X) = ∅ := rfl
@[simp, norm_cast] lemma coe_sdiff (s t : Clopens X) : ↑(s \ t) = (s \ t : Set X) := rfl
@[simp, norm_cast] lemma coe_himp (s t : Clopens X) : ↑(s ⇨ t) = (s ⇨ t : Set X) := rfl
@[simp, norm_cast] lemma coe_compl (s : Clopens X) : (↑sᶜ : Set X) = (↑s)ᶜ := rfl

instance : BooleanAlgebra (Clopens X) := fast_instance%
  SetLike.coe_injective.booleanAlgebra _ .rfl .rfl coe_sup coe_inf coe_top coe_bot coe_compl
    coe_sdiff coe_himp

instance : Inhabited (Clopens X) := ⟨⊥⟩

instance : SProd (Clopens X) (Clopens Y) (Clopens (X × Y)) where
  sprod s t := ⟨s ×ˢ t, s.isClopen'.prod t.isClopen'⟩

@[simp]
protected lemma mem_prod {s : Clopens X} {t : Clopens Y} {x : X × Y} :
    x ∈ s ×ˢ t ↔ x.1 ∈ s ∧ x.2 ∈ t := .rfl

@[simp]
lemma coe_finset_sup (s : Finset ι) (U : ι → Clopens X) :
    (↑(s.sup U) : Set X) = ⋃ i ∈ s, U i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ IH => simp [IH]

@[simp, norm_cast]
lemma coe_disjoint {s t : Clopens X} : Disjoint (s : Set X) t ↔ Disjoint s t := by
  simp [disjoint_iff, ← SetLike.coe_set_eq]

end Clopens

/-! ### Irreducible closed sets -/

/-- The type of irreducible closed subsets of a topological space. -/
structure IrreducibleCloseds (X : Type*) [TopologicalSpace X] where
  /-- the carrier set, i.e. the points in this set -/
  carrier : Set X
  isIrreducible' : IsIrreducible carrier
  isClosed' : IsClosed carrier

namespace IrreducibleCloseds

instance : SetLike (IrreducibleCloseds X) X where
  coe := IrreducibleCloseds.carrier
  coe_injective s t h := by cases s; cases t; congr

instance : PartialOrder (IrreducibleCloseds X) := fast_instance% .ofSetLike (IrreducibleCloseds X)

instance : CanLift (Set X) (IrreducibleCloseds X) (↑) (fun s ↦ IsIrreducible s ∧ IsClosed s) where
  prf s hs := ⟨⟨s, hs.1, hs.2⟩, rfl⟩

theorem isIrreducible (s : IrreducibleCloseds X) : IsIrreducible (s : Set X) := s.isIrreducible'

theorem isClosed (s : IrreducibleCloseds X) : IsClosed (s : Set X) := s.isClosed'

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : IrreducibleCloseds X) : Set X := s

initialize_simps_projections IrreducibleCloseds (carrier → coe, as_prefix coe)

@[ext]
protected theorem ext {s t : IrreducibleCloseds X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Set X) (h : IsIrreducible s) (h' : IsClosed s) : (mk s h h' : Set X) = s :=
  rfl

@[simps]
instance [T1Space X] : Singleton X (IrreducibleCloseds X) where
  singleton x := ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩

@[simp]
theorem mk_singleton [T1Space X] {x : X} :
    (⟨{x}, isIrreducible_singleton, isClosed_singleton⟩ : IrreducibleCloseds X) = {x} :=
  rfl

@[simp] lemma mem_singleton [T1Space X] {a b : X} : a ∈ ({b} : IrreducibleCloseds X) ↔ a = b :=
  Iff.rfl

theorem singleton_injective [T1Space X] : Function.Injective ({·} : X → IrreducibleCloseds X) :=
  .of_comp (f := SetLike.coe) Set.singleton_injective

@[simp]
theorem singleton_inj [T1Space X] {x y : X} : ({x} : IrreducibleCloseds X) = {y} ↔ x = y :=
  singleton_injective.eq_iff

set_option linter.style.whitespace false in -- manual alignment is not recognised
/--
The equivalence between `IrreducibleCloseds X` and `{x : Set X // IsIrreducible x ∧ IsClosed x }`.
-/
@[simps apply symm_apply]
def equivSubtype : IrreducibleCloseds X ≃ { x : Set X // IsIrreducible x ∧ IsClosed x } where
  toFun a  := ⟨a.carrier, a.isIrreducible', a.isClosed'⟩
  invFun a := ⟨a.val, a.property.1, a.property.2⟩

set_option linter.style.whitespace false in -- manual alignment is not recognised
/--
The equivalence between `IrreducibleCloseds X` and `{x : Set X // IsClosed x ∧ IsIrreducible x }`.
-/
@[simps apply symm_apply]
def equivSubtype' : IrreducibleCloseds X ≃ { x : Set X // IsClosed x ∧ IsIrreducible x } where
  toFun a  := ⟨a.carrier, a.isClosed', a.isIrreducible'⟩
  invFun a := ⟨a.val, a.property.2, a.property.1⟩

variable (X) in
/-- The equivalence `IrreducibleCloseds X ≃ { x : Set X // IsIrreducible x ∧ IsClosed x }` is an
order isomorphism. -/
def orderIsoSubtype : IrreducibleCloseds X ≃o { x : Set X // IsIrreducible x ∧ IsClosed x } :=
  equivSubtype.toOrderIso (fun _ _ h ↦ h) (fun _ _ h ↦ h)

variable (X) in
/-- The equivalence `IrreducibleCloseds X ≃ { x : Set X // IsClosed x ∧ IsIrreducible x }` is an
order isomorphism. -/
def orderIsoSubtype' : IrreducibleCloseds X ≃o { x : Set X // IsClosed x ∧ IsIrreducible x } :=
  equivSubtype'.toOrderIso (fun _ _ h ↦ h) (fun _ _ h ↦ h)

/-! ### Partial order structure on irreducible closed sets and maps thereof.-/

/-- The map on irreducible closed sets induced by a continuous map `f`. -/
def map (f : Y → X) (hf : Continuous f)
    (c : IrreducibleCloseds Y) : IrreducibleCloseds X where
  carrier := closure (f '' c)
  isIrreducible' := c.isIrreducible.image f hf.continuousOn |>.closure
  isClosed' := isClosed_closure

@[simp]
lemma coe_map (f : Y → X) (hf : Continuous f) (s : IrreducibleCloseds Y) :
    (map f hf s : Set X) = closure (f '' s) :=
  rfl

lemma map_mono {f : Y → X} (hf : Continuous f) : Monotone (map f hf) :=
  fun _ _ h_le => closure_mono <| Set.image_mono h_le

/-- The map `IrreducibleCloseds.map` is injective when `f` is inducing.
This relies on the property of embeddings that a closed set in the domain is the preimage
of the closure of its image. -/
lemma map_injective_of_isInducing {f : Y → X} (hf : IsInducing f) :
    Function.Injective (map f hf.continuous) := by
  intro A B h_images_eq
  apply SetLike.coe_injective
  replace h_images_eq : closure (f '' A) = closure (f '' B) := congr($h_images_eq)
  rw [← A.isClosed.closure_eq, hf.closure_eq_preimage_closure_image, h_images_eq,
    ← hf.closure_eq_preimage_closure_image, B.isClosed.closure_eq]

/-- The map `IrreducibleCloseds.map` is strictly monotone when `f` is inducing. -/
lemma map_strictMono_of_isInducing {f : Y → X} (hf : IsInducing f) :
    StrictMono (map f hf.continuous) :=
  Monotone.strictMono_of_injective (map_mono hf.continuous) (map_injective_of_isInducing hf)

set_option backward.isDefEq.respectTransparency false in
/--
Given `f : U → X` a continuous open embedding, the irreducible closeds of `U` are order isomorphic
to the irreducible closeds of `X` nontrivially intersecting the range of `f`.
-/
noncomputable
def orderIsoOfIsOpenEmbedding (f : Y → X) (h : IsOpenEmbedding f) :
    IrreducibleCloseds Y ≃o {V : IrreducibleCloseds X | (f ⁻¹' V).Nonempty} where
  toFun T := ⟨map f h.continuous T,
    nonempty_preimage_closure_image h.continuous T T.isIrreducible'.nonempty⟩
  invFun V :=
    { carrier := f ⁻¹' V
      isIrreducible' := ⟨V.property, V.val.isIrreducible'.isPreirreducible.preimage h⟩
      isClosed' := V.val.isClosed'.preimage h.continuous }
  left_inv V := by
    ext
    simp [h.isOpenMap.preimage_closure_image h.injective h.continuous _ V.isClosed]
  right_inv V := by
    ext
    simp [closure_image_preimage_of_isPreirreducible f h.isOpenMap V V.property
      V.val.isIrreducible'.2 V.val.isClosed']
  map_rel_iff' {a b} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ map_mono h.continuous hle⟩
    simpa [← h.isEmbedding.closure_eq_preimage_closure_image, a.isClosed.closure_eq,
      b.isClosed.closure_eq] using Set.preimage_mono (f := f) hle

end IrreducibleCloseds

end TopologicalSpace
