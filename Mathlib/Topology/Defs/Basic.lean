/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Jeremy Avigad
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.MkIffOfInductiveProp
public import Mathlib.Util.DelabNonCanonical

/-!
# Basic definitions about topological spaces

This file contains definitions about topology that do not require imports
other than `Mathlib/Data/Set/Lattice.lean`.

## Main definitions

* `TopologicalSpace X`: a typeclass endowing `X` with a topology.
  By definition, a topology is a collection of sets called _open sets_ such that

  * `isOpen_univ`: the whole space is open;
  * `IsOpen.inter`: the intersection of two open sets is an open set;
  * `isOpen_sUnion`: the union of a family of open sets is an open set.

* `IsOpen s`: predicate saying that `s` is an open set, same as `TopologicalSpace.IsOpen`.
* `IsClosed s`: a set is called _closed_, if its complement is an open set.
  For technical reasons, this is a typeclass.
* `IsClopen s`: a set is _clopen_ if it is both closed and open.
* `interior s`: the _interior_ of a set `s` is the maximal open set that is included in `s`.

* `closure s`: the _closure_ of a set `s` is the minimal closed set that includes `s`.
* `frontier s`: the _frontier_ of a set is the set difference `closure s \ interior s`.
  A point `x` belongs to `frontier s`, if any neighborhood of `x`
  contains points both from `s` and `sᶜ`.

* `Dense s`: a set is _dense_ if its closure is the whole space.
  We define it as `∀ x, x ∈ closure s` so that one can write `(h : Dense s) x`.
* `DenseRange f`: a function has _dense range_, if `Set.range f` is a dense set.
* `Continuous f`: a map is _continuous_, if the preimage of any open set is an open set.

* `IsOpenMap f`: a map is an _open map_, if the image of any open set is an open set.
* `IsClosedMap f`: a map is a _closed map_, if the image of any closed set is a closed set.


## Notation

We introduce notation `IsOpen[t]`, `IsClosed[t]`, `closure[t]`, `Continuous[t₁, t₂]`
that allow passing custom topologies to these predicates and functions without using `@`.
-/

@[expose] public section

assert_not_exists Monoid

universe u v
open Set

/-- A topology on `X`. -/
@[to_dual_dont_translate, wikidata Q179899]
class TopologicalSpace (X : Type u) where
  /-- A predicate saying that a set is an open set. Use `IsOpen` in the root namespace instead. -/
  protected IsOpen : Set X → Prop
  /-- The set representing the whole space is an open set.
  Use `isOpen_univ` in the root namespace instead. -/
  protected isOpen_univ : IsOpen univ
  /-- The intersection of two open sets is an open set. Use `IsOpen.inter` instead. -/
  protected isOpen_inter : ∀ s t, IsOpen s → IsOpen t → IsOpen (s ∩ t)
  /-- The union of a family of open sets is an open set.
  Use `isOpen_sUnion` in the root namespace instead. -/
  protected isOpen_sUnion : ∀ s, (∀ t ∈ s, IsOpen t) → IsOpen (⋃₀ s)
  /-- The set `Set.univ`, possibly given by another expression.

  This field exists only for definitional equalities. E.g., `Set.univ ×ˢ Set.univ` and `Set.univ`
  are equal but not definitionally equal, so an instance on a product can use the former here.
  State lemmas in terms of `Set.univ`. -/
  protected univSet : Set X := univ
  /-- The set `univSet` is equal to `Set.univ`. -/
  protected univSet_eq : univSet = univ := by rfl

attribute [simp] TopologicalSpace.univSet_eq

variable {X : Type u} {Y : Type v}

/-- Replace the field `univSet` of a topology with a propositionally equal set, to get better
definitional equalities. See also `TopologicalSpace.replaceUniv_eq`. -/
abbrev TopologicalSpace.replaceUniv (t : TopologicalSpace X) (s : Set X) (hs : s = univ) :
    TopologicalSpace X where
  IsOpen := t.IsOpen
  isOpen_univ := t.isOpen_univ
  isOpen_inter := t.isOpen_inter
  isOpen_sUnion := t.isOpen_sUnion
  univSet := s
  univSet_eq := hs

/-! ### Predicates on sets -/

section Defs

variable [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- `IsOpen s` means that `s` is open in the ambient topological space on `X` -/
@[wikidata Q213363]
def IsOpen : Set X → Prop := TopologicalSpace.IsOpen

@[simp] theorem isOpen_univ : IsOpen (univ : Set X) := TopologicalSpace.isOpen_univ

theorem IsOpen.inter (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ t) :=
  TopologicalSpace.isOpen_inter s t hs ht

theorem isOpen_sUnion {s : Set (Set X)} (h : ∀ t ∈ s, IsOpen t) : IsOpen (⋃₀ s) :=
  TopologicalSpace.isOpen_sUnion s h

/-- A set is closed if its complement is open -/
@[wikidata Q320357]
class IsClosed (s : Set X) : Prop where
  /-- The complement of a closed set is an open set. -/
  isOpen_compl : IsOpen sᶜ

/-- A set is clopen if it is both closed and open. -/
@[wikidata Q320369]
def IsClopen (s : Set X) : Prop :=
  IsClosed s ∧ IsOpen s

/--
A set is locally closed if it is the intersection of some open set and some closed set.
Also see `isLocallyClosed_tfae` and other lemmas in `Mathlib/Topology/LocallyClosed.lean`.
-/
def IsLocallyClosed (s : Set X) : Prop := ∃ (U Z : Set X), IsOpen U ∧ IsClosed Z ∧ s = U ∩ Z

/-- The interior of a set `s` is the largest open subset of `s`. -/
@[wikidata Q862761]
def interior (s : Set X) : Set X :=
  ⋃₀ { t | IsOpen t ∧ t ⊆ s }

/-- The closure of `s` is the smallest closed set containing `s`. -/
@[wikidata Q320346]
def closure (s : Set X) : Set X :=
  ⋂₀ { t | IsClosed t ∧ s ⊆ t }

/-- The frontier of a set is the set of points between the closure and interior. -/
@[wikidata Q875399]
def frontier (s : Set X) : Set X :=
  closure s \ interior s

/--
The coborder is defined as the complement of `closure s \ s`,
or the union of `s` and the complement of `∂(s)`.
This is the largest set in which `s` is closed, and `s` is locally closed if and only if
`coborder s` is open.

This is unnamed in the literature, and this name is due to the fact that `coborder s = (border sᶜ)ᶜ`
where `border s = s \ interior s` is the border in the sense of Hausdorff.
-/
def coborder (s : Set X) : Set X :=
  (closure s \ s)ᶜ

/-- A set is dense in a topological space if every point belongs to its closure. -/
@[wikidata Q673444]
def Dense (s : Set X) : Prop :=
  ∀ x, x ∈ closure s

/-- `f : α → X` has dense range if its range (image) is a dense subset of `X`. -/
def DenseRange {α : Type*} (f : α → X) := Dense (range f)

/-- A function between topological spaces is continuous if the preimage
  of every open set is open. Registered as a structure to make sure it is not unfolded by Lean. -/
@[fun_prop, wikidata Q170058]
structure Continuous (f : X → Y) : Prop where
  /-- The preimage of an open set under a continuous function is an open set. Use `IsOpen.preimage`
  instead. -/
  isOpen_preimage : ∀ s, IsOpen s → IsOpen (f ⁻¹' s)

/-- A map `f : X → Y` is said to be an _open map_,
if the image of any open `U : Set X` is open in `Y`. -/
@[wikidata Q56653513]
def IsOpenMap (f : X → Y) : Prop := ∀ U : Set X, IsOpen U → IsOpen (f '' U)

/-- A map `f : X → Y` is said to be a _closed map_,
if the image of any closed `U : Set X` is closed in `Y`. -/
@[wikidata Q3754530]
def IsClosedMap (f : X → Y) : Prop := ∀ U : Set X, IsClosed U → IsClosed (f '' U)

/-- An open quotient map is an open map `f : X → Y` which is both an open map and a quotient map.
Equivalently, it is a surjective continuous open map.
We use the latter characterization as a definition.

Many important quotient maps are open quotient maps, including

* the quotient map from a topological space to its quotient by the action of a group;
* the quotient map from a topological group to its quotient by a normal subgroup;
* the quotient map from a topological space to its separation quotient.

Contrary to general quotient maps,
the category of open quotient maps is closed under `Prod.map`.
-/
@[mk_iff]
structure IsOpenQuotientMap (f : X → Y) : Prop where
  /-- An open quotient map is surjective. -/
  surjective : Function.Surjective f
  /-- An open quotient map is continuous. -/
  continuous : Continuous f
  /-- An open quotient map is an open map. -/
  isOpenMap : IsOpenMap f

end Defs

/-! ### Notation for non-standard topologies -/

namespace Topology

/-- Notation for `IsOpen` with respect to a non-standard topology. -/
scoped notation (name := IsOpen_of) "IsOpen[" t "]" => @IsOpen _ t

/-- Notation for `IsClosed` with respect to a non-standard topology. -/
scoped notation (name := IsClosed_of) "IsClosed[" t "]" => @IsClosed _ t

/-- Notation for `IsClopen` with respect to a non-standard topology. -/
scoped notation (name := IsClopen_of) "IsClopen[" t "]" => @IsClopen _ t

/-- Notation for `closure` with respect to a non-standard topology. -/
scoped notation (name := closure_of) "closure[" t "]" => @closure _ t

/-- Notation for `Continuous` with respect to non-standard topologies. -/
scoped notation (name := Continuous_of) "Continuous[" t₁ ", " t₂ "]" =>
  @Continuous _ _ t₁ t₂

open Lean.PrettyPrinter.Delaborator Delab.Noncanonical

/-- Delaborator for `IsOpen[_]`. -/
@[scoped app_delab IsOpen] meta def delabIsOpen : Delab := delabUnary 2 1 fun x ↦ `(IsOpen[$x])

/-- Delaborator for `IsClosed[_]`. -/
@[scoped app_delab IsClosed]
meta def delabIsClosed : Delab := delabUnary 2 1 fun x ↦ `(IsClosed[$x])

/-- Delaborator for `IsClopen[_]`. -/
@[scoped app_delab IsClopen]
meta def delabIsClopen : Delab := delabUnary 2 1 fun x ↦ `(IsClopen[$x])

/-- Delaborator for `closure[_]`. -/
@[scoped app_delab closure] meta def delabClosure : Delab := delabUnary 2 1 fun x ↦ `(closure[$x])

/-- Delaborator for `Continuous[_, _]`. -/
@[scoped app_delab Continuous]
meta def delabContinuous : Delab :=
  delabBinary 4 2 3 (fun x y ↦ `(Continuous[$x, $y]))

end Topology

/-- The property `BaireSpace α` means that the topological space `α` has the Baire property:
any countable intersection of open dense subsets is dense.
Formulated here when the source space is ℕ.
Use `dense_iInter_of_isOpen` which works for any countable index type instead. -/
@[mk_iff, wikidata Q1150180, pibase topology P000064]
class BaireSpace (X : Type*) [TopologicalSpace X] : Prop where
  baire_property : ∀ f : ℕ → Set X, (∀ n, IsOpen (f n)) → (∀ n, Dense (f n)) → Dense (⋂ n, f n)

/-- A one-field structure wrapper for `X` with the topology coinduced from `t`. -/
@[ext]
structure WithTopology (X : Type*) (t : TopologicalSpace X) where
  /-- Converts an element of `X` to an element of `WithTopology X t`. -/
  toTopology (t) ::
  /-- Converts an element of `WithTopology X t` to an element of `X`. -/
  ofTopology : X

section Notation

open Lean.PrettyPrinter.Delaborator

/-- This prevents `toTopology t x` being printed as `{ ofTopology := x }`
by `delabStructureInstance`. -/
@[app_delab WithTopology.toTopology]
meta def WithTopology.delabToTopology : Delab := delabApp

end Notation
