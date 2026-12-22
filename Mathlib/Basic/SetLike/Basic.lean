/-
Copyright (c) 2021 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.GrindAttrs
public import Mathlib.Tactic.Monotonicity.Attr
public import Mathlib.Tactic.SetLike

import Mathlib.Tactic.TermCongr

/-!
# Typeclass for types with a set-like extensionality property

The `Membership` typeclass is used to let terms of a type have elements.
Many instances of `Membership` have a set-like extensionality property:
things are equal iff they have the same elements.  The `SetLike`
typeclass provides a unified interface to define a `Membership` that is
extensional in this way.

The main use of `SetLike` is for algebraic subobjects (such as
`Submonoid` and `Submodule`), whose non-proof data consists only of a
carrier set.  In such a situation, the projection to the carrier set
is injective.

In general, a type `A` is `SetLike` with elements of type `B` if it
has an injective map to `Set B`.  This module provides standard
boilerplate for every `SetLike`: a `coe_sort`, a `coe` to set,
and various extensionality and simp lemmas. The order induced by set inclusion is
called `PartialOrder.ofSetlike`: this is not an instance for flexibility in choosing orders.
The class `IsMemLE` abstractly states the order is equal to that induced by set inclusion;
an instance is automatically available when defining a `PartialOrder` as
`.ofSetLike (MySubobject X)`.

A typical subobject should be declared as:

```code lean
structure MySubobject (X : Type*) [ObjectTypeclass X] where
  (carrier : Set X)
  (op_mem' : ∀ {x : X}, x ∈ carrier → sorry ∈ carrier)

namespace MySubobject

variable {X : Type*} [ObjectTypeclass X] {x : X}

instance : SetLike (MySubobject X) X :=
  ⟨MySubobject.carrier, fun p q h => by cases p; cases q; congr!⟩

instance : PartialOrder (MySubobject X) := .ofSetLike (MySubobject X)

@[simp] lemma mem_carrier {p : MySubobject X} : x ∈ p.carrier ↔ x ∈ (p : Set X) := Iff.rfl

@[ext] theorem ext {p q : MySubobject X} (h : ∀ x, x ∈ p ↔ x ∈ q) : p = q := SetLike.ext h

/-- Copy of a `MySubobject` with a new `carrier` equal to the old one. Useful to fix definitional
equalities. See Note [range copy pattern]. -/
protected def copy (p : MySubobject X) (s : Set X) (hs : s = ↑p) : MySubobject X :=
  { carrier := s
    op_mem' := hs.symm ▸ p.op_mem' }

@[simp] lemma coe_copy (p : MySubobject X) (s : Set X) (hs : s = ↑p) :
  (p.copy s hs : Set X) = s := rfl

lemma copy_eq (p : MySubobject X) (s : Set X) (hs : s = ↑p) : p.copy s hs = p :=
  SetLike.coe_injective hs

end MySubobject
```

An alternative to `SetLike` could have been an extensional `Membership` typeclass:

```code lean
class ExtMembership (α : out_param <| Type u) (β : Type v) extends Membership α β where
  (ext_iff : ∀ {s t : β}, s = t ↔ ∀ (x : α), x ∈ s ↔ x ∈ t)
```

While this is equivalent, `SetLike` conveniently uses a carrier set projection directly.

## Tags

subobjects
-/

library_note «range copy pattern» /--
For many categories (monoids, modules, rings, ...) the set-theoretic image of a morphism `f` is
a subobject of the codomain. When this is the case, it is useful to define the range of a morphism
in such a way that the underlying carrier set of the range subobject is definitionally
`Set.range f`. In particular this means that the types `↥(Set.range f)` and `↥f.range` are
interchangeable without proof obligations.

A convenient candidate definition for range which is mathematically correct is `map ⊤ f`, just as
`Set.range` could have been defined as `f '' Set.univ`. However, this lacks the desired definitional
convenience, in that it both does not match `Set.range`, and that it introduces a redundant `x ∈ ⊤`
term which clutters proofs. In such a case one may resort to the `copy`
pattern. A `copy` function converts the definitional problem for the carrier set of a subobject
into a one-off propositional proof obligation which one discharges while writing the definition of
the definitionally convenient range (the parameter `hs` in the example below).

A good example is the case of a morphism of monoids. A convenient definition for
`MonoidHom.mrange` would be `(⊤ : Submonoid M).map f`. However since this lacks the required
definitional convenience, we first define `Submonoid.copy` as follows:
```code lean
protected def copy (S : Submonoid M) (s : Set M) (hs : s = S) : Submonoid M :=
  { carrier  := s,
    one_mem' := hs.symm ▸ S.one_mem',
    mul_mem' := hs.symm ▸ S.mul_mem' }
```
and then finally define:
```code lean
def mrange (f : M →* N) : Submonoid N :=
  ((⊤ : Submonoid M).map f).copy (Set.range f) Set.image_univ.symm
```
-/

@[expose] public section

assert_not_exists RelIso

/-- A class to indicate that there is a canonical injection between `A` and `Set B`.

This has the effect of giving terms of `A` elements of type `B` (through a `Membership`
instance) and a compatible coercion to `Type*` as a subtype.

Note: if `SetLike.coe` is a projection, implementers should create a simp lemma such as
```code lean
@[simp] lemma mem_carrier {p : MySubobject X} : x ∈ p.carrier ↔ x ∈ (p : Set X) := Iff.rfl
```
to normalize terms.

If you declare an unbundled subclass of `SetLike`, for example:
```code lean
class MulMemClass (S : Type*) (M : Type*) [Mul M] [SetLike S M] where
  ...
```
Then you should _not_ repeat the `outParam` declaration so `SetLike` will supply the value instead.
This ensures your subclass will not have issues with synthesis of the `[Mul M]` parameter starting
before the value of `M` is known.
-/
@[notation_class* carrier Simps.findCoercionArgs]
class SetLike (A : Type*) (B : outParam Type*) where
  /-- The coercion from a term of a `SetLike` to its corresponding `Set`. -/
  protected coe : A → Set B
  /-- The coercion from a term of a `SetLike` to its corresponding `Set` is injective. -/
  coe_injective : Function.Injective coe

attribute [coe] SetLike.coe

namespace SetLike

variable {A : Type*} {B : Type*} [i : SetLike A B]

@[deprecated (since := "2026-06-04")] alias coe_injective' := coe_injective

instance : CoeTC A (Set B) where coe := SetLike.coe

instance (priority := 100) instMembership : Membership B A :=
  ⟨fun p x => x ∈ (p : Set B)⟩

instance (priority := 100) : CoeSort A (Type _) :=
  ⟨fun p => { x : B // x ∈ p }⟩

section Delab
open Lean PrettyPrinter.Delaborator SubExpr

/-- For terms that match the `CoeSort` instance's body, pretty print as `↥S`
rather than as `{ x // x ∈ S }`. The discriminating feature is that membership
uses the `SetLike.instMembership` instance. -/
@[app_delab Subtype]
meta def delabSubtypeSetLike : Delab := whenPPOption getPPNotation do
  let #[_, .lam n _ body _] := (← getExpr).getAppArgs | failure
  guard <| body.isAppOf ``Membership.mem
  let #[_, _, inst, _, .bvar 0] := body.getAppArgs | failure
  guard <| inst.isAppOfArity ``instMembership 3
  let S ← withAppArg <| withBindingBody n <| withNaryArg 3 delab
  `(↥$S)

end Delab

variable (p q : A)

@[simp, norm_cast]
theorem coe_sort_coe : ((p : Set B) : Type _) = p :=
  rfl

variable {p q}

protected theorem «exists» {q : p → Prop} : (∃ x, q x) ↔ ∃ (x : B) (h : x ∈ p), q ⟨x, ‹_›⟩ :=
  SetCoe.exists

protected theorem «forall» {q : p → Prop} : (∀ x, q x) ↔ ∀ (x : B) (h : x ∈ p), q ⟨x, ‹_›⟩ :=
  SetCoe.forall

@[simp, norm_cast]
theorem coe_set_eq : (p : Set B) = q ↔ p = q :=
  coe_injective.eq_iff

@[norm_cast] lemma coe_ne_coe : (p : Set B) ≠ q ↔ p ≠ q := coe_injective.ne_iff

theorem ext' (h : (p : Set B) = q) : p = q :=
  coe_injective h

theorem ext'_iff : p = q ↔ (p : Set B) = q :=
  coe_set_eq.symm

@[simp, push]
theorem mem_coe {x : B} : x ∈ (p : Set B) ↔ x ∈ p :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_eq_coe {x y : p} : (x : B) = y ↔ x = y :=
  Subtype.ext_iff.symm

@[simp]
theorem coe_mem (x : p) : (x : B) ∈ p :=
  x.property

@[aesop 5% (rule_sets := [SetLike!])]
lemma mem_of_subset {s : Set B} (hp : s ⊆ p) {x : B} (hx : x ∈ s) : x ∈ p := hp hx

@[simp]
protected theorem eta (x : p) (hx : (x : B) ∈ p) : (⟨x, hx⟩ : p) = x := rfl

@[simp] lemma setOfPred_mem_eq (a : A) : {b | b ∈ a} = a := rfl

@[deprecated (since := "2026-07-09")] alias setOf_mem_eq := setOfPred_mem_eq

@[nontriviality]
lemma mem_of_subsingleton [Subsingleton B] (S : A) [h : Nonempty S] {b : B} : b ∈ S := by
  obtain ⟨s, hs⟩ := nonempty_subtype.mp h
  simpa [Subsingleton.elim b s]

/-- If `s` is a proper element of a `SetLike` structure (i.e., `s ≠ ⊤`) and the top element
coerces to the universal set, then there exists an element not in `s`. -/
lemma exists_notMem_of_ne_top [LE A] [OrderTop A] (s : A) (hs : s ≠ ⊤)
    (h_top : ((⊤ : A) : Set B) = Set.univ := by simp) :
    ∃ b : B, b ∉ s := by
  simpa [-SetLike.coe_set_eq, SetLike.ext'_iff, h_top, Set.ne_univ_iff_exists_notMem] using hs

@[deprecated (since := "2026-09-28")] alias exists_not_mem_of_ne_top := exists_notMem_of_ne_top

end SetLike

/--
A class to indicate that the order on a type corresponds to set inclusion.

An instance of this class is automatically available on any order defined via `LE.ofMembership`.
-/
class IsMemLE (A : Type*) (B : outParam Type*) [Membership B A] [LE A] where
  /-- The order corresponds to set inclusion. -/
  le_iff_mem_imp_mem {S T : A} : S ≤ T ↔ ∀ ⦃x⦄, x ∈ S → x ∈ T

export IsMemLE (le_iff_mem_imp_mem)

@[deprecated (since := "2026-11-20")] alias IsConcreteLE := IsMemLE

@[deprecated (since := "2026-09-01")] alias SetLike.le_def := le_iff_mem_imp_mem
@[deprecated (since := "2026-11-20")] alias IsConcreteLE.le_iff := le_iff_mem_imp_mem

@[gcongr] alias ⟨mem_of_le_of_mem, _⟩ := le_iff_mem_imp_mem

grind_pattern [membership] mem_of_le_of_mem => S ≤ T, x ∈ T

instance (α : Type*) : IsMemLE (Set α) α where
  le_iff_mem_imp_mem := .rfl

/-- `IsMemExt A` states that a value of type `A` is determined by its elements. The main purpose of
this class is to allow generalizing over both `SetLike` and `Set`. -/
class IsMemExt (A : Type*) {B : outParam Type*} [Membership B A] where
  protected mem_ext {p q : A} (h : ∀ x, x ∈ p ↔ x ∈ q) : p = q

lemma mem_ext_iff {A B : Type*} [Membership B A] [IsMemExt A] {p q : A} :
    p = q ↔ (∀ x, x ∈ p ↔ x ∈ q) :=
  ⟨by simp +contextual, IsMemExt.mem_ext⟩

alias ⟨_, mem_ext⟩ := mem_ext_iff

instance {α : Type*} : IsMemExt (Set α) where
  mem_ext := Set.ext

instance {A B : Type*} [SetLike A B] : IsMemExt A where
  mem_ext h := SetLike.coe_injective <| Set.ext h

-- Lower priority so that the `SetLike` instance is tried first
instance (priority := low) {A B : Type*} [Membership B A] [PartialOrder A] [IsMemLE A B] :
    IsMemExt A where
  mem_ext h := by simp [le_antisymm_iff, le_iff_mem_imp_mem, h]

/-- Note: implementers of `SetLike` must copy this lemma in order to tag it with `@[ext]`. -/
alias SetLike.ext := mem_ext
alias SetLike.ext_iff := mem_ext_iff

/-- Construct a `SetLike` instance from an existing `Membership` instance. -/
@[instance_reducible]
def SetLike.ofMembership {A B : Type*} [Membership B A] [IsMemExt A] : SetLike A B where
  coe s := {x | x ∈ s}
  coe_injective := private fun _ _ h => mem_ext fun x => congr(x ∈ $h).to_iff

section default

variable (A : Type*) {B : Type*}

/--
The order induced from a `Membership` instance by inclusion.

An order defined this way automatically makes available an instance of `IsMemLE`.
-/
@[reducible] def LE.ofMembership [Membership B A] : LE A where
  le H K := ∀ ⦃x⦄, x ∈ H → x ∈ K

@[deprecated (since := "2026-09-01")] alias LE.ofSetLike := LE.ofMembership

instance [Membership B A] : letI := LE.ofMembership A; IsMemLE A B :=
  letI := LE.ofMembership A; { le_iff_mem_imp_mem := .rfl }

/--
The preorder induced from a `Membership` instance by inclusion.

A preorder defined this way automatically makes available an instance of `IsMemLE`.
-/
@[reducible] def Preorder.ofMembership [Membership B A] : Preorder A where
  __ := LE.ofMembership A
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h₃ := h₂ (h₁ h₃)

/--
The partial order induced from a `Membership` instance by inclusion.

A partial order defined this way automatically makes available an instance of `IsMemLE`.
-/
@[reducible] def PartialOrder.ofSetLike [Membership B A] [IsMemExt A] : PartialOrder A where
  __ := Preorder.ofMembership A
  le_antisymm _ _  h₁ h₂ := mem_ext fun _ => ⟨(mem_of_le_of_mem h₁ ·), (mem_of_le_of_mem h₂ ·)⟩

end default

section Membership

variable {A B : Type*} [Membership B A]

theorem not_le_iff_exists_mem_notMem [LE A] [IsMemLE A B] {p q : A} :
    ¬p ≤ q ↔ ∃ x ∈ p, x ∉ q := by simp [le_iff_mem_imp_mem]

-- Intended to fire on goals of the form `p ≤ q`.
-- `grind` moves the goal to the set of false statements.
grind_pattern [membership] not_le_iff_exists_mem_notMem => p ≤ q where guard ¬p ≤ q

theorem lt_iff_le_and_exists_mem_notMem [Preorder A] [IsMemLE A B] {p q : A} :
    p < q ↔ p ≤ q ∧ ∃ x ∈ q, x ∉ p := by rw [lt_iff_le_not_ge, not_le_iff_exists_mem_notMem]

theorem exists_mem_notMem_of_lt [Preorder A] [IsMemLE A B] {p q : A} (h : p < q) :
    ∃ x ∈ q, x ∉ p := (lt_iff_le_and_exists_mem_notMem.mp h).2

end Membership

@[deprecated (since := "2026-09-01")]
alias SetLike.not_le_iff_exists := not_le_iff_exists_mem_notMem
@[deprecated (since := "2026-09-01")]
alias SetLike.lt_iff_le_and_exists := lt_iff_le_and_exists_mem_notMem
@[deprecated (since := "2026-09-01")]
alias SetLike.exists_of_lt := exists_mem_notMem_of_lt

@[deprecated (since := "2026-11-20")]
alias IsConcreteLE.not_le_iff_exists := not_le_iff_exists_mem_notMem
@[deprecated (since := "2026-11-20")]
alias IsConcreteLE.lt_iff_le_and_exists := lt_iff_le_and_exists_mem_notMem
@[deprecated (since := "2026-11-20")]
alias IsConcreteLE.exists_of_lt := exists_mem_notMem_of_lt

namespace SetLike

variable {A B : Type*} [SetLike A B]

section LE

variable [LE A] [IsMemLE A B] {p q : A}

@[simp, norm_cast, gcongr] lemma coe_subset_coe : (p : Set B) ⊆ q ↔ p ≤ q :=
  (le_iff_mem_imp_mem (A := A)).symm

end LE

section Preorder

variable [Preorder A] [IsMemLE A B]

@[gcongr, mono]
theorem coe_mono : Monotone (SetLike.coe : A → Set B) := fun _ _ => coe_subset_coe.mpr

end Preorder

section PartialOrder

variable [PartialOrder A] [IsMemLE A B] {p q : A}

@[simp, norm_cast, gcongr] lemma coe_ssubset_coe : (p : Set B) ⊂ q ↔ p < q := by
  rw [ssubset_iff_subset_ne, lt_iff_le_and_ne, coe_subset_coe, SetLike.coe_ne_coe]

@[gcongr, mono]
theorem coe_strictMono : StrictMono (SetLike.coe : A → Set B) := fun _ _ => coe_ssubset_coe.mpr

/-- membership is inherited from `Set X` -/
abbrev instSubtypeSet {X} {p : Set X → Prop} : SetLike {s // p s} X where
  coe := (↑)
  coe_injective := Subtype.val_injective

/-- membership is inherited from `S` -/
abbrev instSubtype {X S} [SetLike S X] {p : S → Prop} : SetLike {s // p s} X where
  coe := (↑)
  coe_injective := SetLike.coe_injective.comp Subtype.val_injective

section

attribute [local instance] instSubtypeSet instSubtype

@[simp] lemma mem_mk_set {X} {p : Set X → Prop} {U : Set X} {h : p U} {x : X} :
    x ∈ Subtype.mk U h ↔ x ∈ U := Iff.rfl

@[simp] lemma mem_mk {X S} [SetLike S X] {p : S → Prop} {U : S} {h : p U} {x : X} :
    x ∈ Subtype.mk U h ↔ x ∈ U := Iff.rfl

end

end PartialOrder

end SetLike
