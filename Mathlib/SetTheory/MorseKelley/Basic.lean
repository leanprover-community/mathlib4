/-
Copyright (c) 2026 Zhengtai Xiong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengtai Xiong
-/
module

public import Mathlib.Data.Set.Basic

/-!
# Foundations of Morse–Kelley class theory

`MorseKelley.Model` follows Kelley's numbering I–IX for his eight axioms and one axiom scheme.
A class is a set of the model if it belongs to some class. Pairs and class functions are used
to state replacement and global choice.

Kelley's classification scheme II gives an axiom for each formula of his language (pp. 252–253).
Here `MorseKelley.Class.classOf` accepts any Lean predicate on classes and collects the sets
of the model satisfying it. By comprehension and extensionality, each Lean set of objects
satisfying `MorseKelley.Class.IsSet` is the collection of members of exactly one class.
The resulting equivalence `MorseKelley.Class.membersEquiv` preserves union, intersection,
complement, difference, the empty and universal classes, and inclusion.

## References

* [John L. Kelley, *General Topology*, pp. 250–281][kelley1975]
-/

@[expose] public section

namespace MorseKelley

universe u

/-- The primitive data interpreted by a model of Morse–Kelley class theory. -/
structure Signature where
  /-- The universe of classes. -/
  Carrier : Type u
  /-- Membership, with the element as the first argument. -/
  mem : Carrier → Carrier → Prop
  /-- Comprehension forms a class from a predicate on classes. -/
  classify : (Carrier → Prop) → Carrier

/-- The classes of a signature, equipped with the operations of that signature. -/
def Class (σ : Signature.{u}) : Type u := σ.Carrier

namespace Class

variable {σ : Signature.{u}}

instance : Membership (Class σ) (Class σ) := ⟨fun a x ↦ σ.mem x a⟩

/-- The class of sets satisfying a predicate (axiom II describes its members). -/
def classOf (p : Class σ → Prop) : Class σ := σ.classify p

/-- A class is a set if it belongs to some class (Kelley, Definition 1, p. 252). -/
def IsSet (x : Class σ) : Prop :=
  ∃ y : Class σ, x ∈ y

/-- The binary union of two classes. -/
def union (a b : Class σ) : Class σ :=
  classOf (fun z ↦ z ∈ a ∨ z ∈ b)

instance : Union (Class σ) := ⟨union⟩

/-- The binary intersection of two classes. -/
def inter (a b : Class σ) : Class σ :=
  classOf (fun z ↦ z ∈ a ∧ z ∈ b)

instance : Inter (Class σ) := ⟨inter⟩

/-- The class of sets outside a given class. -/
def compl (a : Class σ) : Class σ :=
  classOf (fun z ↦ z ∉ a)

instance : Compl (Class σ) := ⟨compl⟩

/-- The difference of two classes. -/
def diff (x y : Class σ) : Class σ :=
  x ∩ (y)ᶜ

instance : SDiff (Class σ) := ⟨diff⟩

/-- The empty class. -/
def empty (σ : Signature.{u}) : Class σ :=
  classOf (fun x ↦ x ≠ x)

instance : EmptyCollection (Class σ) := ⟨empty σ⟩

/-- The universal class, whose members are precisely the sets. -/
def univ (σ : Signature.{u}) : Class σ :=
  classOf (fun x ↦ x = x)

/-- The intersection of all members of a class, including the empty family. -/
def sInter (x : Class σ) : Class σ :=
  classOf (fun z ↦ ∀ (y : Class σ), y ∈ x → z ∈ y)

/-- The union of all members of a class. -/
def sUnion (x : Class σ) : Class σ :=
  classOf (fun z ↦ ∃ y : Class σ, z ∈ y ∧ y ∈ x)

/-- Every member of the first class belongs to the second. -/
def Subset (x y : Class σ) : Prop :=
  ∀ (z : Class σ), z ∈ x → z ∈ y

instance : HasSubset (Class σ) := ⟨Subset⟩

/-- The singleton of a set contains just that set. The singleton of a proper class is universal
(Kelley, Definition 40 and Theorems 41 and 43, p. 258). -/
def singleton (x : Class σ) : Class σ :=
  classOf (fun z ↦ x ∈ univ σ → z = x)

/-- The unordered pair obtained by taking the union of two singletons. -/
def pair (x y : Class σ) : Class σ :=
  singleton x ∪ singleton y

/-- The Kuratowski ordered pair. -/
def orderedPair (x y : Class σ) : Class σ :=
  pair (singleton x) (pair x y)

/-- A class all of whose members are ordered pairs. -/
def IsRelation (r : Class σ) : Prop :=
  ∀ (z : Class σ), z ∈ r → (∃ x y : Class σ, z = orderedPair x y)

/-- A relation with at most one output at each input. -/
def IsFunction (f : Class σ) : Prop :=
  IsRelation f ∧ (∀ (x y z : Class σ), orderedPair x y ∈ f ∧ orderedPair x z ∈ f → y = z)

/-- The class of inputs of a relation. -/
def domain (f : Class σ) : Class σ :=
  classOf (fun x ↦ ∃ y : Class σ, orderedPair x y ∈ f)

/-- The class of outputs of a relation. -/
def range (f : Class σ) : Class σ :=
  classOf (fun y ↦ ∃ x : Class σ, orderedPair x y ∈ f)

/-- The intersection of the fiber at an input. An empty fiber gives the universal class
(Kelley, Definition 68 and Theorem 69, p. 261). -/
def value (f x : Class σ) : Class σ :=
  sInter (classOf (fun y ↦ orderedPair x y ∈ f))

/-- A class function choosing a member of each input in its domain. -/
def IsChoiceFunction (c : Class σ) : Prop :=
  IsFunction c ∧ (∀ (x : Class σ), x ∈ domain c → value c x ∈ x)

end Class

open Class

/-- Kelley's axioms on a class signature, with scheme II interpreted for Lean predicates. -/
class Model (σ : Signature.{u}) : Prop where
  /-- Extensionality (I, p. 252). -/
  ext_iff (x y : Class σ) : x = y ↔ ∀ z : Class σ, z ∈ x ↔ z ∈ y
  /-- A comprehension contains exactly the sets satisfying its predicate (II, p. 253). -/
  mem_classOf {b : Class σ} {P : Class σ → Prop} : b ∈ classOf P ↔ IsSet b ∧ P b
  /-- Every set has a set containing all of its subclasses (III, p. 256). -/
  powerset_bound (x : Class σ) : IsSet x → ∃ y : Class σ, IsSet y ∧ ∀ z : Class σ, z ⊆ x → z ∈ y
  /-- The binary union of sets is a set (IV, p. 258). -/
  union_sets (x y : Class σ) : IsSet x ∧ IsSet y → IsSet (x ∪ y)
  /-- A class function with set domain has set range (substitution, V, p. 261). -/
  replacement {f : Class σ} : IsFunction f → IsSet (domain f) → IsSet (range f)
  /-- The union of a set is a set (amalgamation, VI, p. 261). -/
  union_set (x : Class σ) : IsSet x → IsSet (sUnion x)
  /-- Every nonempty class has a member disjoint from it (regularity, VII, p. 266). -/
  foundation (x : Class σ) : x ≠ ∅ → ∃ y : Class σ, y ∈ x ∧ x ∩ y = ∅
  /-- Some set contains the empty set and is closed under successor (VIII, p. 271). -/
  infinity : ∃ y : Class σ, IsSet y ∧ ∅ ∈ y ∧ ∀ x : Class σ, x ∈ y → x ∪ singleton x ∈ y
  /-- A single class function chooses a member of every nonempty set (IX, p. 273). -/
  global_choice : ∃ c : Class σ, IsChoiceFunction c ∧ domain c = univ σ \ singleton (∅ : Class σ)

attribute [simp] Model.mem_classOf

namespace Class

variable {σ : Signature.{u}}

/-- The class of subclasses that are sets of the model. -/
def powerset (a : Class σ) : Class σ := classOf (fun z ↦ z ⊆ a)

/-- Each member of a class is a set. -/
theorem isSet_of_mem {a z : Class σ} (h : z ∈ a) : IsSet z := ⟨a, h⟩

variable [model : Model σ]

/-! ### Membership and extensionality -/

/-- Two classes coincide when they have the same members. -/
@[ext]
theorem ext {a b : Class σ} (h : ∀ z : Class σ, z ∈ a ↔ z ∈ b) : a = b :=
  (model.ext_iff a b).2 h

@[simp]
theorem mem_union {a b z : Class σ} : z ∈ a ∪ b ↔ z ∈ a ∨ z ∈ b := by
  constructor
  · exact fun hz ↦ (model.mem_classOf.mp hz).2
  · rintro (ha | hb)
    · exact model.mem_classOf.mpr ⟨⟨a, ha⟩, Or.inl ha⟩
    · exact model.mem_classOf.mpr ⟨⟨b, hb⟩, Or.inr hb⟩

@[simp]
theorem mem_inter {a b z : Class σ} : z ∈ a ∩ b ↔ z ∈ a ∧ z ∈ b := by
  constructor
  · exact fun hz ↦ (model.mem_classOf.mp hz).2
  · exact fun h ↦ model.mem_classOf.mpr ⟨⟨a, h.1⟩, h⟩

/-- Only sets of the model can belong to a complement. -/
@[simp]
theorem mem_compl {a z : Class σ} : z ∈ aᶜ ↔ IsSet z ∧ z ∉ a :=
  model.mem_classOf

@[simp]
theorem mem_diff {a b z : Class σ} : z ∈ a \ b ↔ z ∈ a ∧ z ∉ b := by
  change z ∈ a ∩ bᶜ ↔ _
  rw [mem_inter, mem_compl]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, isSet_of_mem h.1, h.2⟩⟩

@[simp]
theorem not_mem_empty (z : Class σ) : z ∉ (∅ : Class σ) :=
  fun hz ↦ (model.mem_classOf.mp hz).2 rfl

@[simp]
theorem mem_univ (z : Class σ) : z ∈ univ σ ↔ IsSet z :=
  ⟨fun h ↦ isSet_of_mem h, fun hz ↦ model.mem_classOf.mpr ⟨hz, rfl⟩⟩

@[simp]
theorem mem_powerset {a z : Class σ} : z ∈ powerset a ↔ IsSet z ∧ z ⊆ a :=
  model.mem_classOf

@[simp]
theorem mem_sUnion {a z : Class σ} : z ∈ sUnion a ↔ ∃ y : Class σ, z ∈ y ∧ y ∈ a := by
  constructor
  · exact fun h ↦ (model.mem_classOf.mp h).2
  · rintro ⟨y, hzy, hya⟩
    exact model.mem_classOf.mpr ⟨isSet_of_mem hzy, y, hzy, hya⟩

@[simp]
theorem mem_sInter {a z : Class σ} : z ∈ sInter a ↔ IsSet z ∧ ∀ y : Class σ, y ∈ a → z ∈ y :=
  model.mem_classOf

/-! ### Classes as sets of internal sets -/

/-- The members of a class as a Lean set of the model's internal sets. -/
def members (a : Class σ) : Set {x : Class σ // IsSet x} :=
  {x | x.val ∈ a}

omit model in
@[simp]
theorem mem_members {a : Class σ} {x : {z : Class σ // IsSet z}} :
    x ∈ members a ↔ x.val ∈ a := Iff.rfl

/-- The equivalence sending a class to its members. Its inverse uses class comprehension. -/
def membersEquiv : Class σ ≃ Set {x : Class σ // IsSet x} where
  toFun := members
  invFun s := classOf (fun x ↦ ∃ hx : IsSet x, ⟨x, hx⟩ ∈ s)
  left_inv a := by
    apply ext
    intro x
    rw [model.mem_classOf]
    constructor
    · rintro ⟨_, _, h⟩
      exact h
    · intro h
      have hx : IsSet x := ⟨a, h⟩
      exact ⟨hx, hx, h⟩
  right_inv s := by
    apply Set.ext
    intro x
    rw [mem_members, model.mem_classOf]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.property, x.property, h⟩⟩

@[simp]
theorem membersEquiv_apply (a : Class σ) : membersEquiv a = members a := rfl

@[simp]
theorem members_membersEquiv_symm (s : Set {x : Class σ // IsSet x}) :
    members ((membersEquiv (σ := σ)).symm s) = s :=
  (membersEquiv (σ := σ)).apply_symm_apply s

@[simp]
theorem members_union (a b : Class σ) : members (a ∪ b) = members a ∪ members b :=
  Set.ext fun _ ↦ mem_union

@[simp]
theorem members_inter (a b : Class σ) : members (a ∩ b) = members a ∩ members b :=
  Set.ext fun _ ↦ mem_inter

@[simp]
theorem members_compl (a : Class σ) : members aᶜ = (members a)ᶜ :=
  Set.ext fun x ↦ mem_compl.trans (and_iff_right x.property)

@[simp]
theorem members_diff (a b : Class σ) : members (a \ b) = members a \ members b :=
  Set.ext fun _ ↦ mem_diff

@[simp]
theorem members_empty : members (∅ : Class σ) = ∅ :=
  Set.ext fun _ ↦ iff_false_intro (not_mem_empty _)

@[simp]
theorem members_univ : members (univ σ) = Set.univ :=
  Set.ext fun x ↦ iff_true_intro ((mem_univ _).mpr x.property)

omit model in
/-- Class inclusion agrees with inclusion of the corresponding mathlib sets. -/
theorem members_subset_members_iff {a b : Class σ} : members a ⊆ members b ↔ a ⊆ b := by
  constructor
  · intro h z hz
    exact h (show (⟨z, isSet_of_mem hz⟩ : {x : Class σ // IsSet x}) ∈ members a from hz)
  · intro h z hz
    exact h z.val hz

end Class

end MorseKelley
