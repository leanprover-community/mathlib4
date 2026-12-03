/-
Copyright (c) 2024 Pieter Cuijpers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pieter Cuijpers, Thomas Waring
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Basic

import Mathlib.Tactic.Variable

/-!
# Theory of quantales and residuals

Quantales are the non-commutative generalization of locales/frames and as such are linked
to point-free topology and order theory. Applications are found throughout logic,
quantum mechanics, and computer science (see e.g. [Vickers1989] and [Mulvey1986]).

The most general definition of quantale occurring in literature, is that a quantale is a semigroup
distributing over a complete sup-semilattice. By your favourite adjoint functor theorem, this
condition is equivalent to the existence of a right adjoint to each of `(a * ·)` and `(· * a)`
--- respectively denoted `(a ⇨ᵣ ·)` and `(a ⇨ₗ ·)`. We choose to represent quantales by a
data-carrying typeclass containing these two operations, which generalises the notion to any type
`α` with `[Mul α] [LE α]`.

## Main definitions

* `HasMulResidual` and `HasAddResidual` : classes for types whose multiplication (resp. addition)
  has a right adjoint;

* `Quantale` and `AddQuantale` : Structures serving as a typeclass alias, so one can write
  `variable? [Quantale α]` instead of
  `variable [Semigroup α] [CompleteLattice α] [HasMulResidual α]`, and similarly for the additive
  variant.

* `HasMulResidual.ofSSupDistrib` and `HasAddResidual.ofSSupDistrib` : constructors for
  `Has{Mul/Add}Residual` on a complete lattice whose multiplication (resp. addition) distributes
  over `sSup`.

## Notation

* `x ⇨ₗ y` : the `leftMulResidual` of `y` over `x`;

* `x ⇨ᵣ y` : the `rightMulResidual` of `y` over `x`;

## References

<https://en.wikipedia.org/wiki/Residuated_lattice>
<https://en.wikipedia.org/wiki/Quantale>
<https://encyclopediaofmath.org/wiki/Quantale>
<https://ncatlab.org/nlab/show/residuated+lattice>
<https://ncatlab.org/nlab/show/quantale>
-/

@[expose] public section

open Function

/-- A type has an additive residual if addition on the left and right have right adjoints. -/
class HasAddResidual (α : Type*) [Add α] [LE α] where
  /-- A left (additive) residual is an operation `· ⇨ₗ ·` such that `a ≤ b ⇨ₗ c ↔ a + b ≤ c`. -/
  leftAddResidual (a b : α) : α
  le_leftAddResidual_iff {a b c : α} : a ≤ leftAddResidual b c ↔ a + b ≤ c
  /-- A right (additive) residual is an operation `· ⇨ᵣ ·` such that `a ≤ b ⇨ₗ c ↔ b + a ≤ c`. -/
  rightAddResidual (a b : α) : α
  le_rightAddResidual_iff {a b c : α} : a ≤ rightAddResidual b c ↔ b + a ≤ c

/-- A quantale is a semigroup distributing over a complete lattice. -/
@[variable_alias]
structure AddQuantale (α : Type*)
  [AddSemigroup α] [CompleteLattice α] [HasAddResidual α]

/-- A type has a multiplicative residual if multiplication on the left and right have right
adjoints. -/
@[to_additive]
class HasMulResidual (α : Type*) [Mul α] [LE α] where
  /-- A left (multiplicative) residual is an operation `· ⇨ₗ ·` such that
  `a ≤ b ⇨ₗ c ↔ a * b ≤ c`. -/
  leftMulResidual (a b : α) : α
  le_leftMulResidual_iff {a b c : α} : a ≤ leftMulResidual b c ↔ a * b ≤ c
  /-- A right (multiplicative) residual is an operation `· ⇨ᵣ ·` such that
  `a ≤ b ⇨ₗ c ↔ b * a ≤ c`. -/
  rightMulResidual (a b : α) : α
  le_rightMulResidual_iff {a b c : α} : a ≤ rightMulResidual b c ↔ b * a ≤ c

/-- A quantale is a semigroup distributing over a complete lattice. -/
@[variable_alias, to_additive]
structure Quantale (α : Type*)
  [Semigroup α] [CompleteLattice α] [HasMulResidual α]

namespace HasMulResidual

@[inherit_doc] scoped infixr:60 " ⇨ₗ " => leftMulResidual

@[inherit_doc] scoped infixr:60 " ⇨ᵣ " => rightMulResidual

@[inherit_doc] scoped[HasAddResidual] infixr:60 " ⇨ₗ " => leftAddResidual

@[inherit_doc] scoped[HasAddResidual] infixr:60 " ⇨ᵣ " => rightAddResidual

variable {α : Type*} [Mul α] [Preorder α] [HasMulResidual α]

@[to_additive]
lemma mul_left_gc (a : α) : GaloisConnection (· * a) (a ⇨ₗ ·) :=
  fun _ _ ↦ le_leftMulResidual_iff.symm

@[to_additive]
lemma mul_right_gc (a : α) : GaloisConnection (a * ·) (a ⇨ᵣ ·) :=
  fun _ _ ↦ le_rightMulResidual_iff.symm

@[to_additive]
lemma le_leftMulResidual_mul (a b : α) : a ≤ b ⇨ₗ a * b :=
  le_leftMulResidual_iff.mpr le_rfl

@[to_additive]
lemma le_rightMulResidual_mul (a b : α) : b ≤ a ⇨ᵣ a * b :=
  le_rightMulResidual_iff.mpr le_rfl

@[to_additive]
lemma leftMulResidual_mul_le (a b : α) : (a ⇨ₗ b) * a ≤ b :=
  le_leftMulResidual_iff.mp le_rfl

@[to_additive]
lemma mul_rightMulResidual_le (a b : α) : a * (a ⇨ᵣ b) ≤ b :=
  le_rightMulResidual_iff.mp le_rfl

@[to_additive]
instance (priority := 90) : MulLeftMono α where
  elim a _ _ h := (mul_right_gc a).monotone_l h

@[to_additive]
instance (priority := 90) : MulRightMono α where
  elim a _ _ h := (mul_left_gc a).monotone_l h

@[to_additive (attr := gcongr)]
lemma leftMulResidual_mono {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : b ⇨ₗ c ≤ a ⇨ₗ d := by
  grw [le_leftMulResidual_iff, hab, ← hcd, ← le_leftMulResidual_iff]

@[to_additive (attr := gcongr)]
lemma rightMulResidual_mono {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : b ⇨ᵣ c ≤ a ⇨ᵣ d := by
  grw [le_rightMulResidual_iff, hab, ← hcd, ← le_rightMulResidual_iff]

@[to_additive]
lemma leftMulResidual_mono_right {a b c : α} (h : b ≤ c) : a ⇨ₗ b ≤ a ⇨ₗ c :=
  leftMulResidual_mono le_rfl h

@[to_additive]
lemma rightMulResidual_mono_right {a b c : α} (h : b ≤ c) : a ⇨ᵣ b ≤ a ⇨ᵣ c :=
  rightMulResidual_mono le_rfl h

@[to_additive]
lemma leftMulResidual_anti_left {a b c : α} (h : a ≤ b) : b ⇨ₗ c ≤ a ⇨ₗ c :=
  leftMulResidual_mono h le_rfl

@[to_additive]
lemma rightMulResidual_anti_left {a b c : α} (h : a ≤ b) : b ⇨ᵣ c ≤ a ⇨ᵣ c :=
  rightMulResidual_mono h le_rfl

@[to_additive]
lemma one_leftMulResidual {α : Type*} [MulOneClass α] [PartialOrder α] [HasMulResidual α] {a : α} :
  1 ⇨ₗ a = a := eq_of_forall_le_iff <| by simp [le_leftMulResidual_iff]

@[to_additive]
lemma one_rightMulResidual {α : Type*} [MulOneClass α] [PartialOrder α] [HasMulResidual α] {a : α} :
  1 ⇨ᵣ a = a := eq_of_forall_le_iff <| by simp [le_rightMulResidual_iff]

@[to_additive]
lemma mul_leftMulResidual {α : Type*} [Semigroup α] [PartialOrder α] [HasMulResidual α]
    {a b c : α} : a * b ⇨ₗ c = a ⇨ₗ b ⇨ₗ c :=
  eq_of_forall_le_iff <| by simp [le_leftMulResidual_iff, mul_assoc]

@[to_additive]
lemma mul_rightMulResidual {α : Type*} [Semigroup α] [PartialOrder α] [HasMulResidual α]
    {a b c : α} : a * b ⇨ᵣ c = b ⇨ᵣ a ⇨ᵣ c :=
  eq_of_forall_le_iff <| by simp [le_rightMulResidual_iff, mul_assoc]

@[to_additive]
lemma leftMulResidual_rightMulResidual_assoc {α : Type*} [Semigroup α] [PartialOrder α]
    [HasMulResidual α] {a b c : α} : a ⇨ₗ b ⇨ᵣ c = b ⇨ᵣ a ⇨ₗ c :=
  eq_of_forall_le_iff <| by simp [le_leftMulResidual_iff, le_rightMulResidual_iff, mul_assoc]

-- variable {α : Type*} [Mul α] [PartialOrder α] [HasMulResidual α]

-- @[to_additive (attr := simp)]
-- lemma mul_bot [OrderBot α] {a : α} : a * ⊥ = ⊥ := (mul_right_gc a).l_bot

-- @[to_additive (attr := simp)]
-- lemma bot_mul [OrderBot α] {a : α} : ⊥ * a = ⊥ := (mul_left_gc a).l_bot

-- instance (priority := 90) [OrderBot α] : OrderTop α where
--   top := ⊥ ⇨ₗ ⊥
--   le_top := by simp [le_leftMulResidual_iff, mul_bot]

-- @[to_additive]
-- lemma bot_leftMulResidual [BoundedOrder α] {a : α} : ⊥ ⇨ₗ a = ⊤ := by
--   simp [eq_top_iff, le_leftMulResidual_iff, mul_bot]

-- @[to_additive]
-- lemma bot_rightMulResidual [BoundedOrder α] {a : α} : ⊥ ⇨ᵣ a = ⊤ := by
--   simp [eq_top_iff, le_rightMulResidual_iff, bot_mul]

-- @[to_additive]
-- lemma leftMulResidual_top [OrderTop α] {a : α} : a ⇨ₗ ⊤ = ⊤ := (mul_left_gc a).u_top

-- @[to_additive]
-- lemma rightMulResidual_top [OrderTop α] {a : α} : a ⇨ᵣ ⊤ = ⊤ := (mul_right_gc a).u_top

-- @[to_additive]
-- lemma mul_sup {α : Type*} [Mul α] [SemilatticeSup α] [HasMulResidual α] {a b c : α} :
--   a * (b ⊔ c) = a * b ⊔ a * c := (mul_right_gc a).l_sup

-- @[to_additive]
-- lemma sup_mul {α : Type*} [Mul α] [SemilatticeSup α] [HasMulResidual α] {a b c : α} :
--   (a ⊔ b) * c = a * c ⊔ b * c := (mul_left_gc c).l_sup

-- @[to_additive]
-- lemma leftMulResidual_inf {α : Type*} [Mul α] [SemilatticeInf α] [HasMulResidual α] {a b c : α} :
--   a ⇨ₗ b ⊓ c = (a ⇨ₗ b) ⊓ (a ⇨ₗ c) := (mul_left_gc a).u_inf

-- @[to_additive]
-- lemma rightMulResidual_inf {α : Type*} [Mul α] [SemilatticeInf α] [HasMulResidual α] {a b c : α} :
--   a ⇨ᵣ b ⊓ c = (a ⇨ᵣ b) ⊓ (a ⇨ᵣ c) := (mul_right_gc a).u_inf

-- @[to_additive]
-- lemma sup_leftMulResidual {α : Type*} [Mul α] [Lattice α] [HasMulResidual α] {a b c : α} :
--     a ⊔ b ⇨ₗ c = (a ⇨ₗ c) ⊓ (b ⇨ₗ c) :=
--   eq_of_forall_le_iff <| by simp [le_leftMulResidual_iff, mul_sup]

-- @[to_additive]
-- lemma sup_rightMulResidual {α : Type*} [Mul α] [Lattice α] [HasMulResidual α] {a b c : α} :
--     a ⊔ b ⇨ᵣ c = (a ⇨ᵣ c) ⊓ (b ⇨ᵣ c) :=
--   eq_of_forall_le_iff <| by simp [le_rightMulResidual_iff, sup_mul]

-- variable {ι α : Type*} [Mul α] [CompleteLattice α] [HasMulResidual α]

-- @[to_additive]
-- lemma mul_sSup {a : α} {s : Set α} : a * sSup s = ⨆ b ∈ s, a * b := (mul_right_gc a).l_sSup

-- @[to_additive]
-- lemma sSup_mul {a : α} {s : Set α} : sSup s * a = ⨆ b ∈ s, b * a := (mul_left_gc a).l_sSup

-- @[to_additive]
-- lemma mul_iSup {a : α} {f : ι → α} : a * ⨆ i, f i = ⨆ i, a * f i := (mul_right_gc a).l_iSup

-- @[to_additive]
-- lemma iSup_mul {a : α} {f : ι → α} : (⨆ i, f i) * a = ⨆ i, f i * a := (mul_left_gc a).l_iSup

-- @[to_additive]
-- lemma leftMulResidual_sInf {a : α} {s : Set α} : a ⇨ₗ sInf s = ⨅ b ∈ s, a ⇨ₗ b :=
--   (mul_left_gc a).u_sInf

-- @[to_additive]
-- lemma rightMulResidual_sInf {a : α} {s : Set α} : a ⇨ᵣ sInf s = ⨅ b ∈ s, a ⇨ᵣ b :=
--   (mul_right_gc a).u_sInf

-- @[to_additive]
-- lemma leftMulResidual_iInf {a : α} {f : ι → α} : a ⇨ₗ ⨅ i, f i = ⨅ i, a ⇨ₗ f i :=
--   (mul_left_gc a).u_iInf

-- @[to_additive]
-- lemma rightMulResidual_iInf {a : α} {f : ι → α} : a ⇨ᵣ ⨅ i, f i = ⨅ i, a ⇨ᵣ f i :=
--   (mul_right_gc a).u_iInf

-- @[to_additive]
-- lemma sSup_leftMulResidual {a : α} {s : Set α} : sSup s ⇨ₗ a = ⨅ b ∈ s, b ⇨ₗ a :=
--   eq_of_forall_le_iff <| by simp [le_leftMulResidual_iff, mul_sSup]

-- @[to_additive]
-- lemma sSup_rightMulResidual {a : α} {s : Set α} : sSup s ⇨ᵣ a = ⨅ b ∈ s, b ⇨ᵣ a :=
--   eq_of_forall_le_iff <| by simp [le_rightMulResidual_iff, sSup_mul]

-- @[to_additive]
-- lemma iSup_leftMulResidual {a : α} {f : ι → α} : (⨆ i, f i) ⇨ₗ a = ⨅ i, f i ⇨ₗ a :=
--   eq_of_forall_le_iff <| by simp [le_leftMulResidual_iff, mul_iSup]

-- @[to_additive]
-- lemma iSup_rightMulResidual {a : α} {f : ι → α} : (⨆ i, f i) ⇨ᵣ a = ⨅ i, f i ⇨ᵣ a :=
--   eq_of_forall_le_iff <| by simp [le_rightMulResidual_iff, iSup_mul]

-- omit [HasMulResidual α] in
-- @[to_additive]
-- private lemma le_sSup_mul_right_le_iff {a b c : α}
--   (hdist : ∀ (a : α) (s : Set α), sSup s * a = ⨆ b ∈ s, b * a) :
--   a ≤ sSup {d | d * b ≤ c} ↔ a * b ≤ c := by
--   refine ⟨fun h ↦ ?_, (le_sSup ·)⟩
--   trans sSup {d | d * b ≤ c} * b
--   · rw [← sup_of_le_right h, ← sSup_pair, hdist, ← sSup_image]
--     simp
--   · simp [hdist]

-- omit [HasMulResidual α] in
-- @[to_additive]
-- private lemma le_sSup_mul_left_le_iff {a b c : α}
--   (hdist : ∀ (a : α) (s : Set α), a * sSup s = ⨆ b ∈ s, a * b) :
--   a ≤ sSup {d | b * d ≤ c} ↔ b * a ≤ c := by
--   refine ⟨fun h ↦ ?_, (le_sSup ·)⟩
--   trans b * sSup {d | b * d ≤ c}
--   · rw [← sup_of_le_right h, ← sSup_pair, hdist, ← sSup_image]
--     simp
--   · simp [hdist]

-- @[to_additive]
-- lemma leftMulResidual_eq_sSup {a b : α} : a ⇨ₗ b = sSup {c | c * a ≤ b} := by
--   apply eq_of_forall_le_iff
--   grind [le_leftMulResidual_iff, le_sSup_mul_right_le_iff, sSup_mul]

-- @[to_additive]
-- lemma rightMulResidual_eq_sSup {a b : α} : a ⇨ᵣ b = sSup {c | a * c ≤ b} := by
--   apply eq_of_forall_le_iff
--   grind [le_rightMulResidual_iff, le_sSup_mul_left_le_iff, mul_sSup]

-- /-- Construct multiplicative residuals on a complete lattice equipped with a multiplication
-- distributing over `sSup`. -/
-- @[to_additive (attr := implicit_reducible) /-- Construct additive residuals on a complete lattice
-- equipped with an addition distributing over `sSup`. -/]
-- protected def ofSSupDistrib {α : Type*} [Mul α] [CompleteLattice α]
--     (hl : ∀ (a : α) (s : Set α), a * sSup s = ⨆ b ∈ s, a * b)
--     (hr : ∀ (a : α) (s : Set α), sSup s * a = ⨆ b ∈ s, b * a) : HasMulResidual α where
--   leftMulResidual a b := sSup {c | c * a ≤ b}
--   le_leftMulResidual_iff := private_decl% (le_sSup_mul_right_le_iff hr)
--   rightMulResidual a b := sSup {c | a * c ≤ b}
--   le_rightMulResidual_iff := private_decl% (le_sSup_mul_left_le_iff hl)

-- end HasMulResidual

-- /-- An additive quantale is an additive semigroup distributing over a complete lattice. -/
-- @[deprecated "use `HasAddResidual` via `HasAddResidual.ofSSupDistrib` instead"
--   (since := "2026-11-29")]
-- class IsAddQuantale (α : Type*) [AddSemigroup α] [CompleteLattice α] where
--   /-- Addition is distributive over join in a quantale -/
--   protected add_sSup_distrib (x : α) (s : Set α) : x + sSup s = ⨆ y ∈ s, x + y
--   /-- Addition is distributive over join in a quantale -/
--   protected sSup_add_distrib (s : Set α) (y : α) : sSup s + y = ⨆ x ∈ s, x + y

-- /-- A quantale is a semigroup distributing over a complete lattice. -/
-- @[to_additive (attr := deprecated "use `HasMulResidual` via `HasMulResidual.ofSSupDistrib` instead"
--   (since := "2026-11-29"))]
-- class IsQuantale (α : Type*) [Semigroup α] [CompleteLattice α] where
--   /-- Multiplication is distributive over join in a quantale -/
--   protected mul_sSup_distrib (x : α) (s : Set α) : x * sSup s = ⨆ y ∈ s, x * y
--   /-- Multiplication is distributive over join in a quantale -/
--   protected sSup_mul_distrib (s : Set α) (y : α) : sSup s * y = ⨆ x ∈ s, x * y

-- variable {α ι : Type*} [Semigroup α] [CompleteLattice α] [HasMulResidual α]
-- variable {x y z : α} {s : Set α} {f : ι → α}

-- @[to_additive (attr := deprecated HasMulResidual.mul_sSup +typeChanged (since := "2026-11-29"))]
-- theorem mul_sSup_distrib : x * sSup s = ⨆ y ∈ s, x * y := HasMulResidual.mul_sSup

-- @[to_additive (attr := deprecated HasMulResidual.sSup_mul +typeChanged (since := "2026-11-29"))]
-- theorem sSup_mul_distrib : sSup s * x = ⨆ y ∈ s, y * x := HasMulResidual.sSup_mul

-- namespace Quantale

-- open HasMulResidual

-- /-- Left- and right-residuation operators on a quantale are similar to the Heyting
-- operator on complete lattices, but for a non-commutative logic.
-- I.e. `x ≤ y ⇨ₗ z ↔ x * y ≤ z` or alternatively `x ⇨ₗ y = sSup { z | z * x ≤ y }`. -/
-- @[to_additive
-- (attr := deprecated leftMulResidual +typeChanged (since := "2026-11-29"))
-- /-- Left- and right- residuation operators on an additive quantale are similar
-- to the Heyting operator on complete lattices, but for a non-commutative logic.
-- I.e. `x ≤ y ⇨ₗ z ↔ x + y ≤ z` or alternatively `x ⇨ₗ y = sSup { z | z + x ≤ y }`. -/]
-- def leftMulResiduation (x y : α) := leftMulResidual x y

-- /-- Left- and right- residuation operators on a quantale are similar to the Heyting
-- operator on complete lattices, but for a non-commutative logic.
-- I.e. `x ≤ y ⇨ᵣ z ↔ y * x ≤ z` or alternatively `x ⇨ₗ y = sSup { z | x * z ≤ y }`. -/
-- @[to_additive
-- (attr := deprecated rightMulResidual +typeChanged (since := "2026-11-29"))
-- /-- Left- and right- residuation operators on an additive quantale are similar
-- to the Heyting operator on complete lattices, but for a non-commutative logic.
-- I.e. `x ≤ y ⇨ᵣ z ↔ y + x ≤ z` or alternatively `x ⇨ₗ y = sSup { z | x + z ≤ y }`." -/]
-- def rightMulResiduation (x y : α) := rightMulResidual x y

-- @[to_additive (attr := deprecated mul_iSup +typeChanged (since := "2026-11-29"))]
-- theorem mul_iSup_distrib : x * ⨆ i, f i = ⨆ i, x * f i := mul_iSup

-- @[to_additive (attr := deprecated iSup_mul +typeChanged (since := "2026-11-29"))]
-- theorem iSup_mul_distrib : (⨆ i, f i) * x = ⨆ i, f i * x := iSup_mul

-- @[to_additive (attr := deprecated mul_sup +typeChanged (since := "2026-11-29"))]
-- theorem mul_sup_distrib : x * (y ⊔ z) = (x * y) ⊔ (x * z) := mul_sup

-- @[to_additive (attr := deprecated sup_mul +typeChanged (since := "2026-11-29"))]
-- theorem sup_mul_distrib : (x ⊔ y) * z = (x * z) ⊔ (y * z) := sup_mul

-- @[to_additive (attr := deprecated le_leftMulResidual_iff +typeChanged (since := "2026-11-29"))]
-- theorem leftMulResiduation_le_iff_mul_le : x ≤ y ⇨ₗ z ↔ x * y ≤ z := le_leftMulResidual_iff

-- @[to_additive (attr := deprecated le_rightMulResidual_iff +typeChanged (since := "2026-11-29"))]
-- theorem rightMulResiduation_le_iff_mul_le : x ≤ y ⇨ᵣ z ↔ y * x ≤ z := le_rightMulResidual_iff

-- section Zero

-- @[to_additive (attr := deprecated HasMulResidual.bot_mul +typeChanged (since := "2026-11-29"))]
-- theorem bot_mul : ⊥ * x = ⊥ := HasMulResidual.bot_mul

-- @[to_additive (attr := deprecated HasMulResidual.mul_bot +typeChanged (since := "2026-11-29"))]
-- theorem mul_bot : x * ⊥ = ⊥ := HasMulResidual.mul_bot
-- end Zero

-- end Quantale
