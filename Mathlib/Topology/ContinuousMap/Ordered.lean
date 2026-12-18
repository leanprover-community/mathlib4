/-
Copyright (c) 2021 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Shing Tak Lam
-/
module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.ProjIcc

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Bundled continuous maps into orders, with order-compatible topology
-/

@[expose] public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace ContinuousMap

/-!
We now set up the partial order and lattice structure (given by pointwise min and max)
on continuous functions.
-/

instance partialOrder [PartialOrder Y] : PartialOrder C(X, Y) := fast_instance%
  PartialOrder.lift (fun f => f.toFun) (fun f g _ => by aesop)

theorem le_def [PartialOrder Y] {f g : C(X, Y)} : f ≤ g ↔ ∀ a, f a ≤ g a :=
  Pi.le_def

theorem lt_def [PartialOrder Y] {f g : C(X, Y)} : f < g ↔ (∀ a, f a ≤ g a) ∧ ∃ a, f a < g a :=
  Pi.lt_def

section SemilatticeSup
variable [SemilatticeSup Y] [ContinuousSup Y]

instance sup : Max C(X, Y) where max f g := { toFun := fun a ↦ f a ⊔ g a }

@[simp, norm_cast] lemma coe_sup (f g : C(X, Y)) : ⇑(f ⊔ g) = ⇑f ⊔ g := rfl

@[simp] lemma sup_apply (f g : C(X, Y)) (a : X) : (f ⊔ g) a = f a ⊔ g a := rfl

instance semilatticeSup : SemilatticeSup C(X, Y) := fast_instance%
  DFunLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

lemma sup'_apply {ι : Type*} {s : Finset ι} (H : s.Nonempty) (f : ι → C(X, Y)) (a : X) :
    s.sup' H f a = s.sup' H fun i ↦ f i a :=
  Finset.apply_sup'_eq_sup'_comp H (fun g : C(X, Y) ↦ g a) fun _ _ ↦ rfl

@[simp, norm_cast]
lemma coe_sup' {ι : Type*} {s : Finset ι} (H : s.Nonempty) (f : ι → C(X, Y)) :
    ⇑(s.sup' H f) = s.sup' H fun i ↦ ⇑(f i) := by ext; simp [sup'_apply]

end SemilatticeSup

section SemilatticeInf
variable [SemilatticeInf Y] [ContinuousInf Y]

instance inf : Min C(X, Y) where min f g := { toFun := fun a ↦ f a ⊓ g a }

@[simp, norm_cast] lemma coe_inf (f g : C(X, Y)) : ⇑(f ⊓ g) = ⇑f ⊓ g := rfl

@[simp] lemma inf_apply (f g : C(X, Y)) (a : X) : (f ⊓ g) a = f a ⊓ g a := rfl

instance semilatticeInf : SemilatticeInf C(X, Y) := fast_instance%
  DFunLike.coe_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

lemma inf'_apply {ι : Type*} {s : Finset ι} (H : s.Nonempty) (f : ι → C(X, Y)) (a : X) :
    s.inf' H f a = s.inf' H fun i ↦ f i a :=
  Finset.apply_inf'_eq_inf'_comp H (fun g : C(X, Y) ↦ g a) fun _ _ ↦ rfl

@[simp, norm_cast]
lemma coe_inf' {ι : Type*} {s : Finset ι} (H : s.Nonempty) (f : ι → C(X, Y)) :
    ⇑(s.inf' H f) = s.inf' H fun i ↦ ⇑(f i) := by ext; simp [inf'_apply]

end SemilatticeInf

instance [Lattice Y] [TopologicalLattice Y] : Lattice C(X, Y) where

-- TODO transfer this lattice structure to `BoundedContinuousFunction`

section Extend

variable [LinearOrder X] [OrderTopology X] {a b : X} (h : a ≤ b)

/-- Extend a continuous function `f : C(Set.Icc a b, Y)` to a function `f : C(X, Y)`. -/
def IccExtend (f : C(Set.Icc a b, Y)) : C(X, Y) where
  toFun := Set.IccExtend h f

@[simp]
theorem coe_IccExtend (f : C(Set.Icc a b, Y)) :
    ((IccExtend h f : C(X, Y)) : X → Y) = Set.IccExtend h f :=
  rfl

end Extend

end ContinuousMap
