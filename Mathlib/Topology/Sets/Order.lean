/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Topology.Sets.Closeds

/-!
# Clopen upper sets

In this file we define the type of clopen upper sets.
-/

@[expose] public section

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [LE X]

/-! ## Compact open sets -/

/-- The type of clopen upper sets of a topological space. -/
structure ClopenUpperSet (α : Type*) [TopologicalSpace α] [LE α] extends Clopens α where
  upper' : IsUpperSet carrier

namespace ClopenUpperSet

instance : SetLike (ClopenUpperSet X) X where
  coe s := s.carrier
  coe_injective s t h := by
    obtain ⟨⟨_, _⟩, _⟩ := s
    obtain ⟨⟨_, _⟩, _⟩ := t
    congr

instance : PartialOrder (ClopenUpperSet X) := .ofSetLike (ClopenUpperSet X)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : ClopenUpperSet X) : Set X := s

initialize_simps_projections ClopenUpperSet (carrier → coe, as_prefix coe)

theorem upper (s : ClopenUpperSet X) : IsUpperSet (s : Set X) :=
  s.upper'

theorem isClopen (s : ClopenUpperSet X) : IsClopen (s : Set X) :=
  s.isClopen'

/-- Reinterpret an upper clopen as an upper set. -/
@[simps]
def toUpperSet (s : ClopenUpperSet X) : UpperSet X :=
  ⟨s, s.upper⟩

@[ext]
protected theorem ext {s t : ClopenUpperSet X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Clopens X) (h) : (mk s h : Set X) = s :=
  rfl

instance : Max (ClopenUpperSet X) :=
  ⟨fun s t => ⟨s.toClopens ⊔ t.toClopens, s.upper.union t.upper⟩⟩

instance : Min (ClopenUpperSet X) :=
  ⟨fun s t => ⟨s.toClopens ⊓ t.toClopens, s.upper.inter t.upper⟩⟩

instance : IsMemInf (ClopenUpperSet X) X where

instance : IsMemSup (ClopenUpperSet X) X where

instance : Top (ClopenUpperSet X) :=
  ⟨⟨⊤, isUpperSet_univ⟩⟩

instance : Bot (ClopenUpperSet X) :=
  ⟨⟨⊥, isUpperSet_empty⟩⟩

instance : Lattice (ClopenUpperSet X) :=
  SetLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : BoundedOrder (ClopenUpperSet X) :=
  BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ => id) rfl rfl

@[simp]
theorem coe_sup (s t : ClopenUpperSet X) : (↑(s ⊔ t) : Set X) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem coe_inf (s t : ClopenUpperSet X) : (↑(s ⊓ t) : Set X) = ↑s ∩ ↑t :=
  rfl

@[simp]
theorem coe_top : (↑(⊤ : ClopenUpperSet X) : Set X) = univ :=
  rfl

@[simp]
theorem coe_bot : (↑(⊥ : ClopenUpperSet X) : Set X) = ∅ :=
  rfl

instance : Inhabited (ClopenUpperSet X) :=
  ⟨⊥⟩

end ClopenUpperSet
