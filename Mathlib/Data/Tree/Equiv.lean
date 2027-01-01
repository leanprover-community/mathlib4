/-
Copyright (c) 2027 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim
-/
module

public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Tree.Basic

/-!
# Equivalences involving `BinaryTree`

This file defines some additional constructive equivalences using `Encodable` and the pairing
function on `ℕ`.
-/

@[expose] public section

open BinaryTree
open Nat

namespace Equiv

/-- An equivalence between `α` and `β` generates an equivalence between `List α` and `List β`. -/
def binaryTreeEquivOfEquiv {α β} (e : α ≃ β) : BinaryTree α ≃ BinaryTree β where
  toFun := BinaryTree.map e
  invFun := BinaryTree.map e.symm
  left_inv l := by rw [← comp_map, e.symm_comp_self, id_map]
  right_inv l := by rw [← comp_map, e.self_comp_symm, id_map]

end Equiv

namespace Encodable

variable {α : Type*} [Encodable α]

/-- Explicit encoding function for `BinaryTree α` -/
def encodeBinaryTree : BinaryTree α → ℕ
  | nil => 0
  | node v l r => succ (pair (encode v) (pair (encodeBinaryTree l) (encodeBinaryTree r)))

/-- Explicit decoding function for `BinaryTree α` -/
def decodeBinaryTree : ℕ → Option (BinaryTree α)
  | 0 => some nil
  | succ v =>
    match unpair v, unpair_right_le v with
    | (v₁, v'), _ =>
      match unpair v', unpair_left_le v', unpair_right_le v' with
      | (v₂, v₃), _, _ =>
        .node <$> decode (α := α) v₁ <*> decodeBinaryTree v₂ <*> decodeBinaryTree v₃

@[simp]
theorem decodeBinaryTree_encodeBinaryTree_eq_self (t : BinaryTree α) :
    decodeBinaryTree (encodeBinaryTree t) = some t := by
  induction t <;> simp [encodeBinaryTree, decodeBinaryTree, unpair_pair, encodek, *]

/-- If `α` is encodable, then so is `BinaryTree α`. -/
instance _root_.BinaryTree.encodable : Encodable (BinaryTree α) :=
  ⟨encodeBinaryTree, decodeBinaryTree, decodeBinaryTree_encodeBinaryTree_eq_self⟩

instance _root_.BinaryTree.countable {α : Type*} [Countable α] : Countable (BinaryTree α) := by
  have := Encodable.ofCountable α
  infer_instance

@[simp]
theorem encode_binaryTree_nil : encode (@nil α) = 0 :=
  rfl

@[simp]
theorem encode_binaryTree_node (v : α) (l r : BinaryTree α) :
    encode (node v l r) = succ (pair (encode v) (pair (encodeBinaryTree l) (encodeBinaryTree r))) :=
  rfl

@[simp]
theorem decode_binaryTree_zero : decode (α := BinaryTree α) 0 = some nil :=
  show decodeBinaryTree 0 = some nil by rw [decodeBinaryTree]

@[simp]
theorem decode_binaryTree_succ (v : ℕ) :
    decode (α := BinaryTree α) (succ v) =
      .node <$> decode (α := α) v.unpair.1 <*> decodeBinaryTree v.unpair.2.unpair.1 <*>
        decodeBinaryTree v.unpair.2.unpair.2 :=
  show decodeBinaryTree (succ v) = _ by
    rcases e : unpair v with ⟨v₁, v'⟩
    rcases e' : unpair v' with ⟨v₂, v₃⟩
    simp [decodeBinaryTree, e, e']

theorem numNodes_le_encode : ∀ t : BinaryTree α, numNodes t ≤ encode t
  | nil => Nat.zero_le _
  | node _ l r => succ_le_succ <|
    (add_le_add (numNodes_le_encode l) (numNodes_le_encode r)).trans <|
    (add_le_pair _ _).trans (right_le_pair _ _)

end Encodable

namespace Denumerable

variable {α : Type*} [Denumerable α]

open Encodable

theorem denumerable_binaryTree_aux : ∀ n : ℕ, ∃ a ∈ @decodeBinaryTree α _ n, encodeBinaryTree a = n
  | 0 => by rw [decodeBinaryTree]; exact ⟨_, rfl, rfl⟩
  | succ v => by
    rcases e : unpair v with ⟨v₁, v'⟩
    have h := unpair_right_le v
    rw [e] at h
    rcases e' : unpair v' with ⟨v₂, v₃⟩
    have h' := unpair_add_le v'
    rw [e'] at h'
    have := h'.trans h
    rcases denumerable_binaryTree_aux v₂ with ⟨l, hl₁, hl₂⟩
    rcases denumerable_binaryTree_aux v₃ with ⟨r, hr₁, hr₂⟩
    rw [Option.mem_def] at hl₁ hr₁
    use node (ofNat α v₁) l r
    simp [decodeBinaryTree, e, e', hl₂, hl₁, hr₂, hr₁, encodeBinaryTree,
      pair_eq_of_unpair_eq e', pair_eq_of_unpair_eq e]

/-- If `α` is denumerable, then so is `BinaryTree α`. -/
instance denumerableBinaryTree : Denumerable (BinaryTree α) :=
  ⟨denumerable_binaryTree_aux⟩

@[simp]
theorem binaryTree_ofNat_zero : ofNat (BinaryTree α) 0 = nil := by
  rw [← @encode_binaryTree_nil α, ofNat_encode]

@[simp]
theorem binaryTree_ofNat_succ (v : ℕ) :
    ofNat (BinaryTree α) (succ v) = node (ofNat _ v.unpair.1)
      (ofNat _ v.unpair.2.unpair.1) (ofNat _ v.unpair.2.unpair.2) :=
  ofNat_of_decode <|
    show decodeBinaryTree (succ v) = _ by
      rcases e : unpair v with ⟨v₁, v'⟩
      rcases e' : unpair v' with ⟨v₂, v₃⟩
      simp [decodeBinaryTree, e, e',
        show decodeBinaryTree v₂ = decode (α := BinaryTree α) v₂ from rfl,
        show decodeBinaryTree v₃ = decode (α := BinaryTree α) v₃ from rfl]

end Denumerable

namespace Equiv

/-- `BinaryTree ℕ` is equivalent to `ℕ`. -/
def binaryTreeNatEquivNat : BinaryTree ℕ ≃ ℕ :=
  Denumerable.eqv _

/-- If `α` is equivalent to `ℕ`, then `BinaryTree α` is equivalent to `α`. -/
def binaryTreeEquivSelfOfEquivNat {α : Type*} (e : α ≃ ℕ) : BinaryTree α ≃ α :=
  calc
    BinaryTree α ≃ BinaryTree ℕ := binaryTreeEquivOfEquiv e
    _ ≃ ℕ := binaryTreeNatEquivNat
    _ ≃ α := e.symm

end Equiv
