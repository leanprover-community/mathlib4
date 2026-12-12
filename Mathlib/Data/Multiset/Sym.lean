/-
Copyright (c) 2023 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller
-/
module

public import Mathlib.Data.List.Sym

set_option doc.verso true
set_option doc.verso.module false
set_option doc.verso.suggestions false

/-! # Unordered tuples of elements of a multiset

Defines `Multiset.sym` and the specialized `Multiset.sym2` for computing multisets of all
unordered n-tuples from a given multiset. These are multiset versions of `Nat.multichoose`.

## Main declarations

* `Multiset.sym2`: `xs.sym2` is the multiset of all unordered pairs of elements from `xs`,
  with multiplicity. The multiset's values are in `Sym2 α`.

## TODO

* Once `List.Perm.sym` is defined, define
  ```lean
  protected def sym (n : Nat) (m : Multiset α) : Multiset (Sym α n) :=
    m.liftOn (fun xs => xs.sym n) (List.perm.sym n)
  ```
  and then use this to remove the `DecidableEq` assumption from `Finset.sym`.
-/

@[expose] public section

namespace Multiset

variable {α β : Type*}

section Sym2

/-- `m.sym2` is the multiset of all unordered pairs of elements from `m`, with multiplicity.
If `m` has no duplicates then neither does `m.sym2`. -/
protected def sym2 (m : Multiset α) : Multiset (Sym2 α) :=
  m.liftOn (fun xs => xs.sym2) fun _ _ h => by rw [coe_eq_coe]; exact h.sym2

@[simp] theorem sym2_coe (xs : List α) : (xs : Multiset α).sym2 = xs.sym2 := rfl

@[simp]
theorem sym2_eq_zero_iff {m : Multiset α} : m.sym2 = 0 ↔ m = 0 :=
  m.inductionOn fun xs => by simp

@[simp]
theorem sym2_zero : (0 : Multiset α).sym2 = 0 := rfl

theorem sym2_cons (a : α) (m : Multiset α) :
    (m.cons a).sym2 = ((m.cons a).map <| fun b => s(a, b)) + m.sym2 :=
  m.inductionOn fun _ => rfl

theorem sym2_map (f : α → β) (m : Multiset α) :
    (m.map f).sym2 = m.sym2.map (Sym2.map f) :=
  m.inductionOn fun xs => by simp [List.sym2_map]

theorem mk_mem_sym2_iff {m : Multiset α} {a b : α} :
    s(a, b) ∈ m.sym2 ↔ a ∈ m ∧ b ∈ m :=
  m.inductionOn fun xs => by simp [List.mk_mem_sym2_iff]

theorem mem_sym2_iff {m : Multiset α} {z : Sym2 α} :
    z ∈ m.sym2 ↔ ∀ y ∈ z, y ∈ m :=
  m.inductionOn fun xs => by simp [List.mem_sym2_iff]

lemma setOfPred_mem_sym2 {m : Multiset α} :
    {z : Sym2 α | z ∈ m.sym2} = {x : α | x ∈ m}.sym2 :=
  Set.ext fun z ↦ z.ind fun a b => by simp [mk_mem_sym2_iff]

@[deprecated (since := "2026-07-09")] alias setOf_mem_sym2 := setOfPred_mem_sym2

protected theorem Nodup.sym2 {m : Multiset α} (h : m.Nodup) : m.sym2.Nodup :=
  m.inductionOn (fun _ h => List.Nodup.sym2 h) h

/-- If `x` occurs `n` times in `m`, then `s(x, x)` occurs `Nat.choose (n + 1) 2` times in `m.sym2`.
Each occurrence of `x` can be paired with itself. -/
theorem count_mk_self_sym2 [DecidableEq α] (m : Multiset α) (x : α) :
    count s(x, x) m.sym2 = Nat.choose (count x m + 1) 2 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [sym2_cons, count_cons]
    obtain rfl | hxa := eq_or_ne x a
    · simp only [map_cons, cons_add, count_cons_self, count_add, ↓reduceIte, ih]
      have : count s(x, x) (map (s(x, ·)) s) = count x s :=
        count_map_eq_count' (Sym2.mkEmbedding x) s (Sym2.mkEmbedding x).injective x
      rw [this, Nat.choose_succ_succ' (count x s + 1) 1, Nat.choose_one_right]
      grind
    · aesop

open scoped List in
@[simp, mono]
theorem sym2_mono {m m' : Multiset α} (h : m ≤ m') : m.sym2 ≤ m'.sym2 := by
  induction m, m' using Quotient.inductionOn₂ with | _ xs ys
  suffices xs <+~ ys from this.sym2
  simpa only [quot_mk_to_coe, coe_le, sym2_coe] using h

theorem monotone_sym2 : Monotone (Multiset.sym2 : Multiset α → _) := fun _ _ => sym2_mono

theorem injective_sym2 : Function.Injective (Multiset.sym2 : Multiset α → _) := by
  classical
  intro s t h
  ext x
  refine (strictMono_nat_of_lt_succ (f := fun n ↦ (n + 1).choose 2) (by grind)).injective ?_
  rw [← count_mk_self_sym2 s x, ← count_mk_self_sym2 t x, h]

theorem strictMono_sym2 : StrictMono (Multiset.sym2 : Multiset α → _) :=
  monotone_sym2.strictMono_of_injective injective_sym2

theorem card_sym2 {m : Multiset α} :
    Multiset.card m.sym2 = Nat.choose (Multiset.card m + 1) 2 := by
  refine m.inductionOn fun xs => ?_
  simp [List.length_sym2]

theorem dedup_sym2 [DecidableEq α] (m : Multiset α) : m.sym2.dedup = m.dedup.sym2 :=
  m.inductionOn fun xs => by simp [List.dedup_sym2]

end Sym2

end Multiset
