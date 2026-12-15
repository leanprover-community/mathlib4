/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib

/-!
# Necklace

## Main definitions

* `FooBar`

## Main statements

* `fooBar_unique`

## Notation



## Implementation details



## References

* [F. Bar, *Quuxes*][bibkey]

## Tags

Foobars, barfoos
-/

public section

namespace List

variable {α β : Type*} {l l₁ l₂ l₃ : List α} {n : ℕ}

/-- TODO doc
-/
def IsNecklace (l₁ l₂ : List α) : Prop := l₁ ~r l₂ ∨ l₁ ~r l₂.reverse

@[inherit_doc List.IsNecklace]
infixr:50 " ~rf " => List.IsNecklace

instance isNecklaceDecidable [DecidableEq α] (l₁ l₂ : List α) : Decidable (l₁ ~rf l₂) :=
  inferInstanceAs (Decidable (l₁ ~r l₂ ∨ l₁ ~r l₂.reverse))

namespace IsNecklace

@[refl] theorem refl (l : List α) : l ~rf l := .inl <| .refl l

theorem rfl {l : List α} : l ~rf l := .refl _

@[symm] theorem symm (h : l₁ ~rf l₂) : l₂ ~rf l₁ :=
  h.imp .symm (reverse_reverse l₂ ▸ ·.reverse.symm)

theorem comm : l₁ ~rf l₂ ↔ l₂ ~rf l₁ := ⟨.symm, .symm⟩

@[trans] theorem trans : l₁ ~rf l₂ → l₂ ~rf l₃ → l₁ ~rf l₃
  | .inl h₁, .inl h₂ => .inl <| h₁.trans h₂
  | .inl h₁, .inr h₂ => .inr <| h₁.trans h₂
  | .inr h₁, .inl h₂ => .inr <| h₁.trans h₂.reverse
  | .inr h₁, .inr h₂ => .inl <| h₁.trans <| List.reverse_reverse l₃ ▸ h₂.reverse

instance : IsEquiv (List α) IsNecklace where
  refl := .refl
  symm _ _ := .symm
  trans _ _ _ := .trans

/-- The relation `List.IsNecklace l l'` forms a `Setoid` of necklaces. -/
def setoid (α : Type*) : Setoid (List α) where
  r := IsNecklace
  iseqv := .of_isEquiv IsNecklace

theorem perm (h : l₁ ~rf l₂) : l₁ ~ l₂ :=
  h.elim IsRotated.perm (·.perm.trans <| reverse_perm l₂)

theorem nodup_iff (h : l₁ ~rf l₂) : Nodup l₁ ↔ Nodup l₂ := h.perm.nodup_iff

theorem mem_iff (h : l₁ ~rf l₂) {a : α} : a ∈ l₁ ↔ a ∈ l₂ := h.perm.mem_iff

theorem length_eq (h : l₁ ~rf l₂) : l₁.length = l₂.length := h.perm.length_eq

theorem map (h : l₁ ~rf l₂) (f : α → β) : map f l₁ ~rf map f l₂ :=
  h.imp (fun h => h.map f) fun h => map_reverse ▸ h.map f

end IsNecklace

@[simp] theorem isNecklace_nil_iff {l : List α} : l ~rf [] ↔ l = [] :=
  ⟨fun h => length_eq_zero_iff.mp h.length_eq, fun h => h ▸ .rfl⟩

@[simp] theorem isNecklace_rotate : l ~rf l.rotate n :=
  .inl ⟨n, rfl⟩

@[simp] theorem isNecklace_reverse : l ~rf l.reverse :=
  .inr ((reverse_reverse l).symm ▸ .refl l)

theorem isNecklace_reverse_rotate : l ~rf (l.rotate n).reverse :=
  isNecklace_rotate.trans isNecklace_reverse

-- move this lemma later
theorem isRotated_iff_mod' {l' : List α} (hl : 0 < l.length) :
    l ~r l' ↔ ∃ n < l.length, l.rotate n = l' := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun ⟨n, _, h⟩ => ⟨n, h⟩⟩
  use n % l.length, n.mod_lt hl, rotate_mod _ _ |>.trans hn

theorem isNecklace_iff (hl₁ : 0 < l₁.length) : l₁ ~rf l₂ ↔
    ∃ n < l₁.length, l₁.rotate n = l₂ ∨ l₁.rotate n = l₂.reverse := by
  refine ⟨?_, fun ⟨n, hn, h⟩ => h.imp (⟨n, ·⟩) (⟨n, ·⟩)⟩
  rintro (h | h) <;> rw [isRotated_iff_mod' hl₁] at h <;> grind

end List

open List

/-- TODO doc -/
@[expose] def Necklace (α : Type*) : Type _ :=
  Quotient (IsNecklace.setoid α)

namespace Necklace

variable {α : Type*}

/-- TODO doc -/
@[coe] def ofList : List α → Necklace α :=
  Quot.mk _

instance : Coe (List α) (Necklace α) :=
  ⟨ofList⟩

@[simp] theorem coe_eq_coe {l₁ l₂ : List α} : (l₁ : Necklace α) = (l₂ : Necklace α) ↔ l₁ ~rf l₂ :=
  Quotient.eq

@[simp] theorem mk''_eq_coe (l : List α) : ⟦l⟧ = (l : Necklace α) := by rfl

/-- The unique empty necklace. -/
def nil : Necklace α := ([] : List α)

instance : EmptyCollection (Necklace α) := ⟨nil⟩

-- @[simp] theorem nil_eq_empty : @nil α = ∅ := rfl

@[simp] theorem coe_eq_empty (l : List α) : (l : Necklace α) = ∅ ↔ l = [] :=
  coe_eq_coe.trans isNecklace_nil_iff

instance : Inhabited (Necklace α) :=
  ⟨∅⟩

/-- An induction principle for `Necklace`. Use as `induction s`. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {motive : Necklace α → Prop} (s : Necklace α)
    (nil : motive nil) (cons : ∀ (a) (l : List α), motive l → motive (a :: l)) : motive s :=
  s.inductionOn fun l => l.recOn nil cons

/-- For `x : α`, `s : Necklace α`, `x ∈ s` indicates that `x` occurs at least once in `s`. -/
def Mem (s : Necklace α) (a : α) : Prop :=
  s.liftOn (a ∈ ·) fun _ _ e => propext e.mem_iff

instance : Membership α (Necklace α) := ⟨Mem⟩

@[simp] theorem mem_coe_iff {a : α} {l : List α} : a ∈ (l : Necklace α) ↔ a ∈ l := Iff.rfl

@[simp] theorem notMem_empty (a : α) : a ∉ (∅ : Necklace α) := List.not_mem_nil

instance [DecidableEq α] : DecidableEq (Necklace α) := fun s₁ s₂ =>
  Quotient.recOnSubsingleton₂ s₁ s₂ fun l₁ l₂ => decidable_of_iff' (l₁ ~rf l₂) (by simp)

instance [DecidableEq α] (x : α) (s : Necklace α) : Decidable (x ∈ s) :=
  Quotient.recOnSubsingleton s fun l => decidable_of_iff' (x ∈ l) (by rfl)

/-- The length of the `s : Necklace α`, which is the number of elements, counting duplicates. -/
def length (s : Necklace α) : ℕ :=
  s.liftOn List.length fun _ _ => IsNecklace.length_eq

@[simp] theorem length_empty : length (∅ : Necklace α) = 0 := by rfl

@[simp] theorem length_coe (l : List α) : length (l : Necklace α) = l.length := by rfl

/-- The `s : Necklace α` contains no duplicates. -/
def Nodup (s : Necklace α) : Prop := s.liftOn List.Nodup fun _ _ e => propext e.nodup_iff

@[simp] theorem nodup_empty : Nodup (∅ : Necklace α) := nodup_nil

@[simp] theorem nodup_coe_iff {l : List α} : Nodup (l : Necklace α) ↔ l.Nodup := Iff.rfl

/-- The lift of `List.map`. -/
def map {β : Type*} (f : α → β) : Necklace α → Necklace β :=
  Quotient.map' (List.map f) fun _ _ h => h.map _

@[simp] theorem map_empty {β : Type*} (f : α → β) : map f ∅ = ∅ := by rfl

@[simp] theorem map_coe {β : Type*} (f : α → β) (l : List α) : map f l = List.map f l := by rfl

@[simp] theorem map_eq_empty {β : Type*} (f : α → β) (s : Necklace α) : map f s = ∅ ↔ s = ∅ :=
  s.inductionOn (by simp)

@[simp] theorem mem_map {β : Type*} {f : α → β} {b : β} {s : Necklace α} :
    b ∈ s.map f ↔ ∃ a, a ∈ s ∧ f a = b :=
  s.inductionOn (by simp)

/-- The `s : Necklace α` as a `Multiset α`. -/
def toMultiset (s : Necklace α) : Multiset α :=
  Quotient.liftOn' s (↑) fun _ _ h => Multiset.coe_eq_coe.mpr h.perm

@[simp] theorem toMultiset_empty : (∅ : Necklace α).toMultiset = (∅ : Multiset α) := by rfl

@[simp] theorem toMultiset_coe (l : List α) : (l : Necklace α).toMultiset = l := by rfl

@[simp] theorem card_toMultiset (s : Necklace α) : s.toMultiset.card = s.length :=
  s.inductionOn (by simp)

@[simp] theorem toMultiset_eq_nil {s : Necklace α} : s.toMultiset = 0 ↔ s = ∅ :=
  s.inductionOn (by simp)

/-- The `s : Necklace α` as a `Finset α`. -/
def toFinset [DecidableEq α] (s : Necklace α) : Finset α :=
  s.toMultiset.toFinset

@[simp] theorem toFinset_coe [DecidableEq α] (l : List α) : toFinset l = l.toFinset := by rfl

@[simp] theorem toFinset_empty [DecidableEq α] : (∅ : Necklace α).toFinset = ∅ := by rfl

@[simp] theorem toFinset_eq_empty [DecidableEq α] {s : Necklace α} : s.toFinset = ∅ ↔ s = ∅ :=
  s.inductionOn (by simp)

@[simp] theorem mem_toFinset [DecidableEq α] (s : Necklace α) (a : α) : a ∈ s.toFinset ↔ a ∈ s :=
  s.inductionOn (by simp)

/-- TODO doc -/
unsafe instance [Repr α] : Repr (Necklace α) :=
  ⟨fun s _ => "nl[" ++ Std.Format.joinSep (s.map repr).unquot ", " ++ "]"⟩

/--
info: nl[3, 1, 2]
-/
#guard_msgs in
#eval ([1, 2, 3].rotate 2 : Necklace ℕ)

/-- `chain R s` means that `R` holds between adjacent elements of `s`.

`chain R ([a, b, c] : Necklace α) ↔ (R a b ∧ R b c ∧ R c a) ∨ (R a c ∧ R c b ∧ R b a)` -/
def Chain (r : α → α → Prop) (s : Necklace α) : Prop :=
  s.liftOn' (fun l => Cycle.Chain r l ∨ Cycle.Chain r l.reverse)
    fun l₁ l₂ (h : l₁ ~rf l₂) => propext <| by
      rcases h with h | h
      · rw [Cycle.coe_eq_coe.mpr h, Cycle.coe_eq_coe.mpr h.reverse]
      · rw [Cycle.coe_eq_coe.mpr h, Cycle.coe_eq_coe.mpr h.reverse, reverse_reverse, Or.comm]

@[simp] theorem Chain.empty (r : α → α → Prop) : Chain r (∅ : Necklace α) :=
  Or.inl trivial

theorem chain_coe_iff {r : α → α → Prop} {l : List α} :
    Necklace.Chain r l ↔ Cycle.Chain r l ∨ Cycle.Chain r l.reverse := by rfl

example : ¬ Chain (· ≤ ·) ⟦[1, 2, 3]⟧ := by simp [chain_coe_iff]

theorem chain_singleton (r : α → α → Prop) (a : α) : Chain r [a] ↔ r a a := by
  rw [chain_coe_iff, reverse_singleton, Cycle.chain_singleton, or_self]

theorem chain_map {β : Type*} {r : α → α → Prop} (f : β → α) {s : Necklace β} :
    Chain r (s.map f) ↔ Chain (fun a b => r (f a) (f b)) s :=
  s.inductionOn fun l => by
    simp [chain_coe_iff, ← Cycle.map_coe, ← List.map_reverse, Cycle.chain_map]

end Necklace

namespace DihedralGroup

open MulAction

variable {α : Type*} {n : ℕ} {i : ZMod n}

/-- TODO doc -/
def act : DihedralGroup n -> List.Vector α n -> List.Vector α n
| DihedralGroup.r i, ⟨l, hl⟩ => ⟨l.rotate i.val, by simpa⟩
| DihedralGroup.sr i, ⟨l, hl⟩ => ⟨l.rotate i.val |>.reverse, by simpa⟩

theorem act_r {l : List α} {hl : l.length = n} :
    act (.r i) ⟨l, hl⟩ = ⟨l.rotate i.val, by simpa⟩ := by rfl

theorem act_sr {l : List α} {hl : l.length = n} :
    act (.sr i) ⟨l, hl⟩ = ⟨l.rotate i.val |>.reverse, by simpa⟩ := by rfl

theorem act_one (l : List.Vector α n) : act 1 l = l := by
  cases l
  rw [one_def, act_r]
  simp
  rfl

theorem act_mul :
    ∀ a b : DihedralGroup n, ∀ l : List.Vector α n, act (a * b) l = act a (act b l) := by
  by_cases hn : n = 0
  · subst n
    rintro (⟨i⟩ | ⟨i⟩) (⟨j⟩ | ⟨j⟩) ⟨l, hl⟩ <;>
      rw [length_eq_zero_iff] at hl <;> subst l <;> simp [act] <;> rfl
  have : NeZero n := ⟨hn⟩
  rintro (⟨i⟩ | ⟨i⟩) (⟨j⟩ | ⟨j⟩) ⟨l, hl⟩
  · rw [r_mul_r, act_r, act_r, act_r]
    congr 1
    rw [rotate_rotate, ← rotate_mod l, ← rotate_mod l (_ + _), hl]
    congr 1
    simp [← ZMod.natCast_eq_natCast_iff', add_comm]
  · rw [r_mul_sr, act_sr, act_sr, act_r]
    congr 1
    rw [rotate_reverse, rotate_rotate, ← rotate_mod l, ← rotate_mod l (_ + _), length_rotate, hl]
    congr 2
    simp [← ZMod.natCast_eq_natCast_iff', sub_eq_add_neg,
      Nat.cast_sub (i.val.mod_lt (Nat.ne_zero_iff_zero_lt.mp hn)).le]
  · rw [sr_mul_r, act_sr, act_r, act_sr]
    congr 1
    rw [rotate_rotate, ← rotate_mod l, ← rotate_mod l (_ + _), hl]
    congr 2
    simp [← ZMod.natCast_eq_natCast_iff', add_comm]
  · rw [sr_mul_sr, act_sr, act_sr, act_r]
    congr 1
    rw [reverse_rotate, reverse_reverse, rotate_rotate, ← rotate_mod l, ← rotate_mod l (_ + _),
      length_reverse, length_rotate, hl]
    congr 1
    simp [← ZMod.natCast_eq_natCast_iff', sub_eq_add_neg,
      Nat.cast_sub (i.val.mod_lt (Nat.ne_zero_iff_zero_lt.mp hn)).le]

instance {n : ℕ} : MulAction (DihedralGroup n) (List.Vector α n) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

theorem r_smul {v : List.Vector α n} : r i • v = ⟨v.val.rotate i.val, by simp⟩ := by
  rfl

theorem sr_smul {v : List.Vector α n} : sr i • v = ⟨v.val.rotate i.val |>.reverse, by simp⟩ := by
  rfl

theorem isNecklace_iff_orbitRel {n : ℕ} (v₁ v₂ : List.Vector α n) :
    IsNecklace v₁.val v₂.val ↔ orbitRel (DihedralGroup n) (List.Vector α n) v₁ v₂ := by
  rw [orbitRel_apply, mem_orbit_iff]
  rcases v₁ with ⟨v₁, hv₁⟩
  rcases v₂ with ⟨v₂, hv₂⟩
  by_cases hn₀ : n = 0
  · rw [hn₀, length_eq_zero_iff] at hv₁ hv₂
    subst v₁ v₂
    simp only [isNecklace_nil_iff, true_iff]
    use 1
    rfl
  have : NeZero n := ⟨hn₀⟩
  rw [IsNecklace.comm, isNecklace_iff (by grind)]
  constructor
  · rintro ⟨m, hm, h | h⟩
    · use .r m
      rw [@r_smul α n m ⟨v₂, hv₂⟩]
      congr 1
      simpa [Nat.mod_eq_of_lt <| by simpa [hv₂] using hm] using h
    · use .sr m
      rw [@sr_smul α n m ⟨v₂, hv₂⟩]
      congr 1
      rw [← reverse_inj, reverse_reverse]
      simpa [Nat.mod_eq_of_lt <| by simpa [hv₂] using hm] using h
  · rintro ⟨⟨i⟩ | ⟨i⟩, hi⟩
    · use i.val, by simpa [hv₂] using i.val_lt
      left
      rw [@r_smul α n i ⟨v₂, hv₂⟩] at hi
      simpa using Subtype.ext_iff.mp hi
    · use i.val, by simpa [hv₂] using i.val_lt
      right
      rw [@sr_smul α n i ⟨v₂, hv₂⟩] at hi
      rw [← reverse_inj, reverse_reverse]
      simpa using Subtype.ext_iff.mp hi

/-- TODO doc -/
noncomputable def lengthSliceEquiv (n : ℕ) :
    orbitRel.Quotient (DihedralGroup n) (List.Vector α n) ≃ { s : Necklace α // s.length = n } := by
  set σ : orbitRel.Quotient (DihedralGroup n) (List.Vector α n) ->
      { s : Necklace α // s.length = n } :=
    fun q => q.liftOn (fun ⟨l, hl⟩ => ⟨l, by simpa⟩) <| fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h => by
      simpa using isNecklace_iff_orbitRel _ _ |>.mpr h
  apply Equiv.ofBijective σ
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with | h v₁ v₂
    simp only [Quotient.lift_mk, σ]
    intro h
    rw [Quotient.eq'']
    apply isNecklace_iff_orbitRel v₁ v₂ |>.mp
    rcases v₁; rcases v₂
    simpa using h
  · intro ⟨s, hs⟩
    induction s using Quotient.inductionOn with | h l
    have hl : l.length = n := by simpa
    set v : List.Vector α n := ⟨l, hl⟩ with hv
    use ⟦v⟧
    simp only [Quotient.lift_mk, σ]
    simp [hv]

end DihedralGroup

end
