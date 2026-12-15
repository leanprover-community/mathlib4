/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Bracelet

## Main definitions

* `FooBar`

## Main statements

* `fooBar_unique`

## Notation



## Implementation details



## References

* <https://en.wikipedia.org/wiki/Necklace_(combinatorics)>

## Tags

Foobars, barfoos
-/

public section

namespace List

variable {α β : Type*} {l l₁ l₂ l₃ : List α} {n : ℕ}

/-- TODO doc
-/
@[expose]
def IsDihedralEquiv (l₁ l₂ : List α) : Prop := l₁ ~r l₂ ∨ l₁ ~r l₂.reverse

@[inherit_doc List.IsDihedralEquiv]
infixr:50 " ~d " => List.IsDihedralEquiv

theorem isDihedralEquiv_def (l₁ l₂ : List α) : l₁ ~d l₂ ↔ l₁ ~r l₂ ∨ l₁ ~r l₂.reverse := Iff.rfl

theorem IsRotated.isDihedralEquiv (h : l₁ ~r l₂) : l₁ ~d l₂ := Or.inl h

instance [DecidableEq α] (l₁ l₂ : List α) : Decidable (l₁ ~d l₂) :=
  decidable_of_iff' _ <| isDihedralEquiv_def _ _

namespace IsDihedralEquiv

@[refl] theorem refl (l : List α) : l ~d l := IsRotated.refl l |>.isDihedralEquiv

theorem rfl {l : List α} : l ~d l := .refl _

@[symm] theorem symm (h : l₁ ~d l₂) : l₂ ~d l₁ :=
  h.imp .symm (reverse_reverse l₂ ▸ ·.reverse.symm)

theorem comm : l₁ ~d l₂ ↔ l₂ ~d l₁ := ⟨.symm, .symm⟩

@[trans] theorem trans : l₁ ~d l₂ → l₂ ~d l₃ → l₁ ~d l₃
  | .inl h₁, .inl h₂ => h₁.trans h₂ |>.isDihedralEquiv
  | .inl h₁, .inr h₂ => .inr <| h₁.trans h₂
  | .inr h₁, .inl h₂ => .inr <| h₁.trans h₂.reverse
  | .inr h₁, .inr h₂ => h₁.trans (List.reverse_reverse l₃ ▸ h₂.reverse) |>.isDihedralEquiv

instance : IsEquiv (List α) IsDihedralEquiv where
  refl := .refl
  symm _ _ := .symm
  trans _ _ _ := .trans

/-- The relation `List.IsDihedralEquiv l₁ l₂` forms a `Setoid` of bracelets. -/
@[expose] def setoid (α : Type*) : Setoid (List α) where
  r := IsDihedralEquiv
  iseqv := .of_isEquiv IsDihedralEquiv

theorem perm (h : l₁ ~d l₂) : l₁ ~ l₂ :=
  h.elim IsRotated.perm (·.perm.trans <| reverse_perm l₂)

theorem nodup_iff (h : l₁ ~d l₂) : Nodup l₁ ↔ Nodup l₂ := h.perm.nodup_iff

theorem mem_iff (h : l₁ ~d l₂) {a : α} : a ∈ l₁ ↔ a ∈ l₂ := h.perm.mem_iff

theorem length_eq (h : l₁ ~d l₂) : l₁.length = l₂.length := h.perm.length_eq

theorem map (h : l₁ ~d l₂) (f : α → β) : map f l₁ ~d map f l₂ :=
  h.imp (fun h => h.map f) fun h => map_reverse ▸ h.map f

end IsDihedralEquiv

@[simp] theorem isDihedralEquiv_nil_iff : l ~d [] ↔ l = [] :=
  ⟨fun h => length_eq_zero_iff.mp h.length_eq, fun h => h ▸ .rfl⟩

@[simp] theorem isDihedralEquiv_singleton {a : α} : l ~d [a] ↔ l = [a] :=
  ⟨by rintro (h | h) <;> simpa using h, fun h => h ▸ .rfl⟩

@[simp] theorem isDihedralEquiv_rotate : l ~d l.rotate n :=
  IsRotated.forall l n |>.symm.isDihedralEquiv

@[simp] theorem isDihedralEquiv_reverse : l ~d l.reverse :=
  .inr ((reverse_reverse l).symm ▸ .refl l)

@[simp] theorem isDihedralEquiv_reverse_left : l₁.reverse ~d l₂ ↔ l₁ ~d l₂ := by
  rw [isDihedralEquiv_def, isDihedralEquiv_def, isRotated_reverse_iff, Or.comm,
    ← isRotated_reverse_iff (l := l₁.reverse), reverse_reverse]

@[simp] theorem isDihedralEquiv_reverse_right : l₁ ~d l₂.reverse ↔ l₁ ~d l₂ := by
  rw [IsDihedralEquiv.comm, isDihedralEquiv_reverse_left, IsDihedralEquiv.comm]

-- move this lemma later
theorem isRotated_iff_mod_of_pos {l' : List α} (hl : 0 < l.length) :
    l ~r l' ↔ ∃ n < l.length, l.rotate n = l' := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun ⟨n, _, h⟩ => ⟨n, h⟩⟩
  use n % l.length, n.mod_lt hl, rotate_mod _ _ |>.trans hn

theorem isDihedralEquiv_iff_lt (hl₁ : 0 < l₁.length) : l₁ ~d l₂ ↔
    ∃ n < l₁.length, l₁.rotate n = l₂ ∨ l₁.rotate n = l₂.reverse := by
  refine ⟨?_, fun ⟨n, hn, h⟩ => h.imp (⟨n, ·⟩) (⟨n, ·⟩)⟩
  rintro (h | h) <;> rw [isRotated_iff_mod_of_pos hl₁] at h <;> grind

end List

open List

/-- TODO doc -/
@[expose] def Bracelet (α : Type*) : Type _ :=
  Quotient (IsDihedralEquiv.setoid α)

namespace Bracelet

variable {α β : Type*}

/-- TODO doc -/
@[coe, expose] def ofList : List α → Bracelet α :=
  (⟦·⟧)

instance : Coe (List α) (Bracelet α) :=
  ⟨ofList⟩

@[simp] theorem coe_eq_coe {l₁ l₂ : List α} : (l₁ : Bracelet α) = (l₂ : Bracelet α) ↔ l₁ ~d l₂ :=
  Quotient.eq

@[simp] theorem mk''_eq_coe (l : List α) : ⟦l⟧ = (l : Bracelet α) := by rfl

@[coe, expose] def ofCycle : Cycle α → Bracelet α :=
  fun c => c.liftOn (fun l => l) (fun _ _ h => coe_eq_coe.mpr <| Or.inl h)

instance : Coe (Cycle α) (Bracelet α) :=
  ⟨ofCycle⟩

@[simp] theorem ofCycle_coe (l : List α) : (l : Cycle α) = (l : Bracelet α) := by rfl

instance : EmptyCollection (Bracelet α) := ⟨([] : List α)⟩

@[simp] theorem coe_eq_empty (l : List α) : (l : Bracelet α) = ∅ ↔ l = [] :=
  coe_eq_coe.trans isDihedralEquiv_nil_iff

@[simp] theorem coe_reverse (l : List α) : (l.reverse : Bracelet α) = l :=
  coe_eq_coe.mpr isDihedralEquiv_reverse.symm

@[simp] theorem coe_rotate (l : List α) (n : ℕ) : (l.rotate n : Bracelet α) = l :=
  coe_eq_coe.mpr isDihedralEquiv_rotate.symm

instance : Inhabited (Bracelet α) :=
  ⟨∅⟩

/-- An induction principle for `Bracelet`. Use as `induction s`. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {motive : Bracelet α → Prop} (s : Bracelet α)
    (empty : motive ∅) (cons : ∀ (a) (l : List α), motive l → motive (a :: l)) : motive s :=
  s.inductionOn fun l => l.recOn empty cons

/-- For `x : α`, `s : Bracelet α`, `x ∈ s` indicates that `x` occurs at least once in `s`. -/
def Mem (s : Bracelet α) (a : α) : Prop :=
  s.liftOn (a ∈ ·) fun _ _ e => propext e.mem_iff

instance : Membership α (Bracelet α) := ⟨Mem⟩

@[simp] theorem mem_coe_iff {a : α} {l : List α} : a ∈ (l : Bracelet α) ↔ a ∈ l := Iff.rfl

@[simp] theorem notMem_empty (a : α) : a ∉ (∅ : Bracelet α) := List.not_mem_nil

instance [DecidableEq α] : DecidableEq (Bracelet α) := fun s₁ s₂ =>
  Quotient.recOnSubsingleton₂ s₁ s₂ fun l₁ l₂ => decidable_of_iff' (l₁ ~d l₂) (by simp)

instance [DecidableEq α] (x : α) (s : Bracelet α) : Decidable (x ∈ s) :=
  Quotient.recOnSubsingleton s fun l => decidable_of_iff' (x ∈ l) (by rfl)

/-- The length of the `s : Bracelet α`, which is the number of elements, counting duplicates. -/
@[expose] def length (s : Bracelet α) : ℕ :=
  s.liftOn List.length fun _ _ => IsDihedralEquiv.length_eq

@[simp] theorem length_empty : length (∅ : Bracelet α) = 0 := by rfl

@[simp] theorem length_coe (l : List α) : length (l : Bracelet α) = l.length := by rfl

/-- The `s : Bracelet α` contains no duplicates. -/
@[expose] def Nodup (s : Bracelet α) : Prop := s.liftOn List.Nodup fun _ _ e => propext e.nodup_iff

@[simp] theorem nodup_empty : Nodup (∅ : Bracelet α) := nodup_nil

@[simp] theorem nodup_coe_iff {l : List α} : Nodup (l : Bracelet α) ↔ l.Nodup := Iff.rfl

/-- The lift of `List.map`. -/
@[expose] def map (f : α → β) : Bracelet α → Bracelet β :=
  Quotient.map' (List.map f) fun _ _ h => h.map _

@[simp] theorem map_empty (f : α → β) : map f ∅ = ∅ := by rfl

@[simp] theorem map_coe (f : α → β) (l : List α) : map f l = List.map f l := by rfl

@[simp] theorem map_eq_empty (f : α → β) (s : Bracelet α) : map f s = ∅ ↔ s = ∅ :=
  s.inductionOn (by simp)

@[simp] theorem mem_map {f : α → β} {b : β} {s : Bracelet α} :
    b ∈ s.map f ↔ ∃ a, a ∈ s ∧ f a = b :=
  s.inductionOn (by simp)

/-- The `s : Bracelet α` as a `Multiset α`. -/
@[expose] def toMultiset (s : Bracelet α) : Multiset α :=
  Quotient.liftOn' s (↑) fun _ _ h => Multiset.coe_eq_coe.mpr h.perm

@[simp] theorem toMultiset_empty : (∅ : Bracelet α).toMultiset = (0 : Multiset α) := by rfl

@[simp] theorem toMultiset_coe (l : List α) : (l : Bracelet α).toMultiset = l := by rfl

@[simp] theorem card_toMultiset (s : Bracelet α) : s.toMultiset.card = s.length :=
  s.inductionOn (by simp)

@[simp] theorem toMultiset_eq_zero {s : Bracelet α} : s.toMultiset = 0 ↔ s = ∅ :=
  s.inductionOn (by simp)

/-- The `s : Bracelet α` as a `Finset α`. -/
@[expose] def toFinset [DecidableEq α] (s : Bracelet α) : Finset α :=
  s.toMultiset.toFinset

@[simp] theorem toFinset_coe [DecidableEq α] (l : List α) : toFinset l = l.toFinset := by rfl

@[simp] theorem toFinset_empty [DecidableEq α] : (∅ : Bracelet α).toFinset = ∅ := by rfl

@[simp] theorem toFinset_eq_empty [DecidableEq α] {s : Bracelet α} : s.toFinset = ∅ ↔ s = ∅ :=
  s.inductionOn (by simp)

@[simp] theorem mem_toFinset [DecidableEq α] (s : Bracelet α) (a : α) : a ∈ s.toFinset ↔ a ∈ s :=
  s.inductionOn (by simp)

/-- TODO doc -/
unsafe instance [Repr α] : Repr (Bracelet α) :=
  ⟨fun s _ => "b[" ++ Std.Format.joinSep (s.map repr).unquot ", " ++ "]"⟩

/--
info: b[3, 1, 2]
-/
#guard_msgs in
#eval ([1, 2, 3].rotate 2 : Bracelet ℕ)

section Chain

variable {r : α → α → Prop}

/-- `Chain R s` means that `R` holds between adjacent elements of `s`.

`Chain R ([a, b, c] : Bracelet α) ↔ (R a b ∧ R b c ∧ R c a) ∨ (R a c ∧ R c b ∧ R b a)` -/
@[expose] def Chain (r : α → α → Prop) (s : Bracelet α) : Prop :=
  s.liftOn' (fun l => Cycle.Chain r l ∨ Cycle.Chain r l.reverse) fun l₁ l₂ h => propext <| by
    rcases h with h | h
    · rw [Cycle.coe_eq_coe.mpr h, Cycle.coe_eq_coe.mpr h.reverse]
    · rw [Cycle.coe_eq_coe.mpr h, Cycle.coe_eq_coe.mpr h.reverse, reverse_reverse, Or.comm]

@[simp] theorem Chain.empty (r : α → α → Prop) : Chain r (∅ : Bracelet α) :=
  Or.inl trivial

theorem chain_coe_iff (l : List α) :
    Bracelet.Chain r l ↔ Cycle.Chain r l ∨ Cycle.Chain r l.reverse := by rfl

example : ¬ Chain (· ≤ ·) ⟦[1, 2, 3]⟧ := by simp [chain_coe_iff]

theorem chain_singleton (a : α) : Chain r [a] ↔ r a a := by
  rw [chain_coe_iff, reverse_singleton, Cycle.chain_singleton, or_self]

theorem chain_map (f : β → α) {s : Bracelet β} :
    Chain r (s.map f) ↔ Chain (fun a b => r (f a) (f b)) s :=
  s.inductionOn fun l => by
    simp [chain_coe_iff, ← Cycle.map_coe, ← List.map_reverse, Cycle.chain_map]

theorem chain_coe_iff_cycle_chain (l : List α) [Std.Symm r] :
    Bracelet.Chain r l ↔ Cycle.Chain r l := by
  rw [chain_coe_iff]
  refine or_iff_left_iff_imp.mpr fun h => ?_
  match l with
  | [] => trivial
  | a :: as =>
  match hb : as.reverse with
  | [] => simp_all
  | b :: bs =>
  rw [reverse_cons, hb] at h
  rw [← reverse_inj, reverse_reverse, reverse_cons] at hb
  rw [hb]
  simp only [Cycle.chain_coe_cons, append_assoc, cons_append, nil_append,
    isChain_cons_append_cons_cons, List.IsChain.singleton, and_true] at h ⊢
  rw [← Std.Symm.swap_eq (r := r), ← isChain_reverse] at h
  simpa using h

end Chain

end Bracelet

namespace DihedralGroup

open MulAction

variable {α : Type*} {n : ℕ} {i : ZMod n}

/-- TODO doc -/
def act : DihedralGroup n → List.Vector α n → List.Vector α n
| DihedralGroup.r i, ⟨l, hl⟩ => ⟨l.rotate i.val, by simpa⟩
| DihedralGroup.sr i, ⟨l, hl⟩ => ⟨l.rotate i.val |>.reverse, by simpa⟩

#eval act (.r 0) ⟨[1, 2, 3], rfl⟩
#eval act (.r 1) ⟨[1, 2, 3], rfl⟩
#eval act (.r 2) ⟨[1, 2, 3], rfl⟩
#eval act (.sr 0) ⟨[1, 2, 3], rfl⟩
#eval act (.sr 1) ⟨[1, 2, 3], rfl⟩
#eval act (.sr 2) ⟨[1, 2, 3], rfl⟩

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

scoped instance {n : ℕ} : MulAction (DihedralGroup n) (List.Vector α n) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

theorem r_smul (i : ZMod n) (v : List.Vector α n) : r i • v = ⟨v.val.rotate i.val, by simp⟩ := by
  rfl

theorem sr_smul (i : ZMod n) (v : List.Vector α n) :
    sr i • v = ⟨v.val.rotate i.val |>.reverse, by simp⟩ := by
  rfl

theorem _root_.List.isDihedralEquiv_iff_orbitRel {n : ℕ} (v₁ v₂ : List.Vector α n) :
    IsDihedralEquiv v₁.val v₂.val ↔ orbitRel (DihedralGroup n) (List.Vector α n) v₁ v₂ := by
  rw [orbitRel_apply, mem_orbit_iff]
  rcases v₁ with ⟨v₁, hv₁⟩
  rcases v₂ with ⟨v₂, hv₂⟩
  by_cases hn₀ : n = 0
  · rw [hn₀, length_eq_zero_iff] at hv₁ hv₂
    subst v₁ v₂
    simp only [isDihedralEquiv_nil_iff, true_iff]
    use 1
    rfl
  have : NeZero n := ⟨hn₀⟩
  rw [IsDihedralEquiv.comm, isDihedralEquiv_iff_lt (by grind)]
  constructor
  · rintro ⟨m, hm, h | h⟩
    · use .r m
      rw [r_smul m ⟨v₂, hv₂⟩]
      congr 1
      simpa [Nat.mod_eq_of_lt <| by simpa [hv₂] using hm] using h
    · use .sr m
      rw [sr_smul m ⟨v₂, hv₂⟩]
      congr 1
      rw [← reverse_inj, reverse_reverse]
      simpa [Nat.mod_eq_of_lt <| by simpa [hv₂] using hm] using h
  · rintro ⟨⟨i⟩ | ⟨i⟩, hi⟩
    · use i.val, by simpa [hv₂] using i.val_lt
      left
      rw [r_smul i ⟨v₂, hv₂⟩] at hi
      simpa using Subtype.ext_iff.mp hi
    · use i.val, by simpa [hv₂] using i.val_lt
      right
      rw [sr_smul i ⟨v₂, hv₂⟩] at hi
      rw [← reverse_inj, reverse_reverse]
      simpa using Subtype.ext_iff.mp hi

/-- TODO doc -/
def _root_.Bracelet.quotientEquiv (n : ℕ) :
    orbitRel.Quotient (DihedralGroup n) (List.Vector α n) ≃ { s : Bracelet α // s.length = n } where
  toFun q := q.liftOn' (fun v => ⟨v.val, v.property⟩) fun v₁ v₂ h =>
    Subtype.ext <| Bracelet.coe_eq_coe.mpr <| isDihedralEquiv_iff_orbitRel v₁ v₂ |>.mpr h
  invFun s := s.val.hrecOn' (φ := fun b => Bracelet.length b = n → _) (fun l hl => ⟦⟨l, hl⟩⟧)
    (fun l₁ l₂ h => Function.hfunext congr(Bracelet.length $(Quotient.sound h) = n)
      fun hl₁ hl₂ h' => heq_of_eq <| Quotient.sound <|
        isDihedralEquiv_iff_orbitRel ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ |>.mp h) s.property
  left_inv q := Quotient.inductionOn q fun ⟨v, hv⟩ => rfl
  right_inv := fun ⟨s, hs⟩ => by induction s using Quotient.inductionOn with | h l => rfl

end DihedralGroup

end
