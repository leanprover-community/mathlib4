/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Bracelets

This file defines dihedral equivalence on lists and the type `Bracelet α` of bracelets
(also known as turnover (or free) necklaces), i.e. finite lists considered up to
cyclic rotation and reversal.

## Main definitions

* `List.IsDihedralEquiv`: Two lists are dihedrally equivalent if one is a rotation
  of the other or of its reversal.
* `Bracelet α`: The quotient of `List α` by `List.IsDihedralEquiv`.
* `Bracelet.quotientEquiv`: Equivalence between
  `orbitRel.Quotient (DihedralGroup n) (List.Vector α n)` and the subtype
  `{ s : Bracelet α // s.length = n }` of bracelets of length `n`.

## Notation

* `l₁ ~d l₂` denotes `List.IsDihedralEquiv l₁ l₂`.

## References

* <https://en.wikipedia.org/wiki/Necklace_(combinatorics)>

## Tags

bracelet, turnover necklace, free necklace, list, quotient type
-/

public section

namespace List

variable {α β : Type*} {l l₁ l₂ l₃ : List α} {n : ℕ}

/-- Two lists are dihedrally equivalent (`l₁ ~d l₂`) if `l₁` is a cyclic rotation of `l₂` or of
`l₂.reverse`. -/
@[expose]
def IsDihedralEquiv (l₁ l₂ : List α) : Prop := l₁ ~r l₂ ∨ l₁ ~r l₂.reverse

@[inherit_doc List.IsDihedralEquiv]
infixr:50 " ~d " => List.IsDihedralEquiv

theorem isDihedralEquiv_def (l₁ l₂ : List α) : l₁ ~d l₂ ↔ l₁ ~r l₂ ∨ l₁ ~r l₂.reverse := Iff.rfl

theorem IsRotated.isDihedralEquiv (h : l₁ ~r l₂) : l₁ ~d l₂ := Or.inl h

instance [DecidableEq α] (l₁ l₂ : List α) : Decidable (l₁ ~d l₂) :=
  decidable_of_iff' _ <| isDihedralEquiv_def _ _

namespace IsDihedralEquiv

@[refl, simp] theorem refl (l : List α) : l ~d l := IsRotated.refl l |>.isDihedralEquiv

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

@[simp] theorem isDihedralEquiv_singleton_iff {a : α} : l ~d [a] ↔ l = [a] :=
  ⟨by rintro (h | h) <;> simpa using h, fun h => h ▸ .rfl⟩

theorem isDihedralEquiv_rotate : l ~d l.rotate n :=
  IsRotated.forall l n |>.symm.isDihedralEquiv

theorem isDihedralEquiv_reverse : l ~d l.reverse :=
  IsDihedralEquiv.symm <| .inr <| .refl l.reverse

@[simp] theorem isDihedralEquiv_reverse_left : l₁.reverse ~d l₂ ↔ l₁ ~d l₂ := by
  rw [isDihedralEquiv_def, isDihedralEquiv_def, isRotated_reverse_iff, Or.comm,
    ← isRotated_reverse_iff (l := l₁.reverse), reverse_reverse]

@[simp] theorem isDihedralEquiv_reverse_right : l₁ ~d l₂.reverse ↔ l₁ ~d l₂ := by
  rw [IsDihedralEquiv.comm, isDihedralEquiv_reverse_left, IsDihedralEquiv.comm]

@[simp] theorem isDihedralEquiv_rotate_left : l₁.rotate n ~d l₂ ↔ l₁ ~d l₂ := by
  simp [isDihedralEquiv_def]

@[simp] theorem isDihedralEquiv_rotate_right : l₁ ~d l₂.rotate n ↔ l₁ ~d l₂ := by
  simp [isDihedralEquiv_def, reverse_rotate]

theorem isDihedralEquiv_iff_lt (hl₁ : 0 < l₁.length) : l₁ ~d l₂ ↔
    ∃ n < l₁.length, l₁.rotate n = l₂ ∨ l₁.rotate n = l₂.reverse := by
  refine ⟨?_, fun ⟨n, hn, h⟩ => h.imp (⟨n, ·⟩) (⟨n, ·⟩)⟩
  rintro (h | h) <;> rw [isRotated_iff_mod_of_pos hl₁] at h <;> grind

end List

open List

/-- `Bracelet α` is the type of bracelets (turnover necklaces) with elements in `α`, defined as
the quotient of `List α` by cyclic rotation and reversal (`List.IsDihedralEquiv`). -/
@[expose] def Bracelet (α : Type*) : Type _ :=
  Quotient (IsDihedralEquiv.setoid α)

namespace Bracelet

variable {α β : Type*}

/-- Coercion from a `List α` to the `Bracelet α` it represents. -/
@[coe, expose] def ofList : List α → Bracelet α :=
  (⟦·⟧)

instance : Coe (List α) (Bracelet α) :=
  ⟨ofList⟩

@[simp] theorem ofList_eq_ofList {l₁ l₂ : List α} :
    (l₁ : Bracelet α) = (l₂ : Bracelet α) ↔ l₁ ~d l₂ :=
  Quotient.eq

@[simp] theorem mk_eq_ofList (l : List α) : ⟦l⟧ = (l : Bracelet α) := by rfl

/-- Coercion from a `Cycle α` to the `Bracelet α` obtained by additionally identifying a cycle
with its reversal. -/
@[coe, expose] def ofCycle : Cycle α → Bracelet α :=
  fun c => c.liftOn' (fun l => l) (fun _ _ h => ofList_eq_ofList.mpr <| Or.inl h)

instance : Coe (Cycle α) (Bracelet α) :=
  ⟨ofCycle⟩

@[simp]
theorem ofCycle_ofList (l : List α) : ((l : Cycle α) : Bracelet α) = (l : Bracelet α) := by rfl

instance : EmptyCollection (Bracelet α) := ⟨([] : List α)⟩

@[simp] theorem ofList_nil : ([] : List α) = (∅ : Bracelet α) := rfl

@[simp] theorem ofCycle_nil : ↑(@Cycle.nil α) = (∅ : Bracelet α) := rfl

@[simp] theorem ofList_eq_empty (l : List α) : (l : Bracelet α) = ∅ ↔ l = [] :=
  ofList_eq_ofList.trans isDihedralEquiv_nil_iff

@[simp] theorem ofList_reverse (l : List α) : (l.reverse : Bracelet α) = l :=
  ofList_eq_ofList.mpr isDihedralEquiv_reverse.symm

@[simp] theorem ofList_rotate (l : List α) (n : ℕ) : (l.rotate n : Bracelet α) = l :=
  ofList_eq_ofList.mpr isDihedralEquiv_rotate.symm

instance : Inhabited (Bracelet α) :=
  ⟨∅⟩

/-- An induction principle for `Bracelet`. Use as `induction s`. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {motive : Bracelet α → Prop} (s : Bracelet α)
    (empty : motive ∅) (cons : ∀ (a) (l : List α), motive l → motive (a :: l)) : motive s :=
  s.inductionOn fun l => l.recOn empty cons

instance [DecidableEq α] : DecidableEq (Bracelet α) := fun s₁ s₂ =>
  Quotient.recOnSubsingleton₂ s₁ s₂ fun l₁ l₂ => decidable_of_iff' (l₁ ~d l₂) (by simp)

/-- For `a : α`, `s : Bracelet α`, `a ∈ s` indicates that `a` occurs at least once in `s`. -/
@[expose] def Mem (s : Bracelet α) (a : α) : Prop :=
  s.liftOn' (a ∈ ·) fun _ _ h => propext h.mem_iff

instance : Membership α (Bracelet α) := ⟨Mem⟩

@[simp] theorem mem_ofList_iff {a : α} {l : List α} : a ∈ (l : Bracelet α) ↔ a ∈ l := Iff.rfl

@[simp] theorem notMem_empty (a : α) : a ∉ (∅ : Bracelet α) := List.not_mem_nil

instance [DecidableEq α] (x : α) (s : Bracelet α) : Decidable (x ∈ s) :=
  Quotient.recOnSubsingleton s fun l => decidable_of_iff' (x ∈ l) (by rfl)

/-- The length of the `s : Bracelet α`, which is the number of elements, counting duplicates. -/
@[expose] def length (s : Bracelet α) : ℕ :=
  s.liftOn' List.length fun _ _ => IsDihedralEquiv.length_eq

@[simp] theorem length_empty : length (∅ : Bracelet α) = 0 := by rfl

@[simp] theorem length_ofList (l : List α) : length (l : Bracelet α) = l.length := by rfl

@[simp] theorem length_eq_zero {s : Bracelet α} : length s = 0 ↔ s = ∅ := by
  induction s <;> simp

/-- `s.Nodup` means that the `s : Bracelet α` contains no duplicate elements. -/
@[expose] def Nodup (s : Bracelet α) : Prop := s.liftOn' List.Nodup fun _ _ e => propext e.nodup_iff

@[simp] theorem nodup_empty : Nodup (∅ : Bracelet α) := nodup_nil

@[simp] theorem nodup_ofList_iff {l : List α} : Nodup (l : Bracelet α) ↔ l.Nodup := Iff.rfl

/-- The lift of `List.map`. -/
@[expose] def map (f : α → β) : Bracelet α → Bracelet β :=
  Quotient.map' (List.map f) fun _ _ h => h.map _

@[simp] theorem map_empty (f : α → β) : map f ∅ = ∅ := by rfl

@[simp] theorem map_ofList (f : α → β) (l : List α) : map f l = List.map f l := by rfl

@[simp] theorem map_eq_empty (f : α → β) (s : Bracelet α) : map f s = ∅ ↔ s = ∅ :=
  s.inductionOn (by simp)

@[simp] theorem mem_map {f : α → β} {b : β} {s : Bracelet α} :
    b ∈ s.map f ↔ ∃ a, a ∈ s ∧ f a = b :=
  s.inductionOn (by simp)

@[simp] theorem length_map (f : α → β) (s : Bracelet α) : (s.map f).length = s.length :=
  s.inductionOn (by simp)

/-- The `s : Bracelet α` as a `Multiset α`. -/
@[expose] def toMultiset (s : Bracelet α) : Multiset α :=
  s.liftOn' (↑) fun _ _ h => Multiset.coe_eq_coe.mpr h.perm

@[simp] theorem toMultiset_empty : toMultiset (∅ : Bracelet α) = 0 := by rfl

@[simp] theorem toMultiset_ofList (l : List α) : toMultiset (l : Bracelet α) = l := by rfl

@[simp] theorem card_toMultiset (s : Bracelet α) : s.toMultiset.card = s.length :=
  s.inductionOn (by simp)

@[simp] theorem toMultiset_eq_zero {s : Bracelet α} : s.toMultiset = 0 ↔ s = ∅ :=
  s.inductionOn (by simp)

/-- The `s : Bracelet α` as a `Finset α`. -/
@[expose] def toFinset [DecidableEq α] (s : Bracelet α) : Finset α :=
  s.toMultiset.toFinset

@[simp] theorem toFinset_ofList [DecidableEq α] (l : List α) : toFinset l = l.toFinset := by rfl

@[simp] theorem toFinset_empty [DecidableEq α] : (∅ : Bracelet α).toFinset = ∅ := by rfl

@[simp] theorem toFinset_eq_empty [DecidableEq α] {s : Bracelet α} : s.toFinset = ∅ ↔ s = ∅ :=
  s.inductionOn (by simp)

@[simp] theorem mem_toFinset [DecidableEq α] (s : Bracelet α) (a : α) : a ∈ s.toFinset ↔ a ∈ s :=
  s.inductionOn (by simp)

/-- Display a bracelet as `b[a₁, a₂, ...]` using its underlying VM representative.
This instance is `unsafe` because it inspects the non-canonical representative
via `Quotient.unquot`. -/
unsafe instance [Repr α] : Repr (Bracelet α) :=
  ⟨fun s _ => "b[" ++ Std.Format.joinSep (s.map repr).unquot ", " ++ "]"⟩

section Chain

variable {r : α → α → Prop}

/-- `Chain r s` means that `r` holds between adjacent elements of `s`.

`Chain r ([a, b, c] : Bracelet α) ↔ (r a b ∧ r b c ∧ r c a) ∨ (r a c ∧ r c b ∧ r b a)` -/
@[expose] def Chain (r : α → α → Prop) (s : Bracelet α) : Prop :=
  s.liftOn' (fun l => Cycle.Chain r l ∨ Cycle.Chain r l.reverse) fun l₁ l₂ h => propext <| by
    rcases h with h | h
    · rw [Cycle.coe_eq_coe.mpr h, Cycle.coe_eq_coe.mpr h.reverse]
    · rw [Cycle.coe_eq_coe.mpr h, Cycle.coe_eq_coe.mpr h.reverse, reverse_reverse, Or.comm]

@[simp] theorem Chain.empty (r : α → α → Prop) : Chain r (∅ : Bracelet α) :=
  Or.inl trivial

theorem chain_ofList_iff (l : List α) :
    Bracelet.Chain r l ↔ Cycle.Chain r l ∨ Cycle.Chain r l.reverse := by rfl

theorem chain_singleton (a : α) : Chain r [a] ↔ r a a := by
  rw [chain_ofList_iff, reverse_singleton, Cycle.chain_singleton, or_self]

theorem chain_map (f : β → α) {s : Bracelet β} :
    Chain r (s.map f) ↔ Chain (fun a b => r (f a) (f b)) s :=
  s.inductionOn fun l => by
    simp [chain_ofList_iff, ← Cycle.map_coe, ← List.map_reverse, Cycle.chain_map]

theorem chain_ofList_iff_cycle_chain [Std.Symm r] (l : List α) :
    Bracelet.Chain r l ↔ Cycle.Chain r l := by
  simpa [chain_ofList_iff] using (↑l : Cycle α).chain_reverse_iff.mp

end Chain

end Bracelet

namespace DihedralGroup

open MulAction

variable {α : Type*} {n : ℕ} {i : ZMod n}

/-- Action of `DihedralGroup n` on `List.Vector α n`: `r i` rotates the underlying list left by
`i.val` steps, and `sr i` rotates left by `i.val` steps followed by `List.reverse`.

For example, on `[1, 2, 3]`, `r 1` yields `[2, 3, 1]` and `sr 0` yields `[3, 2, 1]`. -/
def act : DihedralGroup n → List.Vector α n → List.Vector α n
| DihedralGroup.r i, ⟨l, hl⟩ => ⟨l.rotate i.val, by simpa⟩
| DihedralGroup.sr i, ⟨l, hl⟩ => ⟨l.rotate i.val |>.reverse, by simpa⟩

private theorem act_r {l : List α} {hl : l.length = n} :
    act (.r i) ⟨l, hl⟩ = ⟨l.rotate i.val, by simpa⟩ := by rfl

private theorem act_sr {l : List α} {hl : l.length = n} :
    act (.sr i) ⟨l, hl⟩ = ⟨l.rotate i.val |>.reverse, by simpa⟩ := by rfl

private theorem act_one (l : List.Vector α n) : act 1 l = l := by
  cases l
  rw [one_def, act_r]
  simp
  congr

private theorem act_mul :
    ∀ a b : DihedralGroup n, ∀ l : List.Vector α n, act (a * b) l = act a (act b l) := by
  by_cases hn : n = 0
  · intro a b v
    subst n
    apply Subsingleton.elim
  have : NeZero n := ⟨hn⟩
  rintro (⟨i⟩ | ⟨i⟩) (⟨j⟩ | ⟨j⟩) ⟨l, hl⟩
  all_goals
    simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, act_r, act_sr, rotate_rotate,
      rotate_reverse, reverse_reverse, length_rotate]
    congr 1
    try rw [reverse_inj]
    rw [← rotate_mod l, ← rotate_mod l (_ + _), hl]
    congr 1
    simp [← ZMod.natCast_eq_natCast_iff', add_comm, sub_eq_add_neg,
      Nat.cast_sub (i.val.mod_lt (NeZero.pos n)).le, ZMod.natCast_mod]

/-- The action of `DihedralGroup n` on `List.Vector α n`. -/
scoped instance {n : ℕ} : MulAction (DihedralGroup n) (List.Vector α n) where
  smul := act
  one_smul := by exact act_one
  mul_smul := by exact act_mul

theorem r_smul (i : ZMod n) (v : List.Vector α n) : r i • v = ⟨v.val.rotate i.val, by simp⟩ := by
  rfl

theorem sr_smul (i : ZMod n) (v : List.Vector α n) :
    sr i • v = ⟨v.val.rotate i.val |>.reverse, by simp⟩ := by
  rfl

theorem _root_.List.isDihedralEquiv_iff_orbitRel (v₁ v₂ : List.Vector α n) :
    IsDihedralEquiv v₁.val v₂.val ↔ orbitRel (DihedralGroup n) (List.Vector α n) v₁ v₂ := by
  rw [orbitRel_apply, mem_orbit_iff]
  rcases v₁ with ⟨v₁, hv₁⟩
  rcases v₂ with ⟨v₂, hv₂⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · rw [length_eq_zero_iff] at hv₁ hv₂
    subst v₁ v₂
    exact ⟨fun _ => ⟨1, rfl⟩, fun _ => .rfl⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [IsDihedralEquiv.comm, isDihedralEquiv_iff_lt (hv₂.symm ▸ hn)]
  constructor
  · rintro ⟨m, hm, h | h⟩
    · refine ⟨.r m, Subtype.ext ?_⟩
      simpa [r_smul m ⟨v₂, hv₂⟩, m.mod_eq_of_lt (hv₂ ▸ hm)] using h
    · refine ⟨.sr m, Subtype.ext ?_⟩
      rw [sr_smul m ⟨v₂, hv₂⟩, ← reverse_inj, reverse_reverse]
      simpa [m.mod_eq_of_lt (hv₂ ▸ hm)] using h
  · rintro ⟨⟨i⟩ | ⟨i⟩, hi⟩
    · refine ⟨i.val, by simpa [hv₂] using i.val_lt, Or.inl ?_⟩
      rw [r_smul i ⟨v₂, hv₂⟩] at hi
      simpa using (Subtype.ext_iff.mp hi)
    · refine ⟨i.val, by simpa [hv₂] using i.val_lt, Or.inr ?_⟩
      rw [sr_smul i ⟨v₂, hv₂⟩] at hi
      rw [← reverse_inj, reverse_reverse]
      simpa using (Subtype.ext_iff.mp hi)

/-- A computable equivalence between the orbit quotient of `List.Vector α n` under `DihedralGroup n`
and the subtype of bracelets of length `n`. -/
@[expose] def _root_.Bracelet.quotientEquiv (n : ℕ) :
    orbitRel.Quotient (DihedralGroup n) (List.Vector α n) ≃ { s : Bracelet α // s.length = n } where
  toFun q := q.liftOn' (fun v => ⟨v.val, v.property⟩) fun v₁ v₂ h =>
    Subtype.ext <| Bracelet.ofList_eq_ofList.mpr <| isDihedralEquiv_iff_orbitRel v₁ v₂ |>.mpr h
  invFun s := s.val.hrecOn' (φ := fun b => Bracelet.length b = n → _) (fun l hl => ⟦⟨l, hl⟩⟧)
    (fun l₁ l₂ h => Function.hfunext congr(Bracelet.length $(Quotient.sound h) = n)
      fun hl₁ hl₂ _ => heq_of_eq <| Quotient.sound <|
        isDihedralEquiv_iff_orbitRel ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ |>.mp h) s.property
  left_inv q := Quotient.inductionOn q fun ⟨v, hv⟩ => rfl
  right_inv := fun ⟨s, _⟩ => by induction s using Quotient.inductionOn with | h _ => rfl

@[simp] theorem _root_.Bracelet.quotientEquiv_mk (v : List.Vector α n) :
    Bracelet.quotientEquiv n ⟦v⟧ = ⟨v.val, v.property⟩ := rfl

@[simp] theorem _root_.Bracelet.quotientEquiv_symm_mk (l : List α) (hl : l.length = n) :
    (Bracelet.quotientEquiv n).symm ⟨l, by simpa⟩ = ⟦⟨l, hl⟩⟧ := rfl

end DihedralGroup

end
