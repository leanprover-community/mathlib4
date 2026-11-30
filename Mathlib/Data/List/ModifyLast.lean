/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module

public import Batteries.Data.List.Basic

import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # `List.modifyLast` -/

public section

variable {α : Type*}

namespace List

private theorem modifyLast.go_concat (f : α → α) (a : α) (tl : List α) (r : Array α) :
    modifyLast.go f (tl ++ [a]) r = (r.toListAppend <| modifyLast.go f (tl ++ [a]) #[]) := by
  cases tl with
  | nil =>
    simp only [nil_append, modifyLast.go]; simp
  | cons hd tl =>
    simp only [cons_append]
    rw [modifyLast.go, modifyLast.go]
    case x_3 | x_3 => exact append_ne_nil_of_right_ne_nil tl (cons_ne_nil a [])
    rw [modifyLast.go_concat _ _ tl _, modifyLast.go_concat _ _ tl (Array.push #[] hd)]
    simp only [Array.toListAppend_eq, Array.toList_push, nil_append,
      append_assoc]

theorem modifyLast_concat (f : α → α) (a : α) (l : List α) :
    modifyLast f (l ++ [a]) = l ++ [f a] := by
  cases l with
  | nil =>
    simp only [nil_append, modifyLast, modifyLast.go, Array.toListAppend_eq]
  | cons _ tl =>
    simp only [cons_append, modifyLast]
    rw [modifyLast.go]
    case x_3 => exact append_ne_nil_of_right_ne_nil tl (cons_ne_nil a [])
    rw [modifyLast.go_concat, Array.toListAppend_eq, Array.toList_push, List.toList_toArray,
      nil_append, cons_append, nil_append, cons_inj_right]
    exact modifyLast_concat _ _ tl

theorem modifyLast_append_of_right_ne_nil (f : α → α) (l₁ l₂ : List α) (_ : l₂ ≠ []) :
    modifyLast f (l₁ ++ l₂) = l₁ ++ modifyLast f l₂ := by
  cases l₂ with
  | nil => contradiction
  | cons hd tl =>
    cases tl with
    | nil =>
      simp only [modifyLast, modifyLast.go, Array.toListAppend_eq, nil_append]
      exact modifyLast_concat _ hd _
    | cons hd' tl' =>
      rw [append_cons, ← nil_append (hd :: hd' :: tl'), append_cons [], nil_append,
        modifyLast_append_of_right_ne_nil _ (l₁ ++ [hd]) (hd' :: tl') _,
        modifyLast_append_of_right_ne_nil _ [hd] (hd' :: tl') _,
        append_assoc]
      all_goals { exact cons_ne_nil _ _ }

@[simp]
theorem modifyLast_nil {f : α → α} :
    modifyLast f [] = [] :=
  rfl

@[simp]
theorem modifyLast_singleton (f : α → α) (a : α) :
    modifyLast f [a] = [f a] := by
  rw [← nil_append [a], modifyLast_concat, nil_append]

@[simp]
theorem modifyLast_cons_cons (f : α → α) (a b : α) (l : List α) :
    modifyLast f (a :: b :: l) = a :: modifyLast f (b :: l) := by
  rw [← singleton_append, modifyLast_append_of_right_ne_nil, singleton_append]
  simp

theorem modifyLast_cons_of_ne_nil {f : α → α} {a : α} {l : List α} (h : l ≠ []) :
    modifyLast f (a :: l) = a :: modifyLast f l := by
  match l with | _ :: _ => rw [modifyLast_cons_cons]

@[simp, grind =]
theorem length_modifyLast {f : α → α} {l : List α} :
    (l.modifyLast f).length = l.length := by
  match l with
  | [] | [_] => simp
  | _ :: _ :: _ =>
    rw [modifyLast_cons_cons, length_cons]
    rw [length_modifyLast]
    rfl

@[simp]
theorem modifyLast_eq_nil_iff {f : α → α} {l : List α} :
    modifyLast f l = [] ↔ l = [] := by
  rw [eq_nil_iff_length_eq_zero, length_modifyLast, eq_nil_iff_length_eq_zero]

@[simp, grind =]
theorem modifyLast_modifyLast {f g : α → α} {l : List α} :
    modifyLast g (modifyLast f l) = modifyLast (g ∘ f) l := by
  match l with
  | [] | [_] => simp
  | _ :: _ :: _ =>
    rw [modifyLast_cons_cons, modifyLast_cons_cons]
    rw [modifyLast_cons_of_ne_nil (by simp), modifyLast_modifyLast]

@[grind =]
theorem getElem_modifyLast {l : List α} {f : α → α} {i : Nat} (h : i < (modifyLast f l).length) :
    (modifyLast f l)[i] =
    if h' : i = l.length - 1 then
      f (l[l.length - 1]'(by simp at h; omega))
    else
      (l[i]'(by simpa using h)) := by
  match i, l with
  | 0, [_] | 0, _ :: _ :: _ => simp
  | _ + 1, _ :: _ :: _ =>
    simp only [modifyLast_cons_cons, getElem_cons_succ, length_cons, Nat.add_one_sub_one,
      Nat.add_right_cancel_iff]
    apply getElem_modifyLast
  | _ + 1, [_] => simp at h

@[simp] theorem getElem_modifyLast_length_sub_one {l : List α} {f : α → α}
  {h : l.length - 1 < (modifyLast f l).length} :
    (l.modifyLast f)[l.length - 1] = f (l[l.length - 1]'(by simpa using h)) := by
  simp [getElem_modifyLast]

@[grind =]
theorem getElem?_modifyLast {l : List α} {f : α → α} {i : Nat} :
    (l.modifyLast f)[i]? = if i = l.length - 1 then l[i]?.map f else l[i]? := by
  match i, l with
  | _, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [_] => simp
  | _ + 1, _ :: _ :: _ =>
    simp only [modifyLast_cons_cons, getElem?_cons_succ, length_cons, Nat.add_one_sub_one,
      Nat.add_right_cancel_iff]
    rw [getElem?_modifyLast]
    simp

@[simp] theorem getElem?_modifyLast_length_sub_one {l : List α} {f : α → α} :
    (l.modifyLast f)[l.length - 1]? = l[l.length - 1]?.map f := by
  simp [getElem?_modifyLast]

@[simp, grind =]
theorem getLast_modifyLast (f : α → α) (l : List α) (h : modifyLast f l ≠ []) :
    (modifyLast f l).getLast h = f (l.getLast (by simpa using h)) := by
  match l with
  | [_] => simp
  | _ :: _ :: _ =>
    simp only [modifyLast_cons_cons, getLast_cons_cons]
    rw [getLast_cons (by simp), getLast_modifyLast]

@[simp, grind =]
theorem getLast?_modifyLast (f : α → α) (l : List α) :
    (modifyLast f l).getLast? = Option.map f l.getLast? := by
  match l with
  | [] => simp
  | _ :: _ =>
    rw [getLast?_eq_some_getLast (by simp), getLast_modifyLast]
    rw [getLast?_eq_some_getLast (by simp), Option.map_some]

@[simp, grind =]
theorem dropLast_modifyLast {f : α → α} {l : List α} :
    dropLast (modifyLast f l) = dropLast l := by
  match l with
  | [] | [_] => simp
  | _ :: _ :: _ =>
    rw [modifyLast_cons_cons, dropLast_cons_cons]
    rw [dropLast_cons_of_ne_nil (by simp), dropLast_modifyLast]

@[simp]
theorem drop_modifyLast {f : α → α} {l : List α} {i : Nat} :
    drop i (modifyLast f l) = modifyLast f (drop i l) := by
  match i, l with
  | 0, _ | _, nil | _ + 1, [_] => simp
  | _ + 1, _ :: _ :: _ =>
    rw [modifyLast_cons_cons, drop_succ_cons, drop_succ_cons, drop_modifyLast]

@[simp]
theorem take_modifyLast_of_lt_length {f : α → α} {l : List α} {i : Nat} (h : i < l.length) :
    take i (modifyLast f l) = take i l := by
  match i, l with
  | 0, _ => simp
  | _ + 1, _ :: _ :: _ =>
    rw [modifyLast_cons_cons, take_succ_cons, take_succ_cons, take_modifyLast_of_lt_length]
    simpa using h

@[grind =]
theorem eraseIdx_modifyLast_length_sub_one {f : α → α} {l : List α} :
    (l.modifyLast f).eraseIdx (l.length - 1) = l.eraseIdx (l.length - 1) := by
  rw [eraseIdx_length_sub_one]
  rw [← length_modifyLast (f := f)]
  rw [eraseIdx_length_sub_one, dropLast_modifyLast]

@[simp] theorem eraseIdx_modifyLast_of_lt_length_sub_one {f : α → α} {l : List α} {i : Nat}
  (h : i < l.length - 1) :
    (l.modifyLast f).eraseIdx i = (l.eraseIdx i).modifyLast f := by
  match i, l with
  | 0, _ :: _ :: _  => simp
  | _ + 1, _ :: _ :: _ =>
    rw [modifyLast_cons_cons, eraseIdx_cons_succ, eraseIdx_cons_succ]
    rw [length_cons, Nat.add_sub_cancel] at h
    rw [eraseIdx_modifyLast_of_lt_length_sub_one (by omega)]
    rw [modifyLast_cons_of_ne_nil]
    apply ne_nil_of_length_pos
    rw [length_eraseIdx_of_lt (by omega)]
    omega

@[simp]
theorem modifyLast_id {l : List α} :
    modifyLast id l = l := by
  match l with
  | [] | [_] => simp [modifyLast_nil]
  | _ :: _ :: _ => rw [modifyLast_cons_cons, modifyLast_id]

@[simp, grind =]
theorem modifyLast_tail {f : α → α} {l : List α} :
    modifyLast f l.tail = (modifyLast f l).tail := by
  match l with | [] | [_] | _ :: _ :: _  => simp

theorem modifyHead_eq_reverse_modifyLast_reverse {f : α → α} {l : List α} :
    modifyHead f l = (modifyLast f l.reverse).reverse := by
  match l with
  | [] => simp
  | _ :: _ =>
    rw [reverse_cons, modifyLast_concat, reverse_concat, reverse_reverse, modifyHead_cons]

theorem reverse_modifyHead_eq_modifyLast_reverse {f : α → α} {l : List α} :
    (modifyHead f l).reverse = modifyLast f l.reverse := by
  rw [modifyHead_eq_reverse_modifyLast_reverse, reverse_reverse]

theorem reverse_modifyLast_eq_modifyHead_reverse {f : α → α} {l : List α} :
    (modifyLast f l).reverse = modifyHead f l.reverse := by
  rw [modifyHead_eq_reverse_modifyLast_reverse, reverse_reverse]

theorem modifyLast_eq_reverse_modifyHead_reverse {f : α → α} {l : List α} :
    modifyLast f l = (modifyHead f l.reverse).reverse := by
  rw [← reverse_modifyLast_eq_modifyHead_reverse, reverse_reverse]

end List
