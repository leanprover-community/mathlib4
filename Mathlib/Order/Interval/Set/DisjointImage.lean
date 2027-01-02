/-
Copyright (c) 2027 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Order.Monotone.Defs

import Mathlib.Order.Interval.Set.Disjoint

/-!
# Monotone functions and disjoint intervals

In this file we show that a monotone or antitone function
sends the endpoints of two disjoint intervals to the endpoints of two disjoint intervals.
For example, if `f` is monotone and `Set.Ioc a b` is disjoint from `Set.Ioc c d`,
then `Set.Ioc (f a) (f b)` is disjoint from `Set.Ioc (f c) (f d)`.

We prove these theorems for `MonotoneOn`, `AntitoneOn`, `Monotone`, and `Antitone` functions.
The theorems are named after the intervals in the domain. An antitone function swaps the endpoints,
so, e.g., `Set.Ioc a b` in the domain corresponds to `Set.Ico (f b) (f a)` in the codomain.
-/

open Set

public section

section LinearOrderDom

variable {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β} {a b c d : α} {s : Set α}

namespace MonotoneOn

@[to_dual (reorder := a b, c d, ha hb, hc hd) (rename := a ↔ b, c ↔ d, ha ↔ hb, hc ↔ hd)
  map_disjoint_Ico_Ico]
theorem map_disjoint_Ioc_Ioc (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (hdisj : Disjoint (Ioc a b) (Ioc c d)) :
    Disjoint (Ioc (f a) (f b)) (Ioc (f c) (f d)) := by
  grind [Ioc_disjoint_Ioc, Ioc_disjoint_Ioc_of_le, MonotoneOn]

@[to_dual (reorder := b c, hb hc) (rename := b ↔ c, hb ↔ hc) map_disjoint_Ici_Ico]
theorem map_disjoint_Iic_Ioc (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hdisj : Disjoint (Iic a) (Ioc b c)) : Disjoint (Iic (f a)) (Ioc (f b) (f c)) := by
  have := hdisj.notMem_of_mem_left (a := min a c)
  grind [MonotoneOn]

@[to_dual (reorder := a b, ha hb) (rename := a ↔ b, ha ↔ hb) map_disjoint_Ico_Iio]
theorem map_disjoint_Ioc_Ioi (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hdisj : Disjoint (Ioc a b) (Ioi c)) : Disjoint (Ioc (f a) (f b)) (Ioi (f c)) := by
  have := hdisj.notMem_of_mem_left (a := b)
  grind [MonotoneOn]

@[to_dual map_disjoint_Ici_Iio]
theorem map_disjoint_Iic_Ioi (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hdisj : Disjoint (Iic a) (Ioi b)) : Disjoint (Iic (f a)) (Ioi (f b)) := by
  have := hdisj.notMem_of_mem_left (a := a)
  grind [MonotoneOn]

@[to_dual self (reorder := a b, c d, ha hb, hc hd)]
theorem map_disjoint_Ioo_Ioo [DenselyOrdered α] (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : d ∈ s) (hdisj : Disjoint (Ioo a b) (Ioo c d)) :
    Disjoint (Ioo (f a) (f b)) (Ioo (f c) (f d)) := by
  grind [Ioo_disjoint_Ioo, MonotoneOn]

@[to_dual (reorder := a b, ha hb) (rename := a ↔ b, ha ↔ hb) map_disjoint_Ioo_Iio]
theorem map_disjoint_Ioo_Ioi [DenselyOrdered α] (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hdisj : Disjoint (Ioo a b) (Ioi c)) :
    Disjoint (Ioo (f a) (f b)) (Ioi (f c)) := by
  have : ¬max a c < b := fun h ↦ by
    obtain ⟨x, hx, hxb⟩ := exists_between h
    exact hdisj.notMem_of_mem_left ⟨(le_max_left a c).trans_lt hx, hxb⟩
      ((le_max_right a c).trans_lt hx)
  grind [MonotoneOn]

@[to_dual map_disjoint_Ioi_Iio]
theorem map_disjoint_Iio_Ioi [DenselyOrdered α] (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hdisj : Disjoint (Iio a) (Ioi b)) : Disjoint (Iio (f a)) (Ioi (f b)) := by
  grind [Iio_disjoint_Ioi_iff, MonotoneOn]

end MonotoneOn

namespace AntitoneOn

@[to_dual (reorder := a b, c d, ha hb, hc hd) (rename := a ↔ b, c ↔ d, ha ↔ hb, hc ↔ hd)
  map_disjoint_Ico_Ico]
theorem map_disjoint_Ioc_Ioc (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (hdisj : Disjoint (Ioc a b) (Ioc c d)) :
    Disjoint (Ico (f b) (f a)) (Ico (f d) (f c)) := by
  grind [Ioc_disjoint_Ioc, AntitoneOn]

@[to_dual (reorder := b c, hb hc) (rename := b ↔ c, hb ↔ hc) map_disjoint_Ici_Ico]
theorem map_disjoint_Iic_Ioc (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hdisj : Disjoint (Iic a) (Ioc b c)) : Disjoint (Ici (f a)) (Ico (f c) (f b)) := by
  have := hdisj.notMem_of_mem_left (a := min a c)
  grind [AntitoneOn]

@[to_dual (reorder := a b, ha hb) (rename := a ↔ b, ha ↔ hb) map_disjoint_Ico_Iio]
theorem map_disjoint_Ioc_Ioi (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hdisj : Disjoint (Ioc a b) (Ioi c)) : Disjoint (Ico (f b) (f a)) (Iio (f c)) := by
  have := hdisj.notMem_of_mem_left (a := b)
  grind [AntitoneOn]

@[to_dual map_disjoint_Ici_Iio]
theorem map_disjoint_Iic_Ioi (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hdisj : Disjoint (Iic a) (Ioi b)) : Disjoint (Ici (f a)) (Iio (f b)) := by
  have := hdisj.notMem_of_mem_left (a := a)
  grind [AntitoneOn]

@[to_dual self (reorder := a b, c d, ha hb, hc hd)]
theorem map_disjoint_Ioo_Ioo [DenselyOrdered α] (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : d ∈ s) (hdisj : Disjoint (Ioo a b) (Ioo c d)) :
    Disjoint (Ioo (f b) (f a)) (Ioo (f d) (f c)) := by
  grind [Ioo_disjoint_Ioo, AntitoneOn]

@[to_dual (reorder := a b, ha hb) (rename := a ↔ b, ha ↔ hb) map_disjoint_Ioo_Iio]
theorem map_disjoint_Ioo_Ioi [DenselyOrdered α] (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hdisj : Disjoint (Ioo a b) (Ioi c)) :
    Disjoint (Ioo (f b) (f a)) (Iio (f c)) := by
  have : ¬max a c < b := fun h ↦ by
    obtain ⟨x, hx, hxb⟩ := exists_between h
    exact hdisj.notMem_of_mem_left ⟨(le_max_left a c).trans_lt hx, hxb⟩
      ((le_max_right a c).trans_lt hx)
  grind [AntitoneOn]

@[to_dual map_disjoint_Ioi_Iio]
theorem map_disjoint_Iio_Ioi [DenselyOrdered α] (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hdisj : Disjoint (Iio a) (Ioi b)) : Disjoint (Ioi (f a)) (Iio (f b)) := by
  grind [Iio_disjoint_Ioi_iff, AntitoneOn]

end AntitoneOn

namespace Monotone

@[to_dual (reorder := a b, c d) (rename := a ↔ b, c ↔ d) map_disjoint_Ico_Ico]
theorem map_disjoint_Ioc_Ioc (hf : Monotone f) (hdisj : Disjoint (Ioc a b) (Ioc c d)) :
    Disjoint (Ioc (f a) (f b)) (Ioc (f c) (f d)) :=
  (hf.monotoneOn univ).map_disjoint_Ioc_Ioc (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

@[to_dual (reorder := b c) (rename := b ↔ c) map_disjoint_Ici_Ico]
theorem map_disjoint_Iic_Ioc (hf : Monotone f) (hdisj : Disjoint (Iic a) (Ioc b c)) :
    Disjoint (Iic (f a)) (Ioc (f b) (f c)) :=
  (hf.monotoneOn univ).map_disjoint_Iic_Ioc (mem_univ _) (mem_univ _) (mem_univ _) hdisj

@[to_dual (reorder := a b) (rename := a ↔ b) map_disjoint_Ico_Iio]
theorem map_disjoint_Ioc_Ioi (hf : Monotone f) (hdisj : Disjoint (Ioc a b) (Ioi c)) :
    Disjoint (Ioc (f a) (f b)) (Ioi (f c)) :=
  (hf.monotoneOn univ).map_disjoint_Ioc_Ioi (mem_univ _) (mem_univ _) (mem_univ _) hdisj

@[to_dual map_disjoint_Ici_Iio]
theorem map_disjoint_Iic_Ioi (hf : Monotone f) (hdisj : Disjoint (Iic a) (Ioi b)) :
    Disjoint (Iic (f a)) (Ioi (f b)) :=
  (hf.monotoneOn univ).map_disjoint_Iic_Ioi (mem_univ _) (mem_univ _) hdisj

@[to_dual self]
theorem map_disjoint_Ioo_Ioo [DenselyOrdered α] (hf : Monotone f)
    (hdisj : Disjoint (Ioo a b) (Ioo c d)) : Disjoint (Ioo (f a) (f b)) (Ioo (f c) (f d)) :=
  (hf.monotoneOn univ).map_disjoint_Ioo_Ioo (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

@[to_dual (reorder := a b) (rename := a ↔ b) map_disjoint_Ioo_Iio]
theorem map_disjoint_Ioo_Ioi [DenselyOrdered α] (hf : Monotone f)
    (hdisj : Disjoint (Ioo a b) (Ioi c)) : Disjoint (Ioo (f a) (f b)) (Ioi (f c)) :=
  (hf.monotoneOn univ).map_disjoint_Ioo_Ioi (mem_univ _) (mem_univ _) (mem_univ _) hdisj

@[to_dual map_disjoint_Ioi_Iio]
theorem map_disjoint_Iio_Ioi [DenselyOrdered α] (hf : Monotone f)
    (hdisj : Disjoint (Iio a) (Ioi b)) : Disjoint (Iio (f a)) (Ioi (f b)) :=
  (hf.monotoneOn univ).map_disjoint_Iio_Ioi (mem_univ _) (mem_univ _) hdisj

end Monotone

namespace Antitone

@[to_dual (reorder := a b, c d) (rename := a ↔ b, c ↔ d) map_disjoint_Ico_Ico]
theorem map_disjoint_Ioc_Ioc (hf : Antitone f) (hdisj : Disjoint (Ioc a b) (Ioc c d)) :
    Disjoint (Ico (f b) (f a)) (Ico (f d) (f c)) :=
  (hf.antitoneOn univ).map_disjoint_Ioc_Ioc (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

@[to_dual (reorder := b c) (rename := b ↔ c) map_disjoint_Ici_Ico]
theorem map_disjoint_Iic_Ioc (hf : Antitone f) (hdisj : Disjoint (Iic a) (Ioc b c)) :
    Disjoint (Ici (f a)) (Ico (f c) (f b)) :=
  (hf.antitoneOn univ).map_disjoint_Iic_Ioc (mem_univ _) (mem_univ _) (mem_univ _) hdisj

@[to_dual (reorder := a b) (rename := a ↔ b) map_disjoint_Ico_Iio]
theorem map_disjoint_Ioc_Ioi (hf : Antitone f) (hdisj : Disjoint (Ioc a b) (Ioi c)) :
    Disjoint (Ico (f b) (f a)) (Iio (f c)) :=
  (hf.antitoneOn univ).map_disjoint_Ioc_Ioi (mem_univ _) (mem_univ _) (mem_univ _) hdisj

@[to_dual map_disjoint_Ici_Iio]
theorem map_disjoint_Iic_Ioi (hf : Antitone f) (hdisj : Disjoint (Iic a) (Ioi b)) :
    Disjoint (Ici (f a)) (Iio (f b)) :=
  (hf.antitoneOn univ).map_disjoint_Iic_Ioi (mem_univ _) (mem_univ _) hdisj

@[to_dual self]
theorem map_disjoint_Ioo_Ioo [DenselyOrdered α] (hf : Antitone f)
    (hdisj : Disjoint (Ioo a b) (Ioo c d)) : Disjoint (Ioo (f b) (f a)) (Ioo (f d) (f c)) :=
  (hf.antitoneOn univ).map_disjoint_Ioo_Ioo (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

@[to_dual (reorder := a b) (rename := a ↔ b) map_disjoint_Ioo_Iio]
theorem map_disjoint_Ioo_Ioi [DenselyOrdered α] (hf : Antitone f)
    (hdisj : Disjoint (Ioo a b) (Ioi c)) : Disjoint (Ioo (f b) (f a)) (Iio (f c)) :=
  (hf.antitoneOn univ).map_disjoint_Ioo_Ioi (mem_univ _) (mem_univ _) (mem_univ _) hdisj

@[to_dual map_disjoint_Ioi_Iio]
theorem map_disjoint_Iio_Ioi [DenselyOrdered α] (hf : Antitone f)
    (hdisj : Disjoint (Iio a) (Ioi b)) : Disjoint (Ioi (f a)) (Iio (f b)) :=
  (hf.antitoneOn univ).map_disjoint_Iio_Ioi (mem_univ _) (mem_univ _) hdisj

end Antitone

end LinearOrderDom

/-!
## Unordered intervals

In this section, we prove theorems about `Set.uIoc` and `Set.uIoo`,
assuming that both domain and codomain are linearly ordered.
-/

section UnorderedInterval

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β} {a b c d : α} {s : Set α}

namespace MonotoneOn

theorem map_disjoint_uIoc_uIoc (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (hdisj : Disjoint (uIoc a b) (uIoc c d)) :
    Disjoint (uIoc (f a) (f b)) (uIoc (f c) (f d)) := by
  grind [uIoc, Ioc_disjoint_Ioc, MonotoneOn]

theorem map_disjoint_uIoo_uIoo [DenselyOrdered α] (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : d ∈ s) (hdisj : Disjoint (uIoo a b) (uIoo c d)) :
    Disjoint (uIoo (f a) (f b)) (uIoo (f c) (f d)) := by
  grind [uIoo, Ioo_disjoint_Ioo, MonotoneOn]

end MonotoneOn

namespace Monotone

theorem map_disjoint_uIoc_uIoc (hf : Monotone f) (hdisj : Disjoint (uIoc a b) (uIoc c d)) :
    Disjoint (uIoc (f a) (f b)) (uIoc (f c) (f d)) :=
  (hf.monotoneOn univ).map_disjoint_uIoc_uIoc (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

theorem map_disjoint_uIoo_uIoo [DenselyOrdered α] (hf : Monotone f)
    (hdisj : Disjoint (uIoo a b) (uIoo c d)) :
    Disjoint (uIoo (f a) (f b)) (uIoo (f c) (f d)) :=
  (hf.monotoneOn univ).map_disjoint_uIoo_uIoo (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

end Monotone

namespace AntitoneOn

theorem map_disjoint_uIoc_uIoc (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (hdisj : Disjoint (uIoc a b) (uIoc c d)) :
    Disjoint (uIoc (f a) (f b)) (uIoc (f c) (f d)) := by
  grind [uIoc, Ioc_disjoint_Ioc, AntitoneOn]

theorem map_disjoint_uIoo_uIoo [DenselyOrdered α] (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : d ∈ s) (hdisj : Disjoint (uIoo a b) (uIoo c d)) :
    Disjoint (uIoo (f a) (f b)) (uIoo (f c) (f d)) := by
  grind [uIoo, Ioo_disjoint_Ioo, AntitoneOn]

end AntitoneOn

namespace Antitone

theorem map_disjoint_uIoc_uIoc (hf : Antitone f) (hdisj : Disjoint (uIoc a b) (uIoc c d)) :
    Disjoint (uIoc (f a) (f b)) (uIoc (f c) (f d)) :=
  (hf.antitoneOn univ).map_disjoint_uIoc_uIoc (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

theorem map_disjoint_uIoo_uIoo [DenselyOrdered α] (hf : Antitone f)
    (hdisj : Disjoint (uIoo a b) (uIoo c d)) :
    Disjoint (uIoo (f a) (f b)) (uIoo (f c) (f d)) :=
  (hf.antitoneOn univ).map_disjoint_uIoo_uIoo (mem_univ _) (mem_univ _)
    (mem_univ _) (mem_univ _) hdisj

end Antitone

end UnorderedInterval
