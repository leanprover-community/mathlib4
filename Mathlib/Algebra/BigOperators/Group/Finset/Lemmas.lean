/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Notation.Support

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Miscellaneous lemmas on big operators

The lemmas in this file have been moved out of
`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` to reduce its imports.
-/

public section

variable {ι κ M N : Type*}

@[deprecated "Use FunLike.coe_sum" (since := "2026-12-02")]
theorem AddMonoidHom.coe_finsetSum [AddZeroClass M] [AddCommMonoid N] (f : ι → M →+ N)
    (s : Finset ι) :
    ⇑(∑ x ∈ s, f x) = ∑ x ∈ s, ⇑(f x) :=
  map_sum (AddMonoidHom.coeFn M N) _ _

@[to_additive existing, deprecated "Use FunLike.coe_prod" (since := "2026-12-02")]
theorem MonoidHom.coe_finsetProd [MulOneClass M] [CommMonoid N] (f : ι → M →* N) (s : Finset ι) :
    ⇑(∏ x ∈ s, f x) = ∏ x ∈ s, ⇑(f x) :=
  map_prod (MonoidHom.coeFn M N) _ _

@[deprecated "Use sum_apply" (since := "2026-12-02")]
theorem AddMonoidHom.finsetSum_apply [AddZeroClass M] [AddCommMonoid N] (f : ι → M →+ N)
    (s : Finset ι)
    (b : M) : (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b :=
  map_sum (AddMonoidHom.eval b) _ _

@[to_additive existing, deprecated "Use prod_apply" (since := "2026-12-02")]
theorem MonoidHom.finsetProd_apply [MulOneClass M] [CommMonoid N] (f : ι → M →* N) (s : Finset ι)
    (b : M) : (∏ x ∈ s, f x) b = ∏ x ∈ s, f x b :=
  map_prod (MonoidHom.eval b) _ _

namespace Finset

variable [CommMonoid M]

open Function in
@[to_additive]
lemma mulSupport_prod (s : Finset ι) (f : ι → κ → M) :
    mulSupport (fun x ↦ ∏ i ∈ s, f i x) ⊆ ⋃ i ∈ s, mulSupport (f i) := by
  simp only [mulSupport_subset_iff', Set.mem_iUnion, not_exists, notMem_mulSupport]
  exact fun x ↦ prod_eq_one

-- TODO : add multiset sum version
@[to_additive]
lemma isSquare_prod {s : Finset ι} (f : ι → M) (h : ∀ c ∈ s, IsSquare (f c)) :
    IsSquare (∏ i ∈ s, f i) := by
  rw [isSquare_iff_exists_sq]
  use (∏ (x : s), ((isSquare_iff_exists_sq _).mp (h _ x.property)).choose)
  rw [@sq, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort]
  congr
  ext i
  rw [← @sq]
  exact ((isSquare_iff_exists_sq _).mp (h _ i.property)).choose_spec

end Finset
