/-
Copyright (c) 2026 Kry10. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wrenna Robson
-/
module

public import Mathlib.GroupTheory.InnerAutomorphism
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The outer automorphism group

The *outer automorphism group* of a group `G` is the quotient of its automorphism group by the
inner automorphisms, `MulAut G ⧸ MulAut.inner G`. It is a group because `MulAut.inner G` is
normal (`MulAut.normal_inner`).

## Main definitions

* `MulAut.Outer G` : the outer automorphism group `MulAut G ⧸ MulAut.inner G`.
* `MulAut.Outer.of` : the canonical projection `MulAut G →* MulAut.Outer G`.
* `MulAut.Outer.congr` : the isomorphism of outer automorphism groups induced by `G ≃* H`.
-/

@[expose] public section

namespace MulAut
variable {G : Type*} [Group G]

/-- The **outer automorphism group** of a multiplicative group `G`. -/
@[to_additive /-- The **outer automorphism group** of an additive group `G`. -/]
abbrev Outer (G : Type*) [Group G] := MulAut G ⧸ MulAut.inner G

namespace Outer

/-- The canonical projection from `MulAut G` to the outer automorphism group. -/
@[to_additive
/-- The canonical projection from `AddAut G` to the outer automorphism group. -/]
def of : MulAut G →* Outer G := QuotientGroup.mk' (MulAut.inner G)

@[to_additive]
theorem of_surjective : Function.Surjective ⇑(of (G := G)) :=
  QuotientGroup.mk'_surjective _

@[to_additive (attr := simp)]
theorem ker_of : of.ker = MulAut.inner G := QuotientGroup.ker_mk' _

/-- An isomorphism `G ≃* H` induces an isomorphism of their outer automorphism groups. -/
@[to_additive
/-- An isomorphism `G ≃* H` induces an isomorphism of their outer automorphism groups. -/]
def congr {H : Type*} [Group H] (e : G ≃* H) : Outer G ≃* Outer H :=
  QuotientGroup.congr (MulAut.inner G) (MulAut.inner H) (MulAut.congr e) (map_inner_congr e)

@[to_additive (attr := simp)]
theorem congr_of {H : Type*} [Group H] (e : G ≃* H) (f : MulAut G) :
    congr e (of f) = of (MulAut.congr e f) := rfl

@[to_additive (attr := simp)]
theorem congr_symm_of {H : Type*} [Group H] (e : G ≃* H) (f : MulAut H) :
    (congr e).symm (of f) = of (MulAut.congr e.symm f) := rfl

end Outer

end MulAut
