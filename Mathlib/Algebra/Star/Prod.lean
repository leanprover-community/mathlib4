/-
Copyright (c) 2022 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Star.Basic

/-!
# Basic Results about Star on Product Type

This file provides basic results about the star on product types defined in
`Mathlib/Algebra/Notation/Prod.lean`.
-/

public section

universe u v w

variable {R : Type u} {S : Type v}

namespace Prod

instance [Star R] [Star S] [TrivialStar R] [TrivialStar S] : TrivialStar (R × S) where
  star_trivial _ := Prod.ext (star_trivial _) (star_trivial _)

instance [Star R] [InvolutiveStar R] [Star S] [InvolutiveStar S] : InvolutiveStar (R × S) where
  star_involutive _ := Prod.ext (star_star _) (star_star _)

instance [Mul R] [Mul S] [Star R] [StarMul R] [Star S] [StarMul S] :
    StarMul (R × S) where
  star_mul _ _ := Prod.ext (star_mul _ _) (star_mul _ _)

instance [AddMonoid R] [AddMonoid S] [Star R] [StarAddMonoid R] [Star S] [StarAddMonoid S] :
    StarAddMonoid (R × S) where
  star_add _ _ := Prod.ext (star_add _ _) (star_add _ _)

instance [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] [Star R] [StarRing R] [Star S]
    [StarRing S] : StarRing (R × S) :=
  { (inferInstance : StarAddMonoid (R × S)),
    (inferInstance : StarMul (R × S)) with }

instance {α : Type w} [SMul α R] [SMul α S] [Star α] [Star R] [Star S]
    [StarModule α R] [StarModule α S] : StarModule α (R × S) where
  star_smul _ _ := Prod.ext (star_smul _ _) (star_smul _ _)

end Prod

namespace IsStarOrtho

open scoped StarRing

variable [NonUnitalSemiring R] [Star R] [StarRing R] [NonUnitalSemiring S] [Star S] [StarRing S]

lemma prod_iff {x y : R × S} : x ⋆⟂ y ↔ x.1 ⋆⟂ y.1 ∧ x.2 ⋆⟂ y.2 := by
  aesop (add simp [isStarOrtho_iff, Prod.ext_iff])

protected lemma prod {a b : R} {x y : S} (hab : a ⋆⟂ b) (hxy : x ⋆⟂ y) : (a, x) ⋆⟂ (b, y) :=
  prod_iff.mpr ⟨hab, hxy⟩

end IsStarOrtho

theorem Units.embed_product_star [Monoid R] [Star R] [InvolutiveStar R] [StarMul R] (u : Rˣ) :
    Units.embedProduct R (star u) = star (Units.embedProduct R u) :=
  rfl
