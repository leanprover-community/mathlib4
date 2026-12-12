/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.GroupWithZero.Hom.Instances
public import Mathlib.Algebra.Ring.FunLike
public import Mathlib.Tactic.FastInstance

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Ring instances on spaces of zero-preserving morphisms
-/

@[expose] public section

namespace ZeroHom

variable {M N : Type*}

instance [Zero M] [MulZeroClass N] [HasDistribNeg N] : HasDistribNeg (ZeroHom M N) :=
  fast_instance% FunLike.hasDistribNeg

instance [Zero M] [NonUnitalNonAssocSemiring N] : NonUnitalNonAssocSemiring (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalNonAssocSemiring

instance [Zero M] [NonUnitalSemiring N] : NonUnitalSemiring (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalSemiring

instance [Zero M] [NonUnitalNonAssocCommSemiring N] :
    NonUnitalNonAssocCommSemiring (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalNonAssocCommSemiring

instance [Zero M] [NonUnitalCommSemiring N] : NonUnitalCommSemiring (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalCommSemiring

instance [Zero M] [NonUnitalNonAssocRing N] : NonUnitalNonAssocRing (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalNonAssocRing

instance [Zero M] [NonUnitalRing N] : NonUnitalRing (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalRing

instance [Zero M] [NonUnitalNonAssocCommRing N] : NonUnitalNonAssocCommRing (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalNonAssocCommRing

instance [Zero M] [NonUnitalCommRing N] : NonUnitalCommRing (ZeroHom M N) :=
  fast_instance% FunLike.nonUnitalCommRing

end ZeroHom
