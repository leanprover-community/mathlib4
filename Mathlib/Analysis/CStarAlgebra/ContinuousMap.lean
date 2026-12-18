/-
Copyright (c) 2024 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # C⋆-algebras of continuous functions

We place these here because, for reasons related to the import hierarchy, they cannot be placed in
earlier files.
-/

public section

variable {X A : Type*}
noncomputable section

namespace BoundedContinuousFunction

variable [TopologicalSpace X]

instance [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra (X →ᵇ A) where

instance [NonUnitalCommCStarAlgebra A] : NonUnitalCommCStarAlgebra (X →ᵇ A) where

instance [CStarAlgebra A] : CStarAlgebra (X →ᵇ A) where

instance [CommCStarAlgebra A] : CommCStarAlgebra (X →ᵇ A) where

end BoundedContinuousFunction

namespace ContinuousMap

variable [TopologicalSpace X] [CompactSpace X]

instance [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra C(X, A) where

instance [NonUnitalCommCStarAlgebra A] : NonUnitalCommCStarAlgebra C(X, A) where

instance [CStarAlgebra A] : CStarAlgebra C(X, A) where

instance [CommCStarAlgebra A] : CommCStarAlgebra C(X, A) where

end ContinuousMap

namespace ZeroAtInftyContinuousMap

open scoped ZeroAtInfty

instance [TopologicalSpace X] [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra C₀(X, A) where

instance [TopologicalSpace X] [NonUnitalCommCStarAlgebra A] :
    NonUnitalCommCStarAlgebra C₀(X, A) where

end ZeroAtInftyContinuousMap
