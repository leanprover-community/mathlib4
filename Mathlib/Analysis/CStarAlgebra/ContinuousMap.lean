/-
Copyright (c) 2024 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! # C⋆-algebras of continuous functions

We place these here because, for reasons related to the import hierarchy, they cannot be placed in
earlier files.
-/

public section

variable {X A : Type*}

namespace BoundedContinuousFunction

variable [TopologicalSpace X]

noncomputable instance [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra (X →ᵇ A) where

noncomputable instance [NonUnitalCommCStarAlgebra A] : NonUnitalCommCStarAlgebra (X →ᵇ A) where

noncomputable instance [CStarAlgebra A] : CStarAlgebra (X →ᵇ A) where

noncomputable instance [CommCStarAlgebra A] : CommCStarAlgebra (X →ᵇ A) where

end BoundedContinuousFunction

namespace ContinuousMap

variable [TopologicalSpace X] [CompactSpace X]

noncomputable instance [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra C(X, A) where

noncomputable instance [NonUnitalCommCStarAlgebra A] : NonUnitalCommCStarAlgebra C(X, A) where

noncomputable instance [CStarAlgebra A] : CStarAlgebra C(X, A) where

noncomputable instance [CommCStarAlgebra A] : CommCStarAlgebra C(X, A) where

end ContinuousMap

namespace ZeroAtInftyContinuousMap

open scoped ZeroAtInfty

noncomputable instance [TopologicalSpace X] [NonUnitalCStarAlgebra A] :
    NonUnitalCStarAlgebra C₀(X, A) where

noncomputable instance [TopologicalSpace X] [NonUnitalCommCStarAlgebra A] :
    NonUnitalCommCStarAlgebra C₀(X, A) where

end ZeroAtInftyContinuousMap
