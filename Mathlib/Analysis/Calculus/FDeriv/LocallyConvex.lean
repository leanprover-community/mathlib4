/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.Asymptotics

import Mathlib.Analysis.Asymptotics.Basic

/-! # The Fréchet derivative in locally convex topological vector spaces

In this file, we prove characterizations of the Fréchet derivative for locally convex spaces,
phrased in terms of `WithSeminorms`. These results are generalizations of the results for normed
spaces found in `Mathlib.Analysis.Calculus.FDeriv.Defs`.
-/

public section

namespace WithSeminorms

open scoped Topology

variable {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  {f : E → F} {f' : E →L[𝕜] F} {s : Set E} {x : E} {p : SeminormFamily 𝕜 F ι} {L : Filter (E × E)}

theorem hasFDerivAtFilter_iff_isLittleO (hp : WithSeminorms p) : HasFDerivAtFilter f f' L ↔
    ∀ i, (fun x => p i (f x.1 - f x.2 - f' (x.1 - x.2))) =o[L] fun x => x.1 - x.2 := by
  simp [hasFDerivAtFilter_iff_isLittleOTVS, hp.isLittleOTVS_iff_norm_right, Function.comp_def]

theorem hasFDerivAt_iff_isLittleO (hp : WithSeminorms p) : HasFDerivAt f f' x ↔
    ∀ i, (fun x' ↦ p i (f x' - f x - f' (x' - x))) =o[𝓝 x] fun x' ↦ x' - x := by
  simp [hasFDerivAt_iff_isLittleOTVS, hp.isLittleOTVS_iff_norm_right, Function.comp_def]

theorem hasFDerivWithinAt_iff_isLittleO (hp : WithSeminorms p) : HasFDerivWithinAt f f' s x ↔
    ∀ i, (fun x' ↦ p i (f x' - f x - f' (x' - x))) =o[𝓝[s] x] fun x' ↦ x' - x := by
  simp [hasFDerivWithinAt_iff_isLittleOTVS, hp.isLittleOTVS_iff_norm_right, Function.comp_def]

theorem hasStrictFDerivAt_iff_isLittleO (hp : WithSeminorms p) : HasStrictFDerivAt f f' x ↔
    ∀ i, (fun y ↦ p i (f y.1 - f y.2 - f' (y.1 - y.2))) =o[𝓝 (x, x)] fun y ↦ y.1 - y.2 := by
  simp [hasStrictFDerivAt_iff_isLittleOTVS, hp.isLittleOTVS_iff_norm_right, Function.comp_def]

end WithSeminorms
