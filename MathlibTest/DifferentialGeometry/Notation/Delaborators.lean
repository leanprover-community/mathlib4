module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Tests for the differential geometry delaborators

Specific tests for the delaborators corresponding to the custom elaborators.
-/

set_option pp.unicode.fun true

open Bundle Filter Function Topology
open scoped Manifold ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  (f : M → M) (x : M) (s : Set M) (f' : TangentSpace I x →L[ℝ] TangentSpace I (f x))
  (v : (x : M) → TangentSpace I x) (n : ℕ)

/-- info: MDiff f : Prop -/
#guard_msgs in
#check MDifferentiable I I f

/-- info: MDiff (T% v) : Prop -/
#guard_msgs in
#check MDiff (T% v)

/-- info: MDiffAt f x : Prop -/
#guard_msgs in
#check MDiffAt f x

/-- info: MDiffAt (T% v) x : Prop -/
#guard_msgs in
#check MDiffAt (T% v) x

/-- info: MDiff[s] f : Prop -/
#guard_msgs in
#check MDifferentiableOn I I f s

/-- info: MDiff[s] (T% v) : Prop -/
#guard_msgs in
#check MDifferentiableOn I I.tangent (T% v) s

/-- info: MDiff[s] (T% v) : Prop -/
#guard_msgs in
#check MDiff[s] (T% v)

-- The partially applied form omitting `s` is not delaborated.
/-- info: MDifferentiableOn I I f : Set M → Prop -/
#guard_msgs in
#check MDifferentiableOn I I f

/-- info: MDiffAt[s] f x : Prop -/
#guard_msgs in
#check MDiffAt[s] f x

/-- info: MDiffAt (T% v) x : Prop -/
#guard_msgs in
#check MDiffAt (T% v) x

/-- info: MDiffAt[s] (T% v) x : Prop -/
#guard_msgs in
#check MDiffAt[s] (T% v) x

/-- info: mfderiv% f x : TangentSpace I x →L[ℝ] TangentSpace I (f x) -/
#guard_msgs in
#check mfderiv% f x

/-- info: mfderiv% (T% v) x : TangentSpace I x →L[ℝ] TangentSpace I.tangent ⟨x, v x⟩ -/
#guard_msgs in
#check mfderiv% (T% v) x

/-- info: mfderiv[s] f x : TangentSpace I x →L[ℝ] TangentSpace I (f x) -/
#guard_msgs in
#check mfderivWithin I I f s x

/-- info: mfderiv[s] f x : TangentSpace I x →L[ℝ] TangentSpace I (f x) -/
#guard_msgs in
#check mfderiv[s] f x

/-- info: ⟨x, v x⟩ : TotalSpace E (TangentSpace I) -/
#guard_msgs in
#check TotalSpace.mk' E x (v x)

/-- info: ⟨x, v x⟩ : TotalSpace E (TangentSpace I) -/
#guard_msgs in
#check TotalSpace.mk (F := E) x (v x)

/-- info: UniqueMDiff[s] : Prop -/
#guard_msgs in
#check UniqueMDiffOn I s

/-- info: UniqueMDiffAt[s] : M → Prop -/
#guard_msgs in
#check UniqueMDiffWithinAt I s

/-- info: UniqueMDiffAt[s] x : Prop -/
#guard_msgs in
#check UniqueMDiffWithinAt I s x

/-- info: UniqueMDiffAt[s] : M → Prop -/
#guard_msgs in
#check UniqueMDiffWithinAt (𝕜 := ℝ) I s

/-- info: HasMFDerivAt[s] f x f' : Prop -/
#guard_msgs in
#check HasMFDerivWithinAt I I f s x f'

/-- info: HasMFDerivAt[s] f x f' : Prop -/
#guard_msgs in
#check HasMFDerivAt[s] f x f'

/-- info: HasMFDerivAt% f x f' : Prop -/
#guard_msgs in
#check HasMFDerivAt I I f x f'

/-- info: HasMFDerivAt% f x f' : Prop -/
#guard_msgs in
#check HasMFDerivAt% f x f'

/-- info: CMDiffAt[s] (↑n) f x : Prop -/
#guard_msgs in
#check CMDiffAt[s] n f x

/-- info: CMDiffAt[s] (↑n) f x : Prop -/
#guard_msgs in
#check ContMDiffWithinAt I I n f s x

/-- info: CMDiffAt (↑n) f x : Prop -/
#guard_msgs in
#check CMDiffAt n f x

/-- info: CMDiffAt (↑n) f x : Prop -/
#guard_msgs in
#check ContMDiffAt I I n f x

/-- info: CMDiff[s] (↑n) f : Prop -/
#guard_msgs in
#check ContMDiffOn I I n f s

/-- info: CMDiff[s] (↑n) f : Prop -/
#guard_msgs in
#check CMDiff[s] n f

/-- info: CMDiff (↑n) f : Prop -/
#guard_msgs in
#check ContMDiff I I n f

/-- info: CMDiff (↑n) f : Prop -/
#guard_msgs in
#check CMDiff n f

section TotalSpace

variable {𝕜 B : Type*} {E : B → Type*}

variable
  -- Let `E` be a fiber bundle with base `B` and fiber `F` (a vector space over `𝕜`)
  [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [NormedAddCommGroup F] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [FiberBundle F E]
  -- Moreover let `E` be a vector bundle
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module 𝕜 (E x)] [VectorBundle 𝕜 F E]
  -- Let the base `B` be charted over a fixed model space `HB`
  {HB : Type*} [TopologicalSpace HB] [ChartedSpace HB B]
  -- Moreover let `HB` be modelled on a normed space `EB` so that `B` (and hence `E`) have
  -- differentiable structures
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {I : ModelWithCorners 𝕜 EB HB}

variable {f : B → 𝕜} {a : 𝕜} {s : Π x : B, E x} {u : Set B} {x₀ : B}
  {f' : TangentSpace I x₀ →L[𝕜] TangentSpace (I.prod 𝓘(𝕜, F)) (⟨x₀, s x₀⟩ : TotalSpace F E)}

/--
info: mfderiv% (T% s) : (x : B) → TangentSpace I x →L[𝕜] TangentSpace (I.prod 𝓘(𝕜, F)) ⟨x, s x⟩
-/
#guard_msgs in
#check mfderiv I (I.prod 𝓘(𝕜, F)) (T% s)

/--
info: mfderiv% (T% s) : (x : B) → TangentSpace I x →L[𝕜] TangentSpace (I.prod 𝓘(𝕜, F)) ⟨x, s x⟩
-/
#guard_msgs in
#check mfderiv% (T% s)

/-- info: mfderiv[u] (T% s) x₀ : TangentSpace I x₀ →L[𝕜] TangentSpace (I.prod 𝓘(𝕜, F)) ⟨x₀, s x₀⟩ -/
#guard_msgs in
#check mfderivWithin I (I.prod 𝓘(𝕜, F)) (T% s) u x₀

/-- info: mfderiv[u] (T% s) x₀ : TangentSpace I x₀ →L[𝕜] TangentSpace (I.prod 𝓘(𝕜, F)) ⟨x₀, s x₀⟩ -/
#guard_msgs in
#check mfderiv[u] (T% s) x₀

/-- info: MDiff (T% s) : Prop -/
#guard_msgs in
#check MDifferentiable I (I.prod 𝓘(𝕜, F)) (T% s)

/-- info: MDiff (T% s) : Prop -/
#guard_msgs in
#check MDiff (T% s)

/-- info: MDiffAt (T% s) x₀ : Prop -/
#guard_msgs in
#check MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (T% s) x₀

/-- info: MDiffAt (T% s) x₀ : Prop -/
#guard_msgs in
#check MDiffAt (T% s) x₀

/-- info: MDiff[u] (T% s) : Prop -/
#guard_msgs in
#check MDifferentiableOn I (I.prod 𝓘(𝕜, F)) (T% s) u

/-- info: MDiff[u] (T% s) : Prop -/
#guard_msgs in
#check MDiff[u] (T% s)

/-- info: MDiffAt[u] (T% s) x₀ : Prop -/
#guard_msgs in
#check MDifferentiableWithinAt I (I.prod 𝓘(𝕜, F)) (T% s) u x₀

/-- info: MDiffAt[u] (T% s) x₀ : Prop -/
#guard_msgs in
#check MDiffAt[u] (T% s) x₀

/-- info: HasMFDerivAt[u] (T% s) x₀ f' : Prop -/
#guard_msgs in
#check HasMFDerivWithinAt I (I.prod 𝓘(𝕜, F)) (T% s) u x₀ f'

/-- info: HasMFDerivAt[u] (T% s) x₀ f' : Prop -/
#guard_msgs in
#check HasMFDerivAt[u] (T% s) x₀ f'

/-- info: HasMFDerivAt% (T% s) x₀ f' : Prop -/
#guard_msgs in
#check HasMFDerivAt I (I.prod 𝓘(𝕜, F)) (T% s) x₀ f'

/-- info: HasMFDerivAt% (T% s) x₀ f' : Prop -/
#guard_msgs in
#check HasMFDerivAt% (T% s) x₀ f'

/-- info: CMDiffAt[u] ↑n (T% s) : B → Prop -/
#guard_msgs in
#check ContMDiffWithinAt I (I.prod 𝓘(𝕜, F)) n (T% s) u

/-- info: CMDiffAt[u] ↑n (T% s) : B → Prop -/
#guard_msgs in
#check CMDiffAt[u] n (T% s)

/-- info: CMDiffAt ↑n (T% s) : B → Prop -/
#guard_msgs in
#check ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (T% s)

/-- info: CMDiffAt ↑n (T% s) : B → Prop -/
#guard_msgs in
#check CMDiffAt n (T% s)

/-- info: CMDiff[u] ↑n (T% s) : Prop -/
#guard_msgs in
#check ContMDiffOn I (I.prod 𝓘(𝕜, F)) n (T% s) u

/-- info: CMDiff[u] ↑n (T% s) : Prop -/
#guard_msgs in
#check CMDiff[u] n (T% s)

/-- info: CMDiff ↑n (T% s) : Prop -/
#guard_msgs in
#check ContMDiff I (I.prod 𝓘(𝕜, F)) n (T% s)

/-- info: CMDiff ↑n (T% s) : Prop -/
#guard_msgs in
#check CMDiff n (T% s)

end TotalSpace

section ambiguity

variable {g : E × E → M} in
/-- info: MDiff g : Prop -/
#guard_msgs in
#check MDifferentiable 𝓘(ℝ, E × E) I g

variable {g : E × E → M} in
/-- info: MDiff g : Prop -/
#guard_msgs in
#check MDifferentiable ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) I g

-- Note: information about the model with corners is omitted even in ambiguous situations.
variable {g : E × E → E × E}
/-- info: MDiff g : Prop -/
#guard_msgs in
#check MDifferentiable 𝓘(ℝ, E × E) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) g

-- The charts and the maps agree by definition, so unification can see through the difference.
example : MDifferentiable 𝓘(ℝ, E × E) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (@id (E × E)) := by
  apply mdifferentiable_id

-- Hovering over the goal in the infoview shows the different models used,
-- so the information is still there (just not presented by default).

-- Disabling the use of notation also displays that two different models with corners are used.
variable {g : E × E → E × E}
/--
info: MDifferentiable (modelWithCornersSelf Real (Prod E E))
  ((modelWithCornersSelf Real E).prod (modelWithCornersSelf Real E)) g : Prop
-/
#guard_msgs in
set_option pp.notation false in
#check MDifferentiable 𝓘(ℝ, E × E) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) g

end ambiguity
