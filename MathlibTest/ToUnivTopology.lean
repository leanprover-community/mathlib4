module

import Mathlib.Tactic.ToUniv
public import Mathlib.Topology.Compactness.Compact

/-! Tests for `@[to_univ]` on real topology lemmas. -/

open Set Topology Filter

set_option linter.unusedVariables false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

attribute [to_univ _root_.isCompact_range'] IsCompact.image_of_continuousOn

/--
info: isCompact_range'.{u, v} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
  {f : X → Y} (hf : Continuous f) : IsCompact (range f)
-/
#guard_msgs (whitespace := lax) in #check isCompact_range'

example [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    isCompact_range' hf = isCompact_range hf := rfl

@[to_univ continuousAt_tendsto (drop := hx hs)]
theorem continuousWithinAt_tendsto {f : X → Y} {s : Set X} {x : X} (hx : x ∈ s)
    (hf : ContinuousWithinAt f s x) (hs : s ∈ 𝓝[s] x) : Tendsto f (𝓝[s] x) (𝓝 (f x)) :=
  hf

/--
info: continuousAt_tendsto.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  {x : X} (hf : ContinuousAt f x) : Tendsto f (𝓝 x) (𝓝 (f x))
-/
#guard_msgs (whitespace := lax) in #check continuousAt_tendsto

/-! Default namespaces registered by `@[to_univ_ns]` in Mathlib. -/

@[to_univ]
theorem IsCompact.toUnivNsTest {s : Set X} (hs : IsCompact s) : IsCompact s := hs

/-- info: CompactSpace.toUnivNsTest.{u_1} {X : Type u_1} [TopologicalSpace X] [CompactSpace X] : CompactSpace X -/
#guard_msgs (whitespace := lax) in #check CompactSpace.toUnivNsTest

@[to_univ]
theorem ContinuousOn.toUnivNsTest {f : X → Y} {s : Set X} (hf : ContinuousOn f s) :
    ContinuousOn f s := hf

/-- info: Continuous.toUnivNsTest.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} (hf : Continuous f) : Continuous f -/
#guard_msgs (whitespace := lax) in #check Continuous.toUnivNsTest

@[to_univ]
theorem ContinuousWithinAt.toUnivNsTest {f : X → Y} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) : ContinuousWithinAt f s x := hf

/-- info: ContinuousAt.toUnivNsTest.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {x : X} (hf : ContinuousAt f x) : ContinuousAt f x -/
#guard_msgs (whitespace := lax) in #check ContinuousAt.toUnivNsTest
