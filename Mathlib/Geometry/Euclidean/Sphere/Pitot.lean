/-
Copyright (c) 2026 sysmemz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: sysmemz
-/
module

public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Pitot's theorem

If four consecutive segments are tangent to a common sphere, the two sums of lengths of
opposite sides agree. The contact points must lie on the segments. No assumption of
coplanarity, convexity or nondegeneracy is needed.

## References

* {url}`https://en.wikipedia.org/wiki/Pitot_theorem`
-/

@[expose] public section

namespace EuclideanGeometry.Sphere

open scoped Affine

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {s : Sphere P} {a b c d : P}

/-- The line through `a` and `b` is tangent to `s` at a point of the closed segment from
`a` to `b`. The contact point may be an endpoint. -/
def IsTangentToSegment (s : Sphere P) (a b : P) : Prop :=
  ∃ p, s.IsTangentAt p line[ℝ, a, b] ∧ Wbtw ℝ a p b

lemma IsTangentToSegment.isTangent (h : s.IsTangentToSegment a b) :
    s.IsTangent line[ℝ, a, b] := by
  obtain ⟨_, hp, _⟩ := h
  exact hp.isTangent

@[symm]
lemma IsTangentToSegment.symm (h : s.IsTangentToSegment a b) :
    s.IsTangentToSegment b a := by
  obtain ⟨p, hp, hab⟩ := h
  exact ⟨p, by rwa [Set.pair_comm], hab.symm⟩

/-- If two consecutive segments tangent to the same sphere have equal lengths,
their other endpoints are equidistant from the center. -/
lemma IsTangentToSegment.dist_center_eq_of_dist_eq (hab : s.IsTangentToSegment a b)
    (hbc : s.IsTangentToSegment b c) (h : dist a b = dist b c) :
    dist a s.center = dist c s.center := by
  obtain ⟨p, hp, hapb⟩ := hab
  obtain ⟨q, hq, hbqc⟩ := hbc
  have hb := hp.dist_eq_of_mem_of_mem hq (right_mem_affineSpan_pair ..)
    (left_mem_affineSpan_pair ..)
  rw [← hapb.dist_add_dist, ← hbqc.dist_add_dist, dist_comm p, hb, add_comm (dist a p),
    add_left_cancel_iff, dist_comm q] at h
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hp.dist_sq_eq_of_mem (left_mem_affineSpan_pair ..),
    hq.dist_sq_eq_of_mem (right_mem_affineSpan_pair ..), h]

/-- *Pitot's theorem*. The two pairs of opposite sides of a tangential quadrilateral
have equal total length. -/
theorem dist_add_dist_eq_dist_add_dist_of_isTangentToSegment
    (hab : s.IsTangentToSegment a b) (hbc : s.IsTangentToSegment b c)
    (hcd : s.IsTangentToSegment c d) (hda : s.IsTangentToSegment d a) :
    dist a b + dist c d = dist b c + dist d a := by
  obtain ⟨p, hp, hapb⟩ := hab
  obtain ⟨q, hq, hbqc⟩ := hbc
  obtain ⟨r, hr, hcrd⟩ := hcd
  obtain ⟨t, ht, hdta⟩ := hda
  have he {x y z u v : P} (hu : s.IsTangentAt u line[ℝ, x, y])
      (hv : s.IsTangentAt v line[ℝ, y, z]) : dist u y = dist y v := by
    rw [dist_comm]
    exact hu.dist_eq_of_mem_of_mem hv (right_mem_affineSpan_pair ..) (left_mem_affineSpan_pair ..)
  rw [← hapb.dist_add_dist, ← hbqc.dist_add_dist, ← hcrd.dist_add_dist, ← hdta.dist_add_dist,
    he hp hq, he hq hr, he hr ht, he ht hp]
  ac_rfl

end EuclideanGeometry.Sphere
