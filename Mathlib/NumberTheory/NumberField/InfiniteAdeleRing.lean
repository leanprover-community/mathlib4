/-
Copyright (c) 2024 Salvatore Mercuri, María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri, María Inés de Frutos-Fernández
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

set_option doc.verso.suggestions false

/-!
# The infinite adele ring of a number field

This file contains the formalisation of the infinite adele ring of a number field as the
finite product of completions over its infinite places.

## Main definitions

* `NumberField.InfiniteAdeleRing` of a number field `K` is defined as the product of
  the completions of `K` over its infinite places.
* `NumberField.InfiniteAdeleRing.ringEquivMixedSpace` is the ring isomorphism between
  the infinite adele ring of `K` and `ℝ ^ r₁ × ℂ ^ r₂`, where `(r₁, r₂)` is the signature of `K`.

## Main results

* `NumberField.InfiniteAdeleRing.locallyCompactSpace` : the infinite adele ring is a
  locally compact space.

## References

* {cite "cassels1967algebraic"}[J.W.S. Cassels, A. Fröhlich, _Algebraic Number Theory_]

## Tags

infinite adele ring, number field
-/

@[expose] public section

noncomputable section

namespace NumberField

open InfinitePlace AbsoluteValue.Completion InfinitePlace.Completion IsDedekindDomain

/-! ## The infinite adele ring

The infinite adele ring is the finite product of completions of a number field over its
infinite places. See `NumberField.InfinitePlace` for the definition of an infinite place and
`NumberField.InfinitePlace.Completion` for the associated completion.
-/

/-- The infinite adele ring of a number field. -/
@[implicit_reducible]
def InfiniteAdeleRing (K : Type*) [Field K] := (v : InfinitePlace K) → v.Completion
deriving CommRing, Inhabited, TopologicalSpace, IsTopologicalRing, Algebra K

namespace InfiniteAdeleRing

/-- `K∞` is notation for `NumberField.InfiniteAdeleRing K`. -/
scoped[NumberField.AdeleRing] notation:max K "∞" => InfiniteAdeleRing K

open scoped AdeleRing

variable (K : Type*) [Field K]

instance [NumberField K] : Nontrivial K∞ :=
  (inferInstance : Nonempty (InfinitePlace K)).elim fun w => Pi.nontrivial_at w

@[simp] theorem algebraMap_apply (x : K) (v : InfinitePlace K) : algebraMap K K∞ x v = x :=
  (AbsoluteValue.Completion.algebraMap_def v.val x).trans <| by
    rw [WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]

/-- The infinite adele ring is locally compact. -/
instance locallyCompactSpace [NumberField K] : LocallyCompactSpace K∞ :=
  Pi.locallyCompactSpace_of_finite

open scoped Classical in
/-- The ring isomorphism between the infinite adele ring of a number field and the
space `ℝ ^ r₁ × ℂ ^ r₂`, where `(r₁, r₂)` is the signature of the number field. -/
abbrev ringEquivMixedSpace : K∞ ≃+* mixedEmbedding.mixedSpace K :=
  RingEquiv.trans
    (RingEquiv.piEquivPiSubtypeProd (fun (v : InfinitePlace K) => IsReal v)
      (fun (v : InfinitePlace K) => v.Completion))
    (RingEquiv.prodCongr
      (RingEquiv.piCongrRight (fun ⟨_, hv⟩ => Completion.ringEquivRealOfIsReal hv))
      (RingEquiv.trans
        (RingEquiv.piCongrRight (fun v => Completion.ringEquivComplexOfIsComplex
          ((not_isReal_iff_isComplex.1 v.property))))
        (RingEquiv.piCongrLeft (fun _ => ℂ) <|
          Equiv.subtypeEquivRight (fun _ => not_isReal_iff_isComplex))))

@[deprecated (since := "2026-12-21")]
alias ringEquiv_mixedSpace := ringEquivMixedSpace

@[simp]
theorem ringEquivMixedSpace_apply (x : K∞) :
    ringEquivMixedSpace K x =
      (fun (v : {w : InfinitePlace K // IsReal w}) => extensionEmbeddingOfIsReal v.property (x v),
       fun (v : {w : InfinitePlace K // IsComplex w}) => extensionEmbedding v.val (x v)) := rfl

@[deprecated (since := "2026-12-21")]
alias ringEquiv_mixedSpace_apply := ringEquivMixedSpace_apply

/-- Transfers the embedding of `x ↦ (x)ᵥ` of the number field `K` into its infinite adele
ring to the mixed embedding `x ↦ (φᵢ(x))ᵢ` of `K` into the space `ℝ ^ r₁ × ℂ ^ r₂`, where
`(r₁, r₂)` is the signature of `K` and `φᵢ` are the complex embeddings of `K`. -/
theorem mixedEmbedding_eq_algebraMap_comp {x : K} :
    mixedEmbedding K x = ringEquivMixedSpace K (algebraMap K K∞ x) := by
  ext v <;> simp

/--
_Weak approximation for the infinite adele ring_

The number field `K` is dense in the infinite adele ring $`\prod_v K_v`.
-/
theorem denseRange_algebraMap [NumberField K] : DenseRange <| algebraMap K K∞ := by
  have h : ⇑(algebraMap K K∞) = (Pi.map fun v (x : WithAbs v.val) => (x : v.Completion)) ∘
      algebraMap K ((v : InfinitePlace K) → WithAbs v.val) :=
    funext₂ (algebraMap_apply K)
  exact h ▸ (DenseRange.piMap fun v => AbsoluteValue.Completion.denseRange_coe v.val).comp
    (InfinitePlace.denseRange_algebraMap_pi K)
    (.piMap fun v => AbsoluteValue.Completion.continuous_coe v.val)

/-- The norm on the infinite adele ring is given by the product of the normalized norms
across infinite places. The normalized norm is the real norm at real places and the
square of the complex norm at complex places. -/
instance [NumberField K] : Norm K∞ where norm x := ∏ v, ‖x v‖ ^ v.mult

variable {K}

theorem norm_def [NumberField K] (x : K∞) : ‖x‖ = ∏ v, ‖x v‖ ^ v.mult := rfl

theorem norm_eq_zero_of_not_isUnit [NumberField K] {x : K∞} (hx : ¬IsUnit x) :
    ‖x‖ = 0 := by
  rw [Pi.isUnit_iff, not_forall] at hx
  obtain ⟨v, hv⟩ := hx
  exact Finset.prod_eq_zero_iff.2 ⟨v, Finset.mem_univ v, by simpa [isUnit_iff_ne_zero] using hv⟩

/-- The product formula for the infinite adele ring. This is the adelic version of
`NumberField.InfinitePlace.prod_eq_abs_norm`. -/
theorem coe_norm_eq_abs_norm [NumberField K] (x : K) :
    ‖algebraMap K K∞ x‖ = |Algebra.norm ℚ x| := by
  simpa [norm_def, AbsoluteValue.Completion.norm_coe] using! InfinitePlace.prod_eq_abs_norm x

/-- The embedding of the completion `Kᵥ` at an infinite place `v` into the infinite adele ring. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completion →* InfiniteAdeleRing K :=
  letI := Classical.decEq (InfinitePlace K)
  MonoidHom.mulSingle Completion v

end InfiniteAdeleRing

end NumberField
