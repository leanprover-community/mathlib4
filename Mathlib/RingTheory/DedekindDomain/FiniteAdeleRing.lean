/-
Copyright (c) 2023 María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.RestrictedProduct.Units

import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# The finite adèle ring of a Dedekind domain

We define the ring of finite adèles of a Dedekind domain `R`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing` : The finite adèle ring of `R`, defined as the
  restricted product `Πʳ_v K_v`. We give this ring a `K`-algebra structure.

## Implementation notes

We are only interested on Dedekind domains of Krull dimension 1 (i.e., not fields). If `R` is a
field, its finite adèle ring is just defined to be the trivial ring.

## References

* {cite "cassels1967algebraic"}[J.W.S. Cassels, A. Fröhlich, _Algebraic Number Theory_]

## Tags

finite adèle ring, dedekind domain
-/

@[expose] public section

variable (R : Type*) [CommRing R] [IsDedekindDomain R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K]

namespace IsDedekindDomain

/--
The support of an element `k` of the field of fractions of a Dedekind domain is
the set of maximal ideals of the Dedekind domain at which `k` is not integral.
-/
def HeightOneSpectrum.Support (k : K) : Set (HeightOneSpectrum R) :=
    {v : HeightOneSpectrum R | 1 < v.valuation K k}

/--
The support of an element of the field of fractions of a Dedekind domain
is finite.
-/
lemma HeightOneSpectrum.Support.finite (k : K) : (Support R k).Finite := by
  -- We write k=n/d.
  obtain ⟨⟨n, ⟨d, hd⟩⟩, hk⟩ := IsLocalization.surj (nonZeroDivisors R) k
  have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
  suffices {v : HeightOneSpectrum R | v.valuation K (algebraMap R K d) < 1}.Finite by
    apply Set.Finite.subset this
    intro v hv
    apply_fun v.valuation K at hk
    simp only [Valuation.map_mul, valuation_of_algebraMap] at hk
    rw [Set.mem_ofPred_eq, valuation_of_algebraMap]
    have := intValuation_le_one v n
    contrapose! this
    rw [← hk, mul_comm]
    exact (lt_mul_of_one_lt_right (by simp) hv).trans_le <|
      mul_le_mul_of_nonneg_right this (by simp)
  simp_rw [valuation_lt_one_iff_dvd]
  apply Ideal.finite_factors
  simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]

end IsDedekindDomain

noncomputable section

open Function Set IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain

variable (K)

open scoped RestrictedProduct

/-! ### The finite adèle ring of a Dedekind domain
We define the finite adèle ring of `R` as the restricted product over all maximal ideals `v` of `R`
of `adicCompletion` with respect to `adicCompletionIntegers`. We prove that it is a commutative
ring. -/

/--
If `K` is the field of fractions of the Dedekind domain `R` then `FiniteAdeleRing R K` is
the ring of finite adeles of `K`, defined as the restricted product of the completions
`K_v` with respect to the subrings `R_v`. Here `v` runs through the nonzero primes of `R`
and the restricted product is the subring of `∏_v K_v` consisting of elements which
are in `R_v` for all but finitely many `v`.
-/
def FiniteAdeleRing : Type _ :=
  Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]

instance : CommRing (FiniteAdeleRing R K) := inferInstanceAs <|
  CommRing <| Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]

instance : TopologicalSpace (FiniteAdeleRing R K) := inferInstanceAs <|
  TopologicalSpace <| Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]

@[macro_inline]
instance : DFunLike (FiniteAdeleRing R K) (HeightOneSpectrum R) (adicCompletion K) where
  coe a := a.val
  coe_injective _ _ := Subtype.ext

namespace FiniteAdeleRing

/-- `𝔸ᶠ[R, K]` is notation for `IsDedekindDomain.FiniteAdeleRing R K`. -/
scoped notation:max "𝔸ᶠ[" R ", " K "]" => FiniteAdeleRing R K

variable {R K}

lemma cofinite_mem_adicCompletionIntegers (a : FiniteAdeleRing R K) : ∀ᶠ v in Filter.cofinite,
    a v ∈ v.adicCompletionIntegers K := a.property

theorem finite_valued_one_lt (a : FiniteAdeleRing R K) : {v | 1 < Valued.v (a v)}.Finite := by
  simpa [mem_adicCompletionIntegers] using a.cofinite_mem_adicCompletionIntegers

variable (R K)

/--
The canonical map from `K` to the finite adeles of `K`.

The content of the existence of this map is the fact that an element `k` of `K` is integral at
all but finitely many places, which is `IsDedekindDomain.HeightOneSpectrum.Support.finite R k`.
-/
protected def algebraMap : K →+* 𝔸ᶠ[R, K] where
  toFun k := ⟨fun i ↦ k, by
    simp only [Filter.eventually_cofinite, SetLike.mem_coe, mem_adicCompletionIntegers R K,
     valuedAdicCompletion_eq_valuation', not_le]
    exact HeightOneSpectrum.Support.finite R k⟩
  map_one' := Subtype.ext <| funext fun _ ↦ adicCompletion.coe_one ..
  map_mul' x y := Subtype.ext <| funext fun _ ↦ adicCompletion.coe_mul ..
  map_zero' := Subtype.ext <| funext fun _ ↦ adicCompletion.coe_zero ..
  map_add' x y := Subtype.ext <| funext fun _ ↦ adicCompletion.coe_add ..

instance : Algebra K 𝔸ᶠ[R, K] := (FiniteAdeleRing.algebraMap R K).toAlgebra

@[simp]
theorem algebraMap_apply (k : K) (v : HeightOneSpectrum R) :
    algebraMap K 𝔸ᶠ[R, K] k v = k := rfl

instance : Algebra R 𝔸ᶠ[R, K] := Algebra.compHom _ (algebraMap R K)

instance : IsScalarTower R K 𝔸ᶠ[R, K] :=
  IsScalarTower.of_algebraMap_eq' rfl

variable {R} in
@[ext]
lemma ext {a₁ a₂ : 𝔸ᶠ[R, K]} (h : ∀ v, a₁ v = a₂ v) : a₁ = a₂ :=
  Subtype.ext <| funext h

section Topology

instance : IsTopologicalRing 𝔸ᶠ[R, K] :=
  haveI : Fact (∀ v : HeightOneSpectrum R,
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  RestrictedProduct.isTopologicalRing (fun (v : HeightOneSpectrum R) ↦ v.adicCompletion K)

instance [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    LocallyCompactSpace 𝔸ᶠ[R, K] :=
  haveI : Fact (∀ v : HeightOneSpectrum R,
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  inferInstanceAs <| LocallyCompactSpace <|
    Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]

end Topology

section Units

variable {R K}

set_option backward.isDefEq.respectTransparency false in
theorem isUnit_iff {a : 𝔸ᶠ[R, K]} :
    IsUnit a ↔ (∀ v, a v ≠ 0) ∧ ∀ᶠ v in Filter.cofinite, Valued.v (a v) = 1 := by
  rw [RestrictedProduct.isUnit_iff]
  simp only [isUnit_iff_ne_zero, adicCompletionIntegers.isUnit_iff_valued_eq_one, exists_prop,
    Filter.eventually_cofinite, not_and_or, Set.ofPred_or]
  simpa using! fun _ _ ↦ a.property

theorem unitsEquiv_finite_valued_eq_one (a : 𝔸ᶠ[R, K]ˣ) :
    ∀ᶠ v in Filter.cofinite, Valued.v (RestrictedProduct.unitsEquiv _ a v).val = 1 := by
  filter_upwards [(RestrictedProduct.unitsEquiv _ a).property] using fun _ h ↦
    adicCompletionIntegers.mem_units_iff_valued_eq_one.1 h

theorem infinite_valued_ne_one_of_not_isUnit {a : 𝔸ᶠ[R, K]} (ha₀ : ∀ v, a v ≠ 0)
    (ha : ¬IsUnit a) : {v | Valued.v (a v) ≠ 1}.Infinite := by
  contrapose! ha
  rw [isUnit_iff]
  exact ⟨ha₀, ha⟩

theorem hasFiniteMulSupport_valued (a : 𝔸ᶠ[R, K]ˣ) :
    (fun v ↦ Valued.v (a.val v)).HasFiniteMulSupport := by
  simp only [Function.HasFiniteMulSupport, Function.mulSupport, ne_eq]
  exact FiniteAdeleRing.unitsEquiv_finite_valued_eq_one _

variable (R)

variable (K) in
/-- The global embedding of the units of `K` into the units of `FiniteAdeleRing R K`. -/
def unitEmbedding : Kˣ →* 𝔸ᶠ[R, K]ˣ := Units.map (algebraMap K 𝔸ᶠ[R, K])

@[simp] theorem unitEmbedding_apply (k : Kˣ) : unitEmbedding R K k = algebraMap K 𝔸ᶠ[R, K] k := rfl

variable {R}

variable (K) in
/-- The embedding of the completion `Kᵥ` at a finite place `v` into the finite adele ring. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : v.adicCompletion K →* FiniteAdeleRing R K :=
  letI := Classical.decEq (HeightOneSpectrum R)
  RestrictedProduct.mulSingleMonoidHom (fun w ↦ w.adicCompletionIntegers K) v

end Units

end FiniteAdeleRing

end IsDedekindDomain
