/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Robert Y. Lewis, Aaron Liu
-/
module

public import Mathlib.RingTheory.WittVector.WittPolynomial

import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.MvPolynomial.Tower

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Witt structure polynomials

In this file we prove the main theorem that makes the whole theory of Witt vectors work.
Briefly, consider a polynomial `Φ : MvPolynomial idx ℤ` over the integers,
with polynomials variables indexed by an arbitrary type `idx`.

Then there exists a unique family of polynomials `φ : ℕ → MvPolynomial (idx × ℕ) ℤ`
such that for all `n : ℕ` we have (`aeval_wittStructureInt_wittPolynomial`)

```
aeval φ (wittPolynomial p ℤ n) = aeval (fun i ↦ (rename (Prod.mk i) (wittPolynomial p ℤ n))) Φ
```

In other words: evaluating the `n`-th Witt polynomial on the family `φ`
is the same as evaluating `Φ` on the (appropriately renamed) `n`-th Witt polynomials.

As far as we know, these polynomials do not have a name in the literature,
so we have decided to call them the “Witt structure polynomials”. See `wittStructureInt`.

## Special cases

With the main result of this file in place, we apply it to certain special polynomials.
For example, by taking `Φ = X 0 + X 1` resp. `Φ = X 0 * X 1`
we obtain families of polynomials `wittAdd` resp. `wittMul`
(with type `ℕ → MvPolynomial (Fin 2 × ℕ) ℤ`) that will be used in later files to define the
addition and multiplication on the ring of Witt vectors.

## Main results

* `wittStructureInt Φ`: the family of polynomials `ℕ → MvPolynomial (idx × ℕ) ℤ`
  associated with `Φ : MvPolynomial idx ℤ` and satisfying the property explained above.
* `aeval_wittStructureInt_wittPolynomial`:
  the proof that `wittStructureInt` indeed satisfies the property.
* Five families of polynomials that will be used to define the ring structure
  on the ring of Witt vectors:
  * `WittVector.wittZero`
  * `WittVector.wittOne`
  * `WittVector.wittAdd`
  * `WittVector.wittMul`
  * `WittVector.wittNeg`

  (We also define `WittVector.wittSub`, and later we will prove that it describes subtraction,
  which is defined as `fun a b ↦ a + -b`. See `WittVector.sub_coeff` for this proof.)

## References

* {cite "Haze09"}[Hazewinkel, _Witt Vectors_]
* {cite "CL21"}[Commelin and Lewis, _Formalizing the Ring of Witt Vectors_]
-/

public section

open MvPolynomial

open Finset (range)

variable (p : ℕ) [hp : Fact p.Prime] {idx : Type*}

-- Notation with ring of coefficients implicit
local notation "W" => wittPolynomial p _

/-- `wittStructureInt Φ` is a family of polynomials `ℕ → MvPolynomial (idx × ℕ) ℤ`
that are uniquely characterised by the property that
```
aeval (wittStructureInt p Φ) (wittPolynomial p ℤ n) =
aeval (fun i ↦ (rename (Prod.mk i) (wittPolynomial p ℤ n))) Φ
```
In other words: evaluating the `n`-th Witt polynomial on the family `wittStructureInt Φ`
is the same as evaluating `Φ` on the (appropriately renamed) `n`-th Witt polynomials.

See `aeval_wittStructureInt_wittPolynomial` for this property,
and `wittStructureInt_uniq` for the uniqueness. -/
-- this definition only makes sense when `p` is prime
@[nolint unusedArguments]
noncomputable def wittStructureInt (p : ℕ) [Fact p.Prime]
    (Φ : MvPolynomial idx ℤ) (n : ℕ) : MvPolynomial (idx × ℕ) ℤ :=
  .ofCoeff <| .mapRange (· / p ^ n) (by simp)
    (aeval (fun b => rename (Prod.mk b) (wittPolynomial p ℤ n)) Φ -
      ∑ i : Fin n, C ((p : ℤ) ^ i.val) * wittStructureInt p Φ i.val ^ p ^ (n - i)).coeff

theorem aeval_wittStructureInt_wittPolynomial (Φ : MvPolynomial idx ℤ) (n : ℕ) :
    aeval (wittStructureInt p Φ) (wittPolynomial p ℤ n) =
      aeval (fun i => rename (Prod.mk i) (W n)) Φ := by
  induction n using Nat.caseStrongRecOn with
  | zero =>
    rw [wittPolynomial_zero, aeval_X, wittStructureInt, Fintype.sum_empty]
    ext1 c
    simp
  | ind n ih =>
    rw [aeval_wittPolynomial, Finset.sum_range_succ_comm, Nat.sub_self, pow_zero, pow_one,
      ← eq_sub_iff_add_eq, ← Fin.sum_univ_eq_sum_range, wittStructureInt]
    suffices hdvd : (p : MvPolynomial (idx × ℕ) ℤ) ^ (n + 1) ∣
        aeval (fun b => rename (Prod.mk b) (W (n + 1))) Φ -
          ∑ i : Fin (n + 1), C ((p : ℤ) ^ i.val) * wittStructureInt p Φ i.val ^ p ^ (n + 1 - i) by
      rw [← map_natCast C, ← map_pow C] at hdvd ⊢
      ext1 c
      rw [coeff_C_mul, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply,
        Int.mul_ediv_cancel' ((C_dvd_iff_dvd_coeff _ _).1 hdvd c)]
      simp
    rw [wittPolynomial_succ_eq_expand,
      ← sub_add_sub_cancel _ (aeval (fun b ↦ rename (Prod.mk b) (expand p (W n))) Φ)]
    refine dvd_add (dvd_aeval_sub_of_forall_dvd_sub Φ (by simp)) ?_
    simp_rw [rename_expand]
    rw [← expand_aeval, ← ih n le_rfl, aeval_wittPolynomial, map_sum, ← Fin.sum_univ_eq_sum_range,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (Fin.forall_iff.2 fun i hi _ => ?_)
    simp_rw [map_mul, map_pow, map_natCast, ← mul_sub]
    rw [show n + 1 - i = n - i + 1 by lia, pow_succ p (n - i), pow_mul',
      show n + 1 = i + (n - i + 1) by lia, pow_add]
    apply mul_dvd_mul_left
    apply dvd_sub_pow_of_dvd_sub
    rw [← map_natCast C, C_dvd_iff_zmod, map_sub, map_expand, map_pow, expand_zmod, sub_self]

theorem aeval_map_wittStructureInt_wittPolynomial
    {R : Type*} [CommRing R] (Φ : MvPolynomial idx ℤ) (n : ℕ) :
    aeval (fun i => map (Int.castRingHom R) (wittStructureInt p Φ i)) (wittPolynomial p ℤ n) =
      aeval (fun i => rename (Prod.mk i) (W n)) Φ := by
  rw [← aeval_map_algebraMap R, algebraMap_int_eq, ← map_aeval_eq_aeval_map_map,
    aeval_wittStructureInt_wittPolynomial, map_aeval_eq_aeval_map_map, ← algebraMap_int_eq,
    aeval_map_algebraMap]
  simp_rw [map_rename, map_wittPolynomial]

theorem map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW
    {R : Type*} [CommRing R] [Invertible (p : R)]
    (Φ : MvPolynomial idx ℤ) (n : ℕ) :
    map (Int.castRingHom R) (wittStructureInt p Φ n) =
    aeval (fun k => aeval (fun i => rename (Prod.mk i) (W k)) Φ) (xInTermsOfW p R n) := by
  simp_rw [← aeval_map_wittStructureInt_wittPolynomial]
  rw [← funext (aeval_map_algebraMap R fun i => map (Int.castRingHom R) (wittStructureInt p Φ i)),
    ← comp_aeval_apply]
  simp

theorem wittStructureInt_uniq_apply (Φ : MvPolynomial idx ℤ) (φ : ℕ → MvPolynomial (idx × ℕ) ℤ)
    (h : ∀ n, aeval φ (wittPolynomial p ℤ n) = aeval (fun i => rename (Prod.mk i) (W n)) Φ)
    (k : ℕ) : φ k = wittStructureInt p Φ k := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW]
  simp_rw [← map_wittPolynomial p (Algebra.ofId ℤ ℚ).toRingHom, ← map_rename,
    AlgHom.toRingHom_eq_coe, ← toRingHom_mapAlgHom, RingHom.coe_coe, ← comp_aeval_apply, ← h,
    comp_aeval_apply, mapAlgHom_apply, Algebra.toRingHom_ofId, algebraMap_int_eq]
  rw [← funext (aeval_map_algebraMap ℚ fun i => map (Int.castRingHom ℚ) (φ i)),
    ← comp_aeval_apply]
  simp

theorem wittStructureInt_uniq (Φ : MvPolynomial idx ℤ) (φ : ℕ → MvPolynomial (idx × ℕ) ℤ)
    (h : ∀ n, aeval φ (wittPolynomial p ℤ n) = aeval (fun i => rename (Prod.mk i) (W n)) Φ) :
    φ = wittStructureInt p Φ :=
  funext (wittStructureInt_uniq_apply p Φ φ h)

theorem wittStructureInt_rename {σ : Type*} (Φ : MvPolynomial idx ℤ) (f : idx → σ) (n : ℕ) :
    wittStructureInt p (rename f Φ) n = rename (Prod.map f id) (wittStructureInt p Φ n) := by
  refine (wittStructureInt_uniq_apply p (rename f Φ)
    (fun k => rename (Prod.map f id) (wittStructureInt p Φ k)) (fun n => ?_) n).symm
  rw [← comp_aeval_apply, aeval_wittStructureInt_wittPolynomial, comp_aeval_apply, aeval_rename]
  simp [Function.comp_def]

@[simp]
theorem constantCoeff_wittStructureInt_zero (Φ : MvPolynomial idx ℤ) :
    constantCoeff (wittStructureInt p Φ 0) = constantCoeff Φ := by
  rw [wittStructureInt, Fintype.sum_empty, sub_zero, constantCoeff_eq,
    AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, ← constantCoeff_eq,
    ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  simp

theorem constantCoeff_wittStructureInt (Φ : MvPolynomial idx ℤ) (h : constantCoeff Φ = 0) (n : ℕ) :
    constantCoeff (wittStructureInt p Φ n) = 0 := by
  induction n using Nat.strong_induction_on with | ind n ih
  rw [wittStructureInt, constantCoeff_eq, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply,
    ← constantCoeff_eq, ← RingHom.toIntAlgHom_apply, map_sub, comp_aeval_apply]
  simp +contextual [h, ih, hp.out.ne_zero]

theorem vars_wittStructureInt (Φ : MvPolynomial idx ℤ) (n : ℕ) :
    (wittStructureInt p Φ n).vars ⊆ Φ.vars ×ˢ Finset.range (n + 1) := by
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [← vars_map_of_injective _ inj, map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW]
  intro x hx
  rw [Finset.mem_product, Finset.mem_range]
  obtain ⟨k, hk, hxar⟩ := mem_vars_aeval _ _ hx
  obtain ⟨i, hxp, hxr⟩ := mem_vars_aeval _ _ hxar
  obtain ⟨j, hj, rfl⟩ := mem_vars_rename _ _ hxr
  rw [vars_wittPolynomial, Finset.mem_range] at hj
  refine ⟨hxp, hj.trans_le ?_⟩
  rw [Nat.add_one_le_iff, ← Finset.mem_range]
  exact xInTermsOfW_vars_subset p n hk

section deprecated

-- Notation with ring of coefficients explicit
local notation "W_" => wittPolynomial p

/-- `wittStructureRat Φ` is a family of polynomials `ℕ → MvPolynomial (idx × ℕ) ℚ`
that are uniquely characterised by the property that
```
aeval (wittStructureRat p Φ) (wittPolynomial p ℚ n) =
aeval (fun i ↦ (rename (prod.mk i) (wittPolynomial p ℚ n))) Φ
```
In other words: evaluating the `n`-th Witt polynomial on the family `wittStructureRat Φ`
is the same as evaluating `Φ` on the (appropriately renamed) `n`-th Witt polynomials.

See `wittStructureRat_prop` for this property,
and `wittStructureRat_existsUnique` for the fact that `wittStructureRat`
gives the unique family of polynomials with this property.

These polynomials turn out to have integral coefficients,
but it requires some effort to show this.
See `wittStructureInt` for the version with integral coefficients,
and `map_wittStructureInt` for the fact that it is equal to `wittStructureRat`
when mapped to polynomials over the rationals.
-/
@[expose,
deprecated "use `map (Int.castRingHom ℚ) (wittStructureInt p Φ n)`"
+typeChanged (since := "2026-12-10")]
noncomputable def wittStructureRat (Φ : MvPolynomial idx ℚ) (n : ℕ) : MvPolynomial (idx × ℕ) ℚ :=
  aeval (fun k => aeval (fun i => rename (Prod.mk i) (W_ ℚ k)) Φ) (xInTermsOfW p ℚ n)

@[deprecated aeval_map_wittStructureInt_wittPolynomial +typeChanged (since := "2026-12-10")]
theorem wittStructureRat_prop (Φ : MvPolynomial idx ℚ) (n : ℕ) :
    aeval (wittStructureRat p Φ) (W_ ℚ n) = aeval (fun i => rename (Prod.mk i) (W_ ℚ n)) Φ :=
  calc
    aeval (wittStructureRat p Φ) (W_ ℚ n) =
        aeval (fun k => aeval (fun i => (rename (Prod.mk i)) (W_ ℚ k)) Φ)
          (aeval (xInTermsOfW p ℚ) (W_ ℚ n)) := by
      rw [comp_aeval_apply]; exact eval₂Hom_congr (RingHom.ext_rat _ _) rfl rfl
    _ = aeval (fun i => rename (Prod.mk i) (W_ ℚ n)) Φ := by
      rw [aeval_xInTermsOfW_wittPolynomial p _ n, aeval_X]

@[deprecated "use `aeval_map_wittStructureInt_wittPolynomial` and `wittStructureInt_uniq`"
+typeChanged (since := "2026-12-10")]
theorem wittStructureRat_existsUnique (Φ : MvPolynomial idx ℚ) :
    ∃! φ : ℕ → MvPolynomial (idx × ℕ) ℚ,
      ∀ n : ℕ, aeval φ (W_ ℚ n) = aeval (fun i => rename (Prod.mk i) (W_ ℚ n)) Φ := by
  refine ⟨wittStructureRat p Φ, ?_, ?_⟩
  · intro n; apply wittStructureRat_prop
  · intro φ H
    funext n
    rw [show φ n = aeval φ (aeval (W_ ℚ) (xInTermsOfW p ℚ n)) by
        rw [aeval_wittPolynomial_xInTermsOfW p, aeval_X]]
    rw [comp_aeval_apply]
    exact eval₂Hom_congr (RingHom.ext_rat _ _) (funext H) rfl

@[deprecated "deprecated without replacement" (since := "2026-12-10")]
theorem wittStructureRat_rec_aux (Φ : MvPolynomial idx ℚ) (n : ℕ) :
    wittStructureRat p Φ n * C ((p : ℚ) ^ n) =
      aeval (fun b => rename (fun i => (b, i)) (W_ ℚ n)) Φ -
        ∑ i ∈ range n, C ((p : ℚ) ^ i) * wittStructureRat p Φ i ^ p ^ (n - i) := by
  have := xInTermsOfW_aux p ℚ n
  replace := congr_arg (aeval fun k : ℕ => aeval (fun i => rename (Prod.mk i) (W_ ℚ k)) Φ) this
  rw [map_mul, aeval_C, algebraMap_eq] at this
  rw [wittStructureRat, this]; clear this
  conv_lhs => simp only [map_sub, aeval_X]
  rw [sub_right_inj]
  simp only [map_sum, map_mul, aeval_C, algebraMap_eq, map_pow]
  rfl

/-- Write `wittStructureRat p φ n` in terms of `wittStructureRat p φ i` for `i < n`. -/
@[deprecated "deprecated without replacement" (since := "2026-12-10")]
theorem wittStructureRat_rec (Φ : MvPolynomial idx ℚ) (n : ℕ) :
    wittStructureRat p Φ n =
      C (1 / (p : ℚ) ^ n) *
        (aeval (fun b => rename (fun i => (b, i)) (W_ ℚ n)) Φ -
          ∑ i ∈ range n, C ((p : ℚ) ^ i) * wittStructureRat p Φ i ^ p ^ (n - i)) := by
  calc
    wittStructureRat p Φ n = C (1 / (p : ℚ) ^ n) * (wittStructureRat p Φ n * C ((p : ℚ) ^ n)) := ?_
    _ = _ := by rw [wittStructureRat_rec_aux]
  rw [mul_left_comm, ← C_mul, div_mul_cancel₀, C_1, mul_one]
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)

variable {p}

@[deprecated "deprecated without replacement" (since := "2026-12-10")]
theorem aeval_rename_expand_wittPolynomial (Φ : MvPolynomial idx ℤ) (n : ℕ)
    (IH :
      ∀ m : ℕ,
        m < n + 1 →
          map (Int.castRingHom ℚ) (wittStructureInt p Φ m) =
            wittStructureRat p (map (Int.castRingHom ℚ) Φ) m) :
    aeval (fun b => rename (fun i => (b, i)) (expand p (W_ ℤ n))) Φ =
      aeval (fun i => expand p (wittStructureInt p Φ i)) (W_ ℤ n) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [map_aeval_eq_aeval_map_map, map_rename, map_expand, rename_expand, map_wittPolynomial]
  have key := (wittStructureRat_prop p (map (Int.castRingHom ℚ) Φ) n).symm
  apply_fun expand p at key
  simp only [expand_aeval] at key
  rw [key]; clear key
  apply eval₂Hom_congr' rfl _ rfl
  rintro i hi -
  rw [vars_wittPolynomial, Finset.mem_range] at hi
  simp only [IH i hi]

@[deprecated "deprecated without replacement" +typeChanged (since := "2026-09-02")]
theorem bind₁_rename_expand_wittPolynomial (Φ : MvPolynomial idx ℤ) (n : ℕ)
    (IH :
      ∀ m : ℕ,
        m < n + 1 →
          map (Int.castRingHom ℚ) (wittStructureInt p Φ m) =
            wittStructureRat p (map (Int.castRingHom ℚ) Φ) m) :
    bind₁ (fun b => rename (fun i => (b, i)) (expand p (W_ ℤ n))) Φ =
      bind₁ (fun i => expand p (wittStructureInt p Φ i)) (W_ ℤ n) :=
  aeval_rename_expand_wittPolynomial Φ n IH

@[deprecated "deprecated without replacement" (since := "2026-12-10")]
theorem C_p_pow_dvd_aeval_rename_wittPolynomial_sub_sum (Φ : MvPolynomial idx ℤ) (n : ℕ)
    (IH :
      ∀ m : ℕ,
        m < n →
          map (Int.castRingHom ℚ) (wittStructureInt p Φ m) =
            wittStructureRat p (map (Int.castRingHom ℚ) Φ) m) :
    (C ((p ^ n :) : ℤ) : MvPolynomial (idx × ℕ) ℤ) ∣
      aeval (fun b : idx => rename (fun i => (b, i)) (wittPolynomial p ℤ n)) Φ -
        ∑ i ∈ range n, C ((p : ℤ) ^ i) * wittStructureInt p Φ i ^ p ^ (n - i) := by
  rcases n with - | n
  · simp
  -- prepare a useful equation for rewriting
  have key := aeval_rename_expand_wittPolynomial Φ n IH
  apply_fun map (Int.castRingHom (ZMod (p ^ (n + 1)))) at key
  conv_lhs at key =>
    simp only [map_aeval_eq_aeval_map_map, map_rename, map_expand, map_wittPolynomial]
  -- clean up and massage
  rw [C_dvd_iff_zmod, map_sub, sub_eq_zero, map_aeval_eq_aeval_map_map]
  simp only [map_rename, map_wittPolynomial, wittPolynomial_zmod_self]
  rw [key]; clear key IH
  rw [aeval_wittPolynomial, map_sum, map_sum, Finset.sum_congr rfl]
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [← sub_eq_zero, ← map_sub, ← C_dvd_iff_zmod, C_eq_natCast, ← Nat.cast_pow,
    ← Nat.cast_pow, C_eq_natCast, ← mul_sub]
  have : p ^ (n + 1) = p ^ k * p ^ (n - k + 1) := by
    rw [← pow_add, ← add_assoc]; congr 2; rw [add_comm, ← tsub_eq_iff_eq_add_of_le hk]
  rw [this]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  apply mul_dvd_mul_left ((p : MvPolynomial (idx × ℕ) ℤ) ^ k)
  rw [show p ^ (n + 1 - k) = p * p ^ (n - k) by rw [← pow_succ', ← tsub_add_eq_add_tsub hk]]
  rw [pow_mul]
  -- the machine!
  apply dvd_sub_pow_of_dvd_sub
  rw [← C_eq_natCast, C_dvd_iff_zmod, map_sub, sub_eq_zero, map_expand, map_pow,
    MvPolynomial.expand_zmod]

@[deprecated "deprecated without replacement" +typeChanged (since := "2026-09-02")]
theorem C_p_pow_dvd_bind₁_rename_wittPolynomial_sub_sum (Φ : MvPolynomial idx ℤ) (n : ℕ)
    (IH :
      ∀ m : ℕ,
        m < n →
          map (Int.castRingHom ℚ) (wittStructureInt p Φ m) =
            wittStructureRat p (map (Int.castRingHom ℚ) Φ) m) :
    (C ((p ^ n :) : ℤ) : MvPolynomial (idx × ℕ) ℤ) ∣
      bind₁ (fun b : idx => rename (fun i => (b, i)) (wittPolynomial p ℤ n)) Φ -
        ∑ i ∈ range n, C ((p : ℤ) ^ i) * wittStructureInt p Φ i ^ p ^ (n - i) :=
  C_p_pow_dvd_aeval_rename_wittPolynomial_sub_sum Φ n IH

variable (p)

@[deprecated map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW
+typeChanged (since := "2026-12-10")]
theorem map_wittStructureInt (Φ : MvPolynomial idx ℤ) (n : ℕ) :
    map (Int.castRingHom ℚ) (wittStructureInt p Φ n) =
      wittStructureRat p (map (Int.castRingHom ℚ) Φ) n := by
  simp_rw [map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW, wittStructureRat,
    ← algebraMap_int_eq, aeval_map_algebraMap]

@[deprecated aeval_wittStructureInt_wittPolynomial (since := "2026-12-10")]
theorem wittStructureInt_prop (Φ : MvPolynomial idx ℤ) (n) :
    aeval (wittStructureInt p Φ) (wittPolynomial p ℤ n) =
      aeval (fun i => rename (Prod.mk i) (W_ ℤ n)) Φ := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have := wittStructureRat_prop p (map (Int.castRingHom ℚ) Φ) n
  simpa only [map_aeval_eq_aeval_map_map, ← eval₂Hom_map_hom, map_rename,
    map_wittPolynomial, AlgHom.coe_toRingHom, map_wittStructureInt]

@[deprecated wittStructureInt_uniq (since := "2026-12-10")]
theorem eq_wittStructureInt (Φ : MvPolynomial idx ℤ) (φ : ℕ → MvPolynomial (idx × ℕ) ℤ)
    (h : ∀ n, aeval φ (wittPolynomial p ℤ n) = aeval (fun i => rename (Prod.mk i) (W_ ℤ n)) Φ) :
    φ = wittStructureInt p Φ := by
  funext k
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_wittStructureInt]
  -- Porting note: was `refine' congr_fun _ k`
  revert k
  refine congr_fun ?_
  apply ExistsUnique.unique (wittStructureRat_existsUnique p (map (Int.castRingHom ℚ) Φ))
  · intro n
    specialize h n
    apply_fun map (Int.castRingHom ℚ) at h
    simpa only [map_aeval_eq_aeval_map_map, ← eval₂Hom_map_hom, map_rename,
      map_wittPolynomial, AlgHom.coe_toRingHom] using h
  · intro n; apply wittStructureRat_prop

@[deprecated "use `aeval_wittStructureInt_wittPolynomial` and `wittStructureInt_uniq`"
+typeChanged (since := "2026-12-10")]
theorem wittStructureInt_existsUnique (Φ : MvPolynomial idx ℤ) :
    ∃! φ : ℕ → MvPolynomial (idx × ℕ) ℤ,
      ∀ n : ℕ,
        aeval φ (wittPolynomial p ℤ n) = aeval (fun i : idx => rename (Prod.mk i) (W_ ℤ n)) Φ :=
  ⟨wittStructureInt p Φ, wittStructureInt_prop _ _, eq_wittStructureInt _ _⟩

@[deprecated aeval_map_wittStructureInt_wittPolynomial (since := "2026-12-10")]
theorem witt_structure_prop {R : Type*} [CommRing R] (Φ : MvPolynomial idx ℤ) (n) :
    aeval (fun i => map (Int.castRingHom R) (wittStructureInt p Φ i)) (wittPolynomial p ℤ n) =
      aeval (fun i => rename (Prod.mk i) (W n)) Φ := by
  convert congr_arg (map (Int.castRingHom R)) (wittStructureInt_prop p Φ n) using 1 <;>
      rw [map_aeval] <;>
    apply eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
  · rfl
  · simp only [map_rename, map_wittPolynomial]

@[deprecated constantCoeff_wittStructureInt_zero +typeChanged (since := "2026-12-10")]
theorem constantCoeff_wittStructureRat_zero (Φ : MvPolynomial idx ℚ) :
    constantCoeff (wittStructureRat p Φ 0) = constantCoeff Φ := by
  simp only [wittStructureRat, map_aeval, xInTermsOfW_zero, constantCoeff_rename,
    constantCoeff_wittPolynomial, aeval_X, constantCoeff_comp_algebraMap, eval₂Hom_zero'_apply,
    RingHom.id_apply]

@[deprecated constantCoeff_wittStructureInt +typeChanged (since := "2026-12-10")]
theorem constantCoeff_wittStructureRat (Φ : MvPolynomial idx ℚ) (h : constantCoeff Φ = 0) (n : ℕ) :
    constantCoeff (wittStructureRat p Φ n) = 0 := by
  simp only [wittStructureRat, eval₂Hom_zero'_apply, h, map_aeval, constantCoeff_rename,
    constantCoeff_wittPolynomial, constantCoeff_comp_algebraMap, RingHom.id_apply,
    constantCoeff_xInTermsOfW]

@[deprecated vars_wittStructureInt +typeChanged (since := "2026-12-10")]
-- we could relax the fintype on `idx`, but then we need to cast from finset to set.
-- for our applications `idx` is always finite.
theorem wittStructureRat_vars [Fintype idx] (Φ : MvPolynomial idx ℚ) (n : ℕ) :
    (wittStructureRat p Φ n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) := by
  rw [wittStructureRat]
  intro x hx
  simp only [Finset.mem_product, true_and, Finset.mem_univ, Finset.mem_range]
  obtain ⟨k, hk, hx'⟩ := mem_vars_aeval _ _ hx
  obtain ⟨i, -, hx''⟩ := mem_vars_aeval _ _ hx'
  obtain ⟨j, hj, rfl⟩ := mem_vars_rename _ _ hx''
  rw [vars_wittPolynomial, Finset.mem_range] at hj
  replace hk := xInTermsOfW_vars_subset p _ hk
  grind

@[deprecated vars_wittStructureInt +typeChanged (since := "2026-12-10")]
-- we could relax the fintype on `idx`, but then we need to cast from finset to set.
-- for our applications `idx` is always finite.
theorem wittStructureInt_vars [Fintype idx] (Φ : MvPolynomial idx ℤ) (n : ℕ) :
    (wittStructureInt p Φ n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) := by
  have : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [← vars_map_of_injective _ this, map_wittStructureInt]
  apply wittStructureRat_vars

end deprecated
