/-
Copyright (c) 2021 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Algebra.Polynomial.Inductions

/-!
# Henselian rings

In this file we set up the basic theory of Henselian (local) rings.
A ring `R` is _Henselian_ at an ideal `I` if the following conditions hold:

* `I` is contained in the Jacobson radical of `R`
* for every polynomial `f` over `R`, with a _simple_ root `a₀` over the quotient ring `R/I`,
  there exists a lift `a : R` of `a₀` that is a root of `f`.

(Here, saying that a root `b` of a polynomial `g` is _simple_ means that `g.derivative.eval b` is a
unit. Warning: if `R/I` is not a field then it is not enough to assume that `g` has a factorization
into monic linear factors in which `X - b` shows up only once; for example `1` is not a simple root
of `X^2-1` over `ℤ/4ℤ`.)

A local ring `R` is _Henselian_ if it is Henselian at its maximal ideal.
In this case the first condition is automatic, and in the second condition we may ask for
`f.derivative.eval a ≠ 0`, since the quotient ring `R/I` is a field in this case.

## Main declarations

* `HenselianRing`: a typeclass on commutative rings,
  asserting that the ring is Henselian at the ideal `I`.
* `HenselianLocalRing`: a typeclass on commutative rings, asserting that the ring is local Henselian
* `Field.henselian`: fields are Henselian local rings
* `HenselianLocalRing.TFAE`: equivalent ways of expressing the Henselian property for local rings
* `HenselianRing.exists_isRoot`: in a Henselian ring the simple roots of *arbitrary* polynomials
  lift, not just those of monic ones
* `IsAdicComplete.henselianRing`:
  a ring `R` with ideal `I` that is `I`-adically complete is Henselian at `I`
* `Polynomial.eq_of_isRoot_of_sub_mem_jacobson`, `Polynomial.eq_of_isRoot_of_sub_mem`:
  uniqueness of lifts of a simple root modulo an ideal contained in the Jacobson radical

## References

{url}`https://stacks.math.columbia.edu/tag/04GE`

## TODO

After a good API for étale ring homomorphisms has been developed,
we can give more equivalent characterization of Henselian rings.

In particular, this can give a proof that factorizations into coprime polynomials can be lifted
from the residue field to the Henselian ring.

The following gist contains some code sketches in that direction.
{url}`https://gist.github.com/jcommelin/47d94e4af092641017a97f7f02bf9598`
-/

public section

noncomputable section

universe u v

open Polynomial IsLocalRing Function List
open scoped Ring

@[deprecated isLocalHom_of_le_jacobson +typeChanged (since := "2026-10-12")]
theorem isLocalHom_of_le_jacobson_bot {R : Type*} [CommRing R] (I : Ideal R)
    (h : I ≤ Ideal.jacobson ⊥) : IsLocalHom (Ideal.Quotient.mk I) := by
  rw [Ideal.jacobson_bot] at h
  exact isLocalHom_of_le_jacobson h

/-- A ring `R` is _Henselian_ at an ideal `I` if the following condition holds:
for every polynomial `f` over `R`, with a _simple_ root `a₀` over the quotient ring `R/I`,
there exists a lift `a : R` of `a₀` that is a root of `f`.

(Here, saying that a root `b` of a polynomial `g` is _simple_ means that `g.derivative.eval b` is a
unit. Warning: if `R/I` is not a field then it is not enough to assume that `g` has a factorization
into monic linear factors in which `X - b` shows up only once; for example `1` is not a simple root
of `X^2-1` over `ℤ/4ℤ`.) -/
class HenselianRing (R : Type*) [CommRing R] (I : Ideal R) : Prop where
  jac : I ≤ Ring.jacobson R
  is_henselian :
    ∀ (f : R[X]) (_ : f.Monic) (a₀ : R) (_ : f.eval a₀ ∈ I)
      (_ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))), ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I

/-- A local ring `R` is _Henselian_ if the following condition holds:
for every polynomial `f` over `R`, with a _simple_ root `a₀` over the residue field,
there exists a lift `a : R` of `a₀` that is a root of `f`.
(Recall that a root `b` of a polynomial `g` is _simple_ if it is not a double root, so if
`g.derivative.eval b ≠ 0`.)

In other words, `R` is local Henselian if it is Henselian at the ideal `I`,
in the sense of `HenselianRing`. -/
class HenselianLocalRing (R : Type*) [CommRing R] : Prop extends IsLocalRing R where
  is_henselian :
    ∀ (f : R[X]) (_ : f.Monic) (a₀ : R) (_ : f.eval a₀ ∈ maximalIdeal R)
      (_ : IsUnit (f.derivative.eval a₀)), ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal R

-- see Note [lower instance priority]
instance (priority := 100) Field.henselian (K : Type*) [Field K] : HenselianLocalRing K where
  is_henselian f _ a₀ h₁ _ := by
    simp only [(maximalIdeal K).eq_bot_of_prime, Ideal.mem_bot] at h₁ ⊢
    exact ⟨a₀, h₁, sub_self _⟩

instance (R : Type*) [CommRing R] [hR : HenselianLocalRing R] :
    HenselianRing R (maximalIdeal R) where
  jac := (ringJacobson_eq_maximalIdeal R).ge
  is_henselian := by
    intro f hf a₀ h₁ h₂
    refine HenselianLocalRing.is_henselian f hf a₀ h₁ ?_
    contrapose h₂
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem] at h₂
    rw [h₂]
    exact not_isUnit_zero

/-- *Hensel's lemma* for a ring that is Henselian at an ideal `I`: a simple root modulo `I` of an
arbitrary polynomial lifts to a root in `R`.

Contrary to `HenselianRing.is_henselian`, the polynomial `f` is not assumed to be monic. -/
theorem HenselianRing.exists_isRoot {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]
    {f : R[X]} {a₀ : R} (h₁ : f.eval a₀ ∈ I)
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a, f.IsRoot a ∧ a - a₀ ∈ I := by
  /- The reduction to the monic case goes as follows: after translating `a₀` to `0` and rescaling by
  `c₀ = f.eval a₀ ∈ I`, one obtains a polynomial `G` with `G ≡ 1 + c₁ * X` modulo `I`, where
  `c₁ = f.derivative.eval a₀`. Since `G` has constant coefficient `1`, its reflection
  `P = X ^ (N + 1) * G (1 / X)` (where `N = G.natDegree`) is monic, and `-c₁` is a simple root of
  `P` modulo `I`. A root `t` of `P` is a unit, and `⅟t` is then a root of `G`, which produces the
  root `a₀ + c₀ * ⅟t` of `f`. -/
  have : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson HenselianRing.jac
  set c₀ := f.eval a₀
  set c₁ := f.derivative.eval a₀
  -- rescale by `c₀`: we look for a root of `f` of the form `a₀ + c₀ * b`
  let G : R[X] := 1 + X * (taylor a₀ f).divX.comp (C c₀ * X)
  have hG (b : R) : c₀ * G.eval b = f.eval (c₀ * b + a₀) := by
    rw [← taylor_eval, ← X_mul_divX_add (taylor a₀ f)]
    simp [G]
    ring
  have hGI : G.map (Ideal.Quotient.mk I) = 1 + C (Ideal.Quotient.mk I c₁) * X := by
    simp [G, c₁, map_comp, Ideal.Quotient.eq_zero_iff_mem.mpr h₁, ← coeff_zero_eq_eval_zero]
  -- `P = X ^ (N + 1) * G (1 / X)` is monic since `G` has constant coefficient `1`; modulo `I` it is
  -- `X ^ N * (X + c₁)` since `G` is `1 + c₁ * X` modulo `I`, so `-c₁` is a simple root
  let N := G.natDegree
  let P := reflect (N + 1) G
  have hP : P.Monic := monic_of_natDegree_le_of_coeff_eq_one (N + 1)
    (natDegree_reflect_le.trans (max_le le_rfl N.le_succ)) (by simp [P, G])
  have hPI : P.map (Ideal.Quotient.mk I) = X ^ N * (X + C (Ideal.Quotient.mk I c₁)) := by
    rw [← reflect_map, hGI, ← pow_one X, reflect_add, reflect_one, reflect_C_mul_X_pow,
      revAt_le le_add_self, Nat.add_sub_cancel]
    ring
  obtain ⟨t, ht, htI⟩ : ∃ t, P.IsRoot t ∧ t - -c₁ ∈ I := by
    refine HenselianRing.is_henselian P hP (-c₁) ?_ ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, hPI]
      simp
    · rw [← eval_map_apply, ← derivative_map, hPI]
      simpa [derivative_mul] using h₂.neg.pow N
  -- `t` is a unit since it is congruent to `-c₁` modulo `I`, and `⅟t` is a root of `G`
  have : Invertible t := by
    refine IsUnit.invertible (IsUnit.of_map (Ideal.Quotient.mk I) t ?_)
    rw [Ideal.Quotient.eq.mpr htI, map_neg]
    exact h₂.neg
  refine ⟨c₀ * ⅟t + a₀, ?_, by simpa using I.mul_mem_right _ h₁⟩
  rw [IsRoot.def, ← hG, mul_eq_zero_of_right]
  simpa [← eval₂_id, ← eval₂_reflect_eq_zero_iff _ (⅟t) (N + 1) G N.le_succ]

/-- *Hensel's lemma* for a Henselian local ring: a simple root in the residue field of an
arbitrary polynomial lifts to a root in `R`.

Contrary to `HenselianLocalRing.is_henselian`, the polynomial `f` is not assumed to be monic. -/
theorem HenselianLocalRing.exists_isRoot {R : Type*} [CommRing R] [HenselianLocalRing R]
    {f : R[X]} {a₀ : R} (h₁ : f.eval a₀ ∈ maximalIdeal R) (h₂ : IsUnit (f.derivative.eval a₀)) :
    ∃ a, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal R :=
  HenselianRing.exists_isRoot h₁ (h₂.map _)

/-- Equivalent characterizations of Henselian local rings. For a local ring `R`, the following
are equivalent:
1. `R` is a Henselian local ring;
2. every simple root in the residue field of a monic polynomial over `R` lifts to a root in `R`;
3. for every surjection `φ : R →+* K` onto a field `K`, every simple root in `K` of a monic
  polynomial over `R` lifts along `φ` to a root in `R`;
4. every simple root in the residue field of an arbitrary polynomial over `R` lifts to a root
  in `R`;
5. for every surjection `φ : R →+* K` onto a field `K`, every simple root in `K` of an arbitrary
  polynomial over `R` lifts along `φ` to a root in `R`. -/
@[stacks 04GG "(1) ↔ (2)"]
theorem HenselianLocalRing.TFAE (R : Type u) [CommRing R] [IsLocalRing R] :
    TFAE
      [HenselianLocalRing R,
        ∀ f : R[X], f.Monic → ∀ a₀ : ResidueField R, aeval a₀ f = 0 →
          aeval a₀ (derivative f) ≠ 0 → ∃ a : R, f.IsRoot a ∧ residue R a = a₀,
        ∀ {K : Type u} [Field K],
          ∀ (φ : R →+* K), Surjective φ → ∀ f : R[X], f.Monic → ∀ a₀ : K,
            f.eval₂ φ a₀ = 0 → f.derivative.eval₂ φ a₀ ≠ 0 → ∃ a : R, f.IsRoot a ∧ φ a = a₀,
        ∀ (f : R[X]) (a₀ : ResidueField R), aeval a₀ f = 0 →
          aeval a₀ (derivative f) ≠ 0 → ∃ a : R, f.IsRoot a ∧ residue R a = a₀,
        ∀ {K : Type u} [Field K],
          ∀ (φ : R →+* K), Surjective φ → ∀ (f : R[X]) (a₀ : K),
            f.eval₂ φ a₀ = 0 → f.derivative.eval₂ φ a₀ ≠ 0 → ∃ a : R, f.IsRoot a ∧ φ a = a₀] := by
  tfae_have 3 → 2
  | H => H (residue R) Ideal.Quotient.mk_surjective
  tfae_have 2 → 1
  | H => by
    constructor
    intro f hf a₀ h₁ h₂
    specialize H f hf (residue R a₀)
    have aux := flip mem_nonunits_iff.mp h₂
    simp only [aeval_def, ResidueField.algebraMap_eq, eval₂_at_apply, ←
      Ideal.Quotient.eq_zero_iff_mem, ← IsLocalRing.mem_maximalIdeal] at H h₁ aux
    obtain ⟨a, ha₁, ha₂⟩ := H h₁ aux
    refine ⟨a, ha₁, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rwa [← sub_eq_zero, ← map_sub] at ha₂
  tfae_have 5 → 4
  | H => H (residue R) Ideal.Quotient.mk_surjective
  tfae_have 5 → 3
  | H, K, _K, φ, hφ, f, _ => H φ hφ f
  tfae_have 4 → 2
  | H, f, _ => H f
  tfae_have 1 → 5
  | hR, K, _K, φ, hφ, f, a₀, h₁, h₂ => by
    obtain ⟨a₀, rfl⟩ := hφ a₀
    have H := HenselianLocalRing.exists_isRoot (f := f) (a₀ := a₀)
    simp only [← ker_eq_maximalIdeal φ hφ, eval₂_at_apply, RingHom.mem_ker] at H h₁ h₂
    obtain ⟨a, ha₁, ha₂⟩ := H h₁ (by
      contrapose h₂
      rwa [← mem_nonunits_iff, ← mem_maximalIdeal, ← ker_eq_maximalIdeal φ hφ,
        RingHom.mem_ker] at h₂)
    refine ⟨a, ha₁, ?_⟩
    rwa [φ.map_sub, sub_eq_zero] at ha₂
  tfae_finish

-- see Note [lower instance priority]
/-- A ring `R` that is `I`-adically complete is Henselian at `I`. -/
instance (priority := 100) IsAdicComplete.henselianRing (R : Type*) [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] : HenselianRing R I where
  jac := IsAdicComplete.le_jacobson _
  is_henselian := by
    intro f _ a₀ h₁ h₂
    classical
      let f' := derivative f
      -- we define a sequence `c n` by starting at `a₀` and then continually
      -- applying the function sending `b` to `b - f(b)/f'(b)` (Newton's method).
      -- Note that `f'.eval b` is a unit, because `b` has the same residue as `a₀` modulo `I`.
      let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
      have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := by
        intro n
        simp only [c]
      -- we now spend some time determining properties of the sequence `c : ℕ → R`
      -- `hc_mod`: for every `n`, we have `c n ≡ a₀ [SMOD I]`
      -- `hf'c`  : for every `n`, `f'.eval (c n)` is a unit
      -- `hfcI`  : for every `n`, `f.eval (c n)` is contained in `I ^ (n+1)`
      have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => ?_
        rw [hc, sub_eq_add_neg, ← add_zero a₀]
        refine ih.add ?_
        rw [SModEq.zero, Ideal.neg_mem_iff]
        refine I.mul_mem_right _ ?_
        rw [← SModEq.zero] at h₁ ⊢
        exact (ih.eval f).trans h₁
      have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
        intro n
        have := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)
        apply IsUnit.of_map (Ideal.Quotient.mk I)
        convert h₂ using 1
        exact SModEq.def.mp ((hc_mod n).eval _)
      have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
        intro n
        induction n with
        | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
        | succ n ih => ?_
        rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
          add_neg_cancel_comm]
        rw [eval_eq_sum_coeff, sum_coeff_eq_sum_range _ _ _
          (degree_le_natDegree.trans_lt (mod_cast lt_add_of_pos_right _ zero_lt_two)), ←
          Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
        swap
        · intro i
          rw [zero_mul]
        refine Ideal.add_mem _ ?_ ?_
        · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
            taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
            mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
          exact Ideal.zero_mem _
        · refine Submodule.sum_mem _ ?_
          simp only [Finset.mem_Ico]
          rintro i ⟨h2i, _⟩
          have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
          refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
          rw [pow_mul']
          exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
      -- we are now in the position to show that `c : ℕ → R` is a Cauchy sequence
      have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
        intro m n hmn
        rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        clear hmn
        induction k with
        | zero => rw [add_zero]
        | succ k ih => ?_
        rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
        refine ih.add ?_
        symm
        rw [SModEq.zero, Ideal.neg_mem_iff]
        refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
        rw [add_assoc]
        exact le_self_add
      -- hence the sequence converges to some limit point `a`, which is the `a` we are looking for
      obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
      refine ⟨a, ?_, ?_⟩
      · show f.IsRoot a
        suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] by exact IsHausdorff.haus' _ this
        intro n
        specialize ha n
        rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
        refine (ha.symm.eval f).trans ?_
        rw [SModEq.zero]
        exact Ideal.pow_le_pow_right le_self_add (hfcI _)
      · show a - a₀ ∈ I
        specialize ha (0 + 1)
        rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
        rw [← SModEq.sub_mem, ← add_zero a₀]
        refine ha.symm.trans (SModEq.rfl.add ?_)
        rw [SModEq.zero, Ideal.neg_mem_iff]
        exact Ideal.mul_mem_right _ _ h₁

/-- If `f'(a)` is a unit and `a - b` lies in the Jacobson radical of `R`, then `a` and `b` cannot
be distinct roots of `f`. -/
theorem Polynomial.eq_of_isRoot_of_sub_mem_jacobson {R : Type*} [CommRing R] {f : R[X]}
    {a b : R} (ha : f.IsRoot a) (hb : f.IsRoot b) (hab : a - b ∈ Ring.jacobson R)
    (h' : IsUnit (f.derivative.eval a)) : a = b := by
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add f a (b - a)
  rw [add_sub_cancel, ha.eq_zero, hb.eq_zero, add_zero] at hc
  have := isLocalHom_of_le_jacobson (I := Ring.jacobson R) le_rfl
  have hu : IsUnit (c * (b - a) + f.derivative.eval a) :=
    IsUnit.of_map (Ideal.Quotient.mk (Ring.jacobson R)) _ <| by
      simpa [Ideal.Quotient.eq.mpr hab] using h'.map (Ideal.Quotient.mk (Ring.jacobson R))
  rw [← sub_eq_zero, ← hu.mul_right_eq_zero]
  grind

/-- If `I ≤ Ring.jacobson R` and `f'(a₀)` is a unit modulo `I`, then `f` has at most one root `a`
with `a - a₀ ∈ I`. -/
theorem Polynomial.eq_of_isRoot_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) {f : R[X]} {a₀ a b : R}
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)))
    (ha : f.IsRoot a) (ha₀ : a - a₀ ∈ I) (hb : f.IsRoot b) (hb₀ : b - a₀ ∈ I) : a = b := by
  have := isLocalHom_of_le_jacobson hI
  refine eq_of_isRoot_of_sub_mem_jacobson ha hb (hI ?_) (IsUnit.of_map (Ideal.Quotient.mk I) _ ?_)
  · simpa using I.sub_mem ha₀ hb₀
  · simpa [← eval_map_apply, Ideal.Quotient.eq.mpr ha₀] using h₂

open Polynomial in
@[stacks 06RR]
theorem IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub {R : Type*} [CommRing R] [IsLocalRing R]
    {f : Polynomial R} {a b : R} (ha : f.eval a = 0) (hb : f.eval b = 0) (h : ¬ IsUnit (a - b))
    (h' : IsUnit (f.derivative.eval a)) : a = b := by
  refine Polynomial.eq_of_isRoot_of_sub_mem_jacobson ha hb ?_ h'
  rwa [ringJacobson_eq_maximalIdeal, mem_maximalIdeal]
