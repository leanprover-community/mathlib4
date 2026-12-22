/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-!
# Factorization of the Dedekind zeta function of `ℚ(i)`

We prove that for any number field `K` whose ring of integers is isomorphic to `GaussianInt` (in
particular, any quadratic number field of discriminant `-4`), the Dedekind zeta function factors
on the half-plane `1 < re s` as

`NumberField.dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ₄ s`,

where `χ₄ : DirichletCharacter ℂ 4` is the nontrivial quadratic Dirichlet character modulo `4`
obtained from `ZMod.χ₄`.

## Main results

* `GaussianInt.card_ideal_absNorm_eq`: for every `n ≠ 0`, the number of ideals of `GaussianInt`
  of absolute norm `n` equals `∑ d ∈ n.divisors, (ZMod.χ₄ d : ℂ)`.
* `NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_of_ringEquiv_gaussianInt`: the
  factorization `ζ_K(s) = ζ(s) L(s, χ₄)` on `1 < re s` for any number field `K` with
  `𝓞 K ≃+* GaussianInt`.
* `NumberField.QuadraticField.dedekindZeta_eq_riemannZeta_mul_LFunction_of_discr_eq_neg_four`:
  the factorization `ζ_K(s) = ζ(s) L(s, χ₄)` on `1 < re s` for any quadratic number field `K`
  with `discr K = -4`.
-/

public section

open Complex Finset Ideal
open scoped LSeries.notation

private lemma absNorm_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] (e : R ≃+* S) (I : Ideal R) :
    Ideal.absNorm (I.map e.toRingHom) = Ideal.absNorm I := by
  by_cases hI : I = ⊥
  · subst hI
    simp
  · have hI' : I.map e.toRingHom ≠ ⊥ := by
      intro hbot
      apply hI
      rw [eq_bot_iff]
      intro x hx
      have hx' : e x ∈ I.map e.toRingHom := Ideal.mem_map_of_mem _ hx
      rw [hbot, Ideal.mem_bot] at hx'
      exact e.injective (by simpa using hx')
    rw [Ideal.absNorm_of_ne_bot hI, Ideal.absNorm_of_ne_bot hI',
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (I.map e.toRingHom) e rfl).toEquiv.symm

namespace GaussianInt

/-! ### Ideal counting in `GaussianInt` -/

/-- Canonical ring equivalence `GaussianInt ≃+* QuadraticAlgebra ℤ (-1) 0`. -/
def ringEquivQuadraticAlgebra : GaussianInt ≃+* QuadraticAlgebra ℤ (-1) 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl
  map_mul' x y := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    ext
    · change a * c + -1 * b * d = a * c + -1 * b * d; rfl
    · change a * d + b * c = a * d + b * c + 0 * b * d; ring
  map_add' x y := by
    cases x; cases y
    ext <;> rfl

private noncomputable def basisInt : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ ![z.re, z.im]
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

local instance : Module.Free ℤ GaussianInt := Module.Free.of_basis basisInt

local instance : Module.Finite ℤ GaussianInt := Module.Finite.of_basis basisInt

private lemma absNorm_span_singleton (z : GaussianInt) :
    Ideal.absNorm (Ideal.span ({z} : Set GaussianInt)) = z.norm.natAbs := by
  rw [Ideal.absNorm_span_singleton, Algebra.norm_eq_matrix_det basisInt z, Matrix.det_fin_two]
  rcases z with ⟨a, b⟩
  simp [Algebra.leftMulMatrix_eq_repr_mul, basisInt, Zsqrtd.norm_def]

private lemma absNorm_span_natCast (m : ℕ) :
    Ideal.absNorm (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) = m ^ 2 := by
  rw [absNorm_span_singleton]
  have hnorm : ((m : GaussianInt).norm) = (m : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
  rw [hnorm, Int.natAbs_pow, Int.natAbs_natCast]

/-- The arithmetic function counting integral ideals of `GaussianInt` of a given absolute norm. -/
private noncomputable def cardIdeals : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else Nat.card {I : Ideal GaussianInt // Ideal.absNorm I = n}
  map_zero' := rfl

private lemma coprime_ideal_split {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) (K : Ideal GaussianInt) (hK : Ideal.absNorm K = m * n) :
    (K ⊔ Ideal.span {(m : GaussianInt)}) * (K ⊔ Ideal.span {(n : GaussianInt)}) = K ∧
      Ideal.absNorm (K ⊔ Ideal.span {(m : GaussianInt)}) = m ∧
      Ideal.absNorm (K ⊔ Ideal.span {(n : GaussianInt)}) = n := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hbez :
      (a : GaussianInt) * (m : GaussianInt) + (b : GaussianInt) * (n : GaussianInt) = 1 := by
    simpa using congrArg (Int.castRingHom GaussianInt) hab
  set I : Ideal GaussianInt := K ⊔ Ideal.span {(m : GaussianInt)}
  set J : Ideal GaussianInt := K ⊔ Ideal.span {(n : GaussianInt)}
  have hIJ : I * J = K := by
    apply le_antisymm
    · rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.sup_mul]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right) (sup_le Ideal.mul_le_left ?_)
      rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hK]
      exact Ideal.span_singleton_absNorm_le K
    · intro x hx
      have hx_eq : x = ((a : GaussianInt) * (m : GaussianInt)) * x +
          x * ((b : GaussianInt) * (n : GaussianInt)) := by
        calc x = 1 * x := (one_mul x).symm
          _ = ((a : GaussianInt) * (m : GaussianInt) + (b : GaussianInt) * (n : GaussianInt)) *
                x := by rw [hbez]
          _ = _ := by ring
      rw [hx_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_mul
          (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
          (Submodule.mem_sup_left hx))
        (Ideal.mul_mem_mul (Submodule.mem_sup_left hx)
          (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))))
  have hprod : Ideal.absNorm I * Ideal.absNorm J = m * n := by rw [← map_mul, hIJ, hK]
  have hI_dvd : Ideal.absNorm I ∣ m ^ 2 := by
    rw [← absNorm_span_natCast m]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hJ_dvd : Ideal.absNorm J ∣ n ^ 2 := by
    rw [← absNorm_span_natCast n]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hI_dvd_m : Ideal.absNorm I ∣ m :=
    (Nat.Coprime.coprime_dvd_left hI_dvd (hcop.pow_left 2)).dvd_of_dvd_mul_right
      ⟨Ideal.absNorm J, hprod.symm⟩
  have hJ_dvd_n : Ideal.absNorm J ∣ n :=
    (Nat.Coprime.coprime_dvd_left hJ_dvd (hcop.symm.pow_left 2)).dvd_of_dvd_mul_left
      ⟨Ideal.absNorm I, by linarith⟩
  have hI_le : Ideal.absNorm I ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hI_dvd_m
  have hJ_le : Ideal.absNorm J ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hJ_dvd_n
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  exact ⟨hIJ, by nlinarith, by nlinarith⟩

private lemma cardIdeals_isMultiplicative : cardIdeals.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · simp only [cardIdeals, ArithmeticFunction.coe_mk, one_ne_zero, ↓reduceIte]
    have : Unique {I : Ideal GaussianInt // Ideal.absNorm I = 1} :=
      { default := ⟨⊤, by simp⟩
        uniq := fun I ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.property) }
    exact Nat.card_unique
  · intro m n hm hn hcop
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [cardIdeals, ArithmeticFunction.coe_mk, hmn, hm, hn, ↓reduceIte]
    rw [← Nat.card_prod]
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have hbez :
        (a : GaussianInt) * (m : GaussianInt) + (b : GaussianInt) * (n : GaussianInt) = 1 := by
      simpa using congrArg (Int.castRingHom GaussianInt) hab
    symm
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.val * p.2.val, by rw [map_mul, p.1.property, p.2.property]⟩
        invFun := fun K ↦
          (⟨K.val ⊔ Ideal.span {(m : GaussianInt)},
            (coprime_ideal_split hm hn hcop K.val K.property).2.1⟩,
           ⟨K.val ⊔ Ideal.span {(n : GaussianInt)},
            (coprime_ideal_split hm hn hcop K.val K.property).2.2⟩)
        left_inv := ?_
        right_inv := fun K ↦ Subtype.ext (coprime_ideal_split hm hn hcop K.val K.property).1 }
    rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩
    ext1 <;> apply Subtype.ext <;> dsimp only
    · refine le_antisymm (sup_le Ideal.mul_le_left (hI ▸ Ideal.span_singleton_absNorm_le I)) ?_
      intro x hx
      have hx_eq : x = x * ((b : GaussianInt) * (n : GaussianInt)) +
          ((a : GaussianInt) * (m : GaussianInt)) * x := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * ((a : GaussianInt) * (m : GaussianInt) +
                (b : GaussianInt) * (n : GaussianInt)) := by rw [hbez]
          _ = _ := by ring
      rw [hx_eq]
      have hnJ : (n : GaussianInt) ∈ J := hJ ▸ Ideal.absNorm_mem J
      exact Submodule.add_mem_sup (Ideal.mul_mem_mul hx (Ideal.mul_mem_left _ _ hnJ))
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    · refine le_antisymm (sup_le Ideal.mul_le_right (hJ ▸ Ideal.span_singleton_absNorm_le J)) ?_
      intro x hx
      have hx_eq : x = ((a : GaussianInt) * (m : GaussianInt)) * x +
          ((b : GaussianInt) * (n : GaussianInt)) * x := by
        calc x = 1 * x := (one_mul x).symm
          _ = ((a : GaussianInt) * (m : GaussianInt) +
                (b : GaussianInt) * (n : GaussianInt)) * x := by rw [hbez]
          _ = _ := by ring
      rw [hx_eq]
      have hmI : (m : GaussianInt) ∈ I := hI ▸ Ideal.absNorm_mem I
      exact Submodule.add_mem_sup (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hmI) hx)
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

private lemma eq_of_isMaximal_dvd_prime {Q P : Ideal GaussianInt} (hQ : Q.IsMaximal)
    (hP_prime : P.IsPrime) (hP_ne : P ≠ ⊥) (hdvd : Q ∣ P) : Q = P :=
  ((hP_prime.isMaximal hP_ne).eq_of_le hQ.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm

private lemma cardIdeals_two_pow (k : ℕ) : cardIdeals (2 ^ k) = 1 := by
  have hne : 2 ^ k ≠ 0 := by positivity
  simp only [cardIdeals, ArithmeticFunction.coe_mk, hne, ↓reduceIte]
  let P : Ideal GaussianInt := Ideal.span {(⟨1, 1⟩ : GaussianInt)}
  have hP_norm : Ideal.absNorm P = 2 := by rw [absNorm_span_singleton]; decide
  have hP_prime : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [hP_norm]; exact (Nat.irreducible_iff_nat_prime 2).mpr Nat.prime_two)
  have hP_ne : P ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hP_norm; norm_num at hP_norm
  have h2_eq : Ideal.span {(2 : GaussianInt)} = P ^ 2 := by
    rw [sq, Ideal.span_singleton_mul_span_singleton]
    refine Ideal.span_singleton_eq_span_singleton.mpr
      ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩, ?_⟩
    ext <;> decide
  have huniq : ∀ m : ℕ, ∀ I : Ideal GaussianInt, Ideal.absNorm I = 2 ^ m → I = P ^ m := by
    intro m
    induction m with
    | zero =>
      intro I hI
      rw [pow_zero] at hI ⊢
      rw [Ideal.one_eq_top]
      exact Ideal.absNorm_eq_one_iff.mp hI
    | succ m ih =>
      intro I hI
      obtain ⟨Q, hQmax, hQunder, hQdvd⟩ :=
        Ideal.exists_isMaximal_dvd_of_dvd_absNorm' Nat.prime_two I
          (by rw [hI, pow_succ]; exact dvd_mul_left _ _)
      have h2Q : (2 : GaussianInt) ∈ Q := by
        have hmem : (2 : ℤ) ∈ Q.under ℤ := by rw [hQunder]; exact Ideal.subset_span rfl
        simpa [Ideal.mem_comap] using hmem
      have hQ_eq_P : Q = P := by
        have hQprime : Prime Q :=
          Ideal.prime_of_isPrime (fun hbot ↦ by subst hbot; simp at h2Q) hQmax.isPrime
        exact eq_of_isMaximal_dvd_prime hQmax hP_prime hP_ne
          (hQprime.dvd_of_dvd_pow (by rw [← h2_eq, Ideal.dvd_span_singleton]; exact h2Q))
      rw [hQ_eq_P] at hQdvd
      obtain ⟨I', rfl⟩ := hQdvd
      have hI'_norm : Ideal.absNorm I' = 2 ^ m := by rw [map_mul, hP_norm, pow_succ'] at hI; omega
      rw [ih I' hI'_norm, pow_succ']
  have : Unique {I : Ideal GaussianInt // Ideal.absNorm I = 2 ^ k} :=
    { default := ⟨P ^ k, by rw [map_pow, hP_norm]⟩
      uniq := fun I ↦ Subtype.ext (huniq k I.val I.property) }
  exact Nat.card_unique

private lemma cardIdeals_prime_three_mod_four {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (k : ℕ) :
    cardIdeals (p ^ k) = if Even k then 1 else 0 := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [cardIdeals, ArithmeticFunction.coe_mk, hne, ↓reduceIte]
  have : Fact p.Prime := ⟨hp⟩
  let P : Ideal GaussianInt := Ideal.span {(p : GaussianInt)}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3)
  have hP_ne : P ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hP_norm : Ideal.absNorm P = p ^ 2 := absNorm_span_natCast p
  have hPdvd_of_dvd : ∀ I : Ideal GaussianInt, p ∣ Ideal.absNorm I → P ∣ I := by
    intro I hpdvd
    obtain ⟨Q, hQmax, hQunder, hQdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpdvd
    have hpQ : (p : GaussianInt) ∈ Q := by
      have hmem : (p : ℤ) ∈ Q.under ℤ := by rw [hQunder]; exact Ideal.subset_span rfl
      simpa [Ideal.mem_comap] using hmem
    rwa [← eq_of_isMaximal_dvd_prime hQmax hP_prime hP_ne (Ideal.dvd_span_singleton.mpr hpQ)]
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [pow_zero, Even.zero, ↓reduceIte]
      have : Unique {I : Ideal GaussianInt // Ideal.absNorm I = 1} :=
        { default := ⟨⊤, by simp⟩
          uniq := fun I ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.property) }
      exact Nat.card_unique
    | 1 =>
      simp only [pow_one, Nat.not_even_one, ↓reduceIte]
      have : IsEmpty {I : Ideal GaussianInt // Ideal.absNorm I = p} := ⟨by
        rintro ⟨I, hI⟩
        have hnorm_dvd : p ^ 2 ∣ p := by
          rw [← hP_norm, ← hI]
          exact map_dvd Ideal.absNorm (hPdvd_of_dvd I (by rw [hI]))
        have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hnorm_dvd
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith⟩
      exact Nat.card_of_isEmpty
    | m + 2 =>
      have hev : _root_.Even (m + 2) ↔ _root_.Even m := by simp [Nat.even_add]
      rw [if_congr hev rfl rfl, ← ih m (by omega) (pow_ne_zero m hp.ne_zero)]
      symm
      let g : {I' : Ideal GaussianInt // Ideal.absNorm I' = p ^ m} →
          {I : Ideal GaussianInt // Ideal.absNorm I = p ^ (m + 2)} :=
        fun I' ↦ ⟨P * I'.val, by rw [map_mul, hP_norm, I'.property, ← pow_add, add_comm]⟩
      refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
      · intro I₁ I₂ h
        exact Subtype.ext (mul_left_cancel₀ hP_ne (congrArg Subtype.val h))
      · intro I
        obtain ⟨I', hI'⟩ :=
          hPdvd_of_dvd I.val (by rw [I.property, pow_succ]; exact dvd_mul_left _ _)
        have hI'_norm : Ideal.absNorm I' = p ^ m := by
          have hmul := congrArg Ideal.absNorm hI'
          rw [I.property, map_mul, hP_norm, pow_add] at hmul
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by linarith)
        exact ⟨⟨I', hI'_norm⟩, Subtype.ext hI'.symm⟩

private lemma cardIdeals_prime_one_mod_four {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (k : ℕ) :
    cardIdeals (p ^ k) = k + 1 := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [cardIdeals, ArithmeticFunction.coe_mk, hne, ↓reduceIte]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π₁ : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  let π₂ : GaussianInt := ⟨(a : ℤ), -(b : ℤ)⟩
  let P₁ : Ideal GaussianInt := Ideal.span {π₁}
  let P₂ : Ideal GaussianInt := Ideal.span {π₂}
  have hπ₁_norm : Ideal.absNorm P₁ = p := by
    rw [absNorm_span_singleton]
    have : π₁.norm = (p : ℤ) := by simp only [π₁, Zsqrtd.norm_def]; zify at hab; linarith
    rw [this, Int.natAbs_natCast]
  have hπ₂_norm : Ideal.absNorm P₂ = p := by
    rw [absNorm_span_singleton]
    have : π₂.norm = (p : ℤ) := by simp only [π₂, Zsqrtd.norm_def]; zify at hab; linarith
    rw [this, Int.natAbs_natCast]
  have hP₁_prime : P₁.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [hπ₁_norm]; exact (Nat.irreducible_iff_nat_prime p).mpr hp)
  have hP₂_prime : P₂.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [hπ₂_norm]; exact (Nat.irreducible_iff_nat_prime p).mpr hp)
  have hP₁_ne : P₁ ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.absNorm_bot] at hπ₁_norm; exact hp.ne_zero hπ₁_norm.symm
  have hP₂_ne : P₂ ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.absNorm_bot] at hπ₂_norm; exact hp.ne_zero hπ₂_norm.symm
  have hP₁P₂ : P₁ * P₂ = Ideal.span {(p : GaussianInt)} := by
    rw [Ideal.span_singleton_mul_span_singleton]
    congr 1
    have hmul : π₁ * π₂ = (p : GaussianInt) := by
      ext
      · change (a : ℤ) * (a : ℤ) + -1 * (b : ℤ) * -(b : ℤ) = (p : ℤ)
        zify at hab; linarith
      · change (a : ℤ) * -(b : ℤ) + (b : ℤ) * (a : ℤ) = 0
        ring
    exact congrArg singleton hmul
  have hP₁_ne_P₂ : P₁ ≠ P₂ := by
    intro heq
    obtain ⟨⟨ur, ui⟩, hu⟩ := Ideal.span_singleton_le_span_singleton.mp (le_of_eq heq.symm)
    have hunorm : (⟨ur, ui⟩ : GaussianInt).norm = 1 := by
      have h1 := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul] at h1
      have hn1 : π₁.norm = (p : ℤ) := by simp only [π₁, Zsqrtd.norm_def]; zify at hab; linarith
      have hn2 : π₂.norm = (p : ℤ) := by simp only [π₂, Zsqrtd.norm_def]; zify at hab; linarith
      rw [hn1, hn2] at h1
      have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      nlinarith
    have hure_im : ur ^ 2 + ui ^ 2 = 1 := by simpa [Zsqrtd.norm_def, sq] using hunorm
    have : -1 ≤ ur := by nlinarith [sq_nonneg ui]
    have : ur ≤ 1 := by nlinarith [sq_nonneg ui]
    have : -1 ≤ ui := by nlinarith [sq_nonneg ur]
    have : ui ≤ 1 := by nlinarith [sq_nonneg ur]
    have hu_re : (a : ℤ) = (a : ℤ) * ur + -1 * (b : ℤ) * ui := congrArg Zsqrtd.re hu
    have hu_im : -(b : ℤ) = (a : ℤ) * ui + (b : ℤ) * ur := congrArg Zsqrtd.im hu
    have ha_ne : a ≠ 0 := fun ha0 ↦ by
      subst ha0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hab
      exact hp.not_isSquare ⟨b, by rw [← hab, sq]⟩
    have hb_ne : b ≠ 0 := fun hb0 ↦ by
      subst hb0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hab
      exact hp.not_isSquare ⟨a, by rw [← hab, sq]⟩
    have hab_ne : a ≠ b := fun heq_ab ↦ by
      subst heq_ab
      have h2p : p = 2 * a ^ 2 := by omega
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ⟨a ^ 2, h2p⟩).symm
      omega
    interval_cases ur <;> interval_cases ui <;> omega
  let f : Fin (k + 1) → {I : Ideal GaussianInt // Ideal.absNorm I = p ^ k} := fun j ↦
    ⟨P₁ ^ j.val * P₂ ^ (k - j.val), by
      rw [map_mul, map_pow, map_pow, hπ₁_norm, hπ₂_norm, ← pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]⟩
  have hf_inj : Function.Injective f := by
    have hlt_false : ∀ {j₁ j₂ : Fin (k + 1)}, f j₁ = f j₂ → j₁.val < j₂.val → False := by
      intro j₁ j₂ h hlt
      have heq : P₁ ^ j₁.val * P₂ ^ (k - j₁.val) = P₁ ^ j₂.val * P₂ ^ (k - j₂.val) :=
        congrArg Subtype.val h
      have h1 : P₁ ^ j₁.val * (P₂ ^ (j₂.val - j₁.val) * P₂ ^ (k - j₂.val)) =
          P₁ ^ j₁.val * (P₁ ^ (j₂.val - j₁.val) * P₂ ^ (k - j₂.val)) := by
        rw [← pow_add, show j₂.val - j₁.val + (k - j₂.val) = k - j₁.val by omega, heq,
          ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
      have h3 : P₂ ^ (j₂.val - j₁.val) = P₁ ^ (j₂.val - j₁.val) :=
        mul_right_cancel₀ (pow_ne_zero _ hP₂_ne) (mul_left_cancel₀ (pow_ne_zero _ hP₁_ne) h1)
      have hP₁_dvd_P₂ : P₁ ∣ P₂ :=
        (Ideal.prime_of_isPrime hP₁_ne hP₁_prime).dvd_of_dvd_pow
          (by rw [h3]; exact dvd_pow_self P₁ (by omega))
      exact hP₁_ne_P₂
        (eq_of_isMaximal_dvd_prime (hP₁_prime.isMaximal hP₁_ne) hP₂_prime hP₂_ne hP₁_dvd_P₂)
    intro j₁ j₂ h
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
    · exact False.elim (hlt_false h hlt)
    · exact Fin.ext heq
    · exact False.elim (hlt_false h.symm hgt)
  have hf_surj : Function.Surjective f := by
    suffices hgen : ∀ m : ℕ, ∀ I : Ideal GaussianInt, Ideal.absNorm I = p ^ m →
        ∃ j ≤ m, I = P₁ ^ j * P₂ ^ (m - j) by
      intro I
      obtain ⟨j, hj, hI⟩ := hgen k I.val I.property
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, Subtype.ext hI.symm⟩
    intro m
    induction m with
    | zero =>
      intro I hI
      rw [pow_zero] at hI
      exact ⟨0, le_refl 0, by rw [Ideal.absNorm_eq_one_iff.mp hI]; simp⟩
    | succ m ih =>
      intro I hI
      obtain ⟨Q, hQmax, hQunder, hQdvd⟩ :=
        Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I
          (by rw [hI, pow_succ]; exact dvd_mul_left _ _)
      have hpQ : (p : GaussianInt) ∈ Q := by
        have hmem : (p : ℤ) ∈ Q.under ℤ := by rw [hQunder]; exact Ideal.subset_span rfl
        simpa [Ideal.mem_comap] using hmem
      have hQprime : Prime Q := Ideal.prime_of_isPrime
        (fun hbot ↦ by
          subst hbot
          rw [Ideal.mem_bot] at hpQ
          exact hp.ne_zero (by exact_mod_cast hpQ))
        hQmax.isPrime
      rcases hQprime.dvd_or_dvd (by rw [hP₁P₂, Ideal.dvd_span_singleton]; exact hpQ) with
        hQ1 | hQ2
      · rw [eq_of_isMaximal_dvd_prime hQmax hP₁_prime hP₁_ne hQ1] at hQdvd
        obtain ⟨I', rfl⟩ := hQdvd
        have hI'_norm : Ideal.absNorm I' = p ^ m := by
          rw [map_mul, hπ₁_norm, pow_succ'] at hI
          exact Nat.eq_of_mul_eq_mul_left hp.pos hI
        obtain ⟨j, hj, rfl⟩ := ih I' hI'_norm
        exact ⟨j + 1, Nat.succ_le_succ hj, by rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]⟩
      · rw [eq_of_isMaximal_dvd_prime hQmax hP₂_prime hP₂_ne hQ2] at hQdvd
        obtain ⟨I', rfl⟩ := hQdvd
        have hI'_norm : Ideal.absNorm I' = p ^ m := by
          rw [map_mul, hπ₂_norm, pow_succ'] at hI
          exact Nat.eq_of_mul_eq_mul_left hp.pos hI
        obtain ⟨j, hj, rfl⟩ := ih I' hI'_norm
        exact ⟨j, Nat.le_succ_of_le hj, by rw [Nat.succ_sub hj, pow_succ', mul_left_comm]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_fin]

/-- For every `n ≠ 0`, the number of integral ideals of `GaussianInt` of absolute norm `n` equals
`∑ d ∈ n.divisors, (ZMod.χ₄ d : ℂ)`. -/
theorem card_ideal_absNorm_eq {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {I : Ideal GaussianInt // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, (ZMod.χ₄ (d : ZMod 4) : ℂ) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let f : ArithmeticFunction ℂ := (cardIdeals : ArithmeticFunction ℂ)
  let g : ArithmeticFunction ℂ :=
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      toArithmeticFunction (fun k : ℕ ↦ χ k)
  have hf_mult : f.IsMultiplicative :=
    ArithmeticFunction.IsMultiplicative.natCast cardIdeals_isMultiplicative
  have hg_mult : g.IsMultiplicative :=
    (ArithmeticFunction.IsMultiplicative.natCast ArithmeticFunction.isMultiplicative_zeta).mul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)
  have hg_eval : ∀ m : ℕ, g m = ∑ d ∈ m.divisors, χ d := by
    intro m
    simp only [g, ArithmeticFunction.mul_apply]
    have h1 : ∑ x ∈ m.divisorsAntidiagonal,
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 *
          toArithmeticFunction (fun k : ℕ ↦ χ k) x.2 =
        ∑ x ∈ m.divisorsAntidiagonal, χ x.2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have ⟨hx1, hx2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
      simp [ArithmeticFunction.zeta_apply, toArithmeticFunction, hx1, hx2]
    rw [h1]
    exact Nat.sum_divisorsAntidiagonal' (f := fun _ d ↦ χ d)
  have hfg : f = g := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers f hf_mult g hg_mult]
    intro p k hp
    have hg_pk : g (p ^ k) = ∑ i ∈ Finset.range (k + 1), χ p ^ i := by
      rw [hg_eval, Nat.divisors_prime_pow hp, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [map_pow]
    have hp_mod : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact Or.inl rfl
      · right
        have hlt := Nat.mod_lt p (by decide : 0 < 4)
        have h2 : p % 2 = (p % 4) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 4)).symm
        omega
    rcases hp_mod with rfl | hp1 | hp3
    · have hχ2 : χ (2 : ℕ) = 0 := by simp [χ]
      rw [show f (2 ^ k) = 1 by simp [f, cardIdeals_two_pow], hg_pk, hχ2, Finset.sum_range_succ']
      simp
    · have hχ1 : χ p = 1 := by simp [χ, ZMod.χ₄_nat_one_mod_four hp1]
      simp [f, cardIdeals_prime_one_mod_four hp hp1, hg_pk, hχ1]
    · have hχ3 : χ p = -1 := by simp [χ, ZMod.χ₄_nat_three_mod_four hp3]
      rw [show f (p ^ k) = if _root_.Even k then 1 else 0 by
        simp only [f, ArithmeticFunction.natCoe_apply, cardIdeals_prime_three_mod_four hp hp3]
        split_ifs <;> simp, hg_pk, hχ3]
      clear hg_pk
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        by_cases hm : _root_.Even m
        · rcases hm with ⟨r, rfl⟩
          simp [← two_mul, pow_succ, pow_mul]
        · have hm1 : _root_.Even (m + 1) := by rw [Nat.even_add_one]; exact hm
          rcases Nat.not_even_iff_odd.mp hm with ⟨r, rfl⟩
          simp [hm, hm1, pow_succ, pow_mul]
  have hval := congrArg (fun h : ArithmeticFunction ℂ ↦ h n) hfg
  have hfn : f n = (Nat.card {I : Ideal GaussianInt // Ideal.absNorm I = n} : ℂ) := by
    rw [show f n = (cardIdeals n : ℂ) from rfl]
    simp [cardIdeals, hn]
  rw [hfn, hg_eval] at hval
  simpa [χ] using hval

end GaussianInt

namespace NumberField

/-! ### Factorization of `NumberField.dedekindZeta` for `ℚ(i)` -/

/-- For any number field `K` whose ring of integers is isomorphic to `GaussianInt`, the Dedekind
zeta function factors on `1 < re s` as `ζ_K(s) = ζ(s) L(s, χ₄)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_of_ringEquiv_gaussianInt
    {K : Type*} [Field K] [NumberField K] (e : 𝓞 K ≃+* GaussianInt)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s *
        DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hcard : ∀ {n : ℕ}, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
        ∑ d ∈ n.divisors, χ d := by
    intro n hn
    have hbij : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
        Nat.card {I : Ideal GaussianInt // Ideal.absNorm I = n} :=
      Nat.card_congr
        { toFun := fun I ↦ ⟨I.val.map e.toRingHom, by rw [absNorm_map_ringEquiv e, I.property]⟩
          invFun := fun I ↦
            ⟨I.val.map e.symm.toRingHom, by rw [absNorm_map_ringEquiv e.symm, I.property]⟩
          left_inv := fun I ↦ Subtype.ext <| by
            dsimp only
            rw [Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
              RingHom.ext fun x ↦ e.symm_apply_apply x, Ideal.map_id]
          right_inv := fun I ↦ Subtype.ext <| by
            dsimp only
            rw [Ideal.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
              RingHom.ext fun x ↦ e.apply_symm_apply x, Ideal.map_id] }
    rw [hbij, GaussianInt.card_ideal_absNorm_eq hn]
    rfl
  have hconv : ((1 : ℕ → ℂ) ⍟ (fun n : ℕ ↦ χ n)) = fun n : ℕ ↦ ∑ d ∈ n.divisors, χ d := by
    ext n
    rw [LSeries.convolution_def]
    simp only [Pi.one_apply, one_mul]
    exact Nat.sum_divisorsAntidiagonal' (f := fun _ d ↦ χ d)
  rw [dedekindZeta, LSeries_congr hcard s, ← hconv,
    LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs),
    LSeries_one_eq_riemannZeta hs, ← DirichletCharacter.LFunction_eq_LSeries χ hs]

namespace QuadraticField

/-- For any quadratic number field `K` of discriminant `-4` (i.e., `K ≃ₐ[ℚ] ℚ(i)`), the Dedekind
zeta function factors on `1 < re s` as `ζ_K(s) = ζ(s) L(s, χ₄)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_of_discr_eq_neg_four
    (K : Type*) [Field K] [CharZero K] [Algebra.IsQuadraticExtension ℚ K]
    (hK : discr K = -4) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s *
        DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s := by
  obtain ⟨e⟩ := nonempty_algEquiv_quadraticAlgebra_int K
  have hdiv : discr K / 4 = -1 := by rw [hK]; decide
  have hmod : discr K % 4 = 0 := by rw [hK]; decide
  let e' : 𝓞 K ≃+* GaussianInt :=
    (e.toRingEquiv.trans (hdiv ▸ hmod ▸ RingEquiv.refl _)).trans
      GaussianInt.ringEquivQuadraticAlgebra.symm
  exact dedekindZeta_eq_riemannZeta_mul_LFunction_of_ringEquiv_gaussianInt e' hs

end QuadraticField

end NumberField
