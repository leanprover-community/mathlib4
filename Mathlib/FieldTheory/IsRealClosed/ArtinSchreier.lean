/-
Copyright (c) 2026 Kiran S. Kedlaya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kiran S. Kedlaya
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic

import Mathlib.FieldTheory.ArtinSchreierExtension
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!

# Artin-Schreier theorem

This file proves the Artin-Schreier theorem `isAlgClosed_or_isRealClosed`:
a field admitting a finite extension which is algebraically closed is either algebraically
closed or real closed.

-/

section Lemmas

open IntermediateField Module Nat Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Hac : IsAlgClosed K]

lemma IntermediateField.top_algClosed {E : IntermediateField F K} (h : E = ⊤) : IsAlgClosed E :=
  have := Hac.of_ringEquiv _ _ ((topEquiv (F := F)).toRingEquiv).symm
  IsAlgClosed.of_ringEquiv _ _ ((equivOfEq h).toRingEquiv).symm

lemma IntermediateField.bot_algClosed (h : (⊥ : IntermediateField F K) = ⊤) : IsAlgClosed F := by
  refine { splits := fun p ↦ ?_ }
  let f := ((botEquiv _ _).symm.trans (equivOfEq h)).trans topEquiv
  let r := (p.map f.toRingEquiv.toRingHom).map f.toRingEquiv.symm.toRingHom
  have hr : r.Splits := Splits.map (IsAlgClosed.splits _) _
  simpa [show r = p by aesop] using hr

-- All of these lemmas are easy corollaries of the main theorem.

/- If a field admits an algebraically closed extension of degree dividing a prime `p`, any
   polynomial either has a root or has all irreducible divisors of degree `p`. -/
lemma exists_root_or_all_irreducible_divisors {p : ℕ} (f : F[X]) (hr : finrank F K ∣ p)
    (hp : p.Prime) :
    (∃ x, f.IsRoot x) ∨ (∀ d, Irreducible d → d ∣ f → d.natDegree = p) := by
  rw [or_iff_not_imp_right]
  push Not
  rintro ⟨d, h1, h2, h3⟩
  have h := h1.natDegree_dvd_finrank (Hac.splits _)
  have h := ((dvd_prime hp).mp (h.trans hr)).resolve_right h3
  obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one h
  exact ⟨x, hx.dvd h2⟩

lemma exists_root_or_all_irreducible_divisors' {p : ℕ} (f : F[X]) (hr : finrank F K ∣ p)
    (hp : p.Prime) : (∃ x, f.IsRoot x) ∨ p ∣ f.natDegree :=
  (exists_root_or_all_irreducible_divisors f hr hp).imp_right (fun h ↦
    dvd_natDegree_of_monic_of_irreducible f p (fun d _ h1 h2 ↦ (h d h1 h2).symm.dvd))

/- A field admitting a finite extension which is algebraically closed is perfect. -/
lemma perfect_of_finite_dimensional_algebraic_closure [hf : FiniteDimensional F K] :
    PerfectField F := by
  open CharP FaithfulSMul IsPurelyInseparable PerfectRing in
  let E := separableClosure F K
  let p := ringExpChar E
  have : PerfectField E := by
    let n := exponent E K
    rcases expChar_is_prime_or_one E p with h | h
    · have : PerfectRing E p := by
        refine ofSurjective E p (fun b ↦ ?_)
        obtain ⟨x, hx⟩ := Hac.exists_pow_nat_eq (algebraMap E K b) (expChar_pow_pos E p (n + 1))
        rw [pow_succ', ←pow_mul_pow_sub p (elemExponent_le_exponent E x)] at hx
        use elemReduct E x ^ p ^ (n - elemExponent E x)
        apply (algebraMap_injective E K).eq_iff.mp
        rw [←hx, frobenius_def, ←pow_mul, map_pow, algebraMap_elemReduct_eq' E p]
        ring
      exact toPerfectField E p
    · have := ringExpChar.of_eq h
      have := charZero_of_expChar_one' E
      exact PerfectField.ofCharZero
  exact perfectField_of_isSeparable_of_perfectField_top F E

/- If a field admits an extension of prime degree `p` which is algebraically closed, then
   its characteristic cannot equal `p`. -/
lemma not_charP_of_finrank {p : ℕ} (hp : p.Prime) (hr : finrank F K = p) : ¬CharP F p := by
  have hf := FiniteDimensional.of_finrank_pos (hr ▸ hp.pos)
  have := perfect_of_finite_dimensional_algebraic_closure (hf := hf)
  have : IsAlgClosure F K := ⟨Hac, inferInstance⟩
  have h : IsGalois F K := inferInstance
  by_contra
  have := Fact.mk hp
  obtain ⟨a, x, ha1, ha2⟩ := (isCyclic_charP_tfae.out 1 4 rfl).mp ⟨hr, h⟩
  have Hac' := IntermediateField.top_algClosed ha2
  absurd (degree_eq_iff_natDegree_eq_of_pos one_pos).mp
    (Hac'.degree_eq_one_of_irreducible _ (irreducible_artinSchreierPoly_tower ha1 (p := p)))
  simpa [natDegree_artinSchreier p] using hp.ne_one

/- If `a` and `b` belong to a field which admits an algebraically closed quadratic extension,
   then one of `a^2 + b` or `-b` is a square. -/
lemma isSquare_mul_add_or_isSquare_neg (h : finrank F K ∣ 2) (a b : F) :
    IsSquare (a * a + b) ∨ IsSquare (-b) := by
  let g := monomial 4 1 + monomial 2 (-2 * a) + monomial 0 (a ^ 2 + b)
  have h1 : g.IsMonicOfDegree 4 := by
    subst g
    exact ⟨by compute_degree!, by monicity⟩
  rcases exists_root_or_all_irreducible_divisors g h prime_two with ⟨x, hx⟩ | h
  · right
    simp only [IsRoot.def, g, eval_add, eval_monomial] at hx
    exact ⟨x^2 - a, by grind only⟩
  · obtain ⟨f, h3, h4, ⟨e, he⟩⟩ := exists_monic_irreducible_factor g
      (not_isUnit_of_natDegree_pos g (by simp [h1.natDegree_eq]))
    subst g
    have hf : f.IsMonicOfDegree 2 := ⟨h f h4 ⟨e, he⟩, h3⟩
    let f₀ := f.coeff 0; let f₁ := f.coeff 1; let e₀ := e.coeff 0; let e₁ := e.coeff 1
    have : f₀ * e₀ = a ^ 2 + b ∧ f₀ * e₁ + f₁ * e₀ = 0 ∧
        f₀ + f₁ * e₁ + e₀ = -2 * a ∧ f₁ + e₁ = 0 := by
      have h2 : ∀ {t : F[X]}, t.IsMonicOfDegree 2 → t.coeff 2 = 1 ∧ t.coeff 3 = 0 := by
        intro _ ⟨h1, h2⟩
        exact h1 ▸ ⟨h2, coeff_eq_zero_of_natDegree_lt (by grind)⟩
      have hm := fun n ↦ (coeff_mul f e n).symm
      simp only [←he, coeff_add, coeff_monomial] at hm
      open And in have hm' := intro (hm 0) (intro (hm 1) (intro (hm 2) (hm 3)))
      simp [Finset.antidiagonal, h2 hf, h2 (hf.of_mul_left (by rw [←he]; exact h1))] at hm'
      ring_nf at hm' ⊢
      exact hm'
    by_cases f₁ = 0
    · exact Or.inr ⟨f₀ + a, by grind only⟩
    · exact Or.inl ⟨f₀, by grind only⟩

/- A field containing a square root of `-1` and admitting a finite extension which is algebraically
   closed is itself algebraically closed. -/
lemma isAlgClosed_of_isSquare_neg_one [hf : FiniteDimensional F K] (hm : IsSquare (-1 : F)) :
    IsAlgClosed F := by
  open IsGalois Subgroup in
  apply bot_algClosed (F := F) (K := K)
  rw [bot_eq_top_iff_finrank_eq_one]
  by_contra h
  obtain ⟨p, hp, hd⟩ := exists_prime_and_dvd h
  have := Fact.mk hp
  have := perfect_of_finite_dimensional_algebraic_closure (hf := hf)
  have : IsAlgClosure F K := ⟨Hac, inferInstance⟩
  have ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (hd.trans (card_aut_eq_finrank _ _).symm.dvd)
  have hr := (finrank_fixedField_eq_card (zpowers g)).trans (card_zpowers g ▸ hg)
  have hG := isCyclic_of_prime_card (hr ▸ card_aut_eq_finrank _ K)
  have h := ((isCyclic_tfae (fixedField (zpowers g)) K ?_).out 1 2).mp
  · rw [hr] at h
    have ⟨a, h2, _⟩ := h ⟨inferInstance, hG⟩
    have h3 := (irreducible_X_pow_sub_C_iff_of_prime hp).mp h2
    by_cases h1 : p = 2
    · subst h1
      absurd (isSquare_iff_exists_sq a).mp.mt (by aesop)
      refine (isSquare_mul_add_or_isSquare_neg hr.dvd 0 a).elim (by simp) (fun h ↦ ?_)
      have := (hm.map (algebraMap F _)).mul h
      aesop
    · have h := ((irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two hp h1 (n := 2)
          (by simp)).mpr h3).natDegree_dvd_finrank (Hac.splits _)
      simp [hr, not_pos_pow_dvd hp.one_lt] at h
  rw [hr]
  rcases exists_root_or_all_irreducible_divisors' _ hr.dvd hp with ⟨z, hz⟩ | hz
  · have := neZero_iff.mpr ((CharP.charP_iff_prime_eq_zero hp).mpr.mt (not_charP_of_finrank hp hr))
    exact ⟨z, (mem_primitiveRoots hp.pos).mpr (isRoot_cyclotomic_iff.mp hz)⟩
  · absurd hz
    simp [natDegree_cyclotomic, totient_prime hp, hp.one_lt]

/- A field in which `-1` is not a square, but adjoining its square root gives an algebraic
   closure, is real closed. -/
omit Hac in
lemma isRealClosed_of_isAlgClosed_adjoin (h1 : ¬IsSquare (-1 : F)) (h2 : ∃ i : K, i ^ 2 = -1 ∧
    IsAlgClosed F⟮i⟯) : IsRealClosed F := by
  open adjoin IsIntegral minpoly in
  obtain ⟨i, h2a, _⟩ := h2
  have h := natDegree_le_of_dvd (dvd F i (by aesop)) (X_pow_add_C_ne_zero two_pos (1 : F))
  rw [natDegree_X_pow_add_C] at h
  have hi : IsIntegral F i := by
    apply of_pow two_pos
    simpa [h2a] using isIntegral_one.neg
  have hr : finrank F F⟮i⟯ ∣ 2 := (dvd_prime prime_two).mpr (by grind [finrank hi, natDegree_pos])
  have hssq : ∀ x : F, IsSumSq x → IsSquare x := by
    apply IsSumSq.rec'
    · simp
    · rintro a b ⟨y, rfl⟩ - h
      by_cases h0 : b = 0
      · simp_all
      · contrapose h1
        simpa [←neg_div_self h0] using ((isSquare_mul_add_or_isSquare_neg
          hr y b).resolve_left h1).div h
  have := isSemireal_iff_not_isSumSq_neg_one.mpr ((hssq _).mt h1)
  exact ⟨by simpa using isSquare_mul_add_or_isSquare_neg hr 0, fun {f} _ ↦
    (exists_root_or_all_irreducible_divisors' f hr prime_two).resolve_right (by grind)⟩

end Lemmas

/- The Artin-Schreier theorem: a field admitting a finite extension which is algebraically closed
   is either algebraically closed or real closed. -/
public theorem isAlgClosed_or_isRealClosed (F K : Type*) [Field F] [Field K] [Algebra F K]
    [IsAlgClosed K] [FiniteDimensional F K] : IsAlgClosed F ∨ IsRealClosed F := by
  by_cases hF : IsSquare (-1 : F)
  · exact Or.inl (isAlgClosed_of_isSquare_neg_one hF (K := K))
  · have ⟨i, hi⟩ := ‹IsAlgClosed K›.exists_pow_nat_eq (-1) two_pos
    refine Or.inr (isRealClosed_of_isAlgClosed_adjoin hF ⟨i, ⟨hi,
        isAlgClosed_of_isSquare_neg_one ?_ (K := K)⟩⟩)
    symm at hi
    exact (isSquare_iff_exists_sq _).mpr (by aesop)
