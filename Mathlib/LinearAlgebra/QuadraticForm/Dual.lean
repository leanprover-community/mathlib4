/-
Copyright (c) 2023 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Quadratic form structures related to `Module.Dual`

## Main definitions

* `LinearMap.dualProd R M`, the bilinear form on `(f, x) : Module.Dual R M × M` defined as
  `f x`.
* `QuadraticForm.dualProd R M`, the quadratic form on `(f, x) : Module.Dual R M × M` defined as
  `f x`.
* `QuadraticForm.toDualProd : (Q.prod <| -Q) →qᵢ QuadraticForm.dualProd R M` a form-preserving map
  from `(Q.prod <| -Q)` to `QuadraticForm.dualProd R M`.

## References

* {cite "hyman1973"}[H. Bass, _Unitary algebraic K-theory_]
* {cite "serre1965"}[J.-P. Serre, _Complex Semisimple Lie Algebras_]
-/

@[expose] public section

variable (R M N : Type*)

namespace LinearMap

section Semiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The symmetric bilinear form on `Module.Dual R M × M` defined as
`B (f, x) (g, y) = f y + g x`. -/
@[simps!]
def dualProd : LinearMap.BilinForm R (Module.Dual R M × M) :=
    (applyₗ.comp (snd R (Module.Dual R M) M)).compl₂ (fst R (Module.Dual R M) M) +
      ((applyₗ.comp (snd R (Module.Dual R M) M)).compl₂ (fst R (Module.Dual R M) M)).flip

theorem isSymm_dualProd : (dualProd R M).IsSymm := ⟨fun _x _y => add_comm _ _⟩

end Semiring

section Ring

variable [CommRing R] [AddCommGroup M] [Module R M]

set_option backward.isDefEq.respectTransparency false in
theorem separatingLeft_dualProd :
    (dualProd R M).SeparatingLeft ↔ Function.Injective (Module.Dual.eval R M) := by
  rw [separatingLeft_iff_ker_eq_bot, ker_eq_bot]
  let e := LinearEquiv.prodComm R _ _ ≪≫ₗ Module.dualProdDualEquivDual R (Module.Dual R M) M
  let h_d := e.symm.toLinearMap.comp (dualProd R M)
  refine (Function.Injective.of_comp_iff e.symm.injective
    (dualProd R M)).symm.trans ?_
  rw [← LinearEquiv.coe_toLinearMap, ← coe_comp]
  change Function.Injective h_d ↔ _
  have : h_d = prodMap id (Module.Dual.eval R M) := by
    refine ext fun x => Prod.ext ?_ ?_
    · ext
      dsimp [e, h_d, Module.Dual.eval, LinearEquiv.prodComm]
      simp
    · ext
      dsimp [e, h_d, Module.Dual.eval, LinearEquiv.prodComm]
      simp
  rw [this, coe_prodMap]
  refine Prod.map_injective.trans ?_
  exact and_iff_right Function.injective_id

end Ring

end LinearMap

open QuadraticMap

namespace QuadraticForm
section Semiring

variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- The quadratic form on `Module.Dual R M × M` defined as `Q (f, x) = f x`. -/
@[simps]
def dualProd : QuadraticForm R (Module.Dual R M × M) where
  toFun p := p.1 p.2
  toFun_smul a p := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  exists_companion' :=
    ⟨LinearMap.dualProd R M, fun p q => by
      rw [LinearMap.dualProd_apply_apply, Prod.fst_add, Prod.snd_add, add_apply, map_add, map_add,
        add_right_comm _ (q.1 q.2), add_comm (q.1 p.2) (p.1 q.2), ← add_assoc, ← add_assoc]⟩

@[simp]
theorem _root_.LinearMap.dualProd.toQuadraticForm :
    (LinearMap.dualProd R M).toQuadraticMap = 2 • dualProd R M :=
  ext fun _a => (two_nsmul _).symm

variable {R M N}

/-- Any module isomorphism induces a quadratic isomorphism between the corresponding `dual_prod.` -/
@[simps!]
def dualProdIsometry (f : M ≃ₗ[R] N) : (dualProd R M).IsometryEquiv (dualProd R N) where
  toLinearEquiv := f.dualMap.symm.prodCongr f
  map_app' x := congr(x.fst $(f.symm_apply_apply _))

/-- `QuadraticForm.dualProd` commutes (isometrically) with `QuadraticForm.prod`. -/
@[simps!]
def dualProdProdIsometry :
    (dualProd R (M × N)).IsometryEquiv ((dualProd R M).prod (dualProd R N)) where
  toLinearEquiv :=
    (Module.dualProdDualEquivDual R M N).symm.prodCongr (LinearEquiv.refl R (M × N)) ≪≫ₗ
      LinearEquiv.prodProdProdComm R _ _ M N
  map_app' m :=
    (m.fst.map_add _ _).symm.trans <| DFunLike.congr_arg m.fst <| Prod.ext (add_zero _) (zero_add _)

end Semiring

section Ring

variable [CommRing R] [AddCommGroup M] [Module R M]
variable {R M}

set_option backward.defeqAttrib.useBackward true in
/-- The isometry sending `(Q.prod <| -Q)` to `(QuadraticForm.dualProd R M)`.

This is `σ` from Proposition 4.8, page 84 of
{cite "hyman1973"}[_Hermitian K-Theory and Geometric Applications_]; though we swap the order of the
pairs.
-/
@[simps!]
def toDualProd (Q : QuadraticForm R M) [Invertible (2 : R)] :
    (Q.prod <| -Q) →qᵢ QuadraticForm.dualProd R M where
  toLinearMap := LinearMap.prod
    (Q.associated.comp (LinearMap.fst _ _ _) + Q.associated.comp (LinearMap.snd _ _ _))
    (LinearMap.fst _ _ _ - LinearMap.snd _ _ _)
  map_app' x := by
    simp only [QuadraticMap.associated, QuadraticMap.associatedHom, smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.prod_apply,
      Function.prod_apply, add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, sub_apply, dualProd_apply, polarBilin_apply_apply,
      QuadraticMap.prod_apply, neg_apply, polar_sub_right, polar_self, nsmul_eq_mul, Nat.cast_ofNat,
      polar_comm _ x.1 x.2, smul_sub, Module.End.smul_def, sub_add_sub_cancel,
      ← sub_eq_add_neg (Q x.1) (Q x.2)]
    rw [← map_sub (⅟2 : Module.End R R), ← mul_sub, ← Module.End.smul_def]
    simp only [Module.End.smul_def, half_moduleEnd_apply_eq_half_smul, smul_eq_mul,
      invOf_mul_cancel_left']

/-- When `2` is invertible in `R` and `Q.associated : M →ₗ[R] Module.Dual R M` is bijective,
`QuadraticForm.toDualProd Q` promotes to an `IsometryEquiv` between `Q.prod (-Q)` and
`QuadraticForm.dualProd R M` (Bass, *Hermitian K-Theory*, Prop. 4.8). -/
noncomputable def toDualProdIsometryEquiv (Q : QuadraticForm R M) [Invertible (2 : R)]
    (hQ : Function.Bijective (Q.associated : M →ₗ[R] Module.Dual R M)) :
    (Q.prod <| -Q).IsometryEquiv (QuadraticForm.dualProd R M) := by
  let e : M ≃ₗ[R] Module.Dual R M := LinearEquiv.ofBijective Q.associated hQ
  refine
    { toLinearEquiv :=
        { toLinearMap := (Q.toDualProd).toLinearMap
          invFun := fun p =>
            ((⅟(2 : R)) • (e.symm p.1 + p.2), (⅟(2 : R)) • (e.symm p.1 - p.2))
          left_inv := fun ⟨x, y⟩ => by
            have hadd : e (x + y) = Q.associated x + Q.associated y := by
              change Q.associated (x + y) = Q.associated x + Q.associated y
              exact map_add _ x y
            have he : e.symm (Q.associated x + Q.associated y) = x + y := by
              rw [← hadd, e.symm_apply_apply]
            apply Prod.ext
            · change (⅟(2 : R)) • (e.symm (Q.associated x + Q.associated y) + (x - y)) = x
              rw [he, show (x + y) + (x - y) = (2 : R) • x by
                rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]
            · change (⅟(2 : R)) • (e.symm (Q.associated x + Q.associated y) - (x - y)) = y
              rw [he, show (x + y) - (x - y) = (2 : R) • y by
                rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]
          right_inv := fun ⟨f, d⟩ => by
            apply Prod.ext
            · change Q.associated ((⅟(2 : R)) • (e.symm f + d)) +
                  Q.associated ((⅟(2 : R)) • (e.symm f - d)) = f
              rw [← map_add, ← smul_add,
                show (e.symm f + d) + (e.symm f - d) = (2 : R) • e.symm f by
                  rw [two_smul]; abel,
                smul_smul, invOf_mul_self, one_smul]
              exact e.apply_symm_apply f
            · change (⅟(2 : R)) • (e.symm f + d) - (⅟(2 : R)) • (e.symm f - d) = d
              rw [← smul_sub,
                show (e.symm f + d) - (e.symm f - d) = (2 : R) • d by
                  rw [two_smul]; abel,
                smul_smul, invOf_mul_self, one_smul] }
      map_app' := (Q.toDualProd).map_app' }

@[simp]
theorem toDualProdIsometryEquiv_toIsometry (Q : QuadraticForm R M) [Invertible (2 : R)]
    (hQ : Function.Bijective (Q.associated : M →ₗ[R] Module.Dual R M)) :
    (toDualProdIsometryEquiv Q hQ).toIsometry = Q.toDualProd :=
  rfl

end Ring

end QuadraticForm

/-- Vectors which subtend obtuse angles with each other and all lie in the same half-space are
linearly independent.

This is {cite "serre1965"}[Serre 1987], Ch. V, §9, Lemma 4. -/
lemma LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero {ι R M : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (hB : B.toQuadraticMap.PosDef)
    (f : Module.Dual R M) (v : ι → M)
    (hp : ∀ i, 0 < f (v i))
    (hn : Pairwise fun i j ↦ B (v i) (v j) ≤ 0) :
    LinearIndependent R v := by
  refine linearIndependent_iff'.mpr fun s c hc ↦ ?_
  set x := ∑ i ∈ s with 0 < c i, c i • v i with hx
  set y := ∑ i ∈ s with 0 < -c i, (-c i) • v i with hy
  replace hc : x = y := by
    classical
    simp_rw [hx, hy, neg_smul, Finset.sum_neg_distrib, ← add_eq_zero_iff_eq_neg]
    rw [← hc, ← Finset.sum_union, Finset.sum_subset]
    · grind only [= Finset.subset_iff, = Finset.mem_union, = Finset.mem_filter]
    · simp +contextual [eq_comm (a := (0 : R))]
    · grind only [Finset.disjoint_filter]
  have hx₀ : x = 0 := by
    suffices B x y ≤ 0 by simpa [hc, ← hB.le_zero_iff, B.toQuadraticMap_apply]
    suffices 0 ≤ ∑ x ∈ s with c x < 0, ∑ i ∈ s with 0 < c i, c x * (c i * (B (v i)) (v x)) by
      simpa [hx, hy, map_neg, Finset.mul_sum]
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    grind [Pairwise, mul_nonneg_iff, mul_nonpos_iff]
  have H (c : ι → R) (h : ∑ i ∈ s with 0 < c i, c i • v i = 0) (i : ι) (hi : i ∈ s) : c i ≤ 0 := by
    have : ∑ i ∈ s with 0 < c i, c i * f (v i) = 0 := by simpa using (congr(f $h))
    rw [Finset.sum_eq_zero_iff_of_nonneg (by grind [mul_nonneg])] at this
    by_contra! hi'
    have : 0 < c i * f (v i) := mul_pos hi' (hp i)
    grind
  replace hx (i : ι) (hi : i ∈ s) : c i ≤ 0 := H _ (by grind) i hi
  replace hy (i : ι) (hi : i ∈ s) : -c i ≤ 0 := H (-c ·) (by grind) i hi
  grind
