/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Multidimensional formal group laws

A formal group law over `R` has an arbitrary coordinate index `σ`, which may be infinite.
Variables are indexed by `Fin 2 × σ`: `(0, i)` denotes `Xᵢ` and `(1, i)` denotes `Yᵢ`.
The linear part is `X + Y`, and the law is associative. In addition, each monomial
occurs in only finitely many coordinate series (`finite_ne_zero`).

## Main declarations

* `MvFormalGroup σ R`: a formal group law over `R` with coordinate index `σ`.
* `MvFormalGroup.IsComm`: the commutativity condition `F(X, Y) = F(Y, X)`.
* `MvFormalGroup.assoc_subst`: associativity after substituting three admissible families.
* `MvFormalGroup.leftX_eq_X`, `MvFormalGroup.rightX_eq_X`: `F(X, 0) = X` and `F(0, X) = X`.
* `MvFormalGroup.add_zero`, `MvFormalGroup.zero_add`: `F(x, 0) = x` and `F(0, x) = x` for any
  admissible substitution `x`.

## References

* {cite "hazewinkel1978"}[M. Hazewinkel, _Formal Groups and Applications_]
-/

@[expose] public section

noncomputable section

open MvPowerSeries Finsupp Function

/-- A formal group law over a commutative ring `R` with (possibly infinite) coordinate
index `σ`. -/
@[ext]
structure MvFormalGroup (σ : Type*) (R : Type*) [CommRing R] [DecidableEq σ] where
  /-- The coordinate power series `F(i)(X, Y)`. -/
  toPowerSeries : σ → MvPowerSeries (Fin 2 × σ) R
  /-- Every coordinate has zero constant term. -/
  constantCoeff_eq_zero i : constantCoeff (toPowerSeries i) = 0
  /-- The coefficient of `Xⱼ` in `F(i)` is the Kronecker delta. -/
  coeff_single_zero i j : coeff (single (0, j) 1) (toPowerSeries i) = (1 : Matrix σ σ R) j i
  /-- The coefficient of `Yⱼ` in `F(i)` is the Kronecker delta. -/
  coeff_single_one i j : coeff (single (1, j) 1) (toPowerSeries i) = (1 : Matrix σ σ R) j i
  /-- Every monomial `XᵐYⁿ` occurs in only finitely many `F(i)`. -/
  finite_ne_zero d : {i | coeff d (toPowerSeries i) ≠ 0}.Finite
  /-- Associativity condition: `F(F(X, Y), Z) = F(X, F(Y, Z))`, coordinate by coordinate. -/
  assoc i :
    let V : Fin 3 → σ → MvPowerSeries (Fin 3 × σ) R := curry X
    (toPowerSeries i).subst (uncurry
      ![fun j ↦ (toPowerSeries j).subst (uncurry ![V 0, V 1]), V 2]) =
    (toPowerSeries i).subst (uncurry
      ![V 0, fun j ↦ (toPowerSeries j).subst (uncurry ![V 1, V 2])])

namespace MvFormalGroup

variable {R : Type*} [CommRing R] {σ τ : Type*} [DecidableEq σ]

/-- Commutativity condition: `F(X, Y) = F(Y, X)`. -/
class IsComm (F : MvFormalGroup σ R) : Prop where
  comm i : F.toPowerSeries i = (F.toPowerSeries i).subst (uncurry ![curry X 1, curry X 0])

section Basic

variable (F : MvFormalGroup σ R) {S : Type*} [CommRing S] [Algebra R S]
  {x y z : σ → MvPowerSeries τ S}

attribute [simp] constantCoeff_eq_zero coeff_single_zero coeff_single_one

@[simp]
lemma coeff_single_zero_eq_ite {i j : σ} :
    (F.toPowerSeries i).coeff (single (0, j) 1) = if j = i then 1 else 0 := by
  rw [coeff_single_zero, Matrix.one_apply]

@[simp]
lemma coeff_single_one_eq_ite {i j : σ} :
    (F.toPowerSeries i).coeff (single (1, j) 1) = if j = i then 1 else 0 := by
  rw [coeff_single_one, Matrix.one_apply]

theorem coeff_eq_of_degree_lt_two (i : σ) {d : Fin 2 × σ →₀ ℕ} (hd : d.degree < 2) :
    coeff d (F.toPowerSeries i) = coeff d (X (0, i) + X (1, i)) := by
  obtain h0 | h1 : d.degree = 0 ∨ d.degree = 1 := by lia
  · have : d = 0 := d.degree_eq_zero_iff.mp h0
    simp [this, F.constantCoeff_eq_zero]
  · obtain ⟨⟨b, j⟩, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp h1
    fin_cases b <;> simp [F.coeff_single_zero, F.coeff_single_one, coeff_X,
      Finsupp.single_left_inj, eq_comm, Matrix.one_apply]

theorem truncTotal_two [Finite σ] (i : σ) :
    (F.toPowerSeries i).truncTotal 2 = MvPolynomial.X (0, i) + MvPolynomial.X (1, i) := by
  ext d
  rw [coeff_truncTotal_eq_ite, ← MvPolynomial.coeff_coe]
  split_ifs with hd
  · simpa using F.coeff_eq_of_degree_lt_two i hd
  · have (s : Fin 2 × σ) : d ≠ single s 1 := by intro rfl; simp at hd
    simp [coeff_X, this]

theorem hasSubst : HasSubst F.toPowerSeries where
  const_coeff i := by simp [F.constantCoeff_eq_zero]
  coeff_zero := F.finite_ne_zero

theorem hasSubst_subst_pair (hx : HasSubst x) (hy : HasSubst y) :
    HasSubst fun j ↦ (F.toPowerSeries j).subst (uncurry ![x, y]) := by
  simpa using F.hasSubst.comp (hx.pair hy)

theorem assoc_subst (hx : HasSubst x) (hy : HasSubst y) (hz : HasSubst z) (i : σ) :
    (F.toPowerSeries i).subst (uncurry ![fun j ↦ (F.toPowerSeries j).subst (uncurry ![x, y]), z]) =
      (F.toPowerSeries i).subst
        (uncurry ![x, fun j ↦ (F.toPowerSeries j).subst (uncurry ![y, z])]) := by
  have ha : HasSubst (uncurry ![x, y, z]) := .uncurry fun b ↦ by fin_cases b <;> assumption
  have hF (b c : Fin 3) :
      HasSubst fun j ↦ (F.toPowerSeries j).subst (uncurry ![curry (X (R := R)) b, curry X c]) := by
    simpa using F.hasSubst.comp (.uncurry fun d ↦ by fin_cases d <;> exact HasSubst.X.curry _)
  simpa [subst_pair_subst, HasSubst.X.curry, hF, ha, subst_X] using
    congr((subst (uncurry ![x, y, z])) $(F.assoc i))

omit [DecidableEq σ] in
private theorem subst_X_add_X (hx : HasSubst x) (hy : HasSubst y) (i : σ) :
    (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × σ) R).subst (uncurry ![x, y]) = x i + y i := by
  simp [subst_add (hx.pair hy), subst_X (hx.pair hy)]

private theorem two_le_order_subst_sub
    (hx : HasSubst x) (hy : HasSubst y) (hx0 : ∀ i, constantCoeff (x i) = 0)
    (hy0 : ∀ i, constantCoeff (y i) = 0) (i : σ) :
    2 ≤ ((F.toPowerSeries i).subst (uncurry ![x, y]) - (x i + y i)).order := by
  have hp0 : ∀ s, constantCoeff (uncurry ![x, y] s) = 0 := by
    simp [Prod.forall, Fin.forall_fin_two, hx0, hy0]
  rw [← subst_X_add_X (R := R) hx hy, ← subst_sub (hx.pair hy), ← one_mul 2]
  refine .trans (mul_le_mul ?_ ?_ zero_le zero_le) (le_order_subst (hx.pair hy) _)
  · simp [one_le_order_iff_constCoeff_eq_zero, hx0, hy0]
  · refine le_order fun d hd => ?_
    rw [map_sub, coeff_eq_of_degree_lt_two _ _ (mod_cast hd), ← map_sub]
    simp

/-- The family of series `F(X, 0)`. -/
abbrev leftX : σ → MvPowerSeries σ R := fun i ↦ (F.toPowerSeries i).subst (uncurry ![X, 0])

/-- The family of series `F(0, X)`. -/
abbrev rightX : σ → MvPowerSeries σ R := fun i ↦ (F.toPowerSeries i).subst (uncurry ![0, X])

@[simp]
theorem constantCoeff_leftX (i : σ) : constantCoeff (F.leftX i) = 0 :=
  constantCoeff_subst_eq_zero (.uncurry <| Fin.forall_fin_two.mpr ⟨.X, .zero⟩)
    (by simp) (F.constantCoeff_eq_zero i)

@[simp]
theorem constantCoeff_rightX (i : σ) : constantCoeff (F.rightX i) = 0 :=
  constantCoeff_subst_eq_zero (.uncurry <| Fin.forall_fin_two.mpr ⟨.zero, .X⟩)
    (by simp) (F.constantCoeff_eq_zero i)

theorem leftX_subst_leftX (i : σ) : (F.leftX i).subst F.leftX = F.leftX i := by
  have hs : HasSubst F.leftX := F.hasSubst_subst_pair .X .zero
  have h0 : (fun k ↦ ((0 : σ → MvPowerSeries σ R) k).subst F.leftX) = 0 :=
    funext fun _ ↦ by rw [Pi.zero_apply, ← substAlgHom_apply hs, map_zero]
  have : (fun k ↦ (F.toPowerSeries k).subst (uncurry ![(0 : σ → MvPowerSeries σ R), 0])) = 0 := by
    have : uncurry ![(0 : σ → MvPowerSeries σ R), 0] = 0 :=
      funext fun ⟨b, _⟩ ↦ by fin_cases b <;> rfl
    funext k
    rw [this, subst_zero_of_constantCoeff_zero (F.constantCoeff_eq_zero k), Pi.zero_apply]
  rw [subst_pair_subst _ (y := 0) .X .zero hs, funext (subst_X hs), h0,
    F.assoc_subst (y := 0) (z := 0) .X .zero .zero i, this]

theorem rightX_subst_rightX (i : σ) : (F.rightX i).subst F.rightX = F.rightX i := by
  have hs : HasSubst F.rightX := F.hasSubst_subst_pair .zero .X
  have h0 : (fun k ↦ ((0 : σ → MvPowerSeries σ R) k).subst F.rightX) = 0 :=
    funext fun _ ↦ by rw [Pi.zero_apply, ← substAlgHom_apply hs, map_zero]
  have : (fun k ↦ (F.toPowerSeries k).subst (uncurry ![(0 : σ → MvPowerSeries σ R), 0])) = 0 := by
    have : uncurry ![(0 : σ → MvPowerSeries σ R), 0] = 0 :=
      funext fun ⟨b, _⟩ ↦ by fin_cases b <;> rfl
    funext k
    rw [this, subst_zero_of_constantCoeff_zero (F.constantCoeff_eq_zero k), Pi.zero_apply]
  rw [subst_pair_subst _ (x := 0) .zero .X hs, funext (subst_X hs), h0,
    ← F.assoc_subst (x := 0) (y := 0) .zero .zero .X i, this]

omit [DecidableEq σ] in
private theorem eq_X_of_idempotent (g : σ → MvPowerSeries σ R) (hg : HasSubst g)
    (hg0 : ∀ i, constantCoeff (g i) = 0) (hlin : ∀ i, 2 ≤ (g i - X i).order)
    (hgg : ∀ i, (g i).subst g = g i) : g = X := by
  have hprod (c : σ → MvPowerSeries σ R) (d : σ →₀ ℕ) :
      d.prod (fun s k ↦ c s ^ k) = ∏ x ∈ d.support.sigma fun s ↦ Finset.range (d s), c x.1 := by
    simp [Finsupp.prod, Finset.prod_sigma]
  suffices ∀ (n : ℕ) i, (n : ℕ∞) ≤ (g i - X i).order from
    funext fun i ↦ sub_eq_zero.mp (order_eq_top_iff.mp (ENat.eq_top_iff_forall_ge.mpr (this · i)))
  intro n i
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hsub : g i - X i = -((g i - X i).subst g - (g i - X i).subst X) := by
      rw [subst_sub hg, hgg, subst_X hg, sub_self, subst_self, id_eq, zero_sub, neg_neg]
    rw [hsub, order_neg]
    refine nat_le_order fun e he ↦ ?_
    rw [map_sub, sub_eq_zero, coeff_subst hg, coeff_subst HasSubst.X]
    refine finsum_congr fun d ↦ ?_
    obtain hd | hd : d.degree < 2 ∨ 2 ≤ d.degree := by lia
    · simp [coeff_of_lt_order (.trans_le (mod_cast hd) (hlin i))]
    congr 1
    have hd : 2 ≤ (d.support.sigma fun s ↦ Finset.range (d s)).card := by
      simpa [Finset.card_sigma, Finsupp.degree_apply] using hd
    rw [hprod, hprod]
    refine coeff_eq_of_lt_order_sub (lt_of_lt_of_le ?_ (add_nsmul_le_order_prod_sub_prod
      (fun x _ ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hg0 x.1))
      (fun x _ ↦ one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X x.1)) fun x _ ↦ ih x.1))
    rw [nsmul_one]
    norm_cast
    lia

@[simp]
theorem leftX_eq_X : F.leftX = X := by
  refine eq_X_of_idempotent F.leftX (F.hasSubst_subst_pair .X .zero)
    F.constantCoeff_leftX (fun j ↦ ?_) F.leftX_subst_leftX
  have h := F.two_le_order_subst_sub (x := X) (y := 0) (S := R) .X .zero constantCoeff_X
    (by simp) j
  rwa [Pi.zero_apply, add_zero] at h

@[simp]
theorem rightX_eq_X : F.rightX = X := by
  refine eq_X_of_idempotent F.rightX (F.hasSubst_subst_pair .zero .X)
    F.constantCoeff_rightX (fun j ↦ ?_) F.rightX_subst_rightX
  have h := F.two_le_order_subst_sub (x := 0) (y := X) (S := R) .zero .X
    (by simp) constantCoeff_X j
  rwa [Pi.zero_apply, zero_add] at h

@[simp]
protected theorem add_zero (hx : HasSubst x) (i : σ) :
    (F.toPowerSeries i).subst (uncurry ![x, 0]) = x i := by
  have h0 : (fun k ↦ ((0 : σ → MvPowerSeries σ R) k).subst x) = 0 :=
    funext fun _ ↦ by rw [Pi.zero_apply, ← substAlgHom_apply hx, map_zero, Pi.zero_apply]
  rw [← subst_X (R := R) hx i, ← congrFun F.leftX_eq_X i,
    subst_pair_subst _ (x := X) (y := 0) .X .zero hx, funext (subst_X hx), h0]

@[simp]
protected theorem zero_add (hx : HasSubst x) (i : σ) :
    (F.toPowerSeries i).subst (uncurry ![0, x]) = x i := by
  have h0 : (fun k ↦ ((0 : σ → MvPowerSeries σ R) k).subst x) = 0 :=
    funext fun _ ↦ by rw [Pi.zero_apply, ← substAlgHom_apply hx, map_zero, Pi.zero_apply]
  rw [← subst_X (R := R) hx i, ← congrFun F.rightX_eq_X i,
    subst_pair_subst _ (x := 0) (y := X) .zero .X hx, funext (subst_X hx), h0]

end Basic

/-- The additive formal group law `F(i)(X, Y) = Xᵢ + Yᵢ`. -/
def additive (σ : Type*) (R : Type*) [CommRing R] [DecidableEq σ] : MvFormalGroup σ R where
  toPowerSeries i := X (0, i) + X (1, i)
  constantCoeff_eq_zero _ := by simp
  coeff_single_zero i j := by simp [coeff_index_single_X, Matrix.one_apply]
  coeff_single_one i j := by simp [coeff_index_single_X, Matrix.one_apply]
  finite_ne_zero := ((HasSubst.X.curry 0).add (HasSubst.X.curry 1)).coeff_zero
  assoc i := by
    have hv (b : Fin 3) := HasSubst.X.curry (R := R) (σ := σ) b
    simp only [subst_X_add_X (hv _) (hv _)]
    rw [subst_X_add_X _ (hv 2), subst_X_add_X (hv 0), add_assoc]
    · exact (hv 1).add (hv 2)
    · exact (hv 0).add (hv 1)

instance : (additive σ R).IsComm where
  comm i := by
    change X (0, i) + X (1, i) = (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × σ) R).subst _
    rw [subst_X_add_X (HasSubst.X.curry 1) (HasSubst.X.curry 0)]
    simp [add_comm]

end MvFormalGroup
