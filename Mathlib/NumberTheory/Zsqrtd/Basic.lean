/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.EuclideanDomain.Int

/-! # `ℤ[√d]`

The ring of integers adjoined with a square root of `d : ℤ`.

We show that it is a linearly ordered commutative ring, as well as an integral domain.
The order instances are scoped in `Zsqrtd.LinearOrder`, because they
assume the embedding where `√d` is nonnegative, which may not be always desired.

We provide the universal property, that ring homomorphisms `ℤ√d →+* R` correspond
to choices of square roots of `d` in `R`.

TODO: the definition has been recently migrated to `QuadraticAlgebra`. Some theorems stated for
`ℤ√d` can be generalized to `QuadraticAlgebra`. Generalize them as much as possible.
-/

@[expose] public section

open QuadraticAlgebra

/-- The ring of integers adjoined with a square root of `d`.
  These have the form `a + b √d` where `a b : ℤ`. The components
  are called `re` and `im` by analogy to the negative `d` case. -/
abbrev Zsqrtd (d : ℤ) := QuadraticAlgebra ℤ d 0

@[inherit_doc] prefix:100 "ℤ√" => Zsqrtd

namespace Zsqrtd

section

variable {d : ℤ}

@[deprecated (since := "2026-12-10")]
alias ext := QuadraticAlgebra.ext

@[deprecated (since := "2026-12-10")]
alias ext_iff := QuadraticAlgebra.ext_iff

/-- Convert an integer to a `ℤ√d` -/
@[deprecated algebraMap +typeChanged (since := "2026-12-10")]
def ofInt (n : ℤ) : ℤ√d := algebraMap ℤ _ n

@[deprecated QuadraticAlgebra.re_C +typeChanged (since := "2026-12-10")]
theorem re_ofInt (n : ℤ) : (ofInt n : ℤ√d).re = n :=
  rfl

@[deprecated QuadraticAlgebra.im_C +typeChanged (since := "2026-12-10")]
theorem im_ofInt (n : ℤ) : (ofInt n : ℤ√d).im = 0 :=
  rfl



@[deprecated QuadraticAlgebra.re_zero +typeChanged (since := "2026-12-10")]
theorem re_zero : (0 : ℤ√d).re = 0 :=
  rfl

@[deprecated QuadraticAlgebra.im_zero +typeChanged (since := "2026-12-10")]
theorem im_zero : (0 : ℤ√d).im = 0 :=
  rfl

@[deprecated QuadraticAlgebra.re_one +typeChanged (since := "2026-12-10")]
theorem re_one : (1 : ℤ√d).re = 1 :=
  rfl

@[deprecated QuadraticAlgebra.im_one +typeChanged (since := "2026-12-10")]
theorem im_one : (1 : ℤ√d).im = 0 :=
  rfl

/-- The representative of `√d` in the ring -/
@[deprecated QuadraticAlgebra.omega +typeChanged (since := "2026-12-10")]
abbrev sqrtd : ℤ√d := ω

@[deprecated QuadraticAlgebra.re_omega +typeChanged (since := "2026-12-10")]
theorem re_sqrtd : (sqrtd : ℤ√d).re = 0 :=
  rfl

@[deprecated QuadraticAlgebra.im_omega +typeChanged (since := "2026-12-10")]
theorem im_sqrtd : (sqrtd : ℤ√d).im = 1 :=
  rfl

theorem add_def (x y x' y' : ℤ) : (⟨x, y⟩ + ⟨x', y'⟩ : ℤ√d) = ⟨x + x', y + y'⟩ :=
  rfl

@[deprecated QuadraticAlgebra.re_add +typeChanged (since := "2026-12-10")]
theorem re_add (z w : ℤ√d) : (z + w).re = z.re + w.re :=
  rfl

@[deprecated QuadraticAlgebra.im_add +typeChanged (since := "2026-12-10")]
theorem im_add (z w : ℤ√d) : (z + w).im = z.im + w.im :=
  rfl

@[deprecated QuadraticAlgebra.re_neg +typeChanged (since := "2026-12-10")]
theorem re_neg (z : ℤ√d) : (-z).re = -z.re :=
  rfl

@[deprecated QuadraticAlgebra.im_neg +typeChanged (since := "2026-12-10")]
theorem im_neg (z : ℤ√d) : (-z).im = -z.im :=
  rfl

@[deprecated QuadraticAlgebra.re_mul +typeChanged (since := "2026-12-10")]
theorem re_mul (z w : ℤ√d) : (z * w).re = z.re * w.re + d * z.im * w.im :=
  rfl

theorem im_mul (z w : ℤ√d) : (z * w).im = z.re * w.im + z.im * w.re := by
  simp

@[deprecated QuadraticAlgebra.re_sub +typeChanged (since := "2026-12-10")]
theorem re_sub (z w : ℤ√d) : (z - w).re = z.re - w.re :=
  rfl

@[deprecated QuadraticAlgebra.im_sub +typeChanged (since := "2026-12-10")]
theorem im_sub (z w : ℤ√d) : (z - w).im = z.im - w.im :=
  rfl

theorem star_mk (x y : ℤ) : star (⟨x, y⟩ : ℤ√d) = ⟨x, -y⟩ := by
  simp

theorem re_star (z : ℤ√d) : (star z).re = z.re := by
  simp

@[deprecated QuadraticAlgebra.im_star +typeChanged (since := "2026-12-10")]
theorem im_star (z : ℤ√d) : (star z).im = -z.im :=
  rfl

@[deprecated QuadraticAlgebra.re_natCast +typeChanged (since := "2026-12-10")]
theorem re_natCast (n : ℕ) : (n : ℤ√d).re = n :=
  rfl

@[deprecated QuadraticAlgebra.re_ofNat +typeChanged (since := "2026-12-10")]
theorem re_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : ℤ√d).re = n :=
  rfl

@[deprecated QuadraticAlgebra.im_natCast +typeChanged (since := "2026-12-10")]
theorem im_natCast (n : ℕ) : (n : ℤ√d).im = 0 :=
  rfl

@[deprecated QuadraticAlgebra.im_ofNat +typeChanged (since := "2026-12-10")]
theorem im_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : ℤ√d).im = 0 :=
  rfl

theorem natCast_val (n : ℕ) : (n : ℤ√d) = ⟨n, 0⟩ :=
  rfl

@[deprecated QuadraticAlgebra.re_intCast +typeChanged (since := "2026-12-10")]
theorem re_intCast (n : ℤ) : (n : ℤ√d).re = n := by cases n <;> rfl

@[deprecated QuadraticAlgebra.im_intCast +typeChanged (since := "2026-12-10")]
theorem im_intCast (n : ℤ) : (n : ℤ√d).im = 0 := by cases n <;> rfl

theorem intCast_val (n : ℤ) : (n : ℤ√d) = ⟨n, 0⟩ := by simp

@[deprecated QuadraticAlgebra.C_intCast +typeChanged (since := "2026-12-10")]
theorem ofInt_eq_intCast (n : ℤ) : (ofInt n : ℤ√d) = n := by ext <;> simp [re_ofInt, im_ofInt]

@[deprecated QuadraticAlgebra.nsmul_mk +typeChanged (since := "2026-12-10")]
theorem nsmul_val (n : ℕ) (x y : ℤ) : (n : ℤ√d) * ⟨x, y⟩ = ⟨n * x, n * y⟩ := by ext <;> simp

@[deprecated QuadraticAlgebra.zsmul_val +typeChanged (since := "2026-12-10")]
theorem smul_val (n x y : ℤ) : (n : ℤ√d) * ⟨x, y⟩ = ⟨n * x, n * y⟩ := by simp

@[deprecated QuadraticAlgebra.re_smul +typeChanged (since := "2026-12-10")]
theorem re_smul (a : ℤ) (b : ℤ√d) : (↑a * b).re = a * b.re := by simp

@[deprecated QuadraticAlgebra.im_smul +typeChanged (since := "2026-12-10")]
theorem im_smul (a : ℤ) (b : ℤ√d) : (↑a * b).im = a * b.im := by simp

theorem omega_mul_mk (x y : ℤ) : (ω * ⟨x, y⟩ : ℤ√d) = ⟨d * y, x⟩ := by
  simp

@[deprecated omega_mul_mk (since := "2026-12-10")]
theorem muld_val (x y : ℤ) : sqrtd (d := d) * ⟨x, y⟩ = ⟨d * y, x⟩ := by ext <;> simp

@[simp]
theorem omega_mul_omega : (ω * ω : ℤ√d) = d := by
  ext <;> simp

@[deprecated omega_mul_omega (since := "2026-12-10")]
theorem dmuld : sqrtd (d := d) * sqrtd (d := d) = d := by ext <;> simp

@[simp]
theorem omega_mul_intCast_mul (n x y : ℤ) : ω * (n : ℤ√d) * ⟨x, y⟩ = ⟨d * n * y, n * x⟩ := by
  ext <;> simp

@[deprecated omega_mul_intCast_mul (since := "2026-12-10")]
theorem smuld_val (n x y : ℤ) : sqrtd * (n : ℤ√d) * ⟨x, y⟩ = ⟨d * n * y, n * x⟩ := by ext <;> simp

theorem decompose {x y : ℤ} : (⟨x, y⟩ : ℤ√d) = (↑x : ℤ√d) + ω * (y : ℤ√d) := by ext <;> simp

theorem mul_star {x y : ℤ} : (⟨x, y⟩ * star ⟨x, y⟩ : ℤ√d) = x * x - d * y * y := by
  ext <;> simp [sub_eq_add_neg, mul_comm]

theorem intCast_dvd (z : ℤ) (a : ℤ√d) : ↑z ∣ a ↔ z ∣ a.re ∧ z ∣ a.im := by
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    use ⟨r, i⟩
    simp [QuadraticAlgebra.ext_iff, hr, hi]

@[deprecated Int.cast_dvd_cast_iff +typeChanged (since := "2026-12-10")]
theorem intCast_dvd_intCast (a b : ℤ) : (a : ℤ√d) ∣ b ↔ a ∣ b := Int.cast_dvd_cast_iff

protected theorem eq_of_smul_eq_smul_left {a : ℤ} {b c : ℤ√d} (ha : a ≠ 0) (h : ↑a * b = a * c) :
    b = c := by
  rw [QuadraticAlgebra.ext_iff] at h ⊢
  apply And.imp _ _ h <;> simpa using mul_left_cancel₀ ha

section Gcd

theorem gcd_eq_zero_iff (a : ℤ√d) : Int.gcd a.re a.im = 0 ↔ a = 0 := by
  simp [QuadraticAlgebra.ext_iff]

theorem gcd_pos_iff (a : ℤ√d) : 0 < Int.gcd a.re a.im ↔ a ≠ 0 :=
  pos_iff_ne_zero.trans <| not_congr a.gcd_eq_zero_iff

theorem isCoprime_of_dvd_isCoprime {a b : ℤ√d} (hcoprime : IsCoprime a.re a.im) (hdvd : b ∣ a) :
    IsCoprime b.re b.im := by
  apply isCoprime_of_dvd
  · rintro ⟨hre, him⟩
    obtain rfl : b = 0 := QuadraticAlgebra.ext hre him
    rw [zero_dvd_iff] at hdvd
    simp [hdvd, not_isCoprime_zero_zero] at hcoprime
  · rintro z hz - hzdvdu hzdvdv
    apply hz
    obtain ⟨ha, hb⟩ : z ∣ a.re ∧ z ∣ a.im := by
      rw [← intCast_dvd]
      apply dvd_trans _ hdvd
      rw [intCast_dvd]
      exact ⟨hzdvdu, hzdvdv⟩
    exact hcoprime.isUnit_of_dvd' ha hb

theorem exists_coprime_of_gcd_pos {a : ℤ√d} (hgcd : 0 < Int.gcd a.re a.im) :
    ∃ b : ℤ√d, a = ((Int.gcd a.re a.im : ℤ) : ℤ√d) * b ∧ IsCoprime b.re b.im := by
  obtain ⟨re, im, H1, Hre, Him⟩ := Int.exists_gcd_one hgcd
  rw [mul_comm] at Hre Him
  refine ⟨⟨re, im⟩, ?_, ?_⟩
  · simp [← Hre, ← Him]
  · rw [Int.isCoprime_iff_gcd_eq_one, H1]

end Gcd

/-- Read `SqLe a c b d` as `a √c ≤ b √d` -/
def SqLe (a c b d : ℕ) : Prop :=
  c * a * a ≤ d * b * b

theorem sqLe_of_le {c d x y z w : ℕ} (xz : z ≤ x) (yw : y ≤ w) (xy : SqLe x c y d) :
    SqLe z c w d := calc
  c * z * z ≤ c * x * x := by gcongr
  _ ≤ d * y * y := xy
  _ ≤ d * w * w := by gcongr

theorem sqLe_add_mixed {c d x y z w : ℕ} (xy : SqLe x c y d) (zw : SqLe z c w d) :
    c * (x * z) ≤ d * (y * w) :=
  Nat.mul_self_le_mul_self_iff.1 <| by
    simpa [mul_comm, mul_left_comm] using Nat.mul_le_mul xy zw

theorem sqLe_add {c d x y z w : ℕ} (xy : SqLe x c y d) (zw : SqLe z c w d) :
    SqLe (x + z) c (y + w) d := by
  have xz := sqLe_add_mixed xy zw
  simp only [SqLe, mul_assoc] at xy zw
  simp [SqLe, mul_add, mul_comm, mul_left_comm, add_le_add, *]

theorem sqLe_cancel {c d x y z w : ℕ} (zw : SqLe y d x c) (h : SqLe (x + z) c (y + w) d) :
    SqLe z c w d := by
  apply le_of_not_gt
  intro l
  refine not_le_of_gt ?_ h
  simp only [mul_add, mul_comm, mul_left_comm, add_assoc]
  have hm := sqLe_add_mixed zw (le_of_lt l)
  simp only [SqLe, mul_assoc] at l zw
  grw [zw, hm]
  gcongr

theorem sqLe_smul {c d x y : ℕ} (n : ℕ) (xy : SqLe x c y d) : SqLe (n * x) c (n * y) d := by
  simpa [SqLe, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left (n * n) xy

theorem sqLe_mul {d x y z w : ℕ} :
    (SqLe x 1 y d → SqLe z 1 w d → SqLe (x * w + y * z) d (x * z + d * y * w) 1) ∧
      (SqLe x 1 y d → SqLe w d z 1 → SqLe (x * z + d * y * w) 1 (x * w + y * z) d) ∧
        (SqLe y d x 1 → SqLe z 1 w d → SqLe (x * z + d * y * w) 1 (x * w + y * z) d) ∧
          (SqLe y d x 1 → SqLe w d z 1 → SqLe (x * w + y * z) d (x * z + d * y * w) 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro xy zw
    have :=
      Int.mul_nonneg (sub_nonneg_of_le (Int.ofNat_le_ofNat_of_le xy))
        (sub_nonneg_of_le (Int.ofNat_le_ofNat_of_le zw))
    refine Int.le_of_ofNat_le_ofNat (le_of_sub_nonneg ?_)
    convert this using 1
    simp only [one_mul, Int.natCast_add, Int.natCast_mul]
    ring

open Int in
/-- "Generalized" `nonneg`. `nonnegg c d x y` means `a √c + b √d ≥ 0`;
  we are interested in the case `c = 1` but this is more symmetric -/
def Nonnegg (c d : ℕ) : ℤ → ℤ → Prop
  | (a : ℕ), (b : ℕ) => True
  | (a : ℕ), -[b+1] => SqLe (b + 1) c a d
  | -[a+1], (b : ℕ) => SqLe (a + 1) d b c
  | -[_+1], -[_+1] => False

theorem nonnegg_comm {c d : ℕ} {x y : ℤ} : Nonnegg c d x y = Nonnegg d c y x := by
  cases x <;> cases y <;> rfl

theorem nonnegg_neg_pos {c d} : ∀ {a b : ℕ}, Nonnegg c d (-a) b ↔ SqLe a d b c
  | 0, b => ⟨by simp [SqLe], fun _ => trivial⟩
  | a + 1, b => by rfl

theorem nonnegg_pos_neg {c d} {a b : ℕ} : Nonnegg c d a (-b) ↔ SqLe b c a d := by
  rw [nonnegg_comm]; exact nonnegg_neg_pos

open Int in
theorem nonnegg_cases_right {c d} {a : ℕ} :
    ∀ {b : ℤ}, (∀ x : ℕ, b = -x → SqLe x c a d) → Nonnegg c d a b
  | (b : Nat), _ => trivial
  | -[b+1], h => h (b + 1) rfl

theorem nonnegg_cases_left {c d} {b : ℕ} {a : ℤ} (h : ∀ x : ℕ, a = -x → SqLe x d b c) :
    Nonnegg c d a b :=
  cast nonnegg_comm (nonnegg_cases_right h)

section Norm

theorem norm_def (n : ℤ√d) : n.norm = n.re * n.re - d * n.im * n.im := by
  simp [QuadraticAlgebra.norm_def]

@[deprecated QuadraticAlgebra.norm_zero +typeChanged (since := "2026-12-10")]
theorem norm_zero : norm (0 : ℤ√d) = 0 := by simp

@[deprecated QuadraticAlgebra.norm_one +typeChanged (since := "2026-12-10")]
theorem norm_one : norm (1 : ℤ√d) = 1 := by simp

@[deprecated QuadraticAlgebra.norm_intCast +typeChanged (since := "2026-12-10")]
theorem norm_intCast (n : ℤ) : norm (n : ℤ√d) = n * n := by simp [norm]

@[deprecated QuadraticAlgebra.norm_natCast +typeChanged (since := "2026-12-10")]
theorem norm_natCast (n : ℕ) : norm (n : ℤ√d) = n * n :=
  norm_intCast n

@[deprecated map_mul +typeChanged (since := "2026-12-10")]
theorem norm_mul (n m : ℤ√d) : norm (n * m) = norm n * norm m := by
  simp [map_mul]

/-- `norm` as a `MonoidHom`. -/
@[deprecated QuadraticAlgebra.norm +typeChanged (since := "2026-12-10")]
def normMonoidHom : ℤ√d →* ℤ where
  toFun := norm
  map_mul' := norm_mul
  map_one' := norm_one

theorem norm_eq_mul_conj (n : ℤ√d) : ((norm n : ℤ) : ℤ√d) = n * star n := by
  ext <;> simp [norm, star, mul_comm, sub_eq_add_neg]

@[deprecated QuadraticAlgebra.norm_neg +typeChanged (since := "2026-12-10")]
theorem norm_neg (x : ℤ√d) : (-x).norm = x.norm :=
  (Int.cast_inj (α := ℤ√d)).1 <| by simp [norm_eq_mul_conj]

@[deprecated QuadraticAlgebra.norm_star +typeChanged (since := "2026-12-10")]
theorem norm_conj (x : ℤ√d) : (star x).norm = x.norm :=
  QuadraticAlgebra.norm_star x

theorem norm_nonneg (hd : d ≤ 0) (n : ℤ√d) : 0 ≤ n.norm := by
  rw [norm_def]
  apply add_nonneg (mul_self_nonneg _)
  rw [mul_assoc, neg_mul_eq_neg_mul]
  exact mul_nonneg (neg_nonneg.2 hd) (mul_self_nonneg _)

@[simp]
theorem abs_norm (hd : d ≤ 0) (n : ℤ√d) : |n.norm| = n.norm :=
  abs_of_nonneg <| norm_nonneg hd n

theorem norm_eq_one_iff {x : ℤ√d} : x.norm.natAbs = 1 ↔ IsUnit x :=
  ⟨fun h =>
    isUnit_iff_dvd_one.2 <|
      (le_total 0 (norm x)).casesOn
        (fun hx =>
          ⟨star x, by
            rwa [← Int.natCast_inj, Int.natAbs_of_nonneg hx, ← @Int.cast_inj (ℤ√d) _ _,
              norm_eq_mul_conj, eq_comm] at h⟩)
        fun hx =>
          ⟨-star x, by
            rwa [← Int.natCast_inj, Int.ofNat_natAbs_of_nonpos hx, ← @Int.cast_inj (ℤ√d) _ _,
              Int.cast_neg, norm_eq_mul_conj, neg_mul_eq_mul_neg, eq_comm] at h⟩,
    fun h => by
    let ⟨y, hy⟩ := isUnit_iff_dvd_one.1 h
    have := congr((norm $hy).natAbs)
    rw [map_mul, Int.natAbs_mul, QuadraticAlgebra.norm_one, Int.natAbs_one, eq_comm, mul_eq_one]
      at this
    exact this.1⟩

theorem isUnit_iff_norm_isUnit {d : ℤ} (z : ℤ√d) : IsUnit z ↔ IsUnit z.norm := by
  rw [Int.isUnit_iff_natAbs_eq, norm_eq_one_iff]

theorem norm_eq_one_iff' {d : ℤ} (hd : d ≤ 0) (z : ℤ√d) : z.norm = 1 ↔ IsUnit z := by
  rw [← norm_eq_one_iff, ← Int.natCast_inj, Int.natAbs_of_nonneg (norm_nonneg hd z), Int.ofNat_one]

theorem norm_eq_zero_iff {d : ℤ} (hd : d < 0) (z : ℤ√d) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [norm_def, sub_eq_add_neg, mul_assoc] at h
    have left := mul_self_nonneg z.re
    have right := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hd.le (mul_self_nonneg z.im))
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg_left left right).mp h
    ext <;> apply eq_zero_of_mul_self_eq_zero
    · exact ha
    · rw [neg_eq_zero, mul_eq_zero] at hb
      exact hb.resolve_left hd.ne
  · rintro rfl
    exact QuadraticAlgebra.norm_zero

theorem norm_eq_of_associated {d : ℤ} (hd : d ≤ 0) {x y : ℤ√d} (h : Associated x y) :
    x.norm = y.norm := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul, (norm_eq_one_iff' hd _).mpr u.isUnit, mul_one]

end Norm

end

section

variable {d : ℕ}

/-- Nonnegativity of an element of `ℤ√d`. -/
def Nonneg : ℤ√d → Prop
  | ⟨a, b⟩ => Nonnegg d 1 a b

/-- The order on `ℤ√d` given by `a ≤ b ↔ Nonneg (b - a)`.
This is only an instance in scope `Zsqrtd.LinearOrder`. -/
@[instance_reducible]
protected def instLE : LE (ℤ√d) :=
  ⟨fun a b => Nonneg (b - a)⟩

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.instLE

open scoped Zsqrtd.LinearOrder

/-- The strict order on `ℤ√d`.
This is only an instance in scope `Zsqrtd.LinearOrder`. -/
@[instance_reducible]
protected def instLT : LT (ℤ√d) :=
  ⟨fun a b => ¬b ≤ a⟩

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.instLT

instance decidableNonnegg (c d) : DecidableRel (Nonnegg c d)
  | .ofNat _, .ofNat _ => inferInstanceAs <| Decidable True
  | .ofNat _, .negSucc _ => inferInstanceAs <| Decidable (_ ≤ _)
  | .negSucc _, .ofNat _ => inferInstanceAs <| Decidable (_ ≤ _)
  | .negSucc _, .negSucc _ => inferInstanceAs <| Decidable False

instance decidableNonneg : ∀ a : ℤ√d, Decidable (Nonneg a)
  | ⟨_, _⟩ => Zsqrtd.decidableNonnegg _ _ _ _

/-- Decidability of the order on `ℤ√d`.
This is only an instance in scope `Zsqrtd.LinearOrder`. -/
@[instance_reducible]
protected def decidableLE : DecidableLE (ℤ√d) := fun _ _ => decidableNonneg _

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.decidableLE

open Int in
theorem nonneg_cases : ∀ {a : ℤ√d}, Nonneg a → ∃ x y : ℕ, a = ⟨x, y⟩ ∨ a = ⟨x, -y⟩ ∨ a = ⟨-x, y⟩
  | ⟨(x : ℕ), (y : ℕ)⟩, _ => ⟨x, y, Or.inl rfl⟩
  | ⟨(x : ℕ), -[y+1]⟩, _ => ⟨x, y + 1, Or.inr <| Or.inl rfl⟩
  | ⟨-[x+1], (y : ℕ)⟩, _ => ⟨x + 1, y, Or.inr <| Or.inr rfl⟩
  | ⟨-[_+1], -[_+1]⟩, h => False.elim h

open Int in
theorem nonneg_add_lem {x y z w : ℕ} (xy : Nonneg (⟨x, -y⟩ : ℤ√d)) (zw : Nonneg (⟨-z, w⟩ : ℤ√d)) :
    Nonneg (⟨x, -y⟩ + ⟨-z, w⟩ : ℤ√d) := by
  have : Nonneg ⟨Int.subNatNat x z, Int.subNatNat w y⟩ :=
    Int.subNatNat_elim x z
      (fun m n i => SqLe y d m 1 → SqLe n 1 w d → Nonneg ⟨i, Int.subNatNat w y⟩)
      (fun j k =>
        Int.subNatNat_elim w y
          (fun m n i => SqLe n d (k + j) 1 → SqLe k 1 m d → Nonneg ⟨Int.ofNat j, i⟩)
          (fun _ _ _ _ => trivial) fun m n xy zw => sqLe_cancel zw xy)
      (fun j k =>
        Int.subNatNat_elim w y
          (fun m n i => SqLe n d k 1 → SqLe (k + j + 1) 1 m d → Nonneg ⟨-[j+1], i⟩)
          (fun m n xy zw => sqLe_cancel xy zw) fun m n xy zw =>
          let t := Nat.le_trans zw (sqLe_of_le (Nat.le_add_right n (m + 1)) le_rfl xy)
          have : k + j + 1 ≤ k :=
            Nat.mul_self_le_mul_self_iff.1 (by simpa [one_mul] using t)
          absurd this (not_le_of_gt <| Nat.succ_le_succ <| Nat.le_add_right _ _))
      (nonnegg_pos_neg.1 xy) (nonnegg_neg_pos.1 zw)
  rw [add_def, neg_add_eq_sub]
  rwa [Int.subNatNat_eq_coe, Int.subNatNat_eq_coe] at this

theorem Nonneg.add {a b : ℤ√d} (ha : Nonneg a) (hb : Nonneg b) : Nonneg (a + b) := by
  rcases nonneg_cases ha with ⟨x, y, rfl | rfl | rfl⟩ <;>
    rcases nonneg_cases hb with ⟨z, w, rfl | rfl | rfl⟩
  · trivial
  · refine nonnegg_cases_right fun i h => sqLe_of_le ?_ ?_ (nonnegg_pos_neg.1 hb)
    · dsimp only [add_def] at h
      exact Int.ofNat_le.1 (le_of_neg_le_neg (Int.le.intro y (by simp [add_comm, *])))
    · apply Nat.le_add_left
  · refine nonnegg_cases_left fun i h => sqLe_of_le ?_ ?_ (nonnegg_neg_pos.1 hb)
    · dsimp only [add_def] at h
      exact Int.ofNat_le.1 (le_of_neg_le_neg (Int.le.intro x (by simp [add_comm, *])))
    · apply Nat.le_add_left
  · refine nonnegg_cases_right fun i h => sqLe_of_le ?_ ?_ (nonnegg_pos_neg.1 ha)
    · dsimp only [add_def] at h
      exact Int.ofNat_le.1 (le_of_neg_le_neg (Int.le.intro w (by simp [*])))
    · apply Nat.le_add_right
  · have : Nonneg ⟨_, _⟩ :=
      nonnegg_pos_neg.2 (sqLe_add (nonnegg_pos_neg.1 ha) (nonnegg_pos_neg.1 hb))
    rw [Nat.cast_add, Nat.cast_add, neg_add] at this
    rwa [add_def]
  · exact nonneg_add_lem ha hb
  · refine nonnegg_cases_left fun i h => sqLe_of_le ?_ ?_ (nonnegg_neg_pos.1 ha)
    · dsimp only [add_def]  at h
      exact Int.ofNat_le.1 (le_of_neg_le_neg (Int.le.intro _ h))
    · apply Nat.le_add_right
  · rw [add_def, add_comm, add_comm (y : ℤ)]
    exact nonneg_add_lem hb ha
  · have : Nonneg ⟨_, _⟩ :=
      nonnegg_neg_pos.2 (sqLe_add (nonnegg_neg_pos.1 ha) (nonnegg_neg_pos.1 hb))
    rw [Nat.cast_add, Nat.cast_add, neg_add] at this
    rwa [add_def]

theorem nonneg_iff_zero_le {a : ℤ√d} : Nonneg a ↔ 0 ≤ a :=
  show _ ↔ Nonneg _ by simp

theorem le_of_le_le {x y z w : ℤ} (xz : x ≤ z) (yw : y ≤ w) : (⟨x, y⟩ : ℤ√d) ≤ ⟨z, w⟩ :=
  show Nonneg ⟨z - x, w - y⟩ from
    match z - x, w - y, Int.le.dest_sub xz, Int.le.dest_sub yw with
    | _, _, ⟨_, rfl⟩, ⟨_, rfl⟩ => trivial

open Int in
protected theorem nonneg_total : ∀ a : ℤ√d, Nonneg a ∨ Nonneg (-a)
  | ⟨(x : ℕ), (y : ℕ)⟩ => Or.inl trivial
  | ⟨-[_+1], -[_+1]⟩ => Or.inr trivial
  | ⟨0, -[_+1]⟩ => Or.inr trivial
  | ⟨-[_+1], 0⟩ => Or.inr trivial
  | ⟨(_ + 1 : ℕ), -[_+1]⟩ => Nat.le_total _ _
  | ⟨-[_+1], (_ + 1 : ℕ)⟩ => Nat.le_total _ _

/-- The preorder on `ℤ√d`.
This is only an instance in scope `Zsqrtd.LinearOrder`. -/
@[instance_reducible]
protected def preorder : Preorder (ℤ√d) where
  le_refl a := show Nonneg (a - a) by simp only [sub_self]; trivial
  le_trans a b c hab hbc := by simpa [sub_add_sub_cancel'] using! hab.add hbc
  lt_iff_le_not_ge a b := by
    have ht : b ≤ a ∨ a ≤ b := by
      have t := (a - b).nonneg_total
      rwa [neg_sub] at t
    exact (and_iff_right_of_imp ht.resolve_left).symm

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.preorder

open Int in
-- TODO add an `Archimedean (ℤ√d)` instance and drop this lemma
theorem le_arch (a : ℤ√d) : ∃ n : ℕ, a ≤ n := by
  obtain ⟨x, y, (h : a ≤ ⟨x, y⟩)⟩ : ∃ x y : ℕ, Nonneg (⟨x, y⟩ + -a) :=
    match -a with
    | ⟨Int.ofNat x, Int.ofNat y⟩ => ⟨0, 0, by trivial⟩
    | ⟨Int.ofNat x, -[y+1]⟩ => ⟨0, y + 1, by simp [Int.negSucc_eq, add_assoc, Nonneg, Nonnegg]⟩
    | ⟨-[x+1], Int.ofNat y⟩ => ⟨x + 1, 0, by simp [Int.negSucc_eq, add_assoc, Nonneg, Nonnegg]⟩
    | ⟨-[x+1], -[y+1]⟩ => ⟨x + 1, y + 1, by simp [Int.negSucc_eq, add_assoc, Nonneg, Nonnegg]⟩
  refine ⟨x + d * y, h.trans ?_⟩
  change Nonneg ⟨↑x + d * y - ↑x, 0 - ↑y⟩
  rcases y with - | y
  · simp only [Nat.cast_zero, mul_zero, add_zero, sub_self]
    trivial
  have h : ∀ y, SqLe y d (d * y) 1 := fun y => by
    simpa [SqLe, mul_comm, mul_left_comm] using Nat.mul_le_mul_right (y * y) (Nat.le_mul_self d)
  rw [show (x : ℤ) + d * Nat.succ y - x = d * Nat.succ y by simp]
  exact h (y + 1)

theorem nonneg_smul {a : ℤ√d} {n : ℕ} (ha : Nonneg a) : Nonneg ((n : ℤ√d) * a) := by
  rw [← Int.cast_natCast n]
  exact
    match a, nonneg_cases ha, ha with
    | _, ⟨x, y, Or.inl rfl⟩, _ => by rw [QuadraticAlgebra.zsmul_val]; trivial
    | _, ⟨x, y, Or.inr <| Or.inl rfl⟩, ha => by
      rw [QuadraticAlgebra.zsmul_val]
      simpa using! nonnegg_pos_neg.2 (sqLe_smul n <| nonnegg_pos_neg.1 ha)
    | _, ⟨x, y, Or.inr <| Or.inr rfl⟩, ha => by
      rw [QuadraticAlgebra.zsmul_val]
      simpa using! nonnegg_neg_pos.2 (sqLe_smul n <| nonnegg_neg_pos.1 ha)

theorem nonneg_mul_omega {a : ℤ√d} (ha : Nonneg a) : Nonneg (ω * a) :=
  match a, nonneg_cases ha, ha with
  | _, ⟨_, _, Or.inl rfl⟩, _ => trivial
  | _, ⟨x, y, Or.inr <| Or.inl rfl⟩, ha => by
    simp only [Zsqrtd.omega_mul_mk, mul_neg]
    apply nonnegg_neg_pos.2
    simpa [SqLe, mul_comm, mul_left_comm] using Nat.mul_le_mul_left d (nonnegg_pos_neg.1 ha)
  | _, ⟨x, y, Or.inr <| Or.inr rfl⟩, ha => by
    simp only [Zsqrtd.omega_mul_mk]
    apply nonnegg_pos_neg.2
    simpa [SqLe, mul_comm, mul_left_comm] using Nat.mul_le_mul_left d (nonnegg_neg_pos.1 ha)

@[deprecated nonneg_mul_omega (since := "2026-12-10")]
theorem nonneg_muld {a : ℤ√d} (ha : Nonneg a) : Nonneg (sqrtd * a) := nonneg_mul_omega ha

theorem nonneg_mul_lem {x y : ℕ} {a : ℤ√d} (ha : Nonneg a) : Nonneg (⟨x, y⟩ * a) := by
  have : (⟨x, y⟩ * a : ℤ√d) = (x : ℤ√d) * a + ω * ((y : ℤ√d) * a) := by
    rw [decompose, right_distrib, mul_assoc, Int.cast_natCast, Int.cast_natCast]
  rw [this]
  exact (nonneg_smul ha).add (nonneg_mul_omega <| nonneg_smul ha)

theorem nonneg_mul {a b : ℤ√d} (ha : Nonneg a) (hb : Nonneg b) : Nonneg (a * b) :=
  match a, b, nonneg_cases ha, nonneg_cases hb, ha, hb with
  | _, _, ⟨_, _, Or.inl rfl⟩, ⟨_, _, Or.inl rfl⟩, _, _ => trivial
  | _, _, ⟨x, y, Or.inl rfl⟩, ⟨z, w, Or.inr <| Or.inr rfl⟩, _, hb => nonneg_mul_lem hb
  | _, _, ⟨x, y, Or.inl rfl⟩, ⟨z, w, Or.inr <| Or.inl rfl⟩, _, hb => nonneg_mul_lem hb
  | _, _, ⟨x, y, Or.inr <| Or.inr rfl⟩, ⟨z, w, Or.inl rfl⟩, ha, _ => by
    rw [mul_comm]; exact nonneg_mul_lem ha
  | _, _, ⟨x, y, Or.inr <| Or.inl rfl⟩, ⟨z, w, Or.inl rfl⟩, ha, _ => by
    rw [mul_comm]; exact nonneg_mul_lem ha
  | _, _, ⟨x, y, Or.inr <| Or.inr rfl⟩, ⟨z, w, Or.inr <| Or.inr rfl⟩, ha, hb => by
    rw [calc
          (⟨-x, y⟩ * ⟨-z, w⟩ : ℤ√d) = ⟨_, _⟩ := rfl
          _ = ⟨x * z + d * y * w, -(x * w + y * z)⟩ := by simp [add_comm]]
    exact nonnegg_pos_neg.2 (sqLe_mul.left (nonnegg_neg_pos.1 ha) (nonnegg_neg_pos.1 hb))
  | _, _, ⟨x, y, Or.inr <| Or.inr rfl⟩, ⟨z, w, Or.inr <| Or.inl rfl⟩, ha, hb => by
    rw [calc
          (⟨-x, y⟩ * ⟨z, -w⟩ : ℤ√d) = ⟨_, _⟩ := rfl
          _ = ⟨-(x * z + d * y * w), x * w + y * z⟩ := by simp [add_comm]]
    exact nonnegg_neg_pos.2 (sqLe_mul.right.left (nonnegg_neg_pos.1 ha) (nonnegg_pos_neg.1 hb))
  | _, _, ⟨x, y, Or.inr <| Or.inl rfl⟩, ⟨z, w, Or.inr <| Or.inr rfl⟩, ha, hb => by
    rw [calc
          (⟨x, -y⟩ * ⟨-z, w⟩ : ℤ√d) = ⟨_, _⟩ := rfl
          _ = ⟨-(x * z + d * y * w), x * w + y * z⟩ := by simp [add_comm]]
    exact
        nonnegg_neg_pos.2 (sqLe_mul.right.right.left (nonnegg_pos_neg.1 ha) (nonnegg_neg_pos.1 hb))
  | _, _, ⟨x, y, Or.inr <| Or.inl rfl⟩, ⟨z, w, Or.inr <| Or.inl rfl⟩, ha, hb => by
    rw [calc
          (⟨x, -y⟩ * ⟨z, -w⟩ : ℤ√d) = ⟨_, _⟩ := rfl
          _ = ⟨x * z + d * y * w, -(x * w + y * z)⟩ := by simp [add_comm]]
    exact
        nonnegg_pos_neg.2
          (sqLe_mul.right.right.right (nonnegg_pos_neg.1 ha) (nonnegg_pos_neg.1 hb))

protected theorem mul_nonneg (a b : ℤ√d) : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := by
  simp_rw [← nonneg_iff_zero_le]
  exact nonneg_mul

theorem not_sqLe_succ (c d y) (h : 0 < c) : ¬SqLe (y + 1) c 0 d :=
  not_le_of_gt <| mul_pos (mul_pos h <| Nat.succ_pos _) <| Nat.succ_pos _

/-- A nonsquare is a natural number that is not equal to the square of an
  integer. This is implemented as a typeclass because it's a necessary condition
  for much of the Pell equation theory. -/
class Nonsquare (x : ℕ) : Prop where
  ns (x) : ∀ n : ℕ, x ≠ n * n

variable [dnsq : Nonsquare d]

theorem d_pos : 0 < d :=
  lt_of_le_of_ne (Nat.zero_le _) <| Ne.symm <| Nonsquare.ns d 0

theorem divides_sq_eq_zero {x y} (h : x * x = d * y * y) : x = 0 ∧ y = 0 :=
  let g := x.gcd y
  Or.elim g.eq_zero_or_pos
    (fun H => ⟨Nat.eq_zero_of_gcd_eq_zero_left H, Nat.eq_zero_of_gcd_eq_zero_right H⟩) fun gpos =>
    False.elim <| by
      let ⟨m, n, co, (hx : x = m * g), (hy : y = n * g)⟩ := Nat.exists_coprime _ _
      rw [hx, hy] at h
      have : m * m = d * (n * n) := by
        refine mul_left_cancel₀ (mul_pos gpos gpos).ne' ?_
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      have co2 :=
        let co1 := co.mul_right co
        co1.mul_left co1
      exact
        Nonsquare.ns d m
          (Nat.dvd_antisymm (by rw [this]; apply dvd_mul_right) <|
            co2.dvd_of_dvd_mul_right <| by simp [this])

theorem divides_sq_eq_zero_z {x y : ℤ} (h : x * x = d * y * y) : x = 0 ∧ y = 0 := by
  rw [mul_assoc, ← Int.natAbs_mul_self, ← Int.natAbs_mul_self, ← Int.natCast_mul, ← mul_assoc] at h
  exact
    let ⟨h1, h2⟩ := divides_sq_eq_zero (Int.ofNat.inj h)
    ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩

theorem not_divides_sq (x y) : (x + 1) * (x + 1) ≠ d * (y + 1) * (y + 1) := fun e => by
  have t := (divides_sq_eq_zero e).left
  contradiction

open Int in
theorem nonneg_antisymm : ∀ {a : ℤ√d}, Nonneg a → Nonneg (-a) → a = 0
  | ⟨0, 0⟩, _, _ => rfl
  | ⟨-[_+1], -[_+1]⟩, xy, _ => False.elim xy
  | ⟨(_ + 1 : Nat), (_ + 1 : Nat)⟩, _, yx => False.elim yx
  | ⟨-[_+1], 0⟩, xy, _ => absurd xy (not_sqLe_succ _ _ _ (by decide))
  | ⟨(_ + 1 : Nat), 0⟩, _, yx => absurd yx (not_sqLe_succ _ _ _ (by decide))
  | ⟨0, -[_+1]⟩, xy, _ => absurd xy (not_sqLe_succ _ _ _ d_pos)
  | ⟨0, (_ + 1 : Nat)⟩, _, yx => absurd yx (not_sqLe_succ _ _ _ d_pos)
  | ⟨(x + 1 : Nat), -[y+1]⟩, (xy : SqLe _ _ _ _), (yx : SqLe _ _ _ _) => by
    let t := le_antisymm yx xy
    rw [one_mul] at t
    exact absurd t (not_divides_sq _ _)
  | ⟨-[x+1], (y + 1 : Nat)⟩, (xy : SqLe _ _ _ _), (yx : SqLe _ _ _ _) => by
    let t := le_antisymm xy yx
    rw [one_mul] at t
    exact absurd t (not_divides_sq _ _)

/-- The linear order on `ℤ√d`.
This is only an instance in scope `Zsqrtd.LinearOrder`. -/
@[instance_reducible]
protected def linearOrder : LinearOrder (ℤ√d) :=
  { Zsqrtd.preorder with
    le_antisymm := fun _ _ ab ba => eq_of_sub_eq_zero <| nonneg_antisymm ba (by rwa [neg_sub])
    le_total := fun a b => by
      have t := (b - a).nonneg_total
      rwa [neg_sub] at t
    toDecidableLE := Zsqrtd.decidableLE
    toDecidableEq := inferInstance }

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.linearOrder

instance : IsDomain (ℤ√d) := by
  have h := dnsq.ns
  rw [QuadraticAlgebra.Int.isDomain_iff, QuadraticAlgebra.discr_def, zero_pow (by simp), zero_add,
    mul_comm]
  contrapose! h
  norm_cast at h
  exact IsSquare.of_mul_right (by simp) h ⟨2, by simp⟩

@[deprecated mul_eq_zero +typeChanged (since := "2026-12-10")]
protected theorem eq_zero_or_eq_zero_of_mul_eq_zero : ∀ {a b : ℤ√d}, a * b = 0 → a = 0 ∨ b = 0 := by
  simp

protected theorem mul_pos (a b : ℤ√d) (a0 : 0 < a) (b0 : 0 < b) : 0 < a * b := fun ab =>
  Or.elim
    (eq_zero_or_eq_zero_of_mul_eq_zero
      (_root_.le_antisymm ab (Zsqrtd.mul_nonneg _ _ (le_of_lt a0) (le_of_lt b0))))
    (fun e => ne_of_gt a0 e) fun e => ne_of_gt b0 e

omit dnsq in
theorem zeroLEOneClass : ZeroLEOneClass (ℤ√d) :=
  { zero_le_one := by trivial }

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.zeroLEOneClass

omit dnsq in
theorem isOrderedAddMonoid : IsOrderedAddMonoid (ℤ√d) :=
  { add_le_add_left := fun a b ab c => show Nonneg _ by rwa [add_sub_add_right_eq_sub] }

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.isOrderedAddMonoid

theorem isStrictOrderedRing : IsStrictOrderedRing (ℤ√d) :=
  .of_mul_pos Zsqrtd.mul_pos

scoped[Zsqrtd.LinearOrder] attribute [instance] Zsqrtd.isStrictOrderedRing

end

theorem norm_eq_zero {d : ℤ} (h_nonsquare : ∀ n : ℤ, d ≠ n * n) (a : ℤ√d) : norm a = 0 ↔ a = 0 := by
  refine ⟨fun ha => QuadraticAlgebra.ext_iff.mpr ?_, fun h => by rw [h, QuadraticAlgebra.norm_zero]⟩
  have ha : a.re * a.re = d * a.im * a.im := by simpa [norm, sub_eq_zero] using ha
  by_cases! h : 0 ≤ d
  · obtain ⟨d', rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : Nonsquare d' := ⟨fun n h => h_nonsquare n <| mod_cast h⟩
    exact divides_sq_eq_zero_z ha
  · suffices a.re * a.re = 0 by
      rw [eq_zero_of_mul_self_eq_zero this] at ha ⊢
      simpa only [true_and, or_self_right, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        eq_self_iff_true, zero_eq_mul, mul_zero, mul_eq_zero, h.ne, false_or, or_self_iff] using ha
    apply _root_.le_antisymm _ (mul_self_nonneg _)
    rw [ha, mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg h.le (mul_self_nonneg _)

variable {R : Type*}

@[ext]
theorem hom_ext [NonAssocRing R] {d : ℤ} (f g : ℤ√d →+* R) (h : f ω = g ω) : f = g := by
  ext ⟨re_x, im_x⟩
  simp [decompose, h]

variable [CommRing R]

/-- The unique `RingHom` from `ℤ√d` to a ring `R`, constructed by replacing `√d` with the provided
root. Conversely, this associates to every mapping `ℤ√d →+* R` a value of `√d` in `R`. -/
@[simps]
def lift {d : ℤ} : { r : R // r * r = ↑d } ≃ (ℤ√d →+* R) where
  toFun r :=
    { toFun := fun a => a.re + a.im * (r : R)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [QuadraticAlgebra.re_add, Int.cast_add, QuadraticAlgebra.im_add]
        ring
      map_one' := by simp
      map_mul' := fun a b => by
        have :
          (a.re + a.im * r : R) * (b.re + b.im * r) =
            a.re * b.re + (a.re * b.im + a.im * b.re) * r + a.im * b.im * (r * r) := by
          ring
        simp only [QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul, im_mul, this, r.prop]
        ring }
  invFun f := ⟨f ω, by rw [← f.map_mul, omega_mul_omega, map_intCast]⟩
  left_inv r := by simp
  right_inv f := by
    ext
    simp

/-- `lift r` is injective if `d` is non-square, and R has characteristic zero (that is, the map from
`ℤ` into `R` is injective). -/
theorem lift_injective [CharZero R] {d : ℤ} (r : { r : R // r * r = ↑d })
    (hd : ∀ n : ℤ, d ≠ n * n) : Function.Injective (lift r) :=
  (injective_iff_map_eq_zero (lift r)).mpr fun a ha => by
    have h_inj : Function.Injective ((↑) : ℤ → R) := Int.cast_injective
    suffices lift r a.norm = 0 by
      simp only [QuadraticAlgebra.re_intCast, add_zero, lift_apply_apply,
        QuadraticAlgebra.im_intCast, Int.cast_zero, zero_mul, Int.cast_eq, Int.cast_eq_zero,
        norm_eq_zero hd] at this
      exact this
    rw [norm_eq_mul_conj, map_mul, ha, zero_mul]

/-- An element of `ℤ√d` has norm equal to `1` if and only if it is contained in the submonoid
of unitary elements. -/
theorem norm_eq_one_iff_mem_unitary {d : ℤ} {a : ℤ√d} : a.norm = 1 ↔ a ∈ unitary (ℤ√d) := by
  rw [Unitary.mem_iff_self_mul_star, ← norm_eq_mul_conj]
  norm_cast

/-- The kernel of the norm map on `ℤ√d` equals the submonoid of unitary elements. -/
theorem mker_norm_eq_unitary {d : ℤ} : MonoidHom.mker QuadraticAlgebra.norm = unitary (ℤ√d) :=
  Submonoid.ext fun _ => norm_eq_one_iff_mem_unitary

end Zsqrtd
