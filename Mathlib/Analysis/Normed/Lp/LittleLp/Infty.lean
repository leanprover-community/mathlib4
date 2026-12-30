/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Jireh Loreaux
-/
module

public import Mathlib.Analysis.Normed.Lp.LittleLp.Basic

/-!
# Algebraic structure on ℓ∞

When each `B i` is a normed ring, `lp B ∞` is one too.

## Main definitions

* `lp.inftyNormedRing`, `lp.inftyNormedCommRing`, `lp.inftyNormedAlgebra`, `lp.inftyStarRing`
  and `lp.inftyCStarRing`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

variable {𝕜 : Type*}

namespace lp

section NonUnitalNormedRing

variable {I : Type*} {B : I → Type*} [∀ i, NonUnitalNormedRing (B i)]

theorem _root_.Memℓp.infty_mul {f g : Π i, B i} (hf : Memℓp f ∞) (hg : Memℓp g ∞) :
    Memℓp (f * g) ∞ := by
  rw [memℓp_infty_iff]
  obtain ⟨⟨Cf, hCf⟩, ⟨Cg, hCg⟩⟩ := hf.bddAbove, hg.bddAbove
  refine ⟨Cf * Cg, ?_⟩
  rintro - ⟨i, rfl⟩
  calc
    ‖(f * g) i‖ ≤ ‖f i‖ * ‖g i‖ := norm_mul_le (f i) (g i)
    _ ≤ Cf * Cg :=
      mul_le_mul (hCf ⟨i, rfl⟩) (hCg ⟨i, rfl⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hCf ⟨i, rfl⟩))

instance : Mul (lp B ∞) where
  mul f g := ⟨⇑f * ⇑g, f.memℓp.infty_mul g.memℓp⟩

instance : IsMulApply (lp B ∞) where

theorem _root_.Memℓp.infty_ppow {f : Π i, B i} (hf : Memℓp f ∞) (n : ℕ+) :
    Memℓp (f ^ n) ∞ := by
  induction n using Semigroup.ppow_induction f with
  | h1 => exact hf
  | hsucc n IH => exact IH.infty_mul hf

instance : Pow (lp B ∞) ℕ+ := ⟨fun f n ↦ ⟨⇑f ^ n, f.memℓp.infty_ppow n⟩⟩

instance : IsPowApply ℕ+ (lp B ∞) where

@[deprecated (since := "2026-11-27")] alias infty_coeFn_mul := FunLike.coe_mul

instance nonUnitalRing : NonUnitalRing (lp B ∞) := fast_instance% FunLike.nonUnitalRing

instance nonUnitalNormedRing : NonUnitalNormedRing (lp B ∞) :=
  { lp.nonUnitalRing, lp.normedAddCommGroup with
    norm_mul_le f g := lp.norm_le_of_forall_le (by positivity) fun i ↦ calc
      ‖(f * g) i‖ ≤ ‖f i‖ * ‖g i‖ := norm_mul_le _ _
      _ ≤ ‖f‖ * ‖g‖ := mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero f i)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero g i) (norm_nonneg _) (norm_nonneg _) }

instance nonUnitalNormedCommRing {B : I → Type*} [∀ i, NonUnitalNormedCommRing (B i)] :
    NonUnitalNormedCommRing (lp B ∞) where
  mul_comm _ _ := ext <| mul_comm ..

-- we also want a `NonUnitalNormedCommRing` instance, but this has to wait for https://github.com/leanprover-community/mathlib3/pull/13719
instance infty_isScalarTower {𝕜} [NormedRing 𝕜] [∀ i, Module 𝕜 (B i)] [∀ i, IsBoundedSMul 𝕜 (B i)]
    [∀ i, IsScalarTower 𝕜 (B i) (B i)] : IsScalarTower 𝕜 (lp B ∞) (lp B ∞) :=
  ⟨fun r f g => lp.ext <| smul_assoc (N := Π i, B i) (α := Π i, B i) r (⇑f) (⇑g)⟩

instance infty_smulCommClass {𝕜} [NormedRing 𝕜] [∀ i, Module 𝕜 (B i)] [∀ i, IsBoundedSMul 𝕜 (B i)]
    [∀ i, SMulCommClass 𝕜 (B i) (B i)] : SMulCommClass 𝕜 (lp B ∞) (lp B ∞) :=
  ⟨fun r f g => lp.ext <| smul_comm (N := Π i, B i) (α := Π i, B i) r (⇑f) (⇑g)⟩

section StarRing

variable [∀ i, StarRing (B i)] [∀ i, NormedStarGroup (B i)]

instance inftyStarRing : StarRing (lp B ∞) :=
  { lp.instStarAddMonoid with
    star_mul := fun _f _g => ext <| star_mul (R := Π i, B i) _ _ }

instance inftyCStarRing [∀ i, CStarRing (B i)] : CStarRing (lp B ∞) where
  norm_mul_self_le f := by
    rw [← sq, ← Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
    refine lp.norm_le_of_forall_le ‖star f * f‖.sqrt_nonneg fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (star f * f) i

end StarRing

end NonUnitalNormedRing

section NormedRing

variable {I : Type*} {B : I → Type*} [∀ i, NormedRing (B i)] [∀ i, NormOneClass (B i)]

theorem _root_.one_memℓp_infty : Memℓp (1 : Π i, B i) ∞ :=
  ⟨1, by rintro i ⟨i, rfl⟩; exact norm_one.le⟩

theorem _root_.Memℓp.infty_pow {f : Π i, B i} (hf : Memℓp f ∞) (n : ℕ) : Memℓp (f ^ n) ∞ := by
  induction n with
  | zero => simpa using one_memℓp_infty
  | succ n ih => simpa [pow_succ] using ih.infty_mul hf

theorem _root_.natCast_memℓp_infty (n : ℕ) : Memℓp (n : Π i, B i) ∞ := by
  simpa using (one_memℓp_infty (B := B)).nsmul n

theorem _root_.intCast_memℓp_infty (z : ℤ) : Memℓp (z : Π i, B i) ∞ := by
  simpa using (one_memℓp_infty (B := B)).zsmul z

instance : One (lp B ∞) := ⟨⟨1, one_memℓp_infty⟩⟩
instance : Pow (lp B ∞) ℕ := ⟨fun f n ↦ ⟨⇑f ^ n, f.memℓp.infty_pow n⟩⟩
instance : NatCast (lp B ∞) := ⟨fun n ↦ ⟨n, natCast_memℓp_infty n⟩⟩
instance : IntCast (lp B ∞) := ⟨fun z ↦ ⟨z, intCast_memℓp_infty z⟩⟩

instance : IsOneApply (lp B ∞) where
instance : IsPowApply ℕ (lp B ∞) where
instance : IsNatCastApply (lp B ∞) where
instance : IsIntCastApply (lp B ∞) where

instance inftyRing : Ring (lp B ∞) := fast_instance% FunLike.ring

variable (B) in
/-- The `𝕜`-subring of elements of `Π i : α, B i` whose `lp` norm is finite. This is `lp E ∞`,
with extra structure. -/
@[deprecated "use `(FunLike.coeRingHom (lp B ∞)).range`" (since := "2026-11-27")]
def _root_.lpInftySubring : Subring (Π i, B i) :=
  (FunLike.coeRingHom (lp B ∞)).range

@[deprecated (since := "2026-11-27")] alias infty_coeFn_one := FunLike.coe_one
@[deprecated (since := "2026-11-27")] alias infty_coeFn_pow := FunLike.coe_pow
@[deprecated (since := "2026-11-27")] alias infty_coeFn_natCast := FunLike.coe_natCast
@[deprecated (since := "2026-11-27")] alias infty_coeFn_intCast := FunLike.coe_intCast

instance [Nonempty I] : NormOneClass (lp B ∞) where
  norm_one := by simp_rw [lp.norm_eq_ciSup, one_apply, norm_one, ciSup_const]

instance inftyNormedRing : NormedRing (lp B ∞) :=
  { lp.inftyRing, lp.nonUnitalNormedRing with }

end NormedRing

section NormedCommRing

variable {I : Type*} {B : I → Type*} [∀ i, NormedCommRing (B i)] [∀ i, NormOneClass (B i)]

instance inftyNormedCommRing : NormedCommRing (lp B ∞) where
  mul_comm := mul_comm

end NormedCommRing

section Algebra

variable {I : Type*} {B : I → Type*}
variable [NormedField 𝕜] [∀ i, NormedRing (B i)] [∀ i, NormedAlgebra 𝕜 (B i)]
variable [∀ i, NormOneClass (B i)]

theorem _root_.algebraMap_memℓp_infty (k : 𝕜) : Memℓp (algebraMap 𝕜 (Π i, B i) k) ∞ := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (one_memℓp_infty.const_smul k : Memℓp (k • (1 : Π i, B i)) ∞)

instance : Algebra 𝕜 (lp B ∞) where
  toSMul := lp.instSMul
  algebraMap :=
    { toFun k := ⟨algebraMap 𝕜 (Π i, B i) k, algebraMap_memℓp_infty k⟩
      map_one' := ext <| map_one (algebraMap 𝕜 (Π i, B i))
      map_mul' _ _ := ext <| map_mul (algebraMap 𝕜 (Π i, B i)) _ _
      map_zero' := ext <| map_zero (algebraMap 𝕜 (Π i, B i))
      map_add' _ _ := ext <| map_add (algebraMap 𝕜 (Π i, B i)) _ _ }
  commutes' k f := ext <| Algebra.commutes (A := Π i, B i) k ⇑f
  smul_def' k f := ext <| Algebra.smul_def (A := Π i, B i) k ⇑f

@[simp]
lemma coe_algebraMap (k : 𝕜) : ⇑(algebraMap 𝕜 (lp B ∞) k) = algebraMap 𝕜 (Π i, B i) k :=
  rfl

variable (𝕜 B) in
/-- The `𝕜`-subalgebra of elements of `∀ i : α, B i` whose `lp` norm is finite. This is `lp E ∞`,
with extra structure. -/
@[deprecated "use `lp B ∞` directly" (since := "2026-11-27")]
def _root_.lpInftySubalgebra : Subalgebra 𝕜 (Π i, B i) where
  __ := (FunLike.coeRingHom (lp B ∞)).range
  algebraMap_mem' k := ⟨algebraMap 𝕜 (lp B ∞) k, rfl⟩

instance inftyNormedAlgebra : NormedAlgebra 𝕜 (lp B ∞) where
  norm_smul_le := norm_smul_le

end Algebra

end lp
