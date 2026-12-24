/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.EMetricSpace.MulOpposite
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Group actions by isometries

In this file we define two typeclasses:

* `IsIsometricSMul M X` says that `M` multiplicatively acts on a (pseudo extended) metric space
  `X` by isometries;
* `IsIsometricVAdd` is an additive version of `IsIsometricSMul`.

We also prove basic facts about isometric actions and define bundled isometries
`IsometryEquiv.constSMul`, `IsometryEquiv.mulLeft`, `IsometryEquiv.mulRight`,
`IsometryEquiv.divLeft`, `IsometryEquiv.divRight`, and `IsometryEquiv.inv`, as well as their
additive versions.

If `G` is a group, then `IsIsometricSMul G G` means that `G` has a left-invariant metric while
`IsIsometricSMul Gᵐᵒᵖ G` means that `G` has a right-invariant metric. For a commutative group,
these two notions are equivalent. A group with a right-invariant metric can be also represented as a
`NormedGroup`.
-/

@[expose] public section

open Set

open scoped ENNReal Pointwise

universe u v w

variable (M : Type u) (G : Type v) (X : Type w)
variable {E W P Q : Type*} [EDist E] [TopologicalSpace W]
  [WeakPseudoEMetricSpace W] [PseudoEMetricSpace P] [PseudoEMetricSpace Q]

/-- An additive action is isometric if each map `x ↦ c +ᵥ x` is an isometry. -/
class IsIsometricVAdd (X : Type w) [EDist X] [VAdd M X] : Prop where
  isometry_vadd (X) : ∀ c : M, Isometry ((c +ᵥ ·) : X → X)

/-- A multiplicative action is isometric if each map `x ↦ c • x` is an isometry. -/
@[to_additive]
class IsIsometricSMul (X : Type w) [EDist X] [SMul M X] : Prop where
  isometry_smul (X) : ∀ c : M, Isometry ((c • ·) : X → X)

export IsIsometricSMul (isometry_smul)
export IsIsometricVAdd (isometry_vadd)

@[to_additive]
instance (priority := 100) IsIsometricSMul.to_continuousConstSMul [SMul M P]
    [IsIsometricSMul M P] : ContinuousConstSMul M P :=
  ⟨fun c => (isometry_smul P c).continuous⟩

@[to_additive]
instance (priority := 100) IsIsometricSMul.opposite_of_comm [SMul M E] [SMul Mᵐᵒᵖ E]
    [IsCentralScalar M E] [IsIsometricSMul M E] : IsIsometricSMul Mᵐᵒᵖ E :=
  ⟨fun c x y => by simpa only [← op_smul_eq_smul] using! isometry_smul E c.unop x y⟩

variable {M G X}

section EMetric

variable [Group G] [MulAction G E] [IsIsometricSMul G E] [MulAction G W]
  [IsIsometricSMul G W]

@[to_additive (attr := simp)]
theorem edist_smul_left [SMul M E] [IsIsometricSMul M E] (c : M) (x y : E) :
    edist (c • x) (c • y) = edist x y :=
  isometry_smul E c x y

@[to_additive (attr := simp)]
theorem ediam_smul [SMul M W] [IsIsometricSMul M W] (c : M) (s : Set W) :
    Metric.ediam (c • s) = Metric.ediam s :=
  (isometry_smul _ _).ediam_image s

@[to_additive]
theorem isometry_mul_left [Mul E] [IsIsometricSMul E E] (a : E) : Isometry (a * ·) :=
  isometry_smul E a

@[to_additive (attr := simp)]
theorem edist_mul_left [Mul E] [IsIsometricSMul E E] (a b c : E) :
    edist (a * b) (a * c) = edist b c :=
  isometry_mul_left a b c

@[to_additive]
theorem isometry_mul_right [Mul E] [IsIsometricSMul Eᵐᵒᵖ E] (a : E) :
    Isometry fun x => x * a :=
  isometry_smul E (MulOpposite.op a)

@[to_additive (attr := simp)]
theorem edist_mul_right [Mul E] [IsIsometricSMul Eᵐᵒᵖ E] (a b c : E) :
    edist (a * c) (b * c) = edist a b :=
  isometry_mul_right c a b

@[to_additive (attr := simp)]
theorem edist_div_right [DivInvMonoid E] [IsIsometricSMul Eᵐᵒᵖ E]
    (a b c : E) : edist (a / c) (b / c) = edist a b := by
  simp only [div_eq_mul_inv, edist_mul_right]

@[to_additive (attr := simp)]
theorem edist_inv_inv [Group W] [IsIsometricSMul W W] [IsIsometricSMul Wᵐᵒᵖ W]
    (a b : W) : edist a⁻¹ b⁻¹ = edist a b := by
  rw [← edist_mul_left a, ← edist_mul_right _ _ b, mul_inv_cancel, one_mul, inv_mul_cancel_right,
    edist_comm]

@[to_additive]
theorem isometry_inv [Group W] [IsIsometricSMul W W] [IsIsometricSMul Wᵐᵒᵖ W] :
    Isometry (Inv.inv : W → W) :=
  edist_inv_inv

@[to_additive]
theorem edist_inv [Group W] [IsIsometricSMul W W] [IsIsometricSMul Wᵐᵒᵖ W]
    (x y : W) : edist x⁻¹ y = edist x y⁻¹ := by rw [← edist_inv_inv, inv_inv]

@[to_additive (attr := simp)]
theorem edist_div_left [Group W] [IsIsometricSMul W W] [IsIsometricSMul Wᵐᵒᵖ W]
    (a b c : W) : edist (a / b) (a / c) = edist b c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, edist_mul_left, edist_inv_inv]

namespace IsometryEquiv

/-- If a group `G` acts on `X` by isometries, then `IsometryEquiv.constSMul` is the isometry of
`X` given by multiplication of a constant element of the group. -/
@[to_additive (attr := simps! toEquiv apply) /-- If an additive group `G` acts on `X` by isometries,
then `IsometryEquiv.constVAdd` is the isometry of `X` given by addition of a constant element of the
group. -/]
def constSMul (c : G) : E ≃ᵢ E where
  toEquiv := MulAction.toPerm c
  isometry_toFun := isometry_smul E c

@[to_additive (attr := simp)]
theorem constSMul_symm (c : G) : (constSMul c : E ≃ᵢ E).symm = constSMul c⁻¹ :=
  ext fun _ => rfl

variable [Group E]

/-- Multiplication `y ↦ x * y` as an `IsometryEquiv`. -/
@[to_additive (attr := simps! apply toEquiv) /-- Addition `y ↦ x + y` as an `IsometryEquiv`. -/]
def mulLeft [IsIsometricSMul E E] (c : E) : E ≃ᵢ E where
  toEquiv := Equiv.mulLeft c
  isometry_toFun := edist_mul_left c

@[to_additive (attr := simp)]
theorem mulLeft_symm [IsIsometricSMul E E] (x : E) :
    (mulLeft x).symm = IsometryEquiv.mulLeft x⁻¹ :=
  constSMul_symm x

/-- Multiplication `y ↦ y * x` as an `IsometryEquiv`. -/
@[to_additive (attr := simps! apply toEquiv) /-- Addition `y ↦ y + x` as an `IsometryEquiv`. -/]
def mulRight [IsIsometricSMul Eᵐᵒᵖ E] (c : E) : E ≃ᵢ E where
  toEquiv := Equiv.mulRight c
  isometry_toFun a b := edist_mul_right a b c

@[to_additive (attr := simp)]
theorem mulRight_symm [IsIsometricSMul Eᵐᵒᵖ E] (x : E) : (mulRight x).symm = mulRight x⁻¹ :=
  ext fun _ => rfl

/-- Division `y ↦ y / x` as an `IsometryEquiv`. -/
@[to_additive (attr := simps! apply toEquiv) /-- Subtraction `y ↦ y - x` as an `IsometryEquiv`. -/]
def divRight [IsIsometricSMul Eᵐᵒᵖ E] (c : E) : E ≃ᵢ E where
  toEquiv := Equiv.divRight c
  isometry_toFun a b := edist_div_right a b c

@[to_additive (attr := simp)]
theorem divRight_symm [IsIsometricSMul Eᵐᵒᵖ E] (c : E) : (divRight c).symm = mulRight c :=
  ext fun _ => rfl

variable [Group W] [IsIsometricSMul W W] [IsIsometricSMul Wᵐᵒᵖ W]

/-- Division `y ↦ x / y` as an `IsometryEquiv`. -/
@[to_additive (attr := simps! apply symm_apply toEquiv)
  /-- Subtraction `y ↦ x - y` as an `IsometryEquiv`. -/]
def divLeft (c : W) : W ≃ᵢ W where
  toEquiv := Equiv.divLeft c
  isometry_toFun := edist_div_left c

variable (W)

/-- Inversion `x ↦ x⁻¹` as an `IsometryEquiv`. -/
@[to_additive (attr := simps! apply toEquiv) /-- Negation `x ↦ -x` as an `IsometryEquiv`. -/]
def inv : W ≃ᵢ W where
  toEquiv := Equiv.inv W
  isometry_toFun := edist_inv_inv

@[to_additive (attr := simp)] theorem inv_symm : (inv W).symm = inv W := rfl

end IsometryEquiv

namespace Metric

@[to_additive (attr := simp)]
theorem smul_eball (c : G) (x : W) (r : ℝ≥0∞) : c • eball x r = eball (c • x) r :=
  (IsometryEquiv.constSMul c).image_eball _ _

@[to_additive (attr := simp)]
theorem preimage_smul_eball (c : G) (x : W) (r : ℝ≥0∞) :
    (c • ·) ⁻¹' eball x r = eball (c⁻¹ • x) r := by
  rw [preimage_smul, smul_eball]

@[to_additive (attr := simp)]
theorem smul_closedEBall (c : G) (x : W) (r : ℝ≥0∞) :
    c • closedEBall x r = closedEBall (c • x) r :=
  (IsometryEquiv.constSMul c).image_closedEBall _ _

@[to_additive (attr := simp)]
theorem preimage_smul_closedEBall (c : G) (x : W) (r : ℝ≥0∞) :
    (c • ·) ⁻¹' closedEBall x r = closedEBall (c⁻¹ • x) r := by
  rw [preimage_smul, smul_closedEBall]

variable [Group W]

@[to_additive (attr := simp)]
theorem preimage_mul_left_eball [IsIsometricSMul W W] (a b : W) (r : ℝ≥0∞) :
    (a * ·) ⁻¹' eball b r = eball (a⁻¹ * b) r :=
  preimage_smul_eball a b r

@[to_additive (attr := simp)]
theorem preimage_mul_right_eball [IsIsometricSMul Wᵐᵒᵖ W] (a b : W) (r : ℝ≥0∞) :
    (fun x => x * a) ⁻¹' eball b r = eball (b / a) r := by
  rw [div_eq_mul_inv]
  exact preimage_smul_eball (MulOpposite.op a) b r

@[to_additive (attr := simp)]
theorem preimage_mul_left_closedEBall [IsIsometricSMul W W] (a b : W) (r : ℝ≥0∞) :
    (a * ·) ⁻¹' closedEBall b r = closedEBall (a⁻¹ * b) r :=
  preimage_smul_closedEBall a b r

@[to_additive (attr := simp)]
theorem preimage_mul_right_closedEBall [IsIsometricSMul Wᵐᵒᵖ W]
    (a b : W) (r : ℝ≥0∞) :
    (fun x => x * a) ⁻¹' closedEBall b r = closedEBall (b / a) r := by
  rw [div_eq_mul_inv]
  exact preimage_smul_closedEBall (MulOpposite.op a) b r

end Metric

end EMetric

@[to_additive (attr := simp)]
theorem dist_smul [PseudoMetricSpace X] [SMul M X] [IsIsometricSMul M X] (c : M) (x y : X) :
    dist (c • x) (c • y) = dist x y :=
  (isometry_smul X c).dist_eq x y

@[to_additive (attr := simp)]
theorem nnDist_smul [PseudoMetricSpace X] [SMul M X] [IsIsometricSMul M X] (c : M) (x y : X) :
    nnDist (c • x) (c • y) = nnDist x y :=
  (isometry_smul X c).nnDist_eq x y

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_smul := nnDist_smul

@[to_additive (attr := simp)]
theorem diam_smul [PseudoMetricSpace X] [SMul M X] [IsIsometricSMul M X] (c : M) (s : Set X) :
    Metric.diam (c • s) = Metric.diam s :=
  (isometry_smul _ _).diam_image s

@[to_additive (attr := simp)]
theorem dist_mul_left [PseudoMetricSpace M] [Mul M] [IsIsometricSMul M M] (a b c : M) :
    dist (a * b) (a * c) = dist b c :=
  dist_smul a b c

@[to_additive (attr := simp)]
theorem nnDist_mul_left [PseudoMetricSpace M] [Mul M] [IsIsometricSMul M M] (a b c : M) :
    nnDist (a * b) (a * c) = nnDist b c :=
  nnDist_smul a b c

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_mul_left := nnDist_mul_left

@[to_additive (attr := simp)]
theorem dist_mul_right [Mul M] [PseudoMetricSpace M] [IsIsometricSMul Mᵐᵒᵖ M] (a b c : M) :
    dist (a * c) (b * c) = dist a b :=
  dist_smul (MulOpposite.op c) a b

@[to_additive (attr := simp)]
theorem nnDist_mul_right [PseudoMetricSpace M] [Mul M] [IsIsometricSMul Mᵐᵒᵖ M] (a b c : M) :
    nnDist (a * c) (b * c) = nnDist a b :=
  nnDist_smul (MulOpposite.op c) a b

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_mul_right := nnDist_mul_right

@[to_additive (attr := simp)]
theorem dist_div_right [DivInvMonoid M] [PseudoMetricSpace M] [IsIsometricSMul Mᵐᵒᵖ M]
    (a b c : M) : dist (a / c) (b / c) = dist a b := by simp only [div_eq_mul_inv, dist_mul_right]

@[to_additive (attr := simp)]
theorem nnDist_div_right [DivInvMonoid M] [PseudoMetricSpace M] [IsIsometricSMul Mᵐᵒᵖ M]
    (a b c : M) : nnDist (a / c) (b / c) = nnDist a b := by
  simp only [div_eq_mul_inv, nnDist_mul_right]

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_div_right := nnDist_div_right

@[to_additive (attr := simp)]
theorem dist_inv_inv [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]
    [IsIsometricSMul Gᵐᵒᵖ G] (a b : G) : dist a⁻¹ b⁻¹ = dist a b :=
  (IsometryEquiv.inv G).dist_eq a b

@[to_additive (attr := simp)]
theorem nnDist_inv_inv [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]
    [IsIsometricSMul Gᵐᵒᵖ G] (a b : G) : nnDist a⁻¹ b⁻¹ = nnDist a b :=
  (IsometryEquiv.inv G).nnDist_eq a b

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_inv_inv := nnDist_inv_inv

@[to_additive (attr := simp)]
theorem dist_div_left [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]
    [IsIsometricSMul Gᵐᵒᵖ G] (a b c : G) : dist (a / b) (a / c) = dist b c := by
  simp [div_eq_mul_inv]

@[to_additive (attr := simp)]
theorem nnDist_div_left [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]
    [IsIsometricSMul Gᵐᵒᵖ G] (a b c : G) : nnDist (a / b) (a / c) = nnDist b c := by
  simp [div_eq_mul_inv]

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_div_left := nnDist_div_left

/-- If `G` acts isometrically on `X`, then the image of a bounded set in `X` under scalar
multiplication by `c : G` is bounded. See also `Bornology.IsBounded.smul₀` for a similar lemma about
normed spaces. -/
@[to_additive /-- Given an additive isometric action of `G` on `X`, the image of a bounded set in
`X` under translation by `c : G` is bounded. -/]
theorem Bornology.IsBounded.smul [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] {s : Set X}
    (hs : IsBounded s) (c : G) : IsBounded (c • s) :=
  (isometry_smul X c).lipschitzWith.isBounded_image hs

namespace Metric

variable [PseudoMetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]

@[to_additive (attr := simp)]
protected theorem smul_ball (c : G) (x : X) (r : ℝ) : c • ball x r = ball (c • x) r :=
  (IsometryEquiv.constSMul c).image_ball _ _

@[to_additive (attr := simp)]
theorem preimage_smul_ball (c : G) (x : X) (r : ℝ) : (c • ·) ⁻¹' ball x r = ball (c⁻¹ • x) r := by
  rw [preimage_smul, Metric.smul_ball]

@[to_additive (attr := simp)]
protected theorem smul_closedBall (c : G) (x : X) (r : ℝ) :
    c • closedBall x r = closedBall (c • x) r :=
  (IsometryEquiv.constSMul c).image_closedBall _ _

@[to_additive (attr := simp)]
theorem preimage_smul_closedBall (c : G) (x : X) (r : ℝ) :
    (c • ·) ⁻¹' closedBall x r = closedBall (c⁻¹ • x) r := by
  rw [preimage_smul, Metric.smul_closedBall]

@[to_additive (attr := simp)]
protected theorem smul_sphere (c : G) (x : X) (r : ℝ) : c • sphere x r = sphere (c • x) r :=
  (IsometryEquiv.constSMul c).image_sphere _ _

@[to_additive (attr := simp)]
theorem preimage_smul_sphere (c : G) (x : X) (r : ℝ) :
    (c • ·) ⁻¹' sphere x r = sphere (c⁻¹ • x) r := by rw [preimage_smul, Metric.smul_sphere]

variable [PseudoMetricSpace G]

@[to_additive (attr := simp)]
theorem preimage_mul_left_ball [IsIsometricSMul G G] (a b : G) (r : ℝ) :
    (a * ·) ⁻¹' ball b r = ball (a⁻¹ * b) r :=
  preimage_smul_ball a b r

@[to_additive (attr := simp)]
theorem preimage_mul_right_ball [IsIsometricSMul Gᵐᵒᵖ G] (a b : G) (r : ℝ) :
    (fun x => x * a) ⁻¹' ball b r = ball (b / a) r := by
  rw [div_eq_mul_inv]
  exact preimage_smul_ball (MulOpposite.op a) b r

@[to_additive (attr := simp)]
theorem preimage_mul_left_closedBall [IsIsometricSMul G G] (a b : G) (r : ℝ) :
    (a * ·) ⁻¹' closedBall b r = closedBall (a⁻¹ * b) r :=
  preimage_smul_closedBall a b r

@[to_additive (attr := simp)]
theorem preimage_mul_right_closedBall [IsIsometricSMul Gᵐᵒᵖ G] (a b : G) (r : ℝ) :
    (fun x => x * a) ⁻¹' closedBall b r = closedBall (b / a) r := by
  rw [div_eq_mul_inv]
  exact preimage_smul_closedBall (MulOpposite.op a) b r

end Metric

section Instances

variable [SMul M P] [IsIsometricSMul M P] [SMul M E] [IsIsometricSMul M E]
  [SMul M W] [IsIsometricSMul M W]

@[to_additive]
instance Prod.instIsIsometricSMul [SMul M Q] [IsIsometricSMul M Q] :
    IsIsometricSMul M (P × Q) :=
  ⟨fun c => (isometry_smul P c).prodMap (isometry_smul Q c)⟩

@[to_additive]
instance Prod.isIsometricSMul' [Mul P] [IsIsometricSMul P P] [Mul Q]
    [IsIsometricSMul Q Q] : IsIsometricSMul (P × Q) (P × Q) :=
  ⟨fun c => (isometry_smul P c.1).prodMap (isometry_smul Q c.2)⟩

@[to_additive]
instance Prod.isIsometricSMul'' [Mul P] [IsIsometricSMul Pᵐᵒᵖ P] [Mul Q]
    [IsIsometricSMul Qᵐᵒᵖ Q] : IsIsometricSMul (P × Q)ᵐᵒᵖ (P × Q) :=
  ⟨fun c => (isometry_mul_right c.unop.1).prodMap (isometry_mul_right c.unop.2)⟩

@[to_additive]
instance Units.isIsometricSMul [Monoid M] : IsIsometricSMul Mˣ E :=
  ⟨fun c => isometry_smul E (c : M)⟩

@[to_additive]
instance : IsIsometricSMul M Wᵐᵒᵖ :=
  ⟨fun c x y => by simpa only using! edist_smul_left c x.unop y.unop⟩

@[to_additive]
instance ULift.isIsometricSMul : IsIsometricSMul (ULift M) P :=
  ⟨fun c => by simpa only using! isometry_smul P c.down⟩

@[to_additive]
instance ULift.isIsometricSMul' : IsIsometricSMul M (ULift P) :=
  ⟨fun c x y => by simpa only using! edist_smul_left c x.down y.down⟩

@[to_additive]
instance {ι} {X : ι → Type*} [Fintype ι] [∀ i, SMul M (X i)] [∀ i, EDist (X i)]
    [∀ i, IsIsometricSMul M (X i)] : IsIsometricSMul M (∀ i, X i) :=
  ⟨fun c => .piMap (fun _ => (c • ·)) fun i => isometry_smul (X i) c⟩

@[to_additive]
instance Pi.isIsometricSMul' {ι} {M X : ι → Type*} [Fintype ι] [∀ i, SMul (M i) (X i)]
    [∀ i, EDist (X i)] [∀ i, IsIsometricSMul (M i) (X i)] :
    IsIsometricSMul (∀ i, M i) (∀ i, X i) :=
  ⟨fun c => .piMap (fun i => (c i • ·)) fun _ => isometry_smul _ _⟩

@[to_additive]
instance Pi.isIsometricSMul'' {ι} {M : ι → Type*} [Fintype ι] [∀ i, Mul (M i)]
    [∀ i, EDist (M i)] [∀ i, IsIsometricSMul (M i)ᵐᵒᵖ (M i)] :
    IsIsometricSMul (∀ i, M i)ᵐᵒᵖ (∀ i, M i) :=
  ⟨fun c => .piMap (fun i (x : M i) => x * c.unop i) fun _ => isometry_mul_right _⟩

instance Additive.isIsIsometricVAdd : IsIsometricVAdd (Additive M) E :=
  ⟨fun c => isometry_smul E c.toMul⟩

instance Additive.isIsIsometricVAdd' [Mul E] [IsIsometricSMul E E] :
    IsIsometricVAdd (Additive E) (Additive E) :=
  ⟨fun c x y => edist_smul_left c.toMul x.toMul y.toMul⟩

instance Additive.isIsIsometricVAdd'' [Mul E] [IsIsometricSMul Eᵐᵒᵖ E] :
    IsIsometricVAdd (Additive E)ᵃᵒᵖ (Additive E) :=
  ⟨fun c x y => edist_smul_left (MulOpposite.op c.unop.toMul) x.toMul y.toMul⟩

instance Multiplicative.isIsometricSMul {M E} [VAdd M E] [EDist E]
    [IsIsometricVAdd M E] : IsIsometricSMul (Multiplicative M) E :=
  ⟨fun c => isometry_vadd E c.toAdd⟩

instance Multiplicative.isIsometricSMul' [Add E] [IsIsometricVAdd E E] :
    IsIsometricSMul (Multiplicative E) (Multiplicative E) :=
  ⟨fun c x y => edist_vadd_left c.toAdd x.toAdd y.toAdd⟩

instance Multiplicative.isIsIsometricVAdd'' [Add E] [IsIsometricVAdd Eᵃᵒᵖ E] :
    IsIsometricSMul (Multiplicative E)ᵐᵒᵖ (Multiplicative E) :=
  ⟨fun c x y => edist_vadd_left (AddOpposite.op c.unop.toAdd) x.toAdd y.toAdd⟩

end Instances
