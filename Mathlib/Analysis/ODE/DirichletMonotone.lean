/-
Copyright (c) 2026 Zhuxuan Xiong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuxuan Xiong
-/
module

public import Mathlib.Analysis.ODE.Dirichlet
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Dini

/-!
# Monotone iteration for the semilinear Dirichlet problem

For `u'' x = f x (u x)` on a nondegenerate interval, the Dirichlet step freezes the source at
the previous iterate. If `f x` is antitone between the barriers for `x ∈ Ioo a b`, this step
preserves order on `Icc a b`. Starting at a lower and an upper solution gives uniform convergence
to the least and greatest solutions between them. The lower solution satisfies
`f x (α x) ≤ α'' x`, and the upper solution satisfies the reverse inequality.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ODE

variable {a b u₀ u₁ : ℝ} {f : ℝ → ℝ → ℝ} {α β : ℝ → ℝ}

/-- One step of Dirichlet iteration: solve the linear problem with source `x ↦ f x (u x)`. -/
@[expose] noncomputable def dirichletStep (a b : ℝ) (f : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ)
    (u : ℝ → ℝ) : ℝ → ℝ :=
  dirichletSolution a b (fun x ↦ f x (u x)) u₀ u₁

/-- A classical solution of the scalar semilinear Dirichlet problem. Differentiability is
required only in the interior. -/
@[expose] def IsSemilinearDirichletSolution (a b : ℝ) (f : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ)
    (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧ DifferentiableOn ℝ u (Ioo a b) ∧
    (∀ x ∈ Ioo a b, HasDerivAt (deriv u) (f x (u x)) x) ∧ u a = u₀ ∧ u b = u₁

private theorem isCompact_band (hα : ContinuousOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b)) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)} := by
  obtain ⟨l, hl⟩ := isCompact_Icc.bddBelow_image hα
  obtain ⟨r, hr⟩ := isCompact_Icc.bddAbove_image hβ
  let s := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc a b
  have hs : IsClosed s := isClosed_Icc.preimage continuous_fst
  have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) s (Icc a b) := fun _ h ↦ h
  have hl' := hs.isClosed_le (hα.comp continuousOn_fst hfst) continuousOn_snd
  have hr' := hs.isClosed_le continuousOn_snd (hβ.comp continuousOn_fst hfst)
  apply ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := l) (b := r))).of_isClosed_subset
  · convert hl'.inter hr' using 1
    ext p
    simp only [s, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc]
    tauto
  · rintro ⟨x, y⟩ ⟨hx, hxy⟩
    exact ⟨hx, (hl (mem_image_of_mem α hx)).trans hxy.1,
      hxy.2.trans (hr (mem_image_of_mem β hx))⟩

private theorem lipschitzOnWith_dirichletSolution (hab : a < b) {g : ℝ → ℝ} {M : ℝ≥0}
    (hg : ContinuousOn g (Icc a b)) (hM : ∀ x ∈ Icc a b, ‖g x‖ ≤ M) :
    LipschitzOnWith (M * ⟨b - a, sub_nonneg.mpr hab.le⟩ + ‖(u₁ - u₀) / (b - a)‖₊)
      (dirichletSolution a b g u₀ u₁) (Icc a b) := by
  let v := dirichletSolution a b g u₀ u₁
  let d := derivWithin v (Icc a b)
  have hv : DifferentiableOn ℝ v (Icc a b) := fun _ hx ↦
    (hasDerivWithinAt_dirichletSolution hg hx).differentiableWithinAt
  obtain ⟨c, hc, hcv⟩ := exists_deriv_eq_slope v hab hv.continuousOn (hv.mono Ioo_subset_Icc_self)
  have hd : d c = (u₁ - u₀) / (b - a) := by
    change derivWithin v (Icc a b) c = _
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2), hcv]
    simp [v, hab.ne]
  refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hv fun x hx ↦ ?_
  have hc' := Ioo_subset_Icc_self hc
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ hasDerivWithinAt_derivWithin_dirichletSolution (u₀ := u₀) (u₁ := u₁) hab hg hy)
    hM hc' hx
  change ‖d x‖ ≤ M * (b - a) + ‖(u₁ - u₀) / (b - a)‖
  rw [← hd]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add_left (h.trans ?_) _)
  exact mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using Real.dist_le_of_mem_Icc hx hc') M.coe_nonneg

private theorem tendstoUniformlyOn_primitive (hab : a ≤ b) {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hG : ∀ n, ContinuousOn (G n) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : TendstoUniformlyOn G g atTop (Icc a b)) :
    TendstoUniformlyOn (fun n x ↦ ∫ t in a..x, G n t) (fun x ↦ ∫ t in a..x, g t)
      atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε / (b - a + 1)) (div_pos hε (by linarith))] with n hn x hx
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((hg.mono hs).intervalIntegrable_of_Icc hx.1) (((hG n).mono hs).intervalIntegrable_of_Icc hx.1)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε / (b - a + 1)) (fun t ht ↦ ?_)).trans_lt ?_
  · rw [uIoc_of_le hx.1] at ht
    simpa only [dist_eq_norm] using (hn t (hs (Ioc_subset_Icc_self ht))).le
  · rw [abs_of_nonneg (sub_nonneg.mpr hx.1), div_mul_eq_mul_div,
      div_lt_iff₀ (by linarith)]
    exact mul_lt_mul_of_pos_left (by linarith [hx.2]) hε

private theorem tendsto_dirichletSolution (hab : a ≤ b) {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hG : ∀ n, ContinuousOn (G n) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : TendstoUniformlyOn G g atTop (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    Tendsto (fun n ↦ dirichletSolution a b (G n) u₀ u₁ x) atTop
      (𝓝 (dirichletSolution a b g u₀ u₁ x)) := by
  have hc {v : ℝ → ℝ} (hv : ContinuousOn v (Icc a b)) :
      ContinuousOn (fun x ↦ ∫ t in a..x, v t) (Icc a b) := by
    rw [← uIcc_of_le hab] at hv ⊢
    exact intervalIntegral.continuousOn_primitive_interval (hv.integrableOn_compact isCompact_uIcc)
  have hh := tendstoUniformlyOn_primitive hab (fun n ↦ hc (hG n)) (hc hg)
    (tendstoUniformlyOn_primitive hab hG hg h)
  simpa only [dirichletSolution] using (tendsto_const_nhds.add (hh.tendsto_at hx)).add
    (tendsto_const_nhds.smul (tendsto_const_nhds.sub (hh.tendsto_at (right_mem_Icc.mpr hab))))

variable (hα : ContinuousOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b))
  (hαβ : ∀ x ∈ Icc a b, α x ≤ β x)
  (hf : ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)})
  (hanti : ∀ x ∈ Ioo a b, AntitoneOn (f x) (Icc (α x) (β x)))

include hα hβ hαβ hf hanti in
/-- Starting from an ordered pair of barriers for the Dirichlet step, the lower iterates increase
and the upper iterates decrease, staying between the barriers. They converge uniformly on the
closed interval to its least and greatest classical solutions between the barriers.
Antitonicity of `f x` between the barriers is required only for `x ∈ Ioo a b`. -/
theorem exists_extremal_semilinearDirichletSolution_of_le_dirichletStep (hab : a < b)
    (hlo : ∀ x ∈ Icc a b, α x ≤ dirichletStep a b f u₀ u₁ α x)
    (hhi : ∀ x ∈ Icc a b, dirichletStep a b f u₀ u₁ β x ≤ β x) :
    ∃ l r, IsSemilinearDirichletSolution a b f u₀ u₁ l ∧
      IsSemilinearDirichletSolution a b f u₀ u₁ r ∧
      TendstoUniformlyOn (fun n ↦ (dirichletStep a b f u₀ u₁)^[n] α) l atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n ↦ (dirichletStep a b f u₀ u₁)^[n] β) r atTop (Icc a b) ∧
      (∀ x ∈ Icc a b, Monotone (fun n ↦ (dirichletStep a b f u₀ u₁)^[n] α x) ∧
        Antitone (fun n ↦ (dirichletStep a b f u₀ u₁)^[n] β x) ∧
        ∀ n, α x ≤ (dirichletStep a b f u₀ u₁)^[n] α x ∧
          (dirichletStep a b f u₀ u₁)^[n] α x ≤ (dirichletStep a b f u₀ u₁)^[n] β x ∧
          (dirichletStep a b f u₀ u₁)^[n] β x ≤ β x) ∧
      (∀ x ∈ Icc a b, α x ≤ l x ∧ l x ≤ r x ∧ r x ≤ β x) ∧
      ∀ u, IsSemilinearDirichletSolution a b f u₀ u₁ u →
        (∀ x ∈ Icc a b, u x ∈ Icc (α x) (β x)) → ∀ x ∈ Icc a b, l x ≤ u x ∧ u x ≤ r x := by
  let T := dirichletStep a b f u₀ u₁
  let B := {w : ℝ → ℝ | ContinuousOn w (Icc a b) ∧ ∀ x ∈ Icc a b, w x ∈ Icc (α x) (β x)}
  have hαB : α ∈ B := ⟨hα, fun x hx ↦ ⟨le_rfl, hαβ x hx⟩⟩
  have hβB : β ∈ B := ⟨hβ, fun x hx ↦ ⟨hαβ x hx, le_rfl⟩⟩
  have hsource {w} (hw : w ∈ B) : ContinuousOn (fun x ↦ f x (w x)) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk hw.1) (fun x hx ↦ ⟨hx, hw.2 x hx⟩)
  have hmono {w z} (hw : w ∈ B) (hz : z ∈ B) (h : ∀ x ∈ Icc a b, w x ≤ z x) :
      ∀ x ∈ Icc a b, T w x ≤ T z x :=
    fun x hx ↦ dirichletSolution_le_dirichletSolution (hsource hw) (hsource hz)
      (fun y hy ↦ let hy' := Ioo_subset_Icc_self hy
        hanti y hy (hw.2 y hy') (hz.2 y hy') (h y hy')) le_rfl le_rfl hx
  have hmap : MapsTo T B B := fun w hw ↦ ⟨continuousOn_dirichletSolution (hsource hw),
    fun x hx ↦ ⟨(hlo x hx).trans (hmono hαB hw (fun y hy ↦ (hw.2 y hy).1) x hx),
      (hmono hw hβB (fun y hy ↦ (hw.2 y hy).2) x hx).trans (hhi x hx)⟩⟩
  let L n := T^[n] α
  let R n := T^[n] β
  have hL n : L n ∈ B := hmap.iterate n hαB
  have hR n : R n ∈ B := hmap.iterate n hβB
  have hstep {v w} (hv : v ∈ B) (hw : w ∈ B) (hvw : ∀ x ∈ Icc a b, v x ≤ w x)
      (n : ℕ) : ∀ x ∈ Icc a b, T^[n] v x ≤ T^[n] w x := by
    induction n with
    | zero => exact hvw
    | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using
        hmono (hmap.iterate n hv) (hmap.iterate n hw) ih
  have hLm x (hx : x ∈ Icc a b) : Monotone (fun n ↦ L n x) :=
    monotone_nat_of_le_succ fun n ↦ by
      simpa only [L, Function.iterate_succ_apply] using hstep hαB (hmap hαB) hlo n x hx
  have hRm x (hx : x ∈ Icc a b) : Antitone (fun n ↦ R n x) :=
    antitone_nat_of_succ_le fun n ↦ by
      simpa only [R, Function.iterate_succ_apply] using hstep (hmap hβB) hβB hhi n x hx
  obtain ⟨M, hM⟩ := (isCompact_band hα hβ).exists_bound_of_continuousOn hf
  let K := M.toNNReal * ⟨b - a, sub_nonneg.mpr hab.le⟩ + ‖(u₁ - u₀) / (b - a)‖₊
  have hLip {w} (hw : w ∈ B) : LipschitzOnWith K (T w) (Icc a b) :=
    lipschitzOnWith_dirichletSolution hab (hsource hw) fun x hx ↦
      (hM (x, w x) ⟨hx, hw.2 x hx⟩).trans (Real.le_coe_toNNReal M)
  have hlimit {V : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (hV : ∀ n, V n ∈ B)
      (hnext : ∀ n, V (n + 1) = T (V n))
      (hpt : ∀ x ∈ Icc a b, Tendsto (fun n ↦ V n x) atTop (𝓝 (v x))) : v ∈ B := by
    refine ⟨LipschitzOnWith.continuousOn (K := K) ?_, fun x hx ↦
      isClosed_Icc.mem_of_tendsto (hpt x hx) (Eventually.of_forall fun n ↦ (hV n).2 x hx)⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have ht := tendsto_add_atTop_nat 1
    refine le_of_tendsto (((hpt x hx).comp ht).dist ((hpt y hy).comp ht)) (Eventually.of_forall ?_)
    intro n
    change dist (V (n + 1) x) (V (n + 1) y) ≤ K * dist x y
    rw [hnext]
    exact (hLip (hV n)).dist_le_mul x hx y hy
  let l x := ⨆ n, L n x
  let r x := ⨅ n, R n x
  have hlt x (hx : x ∈ Icc a b) : Tendsto (fun n ↦ L n x) atTop (𝓝 (l x)) :=
    tendsto_atTop_ciSup (hLm x hx) ⟨β x, by rintro _ ⟨n, rfl⟩; exact ((hL n).2 x hx).2⟩
  have hrt x (hx : x ∈ Icc a b) : Tendsto (fun n ↦ R n x) atTop (𝓝 (r x)) :=
    tendsto_atTop_ciInf (hRm x hx) ⟨α x, by rintro _ ⟨n, rfl⟩; exact ((hR n).2 x hx).1⟩
  have hLs n : L (n + 1) = T (L n) := Function.iterate_succ_apply' T n α
  have hRs n : R (n + 1) = T (R n) := Function.iterate_succ_apply' T n β
  have hl := hlimit hL hLs hlt
  have hr := hlimit hR hRs hrt
  have hLu := Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (fun n ↦ (hL n).1) hLm hl.1 hlt
  have hRu := Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (fun n ↦ (hR n).1) hRm hr.1 hrt
  have hsolve {V : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (hV : ∀ n, V n ∈ B) (hv : v ∈ B)
      (hnext : ∀ n, V (n + 1) = T (V n)) (ht : TendstoUniformlyOn V v atTop (Icc a b)) :
      IsSemilinearDirichletSolution a b f u₀ u₁ v := by
    have hs : TendstoUniformlyOn (fun n x ↦ f x (V n x)) (fun x ↦ f x (v x)) atTop (Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_band hα hβ).uniformContinuousOn_of_continuous hf) ε hε
      filter_upwards [ht δ hδ] with n hn x hx
      exact hδ' (x, v x) ⟨hx, hv.2 x hx⟩ (x, V n x) ⟨hx, (hV n).2 x hx⟩ (by
        simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hn x hx)
    refine ⟨hv.1, (eqOn_dirichletSolution_iff hab (hsource hv) hv.1).mp ?_⟩
    intro x hx
    have ht' : Tendsto (fun n ↦ V (n + 1) x) atTop (𝓝 (v x)) :=
      (ht.tendsto_at hx).comp (tendsto_add_atTop_nat 1)
    simp only [hnext] at ht'
    exact tendsto_nhds_unique ht'
      (tendsto_dirichletSolution hab.le (fun n ↦ hsource (hV n)) (hsource hv) hs hx)
  refine ⟨l, r, hsolve hL hl hLs hLu, hsolve hR hr hRs hRu, hLu, hRu,
    fun x hx ↦ ⟨hLm x hx, hRm x hx,
      fun n ↦ ⟨((hL n).2 x hx).1, hstep hαB hβB hαβ n x hx, ((hR n).2 x hx).2⟩⟩,
    fun x hx ↦ ⟨(hl.2 x hx).1, le_of_tendsto_of_tendsto' (hlt x hx) (hrt x hx)
      (fun n ↦ hstep hαB hβB hαβ n x hx), (hr.2 x hx).2⟩, ?_⟩
  intro u hu hb x hx
  have huB : u ∈ B := ⟨hu.1, hb⟩
  have hfix : EqOn u (T u) (Icc a b) := (eqOn_dirichletSolution_iff hab (hsource huB) hu.1).mpr hu.2
  have hu' (n : ℕ) : ∀ y ∈ Icc a b, L n y ≤ u y ∧ u y ≤ R n y := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      intro y hy
      rw [hLs, hRs, hfix hy]
      exact ⟨hmono (hL n) huB (fun t ht ↦ (ih t ht).1) y hy,
        hmono huB (hR n) (fun t ht ↦ (ih t ht).2) y hy⟩
  exact ⟨le_of_tendsto' (hlt x hx) fun n ↦ (hu' n x hx).1,
    ge_of_tendsto' (hrt x hx) fun n ↦ (hu' n x hx).2⟩

private theorem le_of_deriv2_le {v w : ℝ → ℝ} (hv : ContinuousOn v (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hv' : DifferentiableOn ℝ v (Ioo a b))
    (hw' : DifferentiableOn ℝ w (Ioo a b)) (hv'' : DifferentiableOn ℝ (deriv v) (Ioo a b))
    (hw'' : DifferentiableOn ℝ (deriv w) (Ioo a b))
    (h : ∀ x ∈ Ioo a b, deriv (deriv w) x ≤ deriv (deriv v) x)
    (ha : v a ≤ w a) (hb : v b ≤ w b) {x : ℝ} (hx : x ∈ Icc a b) : v x ≤ w x := by
  have heq : EqOn (deriv (v - w)) (deriv v - deriv w) (Ioo a b) := fun y hy ↦
    (((hv' y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt.sub
      ((hw' y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt).deriv
  have hconv : ConvexOn ℝ (Icc a b) (v - w) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc a b) (hv.sub hw)
    · simpa only [interior_Icc] using hv'.sub hw'
    · rw [interior_Icc]
      exact (hv''.sub hw'').congr heq
    · rw [interior_Icc]
      intro y hy
      have hy' := Ioo_mem_nhds hy.1 hy.2
      have hh : HasDerivAt (deriv (v - w)) (deriv (deriv v) y - deriv (deriv w) y) y :=
        (((hv'' y hy).differentiableAt hy').hasDerivAt.sub
          ((hw'' y hy).differentiableAt hy').hasDerivAt).congr_of_eventuallyEq
          (Filter.mem_of_superset hy' fun z hz ↦ show deriv (v - w) z = _ from heq hz)
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, hh.deriv, sub_nonneg]
        using h y hy
  exact sub_nonpos.mp ((hconv.le_max_of_mem_Icc ⟨le_rfl, hx.1.trans hx.2⟩
    ⟨hx.1.trans hx.2, le_rfl⟩ hx).trans (max_le (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)))

/-- A differential lower solution lies below its Dirichlet step. At a singleton interval,
only the left boundary inequality is used. -/
theorem le_dirichletStep_of_le_deriv2 (hα : ContinuousOn α (Icc a b))
    (hf : ContinuousOn (fun x ↦ f x (α x)) (Icc a b)) (hα' : DifferentiableOn ℝ α (Ioo a b))
    (hα'' : DifferentiableOn ℝ (deriv α) (Ioo a b))
    (h : ∀ x ∈ Ioo a b, f x (α x) ≤ deriv (deriv α) x)
    (ha : α a ≤ u₀) (hb : α b ≤ u₁) {x : ℝ} (hx : x ∈ Icc a b) :
    α x ≤ dirichletStep a b f u₀ u₁ α x := by
  by_cases hab : a = b
  · subst b
    obtain rfl : x = a := hx.2.antisymm hx.1
    simpa only [dirichletStep, dirichletSolution_left] using ha
  exact le_of_deriv2_le hα (continuousOn_dirichletSolution hf) hα'
    (fun y hy ↦ (hasDerivAt_dirichletSolution hf hy).differentiableAt.differentiableWithinAt) hα''
    (fun y hy ↦ (hasDerivAt_deriv_dirichletSolution hf hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ ((hasDerivAt_deriv_dirichletSolution hf hy).deriv).le.trans (h y hy))
    (by simpa using ha) (by simpa [hab] using hb) hx

/-- A differential upper solution lies above its Dirichlet step. At a singleton interval,
only the left boundary inequality is used. -/
theorem dirichletStep_le_of_deriv2_le (hβ : ContinuousOn β (Icc a b))
    (hf : ContinuousOn (fun x ↦ f x (β x)) (Icc a b)) (hβ' : DifferentiableOn ℝ β (Ioo a b))
    (hβ'' : DifferentiableOn ℝ (deriv β) (Ioo a b))
    (h : ∀ x ∈ Ioo a b, deriv (deriv β) x ≤ f x (β x))
    (ha : u₀ ≤ β a) (hb : u₁ ≤ β b) {x : ℝ} (hx : x ∈ Icc a b) :
    dirichletStep a b f u₀ u₁ β x ≤ β x := by
  by_cases hab : a = b
  · subst b
    obtain rfl : x = a := hx.2.antisymm hx.1
    simpa only [dirichletStep, dirichletSolution_left] using ha
  exact le_of_deriv2_le (continuousOn_dirichletSolution hf) hβ
    (fun y hy ↦ (hasDerivAt_dirichletSolution hf hy).differentiableAt.differentiableWithinAt) hβ'
    (fun y hy ↦ (hasDerivAt_deriv_dirichletSolution hf hy).differentiableAt.differentiableWithinAt)
    hβ''
    (fun y hy ↦ (h y hy).trans ((hasDerivAt_deriv_dirichletSolution hf hy).deriv).ge)
    (by simpa using ha) (by simpa [hab] using hb) hx

include hα hβ hαβ hf hanti in
/-- Ordered differential lower and upper solutions bound a least and a greatest classical
solution of the semilinear Dirichlet problem. The antitonicity between the barriers is needed
only at interior points. -/
theorem exists_extremal_semilinearDirichletSolution (hab : a < b)
    (hα' : DifferentiableOn ℝ α (Ioo a b)) (hα'' : DifferentiableOn ℝ (deriv α) (Ioo a b))
    (hβ' : DifferentiableOn ℝ β (Ioo a b)) (hβ'' : DifferentiableOn ℝ (deriv β) (Ioo a b))
    (hlo : ∀ x ∈ Ioo a b, f x (α x) ≤ deriv (deriv α) x)
    (hhi : ∀ x ∈ Ioo a b, deriv (deriv β) x ≤ f x (β x))
    (ha : u₀ ∈ Icc (α a) (β a)) (hb : u₁ ∈ Icc (α b) (β b)) :
    ∃ l r, IsSemilinearDirichletSolution a b f u₀ u₁ l ∧
      IsSemilinearDirichletSolution a b f u₀ u₁ r ∧
      (∀ x ∈ Icc a b, α x ≤ l x ∧ l x ≤ r x ∧ r x ≤ β x) ∧
      ∀ u, IsSemilinearDirichletSolution a b f u₀ u₁ u →
        (∀ x ∈ Icc a b, u x ∈ Icc (α x) (β x)) → ∀ x ∈ Icc a b, l x ≤ u x ∧ u x ≤ r x := by
  obtain ⟨l, r, hls, hrs, _, _, _, hband, hext⟩ :=
    exists_extremal_semilinearDirichletSolution_of_le_dirichletStep hα hβ hαβ hf hanti hab
      (fun x hx ↦ le_dirichletStep_of_le_deriv2 hα (hf.comp (continuousOn_id.prodMk hα)
        (fun y hy ↦ ⟨hy, le_rfl, hαβ y hy⟩)) hα' hα'' hlo ha.1 hb.1 hx)
      (fun x hx ↦ dirichletStep_le_of_deriv2_le hβ (hf.comp (continuousOn_id.prodMk hβ)
        (fun y hy ↦ ⟨hy, hαβ y hy, le_rfl⟩)) hβ' hβ'' hhi ha.2 hb.2 hx)
  exact ⟨l, r, hls, hrs, hband, hext⟩

include hα hβ hαβ hf hanti in
/-- Existence of a classical solution between ordered differential lower and upper solutions,
with antitonicity between the barriers required only at interior points. -/
theorem exists_semilinearDirichletSolution (hab : a < b)
    (hα' : DifferentiableOn ℝ α (Ioo a b)) (hα'' : DifferentiableOn ℝ (deriv α) (Ioo a b))
    (hβ' : DifferentiableOn ℝ β (Ioo a b)) (hβ'' : DifferentiableOn ℝ (deriv β) (Ioo a b))
    (hlo : ∀ x ∈ Ioo a b, f x (α x) ≤ deriv (deriv α) x)
    (hhi : ∀ x ∈ Ioo a b, deriv (deriv β) x ≤ f x (β x))
    (ha : u₀ ∈ Icc (α a) (β a)) (hb : u₁ ∈ Icc (α b) (β b)) :
    ∃ u, IsSemilinearDirichletSolution a b f u₀ u₁ u ∧
      ∀ x ∈ Icc a b, u x ∈ Icc (α x) (β x) := by
  obtain ⟨l, r, hl, _, h, _⟩ :=
    exists_extremal_semilinearDirichletSolution hα hβ hαβ hf hanti hab
      hα' hα'' hβ' hβ'' hlo hhi ha hb
  exact ⟨l, hl, fun x hx ↦ ⟨(h x hx).1, (h x hx).2.1.trans (h x hx).2.2⟩⟩

end ODE
