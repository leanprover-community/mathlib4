module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim

public section

open Filter Asymptotics Set Topology MeasureTheory

namespace Mathlib.Tactic.Integrability

theorem integrableAtFilter_inv_one_add_sq :
    IntegrableAtFilter (fun x : ℝ => (1 + x ^ 2)⁻¹) atTop :=
  integrable_inv_one_add_sq.integrableAtFilter _

theorem integrableAtFilter_atTop {s : ℝ} (hs : s + 1 < 0) :
    IntegrableAtFilter (fun x : ℝ => x ^ ((s - 1) / 2)) atTop :=
  integrableAtFilter_rpow_atTop_iff.2 (by linarith)

theorem integrableAtFilter_atTop_log {g : ℝ → ℝ} (h : IntegrableAtFilter g atTop) :
    IntegrableAtFilter (fun x : ℝ => x⁻¹ * g (Real.log x)) atTop := by
  obtain ⟨b, hb⟩ := integrableAtFilter_atTop_iff.1 h
  refine ⟨Ioi (Real.exp b), Ioi_mem_atTop _, (integrableOn_comp_log_Ioi g (Real.exp_pos b)).2 ?_⟩
  simpa using hb.mono_set Ioi_subset_Ici_self

theorem integrableAtFilter_atBot_neg {g : ℝ → ℝ} (h : IntegrableAtFilter g atTop) :
    IntegrableAtFilter (fun x : ℝ => g (-x)) atBot := by
  obtain ⟨s, hs, hg⟩ := h
  exact ⟨-s, tendsto_neg_atBot_atTop hs, hg.comp_neg⟩

theorem integrableAtFilter_nhdsGT_inv {g : ℝ → ℝ} (a : ℝ) (h : IntegrableAtFilter g atTop) :
    IntegrableAtFilter (fun x : ℝ => ((x - a) ^ 2)⁻¹ * g (x - a)⁻¹) (𝓝[>] a) := by
  obtain ⟨s, hs, hg⟩ := h
  have hlim : Tendsto (fun x => (x - a)⁻¹) (𝓝[>] a) atTop :=
    tendsto_inv_nhdsGT_zero.comp (by simp [Tendsto, map_subRight_nhdsGT])
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim hs)
  have hderiv : ∀ x ∈ Ioo a c,
      HasDerivWithinAt (fun x => (x - a)⁻¹) (-((x - a) ^ 2)⁻¹) (Ioo a c) x := fun x hx =>
    ((hasDerivAt_inv (sub_pos.2 hx.1).ne').comp_sub_const x a).hasDerivWithinAt
  have hg' := hg.mono_set (image_subset_iff.2 hcs)
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
    (inv_injective.comp sub_left_injective).injOn] at hg'
  exact ⟨Ioo a c, Ioo_mem_nhdsGT hc, by simpa using hg'⟩

theorem integrableAtFilter_nhdsLT_inv {g : ℝ → ℝ} (a : ℝ) (h : IntegrableAtFilter g atTop) :
    IntegrableAtFilter (fun x : ℝ => ((a - x) ^ 2)⁻¹ * g (a - x)⁻¹) (𝓝[<] a) := by
  obtain ⟨s, hs, hg⟩ := integrableAtFilter_nhdsGT_inv (-a) h
  exact ⟨-s, tendsto_neg_nhdsLT hs, by simpa [neg_add_eq_sub] using hg.comp_neg⟩

end Mathlib.Tactic.Integrability

end
