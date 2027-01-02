/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Projectivization

import Mathlib.Analysis.Normed.Field.ProperSpace

/-!
# Topology of projective space over normed fields

We show that the projective space associated to a finite-dimensional vector space over
a locally compact field is second countable and compact. Moreover, if the vector space is
Hausdorff then the projective space also is.
-/

public section

open Filter Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V]

instance [FiniteDimensional 𝕜 V] : SecondCountableTopology (ℙ 𝕜 V) := by
  have : SecondCountableTopology V := .of_finiteDimensional 𝕜 V
  infer_instance

instance [FiniteDimensional 𝕜 V] : CompactSpace (ℙ 𝕜 V) := by
  /- To prove compactness of projective space, we write it as the image of a compact shell
  in the vector space. As we are not assuming that the space `V` is Hausdorff nor normed,
  we instead use a shell in the normed space `E` built with the sup norm using a basis of `V`. -/
  have : ProperSpace 𝕜 := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace 𝕜
  let b := Module.finBasis 𝕜 V
  let E := Fin (Module.finrank 𝕜 V) → 𝕜
  let e : E ≃ₗ[𝕜] V := b.equivFun.symm
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hcpos : 0 < ‖c‖ := zero_lt_one.trans hc
  let S : Set E := (fun x : E ↦ ‖x‖) ⁻¹' Set.Icc (1 : ℝ) ‖c‖
  have hSclosed : IsClosed S := isClosed_Icc.preimage continuous_norm
  have hSsubset : S ⊆ Metric.closedBall (0 : E) ‖c‖ :=
    fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hS : IsCompact S := (isCompact_closedBall (0 : E) ‖c‖).of_isClosed_subset hSclosed hSsubset
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f (x : S) : ℙ 𝕜 V :=
    Projectivization.mk 𝕜 (e x.val) (by simpa using zero_lt_one.trans_le x.property.1)
  have hfsurj : Function.Surjective f := by
    apply Projectivization.ind
    intro v hv_ne
    let x : E := e.symm v
    have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (by simpa [x] using congrArg e h0)
    obtain ⟨d, -, hd_lt, hd_ge, -⟩ :=
      rescale_to_shell (x := x) (c := c) (ε := ‖c‖) hc hcpos hx_ne
    refine ⟨⟨d • x, by simpa [hcpos.ne'] using hd_ge, hd_lt.le⟩, ?_⟩
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨d, by rw [map_smul, show e x = v by simp [x]]⟩
  rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr hfsurj]
  exact isCompact_range (Projectivization.continuous_mk (he_cont.comp continuous_subtypeVal) _)

instance [T2Space V] : T2Space (ℙ 𝕜 V) := by
  /- It suffices to prove that the set of pairs `(q, p)` in `V\{0} × V\{0}` for which there
  exists `a` with `q = a p` is closed. Assume `qₙ = aₙ pₙ` and `qₙ → v` and `pₙ → w`.
  If `aₙ` has a subsequence converging to a limit `a`, then `v = a w` and we are done.
  Otherwise, `aₙ` tends to infinity, by local compactness. Therefore, `aₙ⁻¹` tends to `0`.
  Passing to the limit in `pₙ = aₙ⁻¹ qₙ`, we get `w = 0 • v = 0`, a contradiction.

  We write this proof using ultrafilters as we are not assuming that the space is
  first-countable. -/
  classical
  have : ProperSpace 𝕜 := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace 𝕜
  rw [t2Space_iff_of_isOpenQuotientMap Projectivization.isOpenQuotientMap_mk']
  let X := {v : V // v ≠ 0}
  have hker : {q : X × X | Projectivization.mk' 𝕜 q.1 = Projectivization.mk' 𝕜 q.2} =
      {q : X × X | ∃ a : 𝕜, a • q.2.val = q.1.val} := by
    ext q
    simp only [Set.mem_ofPred_eq, Projectivization.mk'_eq_mk,
      Projectivization.mk_eq_mk_iff' 𝕜 q.1.val q.2.val q.1.property q.2.property]
  rw [hker, isClosed_iff_ultrafilter]
  rintro ⟨v, w⟩ H hle hmem
  let aFun : X × X → 𝕜 := fun q ↦
    if h : ∃ a : 𝕜, a • q.2.val = q.1.val then h.choose else 0
  have hrel : ∀ᶠ q in (H : Filter (X × X)), aFun q • q.2.val = q.1.val := by
    filter_upwards [hmem] with q hq
    grind
  let A : Ultrafilter 𝕜 := H.map aFun
  have hv : Tendsto (fun q : X × X ↦ q.1.val) (H : Filter (X × X)) (𝓝 v.val) :=
    ((continuous_subtypeVal.comp continuous_fst).tendsto _).mono_left hle
  have hw : Tendsto (fun q : X × X ↦ q.2.val) (H : Filter (X × X)) (𝓝 w.val) :=
    ((continuous_subtypeVal.comp continuous_snd).tendsto _).mono_left hle
  have hprod_v : Tendsto (fun q : X × X ↦ aFun q • q.2.val) (H : Filter (X × X))
      (𝓝 v.val) := hv.congr' (hrel.mono fun _ hq ↦ hq.symm)
  by_cases hbdd : ∃ n : ℕ, Metric.closedBall (0 : 𝕜) n ∈ A
  · -- case where `aₙ` has a converging subsequence (i.e., it converges for the ultrafilter).
    obtain ⟨n, hn⟩ := hbdd
    obtain ⟨a, -, haA⟩ := (isCompact_closedBall (0 : 𝕜) n).ultrafilter_le_nhds' A hn
    have hconv : Tendsto aFun (H : Filter (X × X)) (𝓝 a) :=
      Filter.tendsto_map.mono_right haA
    exact ⟨a, (tendsto_nhds_unique hprod_v (hconv.smul hw)).symm⟩
  · -- case where `aₙ` tends to infinity. Then `aₙ⁻¹` tends to `0`.
    have hcomp : ∀ n : ℕ, (Metric.closedBall (0 : 𝕜) n)ᶜ ∈ A := fun n ↦
      Ultrafilter.compl_mem_iff_notMem.mpr fun hn ↦ hbdd ⟨n, hn⟩
    have hcobdd : Tendsto aFun (H : Filter (X × X)) (Bornology.cobounded 𝕜) := by
      rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
      intro b
      obtain ⟨n, hn⟩ := exists_nat_ge b
      filter_upwards [Ultrafilter.mem_coe.mpr (Ultrafilter.mem_map.mp (hcomp n))] with q hq
      grind [Metric.mem_closedBall, dist_zero_right]
    have hprod0 : Tendsto (fun q : X × X ↦ (aFun q)⁻¹ • q.1.val) (H : Filter (X × X))
        (𝓝 0) := by simpa using (Filter.tendsto_inv₀_cobounded.comp hcobdd).smul hv
    have heq_inv : ∀ᶠ q in (H : Filter (X × X)), (aFun q)⁻¹ • q.1.val = q.2.val := by
      filter_upwards [hrel] with q hq
      have ha0 : aFun q ≠ 0 := fun h0 ↦ q.1.property (by rw [← hq, h0, zero_smul])
      rw [Set.mem_ofPred] at hq ⊢
      simpa [inv_smul_eq_iff₀ ha0] using hq.symm
    exact (w.property (tendsto_nhds_unique hw (hprod0.congr' heq_inv))).elim

end Projectivization
