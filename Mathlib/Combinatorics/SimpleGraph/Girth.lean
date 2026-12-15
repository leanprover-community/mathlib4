/-
Copyright (c) 2023 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Girth of a simple graph

This file defines the girth and the extended girth of a simple graph as the length of its smallest
cycle, they give `0` or `∞` respectively if the graph is acyclic.
-/

@[expose] public section

namespace SimpleGraph
variable {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}

section egirth

/--
The extended girth of a simple graph is the length of its smallest cycle, or `∞` if the graph is
acyclic.
-/
noncomputable def egirth (G : SimpleGraph α) : ℕ∞ :=
  ⨅ a, ⨅ w : G.Walk a a, ⨅ _ : w.IsCycle, w.length

@[simp]
lemma le_egirth {n : ℕ∞} : n ≤ G.egirth ↔ ∀ a (w : G.Walk a a), w.IsCycle → n ≤ w.length := by
  simp [egirth]

lemma Walk.IsCycle.egirth_le_length {a} {w : G.Walk a a} (h : w.IsCycle) : G.egirth ≤ w.length :=
  le_egirth.mp le_rfl a w h

@[deprecated (since := "2026-07-05")] alias egirth_le_length := Walk.IsCycle.egirth_le_length

lemma Walk.IsCircuit.egirth_le_length {a} {w : G.Walk a a} (hwc : w.IsCircuit) :
    G.egirth ≤ w.length := by
  classical
  by_contra! hlg
  let w' : G.Walk a a := w.cycleBypass
  have hwc' : w'.IsCycle := hwc.isCycle_cycleBypass
  have hwlg' : w'.length < G.egirth := by
    grw [w.length_cycleBypass_le_length]
    exact hlg
  exact not_le_of_gt hwlg' hwc'.egirth_le_length

@[simp]
lemma egirth_eq_top : G.egirth = ⊤ ↔ G.IsAcyclic := by simp [egirth, IsAcyclic]

protected alias ⟨_, IsAcyclic.egirth_eq_top⟩ := egirth_eq_top

lemma egirth_anti : Antitone (egirth : SimpleGraph α → ℕ∞) :=
  fun G H h ↦ iInf_mono fun a ↦ iInf₂_mono' fun w hw ↦ ⟨w.mapLe h, hw.mapLe _, by simp⟩

lemma exists_egirth_eq_length :
    (∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ G.egirth = w.length) ↔ ¬ G.IsAcyclic := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, w, hw, _⟩ hG
    exact hG _ hw
  · simp_rw [← egirth_eq_top, ← Ne.eq_def, egirth, iInf_subtype', iInf_sigma',
      ENat.iInf_natCast_ne_top, ← exists_prop, Subtype.exists', Sigma.exists', eq_comm] at h ⊢
    exact ciInf_mem _

lemma three_le_egirth : 3 ≤ G.egirth := by
  simpa using fun _ _ h ↦ h.three_le_length

@[simp] lemma egirth_bot : egirth (⊥ : SimpleGraph α) = ⊤ := by simp

theorem egirth_top (h : 3 ≤ ENat.card α) : egirth (⊤ : SimpleGraph α) = 3 := by
  apply three_le_egirth.antisymm'
  have : Nonempty (Fin 3 ↪ α) := by simpa [← Cardinal.lift_mk_le', ← Cardinal.ofNat_le_toENat]
  have : cycleGraph 3 ⊑ ⊤ := isContained_top_iff.mpr this
  have ⟨v, p, hcyc, hlen⟩ := (cycleGraph_isContained_iff <| by simp).mp this
  grw [hcyc.egirth_le_length, hlen, Nat.cast_ofNat]

open Walk in
lemma egirth_le_two_mul_ediam_add_one (h : ¬ G.IsAcyclic) : G.egirth ≤ 2 * G.ediam + 1 := by
  obtain ⟨u, w, hw, hwl⟩ := exists_egirth_eq_length.mpr h
  have ⟨p, hp, _⟩ := (w.take (w.length / 2)).reachable.exists_path_of_dist
  have half_g_le_edist : w.length / 2 ≤ G.dist u (w.getVert (w.length / 2)) := by
    by_contra! hlt
    have := hp.exists_isCycle_length_le_add_of_ne (hw.isPath_take (by lia)) (by grind [take_length])
    grind [ENat.natCast_le_natCast, take_length, IsCycle.egirth_le_length]
  have h2 : (w.length : ℕ∞) ≤ 2 * (w.length / 2 :) + 1 := by norm_cast; lia
  grw [hwl, h2, half_g_le_edist, natCast_dist_le_edist, edist_le_ediam]

@[gcongr only]
lemma IsContained.egirth_le (h : G ⊑ G') : G'.egirth ≤ G.egirth := by
  by_cases hacyc : G.IsAcyclic
  · simp [hacyc.egirth_eq_top]
  obtain ⟨a, w, hw, hwl⟩ := exists_egirth_eq_length.mpr hacyc
  rw [hwl, ← w.length_map h.some.toHom]
  exact hw.map h.some.injective |>.egirth_le_length

@[gcongr only]
lemma Iso.egirth_eq (f : G ≃g G') : G.egirth = G'.egirth :=
  le_antisymm f.isContained'.egirth_le f.isContained.egirth_le

variable {a b : α}

/-- If no cycle of length four starts at `a`, then `a` and any distinct vertex `b`
have at most one common neighbor. -/
theorem commonNeighbors_subsingleton_of_no_four_cycle
    (h : ∀ w : G.Walk a a, w.IsCycle → w.length ≠ 4) (hab : a ≠ b) :
    (G.commonNeighbors a b).Subsingleton := by
  intro x hx y hy
  obtain ⟨hax, hbx⟩ := G.mem_commonNeighbors.mp hx
  obtain ⟨hay, hby⟩ := G.mem_commonNeighbors.mp hy
  by_contra hxy
  let p : G.Walk x a := .cons hbx.symm (.cons hby (.cons hay.symm .nil))
  have hp : p.IsPath := by
    simp [p, Walk.isPath_def, hbx.ne.symm, hxy, hax.ne.symm, hby.ne, hab.symm, hay.ne.symm]
  have hclose : s(a, x) ∉ p.edges := by
    simp [p, hax.ne, hab, hay.ne, hxy]
  exact h (.cons hax p) ((p.cons_isCycle_iff hax).mpr ⟨hp, hclose⟩) rfl

/-- In a graph with extended girth at least five, distinct vertices have at most one common
neighbor. This includes acyclic graphs. -/
theorem commonNeighbors_subsingleton_of_five_le_egirth (h : 5 ≤ G.egirth) (hab : a ≠ b) :
    (G.commonNeighbors a b).Subsingleton := by
  refine commonNeighbors_subsingleton_of_no_four_cycle (fun w hw hlen ↦ ?_) hab
  have hle := h.trans hw.egirth_le_length
  rw [hlen] at hle
  exact (by decide : ¬ (5 : ℕ∞) ≤ 4) hle

end egirth

section girth

/--
The girth of a simple graph is the length of its smallest cycle, or junk value `0` if the graph is
acyclic.
-/
noncomputable def girth (G : SimpleGraph α) : ℕ :=
  G.egirth.toNat

variable (G) in
theorem girth_eq_toNat_egirth : G.girth = G.egirth.toNat :=
  rfl

theorem natCast_girth_le_egirth : G.girth ≤ G.egirth :=
  G.egirth.natCast_toNat_le_self

theorem natCast_girth_eq_egirth_iff : G.girth = G.egirth ↔ ¬G.IsAcyclic :=
  G.egirth.natCast_toNat_eq_self.trans G.egirth_eq_top.not

theorem girth_eq_iff_egirth_eq {n : ℕ} : G.girth = n ↔ G.egirth = n ∨ n = 0 ∧ G.IsAcyclic := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [girth_eq_toNat_egirth, (three_pos.trans_le <| G.three_le_egirth).ne']
  · simp [girth_eq_toNat_egirth, ENat.toNat_eq_iff, hn]

theorem girth_eq_iff_egirth_eq_of_ne_zero {n : ℕ} (hn : n ≠ 0) : G.girth = n ↔ G.egirth = n :=
  ENat.toNat_eq_iff hn

theorem girth_eq_iff_of_not_isAcyclic {n : ℕ} (h : ¬G.IsAcyclic) : G.girth = n ↔ G.egirth = n := by
  simp [girth_eq_iff_egirth_eq, h]

@[simp]
theorem le_girth_iff_natCast_le_egirth {n : ℕ} :
    n ≤ G.girth ↔ n ≤ G.egirth ∧ (n = 0 ∨ ¬G.IsAcyclic) := by
  rcases eq_or_ne G.egirth ⊤ with h | h
  · simp [girth_eq_toNat_egirth, egirth_eq_top.mp, h]
  rw [← ENat.natCast_toNat h]
  simp [girth_eq_toNat_egirth, egirth_eq_top.not.mp h]

theorem le_girth {n : ℕ} :
    n ≤ G.girth ↔ (n = 0 ∨ ¬G.IsAcyclic) ∧ ∀ a (w : G.Walk a a), w.IsCycle → n ≤ w.length := by
  simp [and_comm]

lemma Walk.IsCycle.girth_le_length {a} {w : G.Walk a a} (h : w.IsCycle) : G.girth ≤ w.length :=
  ENat.natCast_le_natCast.mp <| natCast_girth_le_egirth.trans h.egirth_le_length

@[deprecated (since := "2026-07-05")] alias girth_le_length := Walk.IsCycle.girth_le_length

lemma three_le_girth (hG : ¬ G.IsAcyclic) : 3 ≤ G.girth :=
  ENat.toNat_le_toNat three_le_egirth <| egirth_eq_top.not.mpr hG

lemma girth_eq_zero : G.girth = 0 ↔ G.IsAcyclic := by
  simp [girth_eq_toNat_egirth, (three_pos.trans_le <| G.three_le_egirth).ne']

protected alias ⟨_, IsAcyclic.girth_eq_zero⟩ := girth_eq_zero

lemma girth_anti {G' : SimpleGraph α} (hab : G ≤ G') (h : ¬ G.IsAcyclic) : G'.girth ≤ G.girth :=
  ENat.toNat_le_toNat (egirth_anti hab) <| egirth_eq_top.not.mpr h

lemma Walk.IsCircuit.girth_le_length {a} {w : G.Walk a a} (hwc : w.IsCircuit) :
    G.girth ≤ w.length :=
  ENat.natCast_le_natCast.mp <| natCast_girth_le_egirth.trans hwc.egirth_le_length

lemma exists_girth_eq_length :
    (∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ G.girth = w.length) ↔ ¬ G.IsAcyclic := by
  refine ⟨by tauto, fun h ↦ ?_⟩
  obtain ⟨_, _, _⟩ := exists_egirth_eq_length.mpr h
  simp_all only [girth, ENat.toNat_natCast]
  tauto

lemma girth_le_two_mul_ediam_add_one : G.girth ≤ 2 * G.ediam + 1 := by
  by_cases h : G.IsAcyclic
  · simp [girth_eq_zero.mpr h]
  · exact le_trans natCast_girth_le_egirth <| egirth_le_two_mul_ediam_add_one h

lemma girth_le_two_mul_diam_add_one (h : G.ediam ≠ ⊤) : G.girth ≤ 2 * G.diam + 1 := by
  exact_mod_cast natCast_diam_eq_ediam_iff.mpr h ▸ girth_le_two_mul_ediam_add_one

@[simp] lemma girth_bot : girth (⊥ : SimpleGraph α) = 0 := by
  simp [girth]

theorem girth_top (h : 3 ≤ ENat.card α) : girth (⊤ : SimpleGraph α) = 3 := by
  simp [girth, egirth_top h]

lemma IsContained.girth_le (h : G ⊑ G') (hG : ¬G.IsAcyclic) : G'.girth ≤ G.girth :=
  ENat.toNat_le_toNat h.egirth_le <| egirth_eq_top.not.mpr hG

lemma Iso.girth_eq (f : G ≃g G') : G.girth = G'.girth := by
  simp [girth, f.egirth_eq]

end girth

end SimpleGraph
