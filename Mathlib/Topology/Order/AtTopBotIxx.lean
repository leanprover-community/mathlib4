/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.SuccPred.Limit
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Order.LeftRightNhds

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# `Filter.atTop` and `Filter.atBot` for intervals in a linear order topology

Let `X` be a linear order with order topology.
Let `a` be a point that is either the bottom element of `X` or is not isolated on the left,
see `Order.IsSuccPrelimit`.
Then the `Filter.atTop` filter on `Set.Iio a` and `𝓝[<] a` are related by the coercion map
via pushforward and pullback, see `map_coe_Iio_atTop` and `comap_coe_Iio_nhdsLT`.

We prove several versions of this statement for `Set.Iio`, `Set.Ioi`, and `Set.Ioo`,
as well as `Filter.atTop` and `Filter.atBot`.

The assumption on `a` is automatically satisfied for densely ordered types,
see `Order.IsSuccPrelimit.of_dense`.
-/

public section

open Set Filter Order OrderDual
open scoped Topology

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
  {s : Set X} {a b : X}

@[to_dual]
theorem comap_coe_nhdsLT_eq_atTop_iff :
    comap ((↑) : s → X) (𝓝[<] b) = atTop ↔
      s ⊆ Iio b ∧ (s.Nonempty → ∀ a < b, (s ∩ Ioo a b).Nonempty) := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp [eq_iff_true_of_subsingleton]
  have := hsne.to_subtype
  simp only [hsne, true_imp_iff]
  by_cases hsub : s ⊆ Iio b
  · simp only [hsub, true_and]
    constructor
    · intro h a ha
      have := preimage_mem_comap (m := ((↑) : s → X)) (Ioo_mem_nhdsLT ha)
      rw [h] at this
      rcases Filter.nonempty_of_mem this with ⟨⟨c, hcs⟩, hc⟩
      exact ⟨c, hcs, hc⟩
    · intro h
      refine (nhdsLT_basis_of_exists_lt (hsne.mono hsub)).comap _ |>.ext atTop_basis ?_ ?_
      · intro a hab
        rcases h a hab with ⟨c, hcs, hc⟩
        use ⟨c, hcs⟩
        simp_all [subset_def, hc.1.trans_le]
      · rintro ⟨a, has⟩ -
        use a, hsub has
        simp_all [subset_def, le_of_lt]
  · suffices ¬Tendsto (↑) (atTop : Filter s) (𝓝[<] b) by
      contrapose this
      simp_all [tendsto_iff_comap]
    intro h
    rcases not_subset_iff_exists_mem_notMem.mp hsub with ⟨a, has, ha⟩
    rcases h.eventually eventually_mem_nhdsWithin |>.and (eventually_ge_atTop ⟨a, has⟩) |>.exists
      with ⟨⟨c, hcs⟩, hcb, hac⟩
    apply lt_irrefl a
    calc
      a ≤ c := by simpa using hac
      _ < b := by simpa using hcb
      _ ≤ a := by simpa using ha

@[to_dual]
theorem comap_coe_nhdsLT_of_Ioo_subset (hsb : s ⊆ Iio b) (hs : s.Nonempty → ∃ a < b, Ioo a b ⊆ s)
    (hb : IsSuccPrelimit b := by exact .of_dense _) :
    comap ((↑) : s → X) (𝓝[<] b) = atTop := by
  rw [comap_coe_nhdsLT_eq_atTop_iff]
  refine ⟨hsb, fun hsne a ha ↦ ?_⟩
  rcases hs hsne with ⟨c, hcb, hcs⟩
  rcases hb.nonempty_Ioo_of_lt (max_lt ha hcb) with ⟨x, hx⟩
  rw [mem_Ioo, max_lt_iff] at hx
  exact ⟨x, hcs ⟨hx.1.2, hx.2⟩, hx.1.1, hx.2⟩

@[to_dual]
theorem map_coe_atTop_of_Ioo_subset (hsb : s ⊆ Iio b) (hs : ∀ a' < b, ∃ a < b, Ioo a b ⊆ s)
    (hb : IsSuccPrelimit b := by exact .of_dense _) :
    map ((↑) : s → X) atTop = 𝓝[<] b := by
  rcases eq_empty_or_nonempty (Iio b) with (hb' | ⟨a, ha⟩)
  · have : IsEmpty s := ⟨fun x => hb'.subset (hsb x.property)⟩
    rw [filter_eq_bot_of_isEmpty atTop, Filter.map_bot, hb', nhdsWithin_empty]
  · rw [← comap_coe_nhdsLT_of_Ioo_subset hsb (fun _ => hs a ha) hb, map_comap_of_mem]
    rw [Subtype.range_val]
    exact (mem_nhdsLT_iff_exists_Ioo_subset' ha).2 (hs a ha)

/-- The `atTop` filter for an open interval `Ioo a b` comes from the left-neighbourhoods filter at
the right endpoint in the ambient order. -/
@[to_dual (attr := simp)
/-- The `atBot` filter for an open interval `Ioo a b` comes from the right-neighbourhoods filter at
the left endpoint in the ambient order. -/]
theorem comap_coe_Ioo_nhdsLT (a b : X) (hb : IsSuccPrelimit b := by exact .of_dense _) :
    comap ((↑) : Ioo a b → X) (𝓝[<] b) = atTop :=
  comap_coe_nhdsLT_of_Ioo_subset Ioo_subset_Iio_self
    (fun h => ⟨a, h.elim fun _x hx ↦ hx.1.trans hx.2, Subset.rfl⟩) hb

@[to_dual (attr := simp)]
theorem comap_coe_Ioi_nhdsGT (a : X) (ha : IsPredPrelimit a := by exact .of_dense _) :
    comap ((↑) : Ioi a → X) (𝓝[>] a) = atBot :=
  comap_coe_nhdsGT_of_Ioo_subset Subset.rfl (fun ⟨x, hx⟩ => ⟨x, hx, Ioo_subset_Ioi_self⟩) ha

@[to_dual (attr := simp)]
theorem map_coe_Ioo_atTop (h : a < b) (hb : IsSuccPrelimit b := by exact .of_dense _) :
    map ((↑) : Ioo a b → X) atTop = 𝓝[<] b :=
  map_coe_atTop_of_Ioo_subset Ioo_subset_Iio_self (fun _ _ => ⟨_, h, Subset.rfl⟩) hb

@[to_dual (attr := simp)]
theorem map_coe_Ioi_atBot (a : X) (ha : IsPredPrelimit a := by exact .of_dense _) :
    map ((↑) : Ioi a → X) atBot = 𝓝[>] a :=
  map_coe_atBot_of_Ioo_subset Subset.rfl (fun b hb => ⟨b, hb, Ioo_subset_Ioi_self⟩) ha

variable {α : Type*} {l : Filter α} {f : X → α}

@[to_dual (attr := simp)]
theorem tendsto_comp_coe_Ioo_atTop (h : a < b) (hb : IsSuccPrelimit b := by exact .of_dense _) :
    Tendsto (fun x : Ioo a b => f x) atTop l ↔ Tendsto f (𝓝[<] b) l := by
  rw [← map_coe_Ioo_atTop h hb, tendsto_map'_iff, Function.comp_def]

@[to_dual (attr := simp)]
theorem tendsto_comp_coe_Ioi_atBot (ha : IsPredPrelimit a := by exact .of_dense _) :
    Tendsto (fun x : Ioi a => f x) atBot l ↔ Tendsto f (𝓝[>] a) l := by
  rw [← map_coe_Ioi_atBot a ha, tendsto_map'_iff, Function.comp_def]

@[to_dual (attr := simp)]
theorem tendsto_Ioo_atTop {f : α → Ioo a b} (hb : IsSuccPrelimit b := by exact .of_dense _) :
    Tendsto f l atTop ↔ Tendsto (fun x => (f x : X)) l (𝓝[<] b) := by
  rw [← comap_coe_Ioo_nhdsLT a b hb, tendsto_comap_iff, Function.comp_def]

@[to_dual (attr := simp)]
theorem tendsto_Ioi_atBot {f : α → Ioi a} (ha : IsPredPrelimit a := by exact .of_dense _) :
    Tendsto f l atBot ↔ Tendsto (fun x => (f x : X)) l (𝓝[>] a) := by
  rw [← comap_coe_Ioi_nhdsGT a ha, tendsto_comap_iff, Function.comp_def]

section LocallyFinite
variable [LinearOrder α] [LocallyFiniteOrder α] [NoMaxOrder X] [NoMinOrder X]

/-- A family of closed intervals bounded by diverging limits is locally finite. -/
@[to_dual self (reorder := 8 9, f g, hl hu)]
theorem locallyFinite_Icc_of_tendsto {f g : α → X}
    (hl : Tendsto f atTop atTop) (hu : Tendsto g atBot atBot) :
    LocallyFinite (fun n => Set.Icc (f n) (g n)) := by
  intro x
  cases isEmpty_or_nonempty α
  · use univ
    simp [Subsingleton.elim _ (∅ : Set α)]
  obtain ⟨x_L, hx_L⟩ := exists_lt x
  obtain ⟨x_R, hx_R⟩ := exists_gt x
  obtain ⟨a_L, ha_L : ∀ a ≤ a_L, g a ≤ x_L⟩ :=
    hu.eventually_le_atBot x_L |>.exists_forall_of_atBot
  obtain ⟨a_R, ha_R : ∀ a ≥ a_R, x_R ≤ f a⟩ :=
    hl.eventually_ge_atTop x_R |>.exists_forall_of_atTop
  refine ⟨Ioo x_L x_R, Ioo_mem_nhds hx_L hx_R, (finite_Icc a_L a_R).subset ?_⟩
  rintro n ⟨y, ⟨hf, hg⟩, ⟨hxL, hxR⟩⟩
  constructor
  · contrapose! hxL
    exact hg.trans (ha_L n hxL.le)
  · contrapose! hxR
    exact (ha_R n hxR.le).trans hf

/-- A family of half-open intervals bounded by diverging limits is locally finite. -/
@[to_dual
/-- A family of half-open intervals bounded by diverging limits is locally finite. -/]
theorem locallyFinite_Ico_of_tendsto {l u : α → X}
    (hl : Tendsto l atTop atTop) (hu : Tendsto u atBot atBot) :
    LocallyFinite (fun n => Set.Ico (l n) (u n)) :=
  locallyFinite_Icc_of_tendsto hl hu |>.subset fun _ => Set.Ico_subset_Icc_self

/-- A family of open intervals bounded by diverging limits is locally finite. -/
theorem locallyFinite_Ioo_of_tendsto {l u : α → X}
    (hl : Tendsto l atTop atTop) (hu : Tendsto u atBot atBot) :
    LocallyFinite (fun n => Set.Ioo (l n) (u n)) :=
  locallyFinite_Icc_of_tendsto hl hu |>.subset fun _ => Set.Ioo_subset_Icc_self

end LocallyFinite
