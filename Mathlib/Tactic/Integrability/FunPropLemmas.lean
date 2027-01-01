module

public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Integrability.AlreadyOnMaster

public section

open Filter Asymptotics Set Topology MeasureTheory

namespace Mathlib.Tactic.Integrability

variable {E F : Type*} [NormedAddCommGroup E]

@[fun_prop]
theorem integrable_of_bound {f : ℝ → E} (hf : Continuous f)
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ f =O[atTop] g)
    (hbot : ∃ g : ℝ → ℝ, IntegrableAtFilter g atBot ∧ f =O[atBot] g) : Integrable f :=
  let ⟨_, hg, ho⟩ := htop
  let ⟨_, hg', ho'⟩ := hbot
  hf.locallyIntegrable.integrable_of_isBigO_atBot_atTop ho' hg' ho hg
@[fun_prop]
theorem integrable_of_bound__comp (f : F → E) (k : ℝ → F) (hf : Continuous fun x => f (k x))
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ (fun x => f (k x)) =O[atTop] g)
    (hbot : ∃ g : ℝ → ℝ, IntegrableAtFilter g atBot ∧ (fun x => f (k x)) =O[atBot] g) :
    Integrable fun x => f (k x) :=
  integrable_of_bound hf htop hbot

@[fun_prop]
theorem integrableOn_Ici_of_bound {f : ℝ → E} {a : ℝ} (hf : ContinuousOn f (Ici a))
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ f =O[atTop] g) : IntegrableOn f (Ici a) :=
  let ⟨_, hg, ho⟩ := htop
  (hf.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop ho hg
@[fun_prop]
theorem integrableOn_Ici_of_bound__comp (f : F → E) (k : ℝ → F) {a : ℝ}
    (hf : ContinuousOn (fun x => f (k x)) (Ici a))
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ (fun x => f (k x)) =O[atTop] g) :
    IntegrableOn (fun x => f (k x)) (Ici a) :=
  integrableOn_Ici_of_bound hf htop

@[fun_prop]
theorem integrableOn_Ioi_of_bound {f : ℝ → E} {a : ℝ} (hf : ContinuousOn f (Ici a))
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ f =O[atTop] g) : IntegrableOn f (Ioi a) :=
  (integrableOn_Ici_of_bound hf htop).mono_set Ioi_subset_Ici_self
@[fun_prop]
theorem integrableOn_Ioi_of_bound__comp (f : F → E) (k : ℝ → F) {a : ℝ}
    (hf : ContinuousOn (fun x => f (k x)) (Ici a))
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ (fun x => f (k x)) =O[atTop] g) :
    IntegrableOn (fun x => f (k x)) (Ioi a) :=
  integrableOn_Ioi_of_bound hf htop

@[fun_prop]
theorem integrableOn_Iic_of_bound {f : ℝ → E} {a : ℝ} (hf : ContinuousOn f (Iic a))
    (hbot : ∃ g : ℝ → ℝ, IntegrableAtFilter g atBot ∧ f =O[atBot] g) : IntegrableOn f (Iic a) :=
  let ⟨_, hg, ho⟩ := hbot
  (hf.locallyIntegrableOn measurableSet_Iic).integrableOn_of_isBigO_atBot ho hg
@[fun_prop]
theorem integrableOn_Iic_of_bound__comp (f : F → E) (k : ℝ → F) {a : ℝ}
    (hf : ContinuousOn (fun x => f (k x)) (Iic a))
    (hbot : ∃ g : ℝ → ℝ, IntegrableAtFilter g atBot ∧ (fun x => f (k x)) =O[atBot] g) :
    IntegrableOn (fun x => f (k x)) (Iic a) :=
  integrableOn_Iic_of_bound hf hbot

@[fun_prop]
theorem integrableOn_Iio_of_bound {f : ℝ → E} {a : ℝ} (hf : ContinuousOn f (Iic a))
    (hbot : ∃ g : ℝ → ℝ, IntegrableAtFilter g atBot ∧ f =O[atBot] g) : IntegrableOn f (Iio a) :=
  (integrableOn_Iic_of_bound hf hbot).mono_set Iio_subset_Iic_self
@[fun_prop]
theorem integrableOn_Iio_of_bound__comp (f : F → E) (k : ℝ → F) {a : ℝ}
    (hf : ContinuousOn (fun x => f (k x)) (Iic a))
    (hbot : ∃ g : ℝ → ℝ, IntegrableAtFilter g atBot ∧ (fun x => f (k x)) =O[atBot] g) :
    IntegrableOn (fun x => f (k x)) (Iio a) :=
  integrableOn_Iio_of_bound hf hbot

@[fun_prop]
theorem integrableOn_Ioi_of_bounds {f : ℝ → E} {a : ℝ} (hf : ContinuousOn f (Ioi a))
    (ha : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[>] a) ∧ f =O[𝓝[>] a] g)
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ f =O[atTop] g) : IntegrableOn f (Ioi a) :=
  let ⟨_, hg, ho⟩ := htop
  let ⟨_, hg', ho'⟩ := ha
  have hloc := hf.locallyIntegrableOn measurableSet_Ioi
  integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.2
    ⟨ho.integrableAtFilter ⟨_, Ioi_mem_atTop a, hloc.aestronglyMeasurable⟩ hg,
      ho'.integrableAtFilter ⟨_, self_mem_nhdsWithin, hloc.aestronglyMeasurable⟩ hg', hloc⟩
@[fun_prop]
theorem integrableOn_Ioi_of_bounds__comp (f : F → E) (k : ℝ → F) {a : ℝ}
    (hf : ContinuousOn (fun x => f (k x)) (Ioi a))
    (ha : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[>] a) ∧ (fun x => f (k x)) =O[𝓝[>] a] g)
    (htop : ∃ g : ℝ → ℝ, IntegrableAtFilter g atTop ∧ (fun x => f (k x)) =O[atTop] g) :
    IntegrableOn (fun x => f (k x)) (Ioi a) :=
  integrableOn_Ioi_of_bounds hf ha htop

@[fun_prop]
theorem integrableOn_Ioo_of_bounds {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Ioo a b))
    (ha : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[>] a) ∧ f =O[𝓝[>] a] g)
    (hb : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[<] b) ∧ f =O[𝓝[<] b] g) :
    IntegrableOn f (Ioo a b) := by
  rcases le_or_gt b a with hab | hab
  · simp [hab]
  let ⟨_, hg, ho⟩ := ha
  let ⟨_, hg', ho'⟩ := hb
  have hm := hf.aestronglyMeasurable (μ := volume) measurableSet_Ioo
  obtain ⟨s, hs, hfs⟩ := ho.integrableAtFilter ⟨_, Ioo_mem_nhdsGT hab, hm⟩ hg
  obtain ⟨t, ht, hft⟩ := ho'.integrableAtFilter ⟨_, Ioo_mem_nhdsLT hab, hm⟩ hg'
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  obtain ⟨d, hd, hdt⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ht
  have hcd := (hf.mono (Icc_subset_Ioo hc hd)).integrableOn_Icc (μ := volume)
  exact ((hfs.union hcd).union hft).mono_set (by grind)
@[fun_prop]
theorem integrableOn_Ioo_of_bounds__comp (f : F → E) (k : ℝ → F) {a b : ℝ}
    (hf : ContinuousOn (fun x => f (k x)) (Ioo a b))
    (ha : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[>] a) ∧ (fun x => f (k x)) =O[𝓝[>] a] g)
    (hb : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[<] b) ∧ (fun x => f (k x)) =O[𝓝[<] b] g) :
    IntegrableOn (fun x => f (k x)) (Ioo a b) :=
  integrableOn_Ioo_of_bounds hf ha hb

@[fun_prop]
theorem integrableOn_Ioc_of_bounds {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Ioo a b))
    (ha : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[>] a) ∧ f =O[𝓝[>] a] g)
    (hb : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[<] b) ∧ f =O[𝓝[<] b] g) :
    IntegrableOn f (Ioc a b) :=
  (integrableOn_Ioo_of_bounds hf ha hb).congr_set_ae Ioo_ae_eq_Ioc.symm
@[fun_prop]
theorem integrableOn_Ioc_of_bounds__comp (f : F → E) (k : ℝ → F) {a b : ℝ}
    (hf : ContinuousOn (fun x => f (k x)) (Ioo a b))
    (ha : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[>] a) ∧ (fun x => f (k x)) =O[𝓝[>] a] g)
    (hb : ∃ g : ℝ → ℝ, IntegrableAtFilter g (𝓝[<] b) ∧ (fun x => f (k x)) =O[𝓝[<] b] g) :
    IntegrableOn (fun x => f (k x)) (Ioc a b) :=
  integrableOn_Ioc_of_bounds hf ha hb

end Mathlib.Tactic.Integrability

end
