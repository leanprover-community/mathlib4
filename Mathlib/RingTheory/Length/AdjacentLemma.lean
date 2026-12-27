/-
Copyright (c) 2026 Vladimir Ushakov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Ushakov
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Localization of adjacent submodules
-/

@[expose] public section

noncomputable section

variable (R : Type) [CommRing R]
variable (M : Type) [AddCommGroup M] [Module R M]

/-- The localization of a submodule at a maximal ideal. -/
def localizeSubmodule (m : MaximalSpectrum R) :=
  Submodule.localized'
    (Localization m.asIdeal.primeCompl)
    m.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M)

/-- The contraction of a localized submodule to the original module. -/
def contractSubmodule (m : MaximalSpectrum R)
    (N : Submodule
      (Localization m.asIdeal.primeCompl)
      (LocalizedModule m.asIdeal.primeCompl M)) :=
  Submodule.comap
    (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M)
    (Submodule.restrictScalars R N)

theorem localized_eq_or_covBy
    (m : MaximalSpectrum R)
    (P Q : Submodule R M) (adjacent : CovBy P Q) :
    localizeSubmodule R M m P = localizeSubmodule R M m Q ∨
    CovBy (localizeSubmodule R M m P)
          (localizeSubmodule R M m Q) := by
  let localizationInsertion := Submodule.localized'gi
    (Localization m.asIdeal.primeCompl)
    m.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M)
  let localizationPreservesInf := Submodule.localized'_inf
    (Localization m.asIdeal.primeCompl)
    m.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M)
  by_cases equality :
    localizeSubmodule R M m P = localizeSubmodule R M m Q
  · left
    exact equality
  · right
    constructor
    · have Q_in_contractedQ :
        Q ≤ contractSubmodule R M m (localizeSubmodule R M m Q) :=
      localizationInsertion.gc.le_u_l Q
      have P_in_contractedQ :
        P ≤ contractSubmodule R M m (localizeSubmodule R M m Q) :=
      le_trans adjacent.lt.le Q_in_contractedQ
      have localizedP_in_localizedQ :
        localizeSubmodule R M m P ≤ localizeSubmodule R M m Q :=
      (localizationInsertion.gc P
        (localizeSubmodule R M m Q)).mpr P_in_contractedQ
      exact lt_of_le_of_ne localizedP_in_localizedQ equality
    · intro N localizedP_lt_N
      let contractedN := contractSubmodule R M m N
      have P_in_contractedN : P ≤ contractedN :=
      (localizationInsertion.gc P N).mp localizedP_lt_N.le
      intro N_lt_localizedQ
      let T := contractedN ⊓ Q
      have P_in_T : P ≤ T :=
      le_inf P_in_contractedN adjacent.lt.le
      have T_in_Q : T ≤ Q :=
      inf_le_right
      have localized_intersection :
        localizeSubmodule R M m T =
          localizeSubmodule R M m contractedN ⊓
          localizeSubmodule R M m Q :=
      localizationPreservesInf contractedN Q
      have localization_of_contraction :
        localizeSubmodule R M m contractedN = N :=
      localizationInsertion.l_u_eq N
      have intersection_eq_N :
        N ⊓ localizeSubmodule R M m Q = N :=
      inf_eq_left.mpr N_lt_localizedQ.le
      have localizedT_eq_N :
        localizeSubmodule R M m T = N := by
        rw [localized_intersection,
          localization_of_contraction,
          intersection_eq_N]
      have P_ne_T : P ≠ T := by
        apply ne_of_apply_ne (localizeSubmodule R M m)
        rw [localizedT_eq_N]
        exact ne_of_lt localizedP_lt_N
      have T_ne_Q : T ≠ Q := by
        apply ne_of_apply_ne (localizeSubmodule R M m)
        rw [localizedT_eq_N]
        exact ne_of_lt N_lt_localizedQ
      have P_strictly_in_T : P < T :=
      lt_of_le_of_ne P_in_T P_ne_T
      have T_strictly_in_Q : T < Q :=
      lt_of_le_of_ne T_in_Q T_ne_Q
      exact adjacent.2 P_strictly_in_T T_strictly_in_Q

end
