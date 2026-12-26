/-
Copyright (c) 2026 Vladimir Ushakov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Ushakov
-/
module

public import Mathlib.RingTheory.Length.GlueLemma

/-!
# Unique surviving localization
-/

@[expose] public section

noncomputable section

variable (R : Type) [CommRing R]
variable (M : Type) [AddCommGroup M] [Module R M]

theorem survives_iff
    (P Q : Submodule R M)
    (adjacent : CovBy P Q)
    (x : M)
    (x_in_Q : x ∈ Q)
    (x_not_in_P : x ∉ P)
    (m : MaximalSpectrum R) :
    localizeSubmodule R M m P ≠
      localizeSubmodule R M m Q ↔
    glueIdeal R M P x = m.asIdeal := by
  let I := glueIdeal R M P x
  have I_maximal : I.IsMaximal :=
    glueIdeal_isMaximal R M P Q adjacent
      x x_in_Q x_not_in_P
  let f := LocalizedModule.mkLinearMap
    m.asIdeal.primeCompl M
  let localizationInsertion := Submodule.localized'gi
    (Localization m.asIdeal.primeCompl)
    m.asIdeal.primeCompl f
  have P_le_Q : P ≤ Q :=
    adjacent.lt.le
  have localizedP_le_localizedQ :
      localizeSubmodule R M m P ≤
        localizeSubmodule R M m Q :=
    localizationInsertion.gc.monotone_l P_le_Q
  have x_mem_iff :
      f x ∈ localizeSubmodule R M m P ↔
        ∃ a : m.asIdeal.primeCompl, (a : R) • x ∈ P := by
    change f x ∈ Submodule.localized'
      (Localization m.asIdeal.primeCompl)
      m.asIdeal.primeCompl f P ↔ _
    rw [Submodule.mem_localized']
    constructor
    · rintro ⟨y, hy, s, hs⟩
      obtain ⟨c, hc⟩ :=
        IsLocalizedModule.exists_of_eq
          (S := m.asIdeal.primeCompl)
          (f := f)
          (show f (s • x) = f y by
            simp [← hs])
      refine ⟨c * s, ?_⟩
      change ((c : R) * (s : R)) • x ∈ P
      rw [mul_smul]
      change (c : R) • ((s : R) • x) =
        (c : R) • y at hc
      rw [hc]
      exact P.smul_mem (c : R) hy
    · rintro ⟨a, ha⟩
      refine ⟨(a : R) • x, ha, a, ?_⟩
      apply IsLocalizedModule.mk'_eq_iff.mpr
      exact f.map_smul (a : R) x
  have collapse_iff :
      localizeSubmodule R M m P =
        localizeSubmodule R M m Q ↔
      f x ∈ localizeSubmodule R M m P := by
    constructor
    · intro collapsed
      rw [collapsed]
      have Q_le_contraction :=
        localizationInsertion.gc.le_u_l Q
      exact Q_le_contraction x_in_Q
    · intro localized_x_in_P
      let C := contractSubmodule R M m
        (localizeSubmodule R M m P)
      have P_le_C : P ≤ C :=
        localizationInsertion.gc.le_u_l P
      have x_in_C : x ∈ C :=
        localized_x_in_P
      have P_le_intersection : P ≤ C ⊓ Q :=
        le_inf P_le_C P_le_Q
      have P_ne_intersection : P ≠ C ⊓ Q := by
        intro equal
        apply x_not_in_P
        rw [equal]
        exact ⟨x_in_C, x_in_Q⟩
      have P_lt_intersection : P < C ⊓ Q :=
        lt_of_le_of_ne P_le_intersection
          P_ne_intersection
      have intersection_eq_Q : C ⊓ Q = Q := by
        by_contra unequal
        exact adjacent.2 P_lt_intersection
          (lt_of_le_of_ne inf_le_right unequal)
      have Q_le_C : Q ≤ C := by
        rw [← intersection_eq_Q]
        exact inf_le_left
      have localizedQ_le_localizedP :
          localizeSubmodule R M m Q ≤
            localizeSubmodule R M m P :=
        (localizationInsertion.gc Q
          (localizeSubmodule R M m P)).mpr Q_le_C
      exact le_antisymm localizedP_le_localizedQ
        localizedQ_le_localizedP
  constructor
  · intro survives
    have I_le_m : I ≤ m.asIdeal := by
      intro a a_in_I
      by_contra a_not_in_m
      have localized_x_in_P :
          f x ∈ localizeSubmodule R M m P :=
        x_mem_iff.mpr
          ⟨⟨a, a_not_in_m⟩, a_in_I⟩
      exact survives
        (collapse_iff.mpr localized_x_in_P)
    by_contra unequal
    have I_lt_m : I < m.asIdeal :=
      lt_of_le_of_ne I_le_m unequal
    have m_eq_top : m.asIdeal = ⊤ :=
      I_maximal.out.2 m.asIdeal I_lt_m
    exact m.isMaximal.ne_top m_eq_top
  · intro idealEquality collapsed
    obtain ⟨a, a_smul_x_in_P⟩ :=
      x_mem_iff.mp (collapse_iff.mp collapsed)
    have a_in_I : (a : R) ∈ I :=
      a_smul_x_in_P
    have a_in_m : (a : R) ∈ m.asIdeal := by
      change (a : R) ∈ glueIdeal R M P x at a_in_I
      rw [idealEquality] at a_in_I
      exact a_in_I
    exact a.property a_in_m

theorem exists_unique_surviving_localization
    (P Q : Submodule R M)
    (adjacent : CovBy P Q) :
    ∃! m : MaximalSpectrum R,
      localizeSubmodule R M m P ≠
        localizeSubmodule R M m Q := by
  obtain ⟨x, x_in_Q, x_not_in_P⟩ :=
    exists_mem_notMem_of_lt adjacent.lt
  let m : MaximalSpectrum R :=
    ⟨glueIdeal R M P x,
      glueIdeal_isMaximal R M P Q adjacent
        x x_in_Q x_not_in_P⟩
  refine ⟨m, ?_, ?_⟩
  · exact (survives_iff R M P Q adjacent
      x x_in_Q x_not_in_P m).mpr rfl
  · intro n survives
    have idealEquality :=
      (survives_iff R M P Q adjacent
        x x_in_Q x_not_in_P n).mp survives
    apply MaximalSpectrum.ext
    exact idealEquality.symm

end
