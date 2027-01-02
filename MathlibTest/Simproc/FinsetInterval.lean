module

import Mathlib.Tactic.Simproc.FinsetInterval

/-!
# Tests for the simprocs that compute intervals of numerals

These are not in the file of the simprocs, since there they could use private lemmas, which fails in
any other `module`.
-/

open Finset

/-! ## `ℕ` -/

example : Icc 1 0 = ∅ := by simp only [Icc_ofNat_ofNat]
example : Icc 1 1 = {1} := by simp only [Icc_ofNat_ofNat]
example : Icc 1 2 = {1, 2} := by simp only [Icc_ofNat_ofNat]

example : Ico 1 1 = ∅ := by simp only [Ico_ofNat_ofNat]
example : Ico 1 2 = {1} := by simp only [Ico_ofNat_ofNat]
example : Ico 1 3 = {1, 2} := by simp only [Ico_ofNat_ofNat]

example : Ioc 1 1 = ∅ := by simp only [Ioc_ofNat_ofNat]
example : Ioc 1 2 = {2} := by simp only [Ioc_ofNat_ofNat]
example : Ioc 1 3 = {2, 3} := by simp only [Ioc_ofNat_ofNat]

example : Ioo 1 2 = ∅ := by simp only [Ioo_ofNat_ofNat]
example : Ioo 1 3 = {2} := by simp only [Ioo_ofNat_ofNat]
example : Ioo 1 4 = {2, 3} := by simp only [Ioo_ofNat_ofNat]

example : Iic 0 = {0} := by simp only [Iic_ofNat]
example : Iic 1 = {0, 1} := by simp only [Iic_ofNat]
example : Iic 2 = {0, 1, 2} := by simp only [Iic_ofNat]

example : Iio 0 = ∅ := by simp only [Iio_ofNat]
example : Iio 1 = {0} := by simp only [Iio_ofNat]
example : Iio 2 = {0, 1} := by simp only [Iio_ofNat]

/-! ## `ℤ` -/

example : Icc (1 : ℤ) 0 = ∅ := by simp only [Icc_ofNat_ofNat]
example : Icc (1 : ℤ) 1 = {1} := by simp only [Icc_ofNat_ofNat]
example : Icc (1 : ℤ) 2 = {1, 2} := by simp only [Icc_ofNat_ofNat]

example : Ico (1 : ℤ) 1 = ∅ := by simp only [Ico_ofNat_ofNat]
example : Ico (1 : ℤ) 2 = {1} := by simp only [Ico_ofNat_ofNat]
example : Ico (1 : ℤ) 3 = {1, 2} := by simp only [Ico_ofNat_ofNat]

example : Ioc (1 : ℤ) 1 = ∅ := by simp only [Ioc_ofNat_ofNat]
example : Ioc (1 : ℤ) 2 = {2} := by simp only [Ioc_ofNat_ofNat]
example : Ioc (1 : ℤ) 3 = {2, 3} := by simp only [Ioc_ofNat_ofNat]

example : Ioo (1 : ℤ) 2 = ∅ := by simp only [Ioo_ofNat_ofNat]
example : Ioo (1 : ℤ) 3 = {2} := by simp only [Ioo_ofNat_ofNat]
example : Ioo (1 : ℤ) 4 = {2, 3} := by simp only [Ioo_ofNat_ofNat]
