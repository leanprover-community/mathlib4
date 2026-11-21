import Mathlib.Tactic.Simproc.LiteralUniv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! ## `Set` -/

example : ({0, 1, 2} : Set (Fin 3)) = Set.univ := by simp [recognizeUniv]
example : ({2, 0, 1} : Set (Fin 3)) = Set.univ := by simp [recognizeUniv]
example : ({true, false} : Set Bool) = Set.univ := by simp [recognizeUniv]
-- duplicates
example : ({2, 0, 2, 1, 0} : Set (Fin 3)) = Set.univ := by simp [recognizeUniv]
-- an explicit `∅` at the end
example : (insert 0 (insert 1 ∅) : Set (Fin 2)) = Set.univ := by simp [recognizeUniv]
-- universe polymorphism
example : ({ULift.up 0, ULift.up 1} : Set (ULift.{3} (Fin 2))) = Set.univ := by
  simp [recognizeUniv]

/-! ## `Finset` -/

example : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by simp [recognizeUniv]
example : ({2, 0, 2, 1, 0} : Finset (Fin 3)) = Finset.univ := by simp [recognizeUniv]
example : ({true, false} : Finset Bool) = Finset.univ := by simp [recognizeUniv]

/-! ## Rewriting inside other terms -/

example (f : Fin 3 → ℕ) : ∑ i ∈ {0, 1, 2}, f i = ∑ i, f i := by
  simp only [recognizeUniv, Nat.card_eq_fintype_card, Fintype.card_fin]

example (f : Fin 3 → Set ℕ) : f '' {1, 2, 0} = Set.range f := by
  simp [recognizeUniv]

/-! ## Literals that are left alone -/

/-- `Nat.card α` must simplify to a numeral. -/
example : ({0, 1, 2} : Set (Fin 3)) = Set.univ := by
  fail_if_success simp only [recognizeUniv]
  simp only [recognizeUniv, Nat.card_eq_fintype_card, Fintype.card_fin]

-- too few distinct elements
example : ({0, 1, 3} : Set (Fin 3)) = {0, 1} := by
  fail_if_success simp only [recognizeUniv, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Set.ext (by decide)
example : ({0, 1, 1} : Finset (Fin 3)) = {0, 1} := by
  fail_if_success simp only [recognizeUniv, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

-- not a literal
example (s : Set (Fin 3)) : insert 0 (insert 1 (insert 2 s)) = Set.univ := by
  fail_if_success simp only [recognizeUniv, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp [Set.eq_univ_iff_forall, Fin.forall_fin_succ]

-- elements whose equality `decide` cannot evaluate
example (x y : Fin 2) (h : x ≠ y) : ({x, y} : Set (Fin 2)) = Set.univ := by
  fail_if_success simp only [recognizeUniv, Nat.card_eq_fintype_card, Fintype.card_fin]
  ext z; revert x y z; decide

-- infinite types
example : ({0, 1} : Set ℕ) = {1, 0} := by
  fail_if_success simp only [recognizeUniv]
  exact Set.pair_comm 0 1
