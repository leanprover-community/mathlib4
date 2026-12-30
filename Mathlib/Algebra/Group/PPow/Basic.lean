/-
Copyright (c) 2024 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.PPow.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.Nonneg.Mul

/-!
# Algebra of positive powers

Basic identities for powers indexed by `ℕ+`,
such as distributivity and commutativity of positive powers.
-/

public section

variable {M : Type*}

section Semigroup

variable [Semigroup M]

@[to_additive (reorder := n x m) add_psmul]
lemma ppow_add (x : M) (n m : ℕ+) : x ^ (n + m) = x ^ n * x ^ m :=
  m.recOn (by simp [ppow_succ]) fun k hk => by
    rw [show n + (k + 1) = n + k + 1 from Pos.ext (Nat.add_assoc ..).symm, ppow_succ, ppow_succ, hk,
      mul_assoc]

@[to_additive (reorder := n x m) mul_comm_psmul]
lemma ppow_mul_comm (x : M) (n m : ℕ+) : x ^ n * x ^ m = x ^ m * x ^ n := by
  rw [← ppow_add, ← ppow_add, show n + m = m + n from Pos.ext (Nat.add_comm ..)]

@[to_additive (reorder := n x) rmul_comm_psmul']
lemma ppow_mul_comm' (x : M) (n : ℕ+) : x ^ n * x = x * x ^ n := by
  simpa only [ppow_one] using ppow_mul_comm x n 1

@[to_additive (reorder := n x m) mul_psmul]
lemma ppow_mul (x : M) (n m : ℕ+) : x ^ (n * m) = (x ^ n) ^ m :=
  m.recOn (by rw [show n * 1 = n from Pos.ext (Nat.mul_one _), ppow_one]) fun k hk => by
    rw [show n * (k + 1) = n * k + n from Pos.ext (Nat.mul_succ ..), ppow_add, hk, ppow_succ]

end Semigroup

instance Nat.instPosMulStrictMono : PosMulStrictMono ℕ where
  mul_lt_mul_of_pos_left _a ha _b _c hbc := Nat.mul_lt_mul_of_pos_left hbc ha

instance AddSemigroup.instPNatMulAction [AddSemigroup M] : MulAction ℕ+ M where
  one_smul := one_psmul
  mul_smul n m x := by rw [mul_comm, mul_psmul]

section CommSemigroup

variable [CommSemigroup M]

/-- `(· ^ (n : ℕ+))` as a `MulHom`. -/
@[expose, to_additive (attr := simps)
  /-- `((n : ℕ+) • ·)` as an `AddHom`. -/]
def ppowMulHom (n : ℕ+) : M →ₙ* M where
  toFun x := x ^ n
  map_mul' := mul_ppow (n := n)

end CommSemigroup

@[to_additive]
theorem pow_mul_comm'' [Monoid M] (a : M) (n : ℕ+) : a ^ n * a = a * a ^ n := by
  exact ppow_mul_comm' a n
