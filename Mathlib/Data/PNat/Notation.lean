/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Simon Hudon, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Order.Nonneg.Defs
public import Mathlib.Data.Nat.Notation

import Mathlib.Tactic.Basify.Attr

/-!
# Definition and notation for positive natural numbers

We provide the `One`, `Add` and `Mul` instances on `ℕ+` in this file, even though they could be
obtained in later files from the analogous instances on `Pos`. We provide them here because they
are needed in low-level files in the import hierarchy. There is no real possibility of these not
being definitionally equal to the `Pos` instances at reducible transparency, but nevertheless this
is tested in `Mathlib/Data/PNat/Basic.lean`.
-/

@[expose] public section

/-- `ℕ+` is the type of positive natural numbers. It is defined as `Pos ℕ`,
  and the VM representation of `ℕ+` is the same as `ℕ` because the proof
  is not stored. -/
abbrev PNat := Pos ℕ

@[inherit_doc]
notation "ℕ+" => PNat

instance : Repr ℕ+ :=
  ⟨fun n n' => reprPrec n.val n'⟩

instance : One ℕ+ :=
  ⟨⟨1, Nat.zero_lt_one⟩⟩

instance (n : ℕ) [NeZero n] : OfNat ℕ+ n :=
  ⟨⟨n, Nat.pos_of_ne_zero <| NeZero.ne n⟩⟩

instance : Add ℕ+ :=
  ⟨fun m n ↦ ⟨m.val + n.val, Nat.add_pos_left m.val_pos n.val⟩⟩

instance : Mul ℕ+ :=
  ⟨fun m n ↦ ⟨m.val * n.val, Nat.mul_pos m.val_pos n.val_pos⟩⟩

namespace PNat

@[simp]
theorem pos (n : ℕ+) : 0 < (n : ℕ) :=
  n.val_pos

@[simp]
theorem ne_zero (n : ℕ+) : (n : ℕ) ≠ 0 :=
  Nat.ne_of_gt n.val_pos

instance _root_.NeZero.pnat {a : ℕ+} : NeZero (a : ℕ) :=
  ⟨a.ne_zero⟩

@[norm_cast, basify_simp ←]
theorem val_inj {m n : ℕ+} : (m : ℕ) = n ↔ m = n :=
  Pos.val_inj

@[deprecated (since := "2026-12-27")] alias coe_inj := val_inj

instance : Inhabited ℕ+ :=
  ⟨1⟩

-- Some lemmas that rewrite `PNat.mk n h`, for `n` an explicit numeral, into explicit numerals.
theorem mk_one {h} : (⟨1, h⟩ : ℕ+) = (1 : ℕ+) :=
  rfl

@[norm_cast, basify_op]
theorem val_one : ((1 : ℕ+) : ℕ) = 1 :=
  rfl

@[deprecated (since := "2026-12-27")] alias one_coe := val_one

@[simp, norm_cast]
theorem val_eq_one_iff {m : ℕ+} : (m : ℕ) = 1 ↔ m = 1 :=
  val_inj (n := 1)

@[deprecated (since := "2026-12-27")] alias coe_eq_one_iff := val_eq_one_iff

@[norm_cast, basify_op]
theorem val_add (m n : ℕ+) : ((m + n : ℕ+) : ℕ) = m + n :=
  rfl

@[deprecated (since := "2026-12-27")] alias add_coe := val_add

@[norm_cast, basify_op]
theorem val_mul (m n : ℕ+) : ((m * n : ℕ+) : ℕ) = m * n :=
  rfl

@[deprecated (since := "2026-12-27")] alias mul_coe := val_mul

/-- An induction principle for `ℕ+`: it takes values in `Sort*`, so it applies also to Types,
not only to `Prop`. -/
@[elab_as_elim, induction_eliminator]
def recOn (n : ℕ+) {p : ℕ+ → Sort*} (one : p 1) (succ : ∀ n, p n → p (n + 1)) : p n := by
  rcases n with ⟨n, h⟩
  induction n with
  | zero => exact absurd h (by decide)
  | succ n IH =>
    rcases n with - | n
    · exact one
    · exact succ _ (IH n.succ_pos)

@[simp]
theorem recOn_one {p} (one succ) : @PNat.recOn 1 p one succ = one :=
  rfl

@[simp]
theorem recOn_succ (n : ℕ+) {p : ℕ+ → Sort*} (one succ) :
    @PNat.recOn (n + 1) p one succ = succ n (@PNat.recOn n p one succ) := by
  obtain ⟨n, h⟩ := n
  cases n with
  | zero => exact absurd h (by decide)
  | succ n => rfl

instance : WellFoundedRelation ℕ+ :=
  measure (fun (a : ℕ+) => (a : ℕ))

end PNat
