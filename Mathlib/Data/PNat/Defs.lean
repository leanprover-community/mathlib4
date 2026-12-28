/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Neil Strickland
-/
module

public import Mathlib.Algebra.Order.Nonneg.Order
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.PNat.Notation
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Coe
public import Mathlib.Tactic.Lift

import Mathlib.Tactic.Basify.Attr

/-!
# The positive natural numbers

This file contains the definitions, and basic results.
Most algebraic facts are deferred to `Data.PNat.Basic`, as they need more imports.
-/

@[expose] public section

instance : One ℕ+ :=
  ⟨⟨1, Nat.zero_lt_one⟩⟩

instance (n : ℕ) [NeZero n] : OfNat ℕ+ n :=
  ⟨⟨n, Nat.pos_of_ne_zero <| NeZero.ne n⟩⟩

namespace PNat

@[deprecated (since := "2026-12-26")] alias mk_coe := Pos.val_mk

/-- Predecessor of a `ℕ+`, as a `ℕ`. -/
def natPred (i : ℕ+) : ℕ :=
  i - 1

@[simp]
theorem natPred_eq_pred {n : ℕ} (h : 0 < n) : natPred (⟨n, h⟩ : ℕ+) = n.pred :=
  rfl

end PNat

namespace Nat

/-- Convert a natural number to a positive natural number. The
  positivity assumption is inferred by `dec_trivial`. -/
def toPNat (n : ℕ) (h : 0 < n := by decide) : ℕ+ :=
  ⟨n, h⟩

/-- Write a successor as an element of `ℕ+`. -/
def succPNat (n : ℕ) : ℕ+ :=
  ⟨succ n, succ_pos n⟩

@[simp]
theorem val_succPNat (n : ℕ) : (succPNat n : ℕ) = succ n :=
  rfl

@[deprecated (since := "2026-12-27")] alias succPNat_coe := val_succPNat

@[simp]
theorem natPred_succPNat (n : ℕ) : n.succPNat.natPred = n :=
  rfl

@[simp]
theorem _root_.PNat.succPNat_natPred (n : ℕ+) : n.natPred.succPNat = n :=
  Pos.ext <| succ_pred_eq_of_pos n.val_pos

/-- Convert a natural number to a `PNat`. `n+1` is mapped to itself,
  and `0` becomes `1`. -/
def toPNat' (n : ℕ) : ℕ+ :=
  succPNat (pred n)

@[simp]
theorem toPNat'_zero : Nat.toPNat' 0 = 1 := rfl

@[simp]
theorem val_toPNat' : ∀ n : ℕ, (toPNat' n : ℕ) = ite (0 < n) n 1
  | 0 => rfl
  | m + 1 => by
    rw [ite_eq_left (succ_pos m)]
    rfl

@[deprecated (since := "2026-12-27")] alias toPNat'_coe := val_toPNat'

end Nat

namespace PNat

open Nat

@[deprecated (since := "2026-12-26")] alias mk_le_mk := Pos.mk_le_mk
@[deprecated (since := "2026-12-26")] alias mk_lt_mk := Pos.mk_lt_mk

/-- We now define a long list of structures on ℕ+ induced by
similar structures on ℕ. Most of these behave in a completely
obvious way, but there are a few things to be said about
subtraction, division and powers.
-/
@[norm_cast, basify_simp ←]
theorem val_le_val (n k : ℕ+) : (n : ℕ) ≤ k ↔ n ≤ k :=
  Iff.rfl

@[deprecated (since := "2026-12-27")] alias coe_le_coe := val_le_val

@[norm_cast, basify_simp ←]
theorem val_lt_val (n k : ℕ+) : (n : ℕ) < k ↔ n < k :=
  Iff.rfl

@[deprecated (since := "2026-12-27")] alias coe_lt_coe := val_lt_val

@[simp]
theorem pos (n : ℕ+) : 0 < (n : ℕ) :=
  n.val_pos

@[deprecated (since := "2026-12-26")] alias eq := Pos.ext
@[deprecated (since := "2026-12-26")] alias coe_injective := Pos.val_injective

@[simp]
theorem ne_zero (n : ℕ+) : (n : ℕ) ≠ 0 :=
  n.val_pos.ne'

instance _root_.NeZero.pnat {a : ℕ+} : NeZero (a : ℕ) :=
  ⟨a.ne_zero⟩

@[basify_simp]
theorem val_toPNat' {n : ℕ} : 0 < n → (n.toPNat' : ℕ) = n :=
  succ_pred_eq_of_pos

@[deprecated (since := "2026-12-27")] alias toPNat'_coe := val_toPNat'

@[simp]
theorem toPNat'_val (n : ℕ+) : (n : ℕ).toPNat' = n :=
  Pos.ext (val_toPNat' n.pos)

@[deprecated (since := "2026-12-27")] alias coe_toPNat' := toPNat'_val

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
  Pos.val_injective.eq_iff' val_one

@[deprecated (since := "2026-12-27")] alias coe_eq_one_iff := val_eq_one_iff

instance : WellFoundedRelation ℕ+ :=
  measure (fun (a : ℕ+) => (a : ℕ))

/-- Strong induction on `ℕ+`. -/
def strongInductionOn {p : ℕ+ → Sort*} (n : ℕ+) : (∀ k, (∀ m, m < k → p m) → p k) → p n
  | IH => IH _ fun a _ => strongInductionOn a IH
termination_by n.val

/-- We define `m % k` and `m / k` in the same way as for `ℕ`
  except that when `m = n * k` we take `m % k = k` and
  `m / k = n - 1`.  This ensures that `m % k` is always positive
  and `m = (m % k) + k * (m / k)` in all cases.  Later we
  define a function `div_exact` which gives the usual `m / k`
  in the case where `k` divides `m`.
-/
def modDivAux : ℕ+ → ℕ → ℕ → ℕ+ × ℕ
  | k, 0, q => ⟨k, q.pred⟩
  | _, r + 1, q => ⟨⟨r + 1, Nat.succ_pos r⟩, q⟩

/-- `mod_div m k = (m % k, m / k)`.
  We define `m % k` and `m / k` in the same way as for `ℕ`
  except that when `m = n * k` we take `m % k = k` and
  `m / k = n - 1`.  This ensures that `m % k` is always positive
  and `m = (m % k) + k * (m / k)` in all cases.  Later we
  define a function `div_exact` which gives the usual `m / k`
  in the case where `k` divides `m`.
-/
def modDiv (m k : ℕ+) : ℕ+ × ℕ :=
  modDivAux k ((m : ℕ) % (k : ℕ)) ((m : ℕ) / (k : ℕ))

/-- We define `m % k` in the same way as for `ℕ`
  except that when `m = n * k` we take `m % k = k` This ensures that `m % k` is always positive.
-/
def mod (m k : ℕ+) : ℕ+ :=
  (modDiv m k).1

/-- We define `m / k` in the same way as for `ℕ` except that when `m = n * k` we take
  `m / k = n - 1`. This ensures that `m = (m % k) + k * (m / k)` in all cases. Later we
  define a function `div_exact` which gives the usual `m / k` in the case where `k` divides `m`.
-/
def div (m k : ℕ+) : ℕ :=
  (modDiv m k).2

theorem val_mod (m k : ℕ+) :
    (mod m k : ℕ) = ite ((m : ℕ) % (k : ℕ) = 0) (k : ℕ) ((m : ℕ) % (k : ℕ)) := by
  dsimp [mod, modDiv]
  cases (m : ℕ) % (k : ℕ) with
  | zero =>
    rw [ite_eq_left rfl]
    rfl
  | succ n =>
    rw [ite_eq_right n.succ_ne_zero]
    rfl

@[deprecated (since := "2026-12-27")] alias mod_coe := val_mod

theorem div_coe (m k : ℕ+) :
    (div m k : ℕ) = ite ((m : ℕ) % (k : ℕ) = 0) ((m : ℕ) / (k : ℕ)).pred ((m : ℕ) / (k : ℕ)) := by
  dsimp [div, modDiv]
  cases (m : ℕ) % (k : ℕ) with
  | zero =>
    rw [ite_eq_left rfl]
    rfl
  | succ n =>
    rw [ite_eq_right n.succ_ne_zero]
    rfl

/-- If `h : k | m`, then `k * (div_exact m k) = m`. Note that this is not equal to `m / k`. -/
def divExact (m k : ℕ+) : ℕ+ :=
  ⟨(div m k).succ, Nat.succ_pos _⟩

end PNat

section CanLift

@[deprecated Pos.canLift +typeChanged (since := "2026-12-26")]
theorem Nat.canLiftPNat : CanLift ℕ ℕ+ Pos.val (fun n => 0 < n) :=
  ⟨fun n hn => ⟨Nat.toPNat' n, PNat.val_toPNat' hn⟩⟩

instance Int.canLiftPNat : CanLift ℤ ℕ+ (↑) ((0 < ·)) :=
  ⟨fun n hn =>
    ⟨Nat.toPNat' (Int.natAbs n), by
      rw [Nat.val_toPNat', ite_eq_left (Int.natAbs_pos.2 hn.ne'),
        Int.natAbs_of_nonneg hn.le]⟩⟩

end CanLift

/-- A `Pos.mk`-free eliminator for `ℕ+`, exposing the underlying natural and its positivity.
See `NNReal.recToNNReal` for why `basify` needs this shape. -/
@[elab_as_elim, basify_elim]
def PNat.recToPNat {C : ℕ+ → Sort*} (mk : ∀ (n : ℕ) (_pos : 0 < n), C n.toPNat') (t : ℕ+) :
    C t :=
  PNat.toPNat'_val t ▸ mk t t.pos
