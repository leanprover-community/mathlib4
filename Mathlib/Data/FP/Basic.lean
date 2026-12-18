/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Semiquot

import Mathlib.Algebra.Ring.Int.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Implementation of floating-point numbers (experimental).
-/

deprecated_module (since := "2026-10-02")

@[expose] public section

-- TODO add docs and remove `@[nolint docBlame]`

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def Int.shift2 (a b : ℕ) : ℤ → ℕ × ℕ
  | Int.ofNat e => (a <<< e, b)
  | Int.negSucc e => (a, b <<< e.succ)

namespace FP

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
inductive RMode
  | NE -- round to nearest even

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
class FloatCfg where
  (prec emax : ℕ)
  precPos : 0 < prec
  precMax : prec ≤ emax
attribute [nolint docBlame] FloatCfg.prec FloatCfg.emax FloatCfg.precPos FloatCfg.precMax

set_option linter.deprecated false
variable [C : FloatCfg]

set_option linter.concreteInstances false

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def prec :=
  C.prec

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def emax :=
  C.emax

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def emin : ℤ :=
  1 - C.emax

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def ValidFinite (e : ℤ) (m : ℕ) : Prop :=
  emin ≤ e + prec - 1 ∧ e + prec - 1 ≤ emax ∧ e = max (e + m.size - prec) emin
deriving Decidable

@[nolint docBlame, deprecated _root_.Float +typeChanged (since := "2026-10-02")]
inductive Float
  | inf : Bool → Float
  | nan : Float
  | finite : Bool → ∀ e m, ValidFinite e m → Float

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def Float.isFinite : Float → Bool
  | Float.finite _ _ _ _ => true
  | _ => false

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def toRat : ∀ f : Float, f.isFinite → ℚ
  | Float.finite s e m _, _ =>
    let (n, d) := Int.shift2 m 1 e
    let r := mkRat n d
    if s then -r else r

@[deprecated "no replacement" (since := "2026-10-02")]
theorem Float.Zero.valid : ValidFinite emin 0 :=
  ⟨by
    rw [add_sub_assoc]
    apply le_add_of_nonneg_right
    apply sub_nonneg_of_le
    apply Int.ofNat_le_ofNat_of_le
    exact C.precPos,
    suffices prec ≤ 2 * emax by
      rw [← Int.ofNat_le] at this
      rw [← sub_nonneg] at *
      simp only [emin, emax] at *
      lia
    le_trans C.precMax (Nat.le_mul_of_pos_left _ Nat.zero_lt_two),
    by (simp [sub_eq_add_neg, Int.natCast_nonneg])⟩

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def Float.zero (s : Bool) : Float :=
  Float.finite s emin 0 Float.Zero.valid

@[deprecated "no replacement" (since := "2026-10-02")]
instance : Inhabited Float :=
  ⟨Float.zero true⟩

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
protected def Float.sign' : Float → Semiquot Bool
  | Float.inf s => pure s
  | Float.nan => ⊤
  | Float.finite s _ _ _ => pure s

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
protected def Float.sign : Float → Bool
  | Float.inf s => s
  | Float.nan => false
  | Float.finite s _ _ _ => s

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
protected def Float.isZero : Float → Bool
  | Float.finite _ _ 0 _ => true
  | _ => false

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
protected def Float.neg : Float → Float
  | Float.inf s => Float.inf (not s)
  | Float.nan => Float.nan
  | Float.finite s e m f => Float.finite (not s) e m f

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
def divNatLtTwoPow (n d : ℕ) : ℤ → Bool
  | Int.ofNat e => n < d <<< e
  | Int.negSucc e => n <<< e.succ < d

-- TODO(Mario): Prove these and drop 'unsafe'
@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def ofPosRatDn (n : ℕ+) (d : ℕ+) : Float × Bool := by
  let e₁ : ℤ := n.val.size - d.val.size - prec
  obtain ⟨d₁, n₁⟩ := Int.shift2 d.val n.val (e₁ + prec)
  let e₂ := if n₁ < d₁ then e₁ - 1 else e₁
  let e₃ := max e₂ emin
  obtain ⟨d₂, n₂⟩ := Int.shift2 d.val n.val (e₃ + prec)
  let r := mkRat n₂ d₂
  let m := r.floor
  refine (Float.finite Bool.false e₃ (Int.toNat m) ?_, r.den = 1)
  exact lcProof

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def nextUpPos (e m) (v : ValidFinite e m) : Float :=
  let m' := m.succ
  if ss : m'.size = m.size then
    Float.finite false e m' (by unfold ValidFinite at *; rw [ss]; exact v)
  else if h : e = emax then Float.inf false else Float.finite false e.succ (Nat.div2 m') lcProof

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def nextDnPos (e m) (v : ValidFinite e m) : Float :=
  match h : m with
  | 0 => nextUpPos _ _ Float.Zero.valid
  | Nat.succ m' =>
    if ss : m'.size = m.size then
      Float.finite false e m' (by subst h; unfold ValidFinite at *; rw [ss]; exact v)
    else
      if h : e = emin then Float.finite false emin m' lcProof
      else Float.finite false e.pred (2 * m' + 1) lcProof

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def nextUp : Float → Float
  | Float.finite Bool.false e m f => nextUpPos e m f
  | Float.finite Bool.true e m f => Float.neg <| nextDnPos e m f
  | f => f

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def nextDn : Float → Float
  | Float.finite Bool.false e m f => nextDnPos e m f
  | Float.finite Bool.true e m f => Float.neg <| nextUpPos e m f
  | f => f

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def ofRatUp : ℚ → Float
  | ⟨0, _, _, _⟩ => Float.zero false
  | ⟨Nat.succ n, d, h, _⟩ =>
    let (f, exact) := ofPosRatDn n.succPNat (.mk d (Nat.pos_of_ne_zero h))
    if exact then f else nextUp f
  | ⟨Int.negSucc n, d, h, _⟩ => Float.neg (ofPosRatDn n.succPNat (.mk d (Nat.pos_of_ne_zero h))).1

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def ofRatDn (r : ℚ) : Float :=
  Float.neg <| ofRatUp (-r)

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def ofRat : RMode → ℚ → Float
  | RMode.NE, r =>
    let low := ofRatDn r
    let high := ofRatUp r
    if hf : high.isFinite then
      if r = toRat _ hf then high
      else
        if lf : low.isFinite then
          if r - toRat _ lf > toRat _ hf - r then high
          else
            if r - toRat _ lf < toRat _ hf - r then low
            else
              match low, lf with
              | Float.finite _ _ m _, _ => if 2 ∣ m then low else high
        else Float.inf true
    else Float.inf false

namespace Float

@[deprecated "no replacement" (since := "2026-10-02")]
instance : Neg Float :=
  ⟨Float.neg⟩

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def add (mode : RMode) : Float → Float → Float
  | nan, _ => nan
  | _, nan => nan
  | inf Bool.true, inf Bool.false => nan
  | inf Bool.false, inf Bool.true => nan
  | inf s₁, _ => inf s₁
  | _, inf s₂ => inf s₂
  | finite s₁ e₁ m₁ v₁, finite s₂ e₂ m₂ v₂ =>
    let f₁ := finite s₁ e₁ m₁ v₁
    let f₂ := finite s₂ e₂ m₂ v₂
    ofRat mode (toRat f₁ rfl + toRat f₂ rfl)

@[deprecated "no replacement" (since := "2026-10-02")]
unsafe instance : Add Float :=
  ⟨Float.add RMode.NE⟩

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def sub (mode : RMode) (f1 f2 : Float) : Float :=
  add mode f1 (-f2)

@[deprecated "no replacement" (since := "2026-10-02")]
unsafe instance : Sub Float :=
  ⟨Float.sub RMode.NE⟩

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def mul (mode : RMode) : Float → Float → Float
  | nan, _ => nan
  | _, nan => nan
  | inf s₁, f₂ => if f₂.isZero then nan else inf (xor s₁ f₂.sign)
  | f₁, inf s₂ => if f₁.isZero then nan else inf (xor f₁.sign s₂)
  | finite s₁ e₁ m₁ v₁, finite s₂ e₂ m₂ v₂ =>
    let f₁ := finite s₁ e₁ m₁ v₁
    let f₂ := finite s₂ e₂ m₂ v₂
    ofRat mode (toRat f₁ rfl * toRat f₂ rfl)

@[nolint docBlame, deprecated "no replacement" (since := "2026-10-02")]
unsafe def div (mode : RMode) : Float → Float → Float
  | nan, _ => nan
  | _, nan => nan
  | inf _, inf _ => nan
  | inf s₁, f₂ => inf (xor s₁ f₂.sign)
  | f₁, inf s₂ => zero (xor f₁.sign s₂)
  | finite s₁ e₁ m₁ v₁, finite s₂ e₂ m₂ v₂ =>
    let f₁ := finite s₁ e₁ m₁ v₁
    let f₂ := finite s₂ e₂ m₂ v₂
    if f₂.isZero then inf (xor s₁ s₂) else ofRat mode (toRat f₁ rfl / toRat f₂ rfl)

end Float

end FP
