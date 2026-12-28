/-
Copyright (c) 2020 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Massot, Alex Brodbelt
-/
module

public meta import Mathlib.Tactic.Group.Common
public meta import Mathlib.Util.Qq
public import Mathlib.Algebra.Group.Commutator  -- shake: keep (tactic dependency)
public import Mathlib.Algebra.Group.Conj  -- shake: keep (`conj_zpow`, for cyclic reduction)
public import Mathlib.Algebra.Order.Sub.Basic  -- shake: keep (tactic dependency)
public import Mathlib.Tactic.FailIfNoProgress
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Common

/-!
# `group` tactic

A tactic for solving equations in groups, where the exponents can also contain variables.

More precisely, expressions of the following form are supported:
- the identity `1`
- variables
- multiplication of expressions (`a * b`)
- inversion of expressions (`a⁻¹`)
- division of expressions (`a / b`, as `a * b⁻¹`)
- exponentiation of expressions (`a ^ n`; the exponent must have type `ℤ` or `ℕ`,
  and is itself normalised by `ring`)

The extension to exponents means that something like `(a * b) ^ n * b⁻¹ = (a * b) ^ (n - 1) * a`
can be proved, even though it is not strictly speaking an equation in the language of groups.

## Implementation notes

The basic approach to prove equalities is to normalise both sides and check for equality.
The normalisation is guided by building a value in the type `ExProd`
(see `Mathlib.Tactic.Group.Common`) at the meta level, together with a proof (at the base level)
that the original value is equal to the normalised version.

The normalisation proceeds in steps. The two sides are compared after each step, so that a goal
which closes early does not pay for the later steps.

- `eval` maps an expression to a *word*: a product of *syllables* `x ^ e`, where the base `x` is an
  atom or again a word (a *compound* base), and the exponent `e` is a polynomial normalised by
  `ring`. Neighbouring syllables with the same base are merged, or cancelled:
  `a * b * b⁻¹ * a = a ^ 2`.
  Any expression not of the above formats is treated as an atom (the same as a variable).
- `evalLeastRotation` rewrites every power, innermost first, as a conjugate of a power of the
  least rotation of its base, or of the inverse of its base: `(b * a) ^ n = b * (a * b) ^ n * b⁻¹`.
  A base which is itself a power is replaced by its primitive root here:
  `(a * b * a * b) ^ n = (a * b) ^ (n * 2)`. The least rotation is rewritten by `evalSeams` with
  `compress` set, which also moves the copies which a neighbour holds in another spelling.
- `openEnds` opens one copy at each end of every power with a constant exponent:
  `(a * b) ^ 5 = a * b * (a * b) ^ 3 * a * b`.
- `evalSeams` moves copies of the base of a power across the ends of the power, as long as the
  word gets smaller: `(a * b) ^ n * b⁻¹ = (a * b) ^ (n - 1) * a`.
- `evalCompression` writes runs of copies as powers with a constant exponent, with the fewest
  syllables: `a * b * a * b * a * b = (a * b) ^ 3`. After this `evalSeams` runs again.

The steps after `eval` are listed in `steps`.

As for `ring`, there are three tactics:
- `group1`, in this file, closes the goal or fails;
- `group_nf`, in `Mathlib.Tactic.Group.GroupNF`, rewrites group expressions into their normal form,
  and cancels the ends which the two sides of an equation share;
- `group`, in that file too, tries `group1` and falls back to `group_nf`.

## Caveats and future work

The normalized form of an expression is the one that is useful for the tactic,
but not as nice to read. To remedy this, the user-facing normalization calls `ExProd.cleanup`.

The normalisation is not complete: there are equations which hold in every group and which `group`
does not close. Those which are known are recorded in `MathlibTest/Tactic/Group.lean`.

Definitions are unfolded by the lemmas tagged `@[group_simps]`, where they are imported, such as
the commutator `⁅a, b⁆`.

Truncated subtraction in an exponent of type `ℕ` is not supported, unless it is of the form
`n - n`: the exponent `k - l` is an atom. Use an exponent of type `ℤ` instead.

A power which `evalCompression` writes keeps the base it was found with, because only
`evalLeastRotation` chooses between a base and its inverse. So `(a * c⁻¹) ^ (-4)` and the flat
`c * a⁻¹ * c * a⁻¹ * c * a⁻¹ * c * a⁻¹` are not brought to the same normal form.

## Tags

group, exponent, power, normal form
-/

public section

namespace Mathlib.Tactic.Group

open Lean Meta Mathlib Tactic AtomM Qq Elab.Tactic
open Mathlib.Tactic.Ring (RatCoeff rcℕ ringCompare)
open Mathlib.Tactic.Ring.Common (ExSum Result evalAdd evalNeg evalSub)

meta section

/--
A typed expression of type `CommRing ℤ` used when we are negating exponents (see `evalNeg`).
-/
def rℤ : Q(CommRing ℤ) := q(Int.instCommRing)

variable {u : Lean.Level} {α : Q(Type u)} {gα : Q(Group $α)}

initialize registerTraceClass `Tactic.group
initialize registerTraceClass `Tactic.group.detail

variable {G : Type*} [Group G]
variable {a a' b b' c d e g gi p r s x y : G}

@[to_additive one_zsmul_of]
theorem zpow_one_of (r : G) {o : ℤ} (ho : (1 : ℤ) = o) : r ^ o = r := by rw [← ho, zpow_one]

@[to_additive neg_one_zsmul_of]
theorem zpow_neg_one_of {o m : ℤ} (ho : (1 : ℤ) = o) (hm : -o = m) (hi : r⁻¹ = d) :
    r ^ m = d := by
  subst ho hm hi; exact zpow_neg_one r

@[to_additive]
theorem zpow_congr {n n' : ℤ} (ha : a = a') (hn : n = n') (hc : a' ^ n' = c) : a ^ n = c := by
  rw [ha, hn, hc]

@[to_additive]
theorem mul_congr (ha : a = a') (hb : b = b') (hc : a' * b' = c) : a * b = c := by
  rw [ha, hb, hc]

@[to_additive]
theorem mul_assoc_congr (hy : x = y) (hr : p * y * b = r) : p * (x * b) = r := by
  rw [← hr, hy, mul_assoc]

mutual

/-- A cleanup routine, which writes a normalized word `va` in a more human-friendly format: the
product of its syllables, nested to the left, where

* `x ^ 1 = x`
* `x ^ (-1) = x⁻¹`
* any other exponent is cleaned up by `RingNF.cleanup`
* a compound base is cleaned up in the same way.

For example, `a ^ (Nat.rawCast 1 + 0) * (b ^ ((Int.negOfNat 1).rawCast + 0) * 1) = a * b⁻¹`.

The clean form is written out from `va` rather than found by `simp`, which would traverse the whole
word, and the atoms in it, with every lemma. -/
partial def ExProd.cleanup {a : Q($α)} : ExProd gα a → AtomM ((b : Q($α)) × Q($a = $b))
  | .one => return ⟨_, q(rfl)⟩
  | .mul vx ve vb => do
    let ⟨y, hy⟩ ← vx.cleanup ve
    let ⟨r, hr⟩ ← go y vb
    return ⟨r, q(mul_congr $hy rfl $hr)⟩
where
  /-- The clean form of `p * b`, for a `p` which is already clean: the syllables of `b` are
  appended to `p` one by one. -/
  go {b : Q($α)} (p : Q($α)) : ExProd gα b → AtomM ((r : Q($α)) × Q($p * $b = $r))
    | .one => return ⟨p, q(mul_one $p)⟩
    | .mul vx ve vb => do
      let ⟨y, hy⟩ ← vx.cleanup ve
      let ⟨r, hr⟩ ← go q($p * $y) vb
      return ⟨r, q(mul_assoc_congr $hy $hr)⟩

/-- The clean form of the syllable `x ^ e` with base `vx` and exponent `ve`, as described in
`ExProd.cleanup`. -/
partial def ExBase.cleanup {x : Q($α)} {e : Q(ℤ)} (vx : ExBase gα x)
    (ve : ExSum RatCoeff sℤ e) : AtomM ((y : Q($α)) × Q($x ^ $e = $y)) := do
  let ⟨x', hx⟩ ← match vx with
    | .atom _ => pure (⟨x, q(rfl)⟩ : (x' : Q($α)) × Q($x = $x'))
    | .prod vw => vw.cleanup
  let ⟨o, vo, po⟩ ← oneℤ
  if ve.cmp rcℕ ringCompare vo == .eq then
    have : $e =Q $o := ⟨⟩
    return ⟨x', q(Eq.trans (zpow_one_of $x $po) $hx)⟩
  let ⟨m, vm, pm⟩ ← evalNeg rcℤ rℤ vo
  if ve.cmp rcℕ ringCompare vm == .eq then
    have : $e =Q $m := ⟨⟩
    return ⟨q($x'⁻¹), q(zpow_neg_one_of $po $pm (congrArg (fun z : $α => z⁻¹) $hx))⟩
  let r ← RingNF.cleanup {} { expr := e }
  have e' : Q(ℤ) := r.expr
  have he : Q($e = $e') := ← r.getProof
  return ⟨q($x' ^ $e'), q(zpow_congr $hx $he rfl)⟩

end

/-- Formats a normalized word `va` for the trace: it is cleaned up by `ExProd.cleanup`, which is
how `group_nf` would leave it. -/
def ppWord {a : Q($α)} (va : ExProd gα a) : AtomM MessageData :=
  return m!"{(← va.cleanup).1}"

/-- Runs `k`, which rewrites the expression `e`, in a trace node `step: input ↝ result`, where
`input` shows `e` and the result is cleaned up. The node is left out if `k` returns `e` and traces
nothing. -/
def withTraceStep {e : Q($α)} (step : String) (input : AtomM MessageData)
    (k : AtomM (Result (ExProd gα) e)) (cls : Name := `Tactic.group) :
    AtomM (Result (ExProd gα) e) := do
  unless ← isTracingEnabledFor cls do return ← k
  let saved ← getTraces
  let (r, childless) ← withTraceNode cls (fun
    | .ok (r, _) => return m!"{step}: {← input} ↝ {← ppWord r.val}"
    | .error _ => return m!"{step}: {← input}") do
      let r ← k
      return (r, (← getTraces).isEmpty)
  if childless && r.expr == e then modifyTraces fun _ => saved
  return r

/-- Adds a line to the trace. The message is only built if `trace.Tactic.group` is enabled. -/
def traceGroup (msg : AtomM MessageData) : AtomM Unit := do
  if ← isTracingEnabledFor `Tactic.group then addTrace `Tactic.group (← msg)

@[to_additive]
theorem eq_zpow_mul_one_of {G : Type*} [Group G] (a : G) {o : ℤ} (h : (1 : ℤ) = o) :
    a = a ^ o * 1 := by
  rw [← h, zpow_one, mul_one]

/--
Evaluates an atom, an expression where `group` can find no additional structure.

* `a = a ^ 1 * 1`

`e` is first rewritten by the context's `evalAtom`, which in `group_nf` normalises the group terms
inside it. The atom is then a new one, or an earlier one which the result is defeq to.
-/
def evalAtom (e : Q($α)) : AtomM (Result (ExProd gα) e) := do
  let r ← (← read).evalAtom e
  have e' : Q($α) := r.expr
  let (i, ⟨a', _⟩) ← addAtomQ e'
  let ⟨_, va, pa⟩ ← oneℤ
  return ⟨_, .mul (.atom (e := a') i) va .one, match r.proof? with
    | none =>
      have : $e =Q $e' := ⟨⟩
      q(eq_zpow_mul_one_of $a' $pa)
    | some (p : Q($e = $a')) => q(Eq.trans $p (eq_zpow_mul_one_of $a' $pa))⟩

/-! ### Multiplication, inversion and exponentiation -/

@[to_additive]
theorem zpow_zero_mul_one (a : G) : a ^ (0 : ℤ) * (1 : G) = 1 := by simp

@[to_additive]
theorem mul_zpow_add_overlap (a c : G) {n m nm : ℤ} (h : n + m = nm) :
    a ^ n * (a ^ m * c) = a ^ nm * c := by
  rw [← mul_assoc, ← zpow_add, h]

@[to_additive]
theorem mul_zpow_cancel (a c : G) {n m : ℤ} (h : n + m = 0) :
    a ^ n * (a ^ m * c) = c := by
  rw [← mul_assoc, ← zpow_add, h, zpow_zero, one_mul]

@[to_additive]
theorem mul_zpow_add_of {n m nm : ℤ} (h : n + m = nm) (hd : a ^ nm = d)
    (he : d * c = e) : a ^ n * (a ^ m * c) = e := by
  rw [← he, ← hd, ← mul_assoc, ← zpow_add, h]

@[to_additive]
theorem mul_cons_congr {n : ℤ} (h₁ : c * b = d) (h₂ : x ^ n * d = e) :
    (x ^ n * c) * b = e := by
  rw [mul_assoc, h₁, h₂]

@[to_additive]
theorem zpow_mul_inv_eq {n n' : ℤ} (hb : b⁻¹ = c) (hn : -n = n')
    (hd : c * (x ^ n' * 1) = d) : (x ^ n * b)⁻¹ = d := by
  rw [← hd, ← hb, ← hn, mul_inv_rev, zpow_neg, mul_one]

@[to_additive]
theorem zpow_zpow_mul_one (x : G) {k n kn : ℤ} (h : k * n = kn) :
    (x ^ k * (1 : G)) ^ n = x ^ kn * 1 := by
  simp [← zpow_mul, h]

@[to_additive]
theorem zpow_zpow_of {k n kn : ℤ} (h : k * n = kn) (hd : x ^ kn = d) :
    (x ^ k * 1) ^ n = d := by
  rw [mul_one, ← zpow_mul, h, hd]

@[to_additive]
theorem zpow_eq_zpow_mul_one (a : G) (n : ℤ) : a ^ n = a ^ n * 1 := (mul_one _).symm

/-- `one_mul` with the `1` of `Group`, as the tactic writes it, rather than that of
`MulOneClass`, which the kernel would have to unfold `Group` to match. -/
@[to_additive]
theorem one_mul_eq (a : G) : 1 * a = a := one_mul a

mutual

/-- Multiplies a syllable `a ^ n` to a word `vb` to get a normalized result word.

* `a ^ 0 * 1 = 1`
* `a ^ n * (x ^ m * c) = a ^ n * (x ^ m * c)` (if `a` and `x` are different bases)
* `a ^ n * (a ^ m * c) = c` (if `n + m = 0`)
* `a ^ n * (a ^ m * c) = a ^ (n + m) * c` (if `a` is an atom)
* `a ^ n * (a ^ m * c) = a ^ (n + m) * c` (if `a` is a compound base; computed using `evalPow`,
  which writes out the power if `n + m = ±1`, and `evalMul`)

Only the first syllable of `vb` is inspected. A cancellation which uncovers another one is
continued by `evalMul`.

For example, `(a * b) ^ n * ((a * b) ^ (1 - n) * c) = a * b * c`.
-/
partial def evalExBaseMul {a b : Q($α)} (va : ExBase gα a) {n : Q(ℤ)}
    (vn : ExSum RatCoeff sℤ n) (vb : ExProd gα b) :
  AtomM (Result (ExProd gα) q($a ^ $n * $b)) := do
  match (dependent := true) va, vb with
  | _, .one =>
    match (dependent := true) vn with
    | .zero => return ⟨_, .one, q(zpow_zero_mul_one $a)⟩ -- `a ^ 0 * 1 = 1`
    | vn => return ⟨_, .mul va vn .one, q(rfl)⟩
  | va, .mul (x := x) (e := m) vx vm (b := c) vc =>
    if !(va.cmp vx == .eq) then
      return ⟨_, .mul va vn (.mul vx vm vc), q(rfl)⟩
    else
      have : $x =Q $a := ⟨⟩
      let ⟨nm, vnm, pnm⟩ ← evalAdd rcℤ rcℕ vn vm
      match (dependent := true) vnm, va with
      | .zero, _ => return ⟨_, vc, q(mul_zpow_cancel $a $c $pnm)⟩ -- `a ^ n * a ^ m * c = c`
      | vnm, .atom _ => return ⟨_, .mul va vnm vc, q(mul_zpow_add_overlap $a $c $pnm)⟩
      -- a compound base is raised again by `evalPow`, which writes out an exponent `±1`
      | vnm, .prod vw =>
        let ⟨_, vd, pd⟩ ← evalPow vw vnm
        let ⟨_, ve, pe⟩ ← evalMul vd vc
        return ⟨_, ve, q(mul_zpow_add_of $pnm $pd $pe)⟩

/-- Multiplies two words `va, vb` together to get a normalized result word.

* `1 * b = b`
* `(x ^ n * a) * b = x ^ n * (a * b)` (uses `evalExBaseMul`)

The syllables of `va` are multiplied to `vb` one at a time, the last one first, so that a
cancellation carries on inward: `(a * b) * (b⁻¹ * a) = a ^ 2` and `(a * b) * (b⁻¹ * a⁻¹) = 1`.

Flat copies of a compound base are not absorbed into its power:
`(a * b) ^ n * (a * b) = (a * b) ^ n * a * b`.
-/
partial def evalMul {a b : Q($α)} (va : ExProd gα a) (vb : ExProd gα b) :
    AtomM (Result (ExProd gα) q($a * $b)) := do
  match (dependent := true) va with
  | .one =>
    return ⟨_, vb, q(one_mul_eq _)⟩
  | .mul vx vn vc =>
    let ⟨_, vd, pd⟩ ← evalMul vc vb
    let ⟨_, ve, pe⟩ ← evalExBaseMul vx vn vd
    return ⟨_, ve, q(mul_cons_congr $pd $pe)⟩

/-- Inverts a word `va` to get a normalized result word.

* `1⁻¹ = 1`
* `(x ^ n * b)⁻¹ = b⁻¹ * x ^ (-n)`

A compound base is kept as it is: `((a * b) ^ n * c)⁻¹ = c⁻¹ * (a * b) ^ (-n)`.
-/
partial def evalInv {a : Q($α)} (va : ExProd gα a) :
    AtomM (Result (ExProd gα) q($a⁻¹)) := do
  match (dependent := true) va with
  | .one => return ⟨_ , .one, q(inv_one)⟩
  | .mul vx vn vb =>
    let ⟨_, vbi, pbi⟩ ← evalInv vb
    let ⟨_, vn', pn⟩ ← evalNeg rcℤ rℤ vn
    let ⟨_, vd, pd⟩ ← evalMul vbi (.mul vx vn' .one)
    return ⟨_, vd, q(zpow_mul_inv_eq $pbi $pn $pd)⟩

/-- Exponentiates a word `va` by a polynomial `vn`, including several special cases.

* `a ^ 0 = 1`
* `1 ^ n = 1`
* `(x ^ k) ^ n = x ^ (k * n)` (if `x` is an atom)
* `(x ^ k) ^ n = x ^ (k * n)` (if `x` is a compound base; this power is evaluated again, so that
  it is written out if `k * n = ±1`)
* `a ^ 1 = a`
* `a ^ (-1) = a⁻¹` computed using `evalInv`

Otherwise `a ^ n` is just encoded as `a ^ n * 1`, one syllable with the compound base `a`,
whatever the sign of `n`.

This only builds the structure of the word. The powers are normalised by the steps after `eval`.
-/
partial def evalPow {a : Q($α)} {n : Q(ℤ)} (va : ExProd gα a) (vn : ExSum RatCoeff sℤ n) :
    AtomM (Result (ExProd gα) q($a ^ $n)) :=
  withTraceStep "evalPow" (ppWord (.mul (.prod va) vn .one)) (cls := `Tactic.group.detail) do
    match (dependent := true) vn, va with
    -- `a ^ 0 = 1`
    | .zero, _ => return ⟨_, .one, q(zpow_zero _)⟩
    -- `1 ^ n = 1`
    | _, .one => return ⟨_, .one, q(one_zpow _)⟩
    -- `(x ^ k) ^ n = x ^ (k * n)`
    | vn, .mul (x := x) (vx@(.atom _)) (e := k) vk .one =>
      let ⟨_, vkn, pkn⟩ ← Mathlib.Tactic.Ring.Common.evalMul rcℤ rcℕ vk vn
      return ⟨_, .mul vx vkn .one, q(zpow_zpow_mul_one $x $pkn)⟩
    -- a compound `x` is raised again, so that `k * n = ±1` writes it out
    | vn, .mul (.prod vw) (e := k) vk .one =>
      let ⟨_, vkn, pkn⟩ ← Mathlib.Tactic.Ring.Common.evalMul rcℤ rcℕ vk vn
      let ⟨_, vd, pd⟩ ← evalPow vw vkn
      return ⟨_, vd, q(zpow_zpow_of $pkn $pd)⟩
    | vn, va =>
      -- `(b * a * c) ^ (±1)` is `b * a * c` or its inverse, written out; `ring`'s normal forms of
      -- `1` and `-1` are not the literals
      let ⟨o, vo, po⟩ ← oneℤ
      if vn.cmp rcℕ ringCompare vo == .eq then
        have : $n =Q $o := ⟨⟩
        return ⟨_, va, q(zpow_one_of $a $po)⟩
      let ⟨m, vm, pm⟩ ← evalNeg rcℤ rℤ vo
      if vn.cmp rcℕ ringCompare vm == .eq then
        have : $n =Q $m := ⟨⟩
        let ⟨_, vai, pai⟩ ← evalInv va
        return ⟨_, vai, q(zpow_neg_one_of $po $pm $pai)⟩
      -- `(b * a * c) ^ n`, kept as one syllable
      return ⟨_, .mul (.prod va) vn .one, q(zpow_eq_zpow_mul_one $a $n)⟩

end

/-! ### Evaluation -/

theorem natCast_add_of {m n : ℕ} {m' n' : ℤ} (hm : (m : ℤ) = m') (hn : (n : ℤ) = n') :
    ((m + n : ℕ) : ℤ) = m' + n' := by rw [Int.natCast_add, hm, hn]

theorem natCast_mul_of {m n : ℕ} {m' n' : ℤ} (hm : (m : ℤ) = m') (hn : (n : ℤ) = n') :
    ((m * n : ℕ) : ℤ) = m' * n' := by rw [Int.natCast_mul, hm, hn]

theorem natCast_sub_self_of {m : ℕ} {m' : ℤ} (hm : (m : ℤ) = m') :
    ((m - m : ℕ) : ℤ) = m' - m' := by rw [Int.natCast_sub (Nat.le_refl _), hm]

theorem natCast_pow_of {m n : ℕ} {m' : ℤ} (hm : (m : ℤ) = m') :
    ((m ^ n : ℕ) : ℤ) = m' ^ n := by rw [Int.natCast_pow, hm]

/-- Converts an exponent `e` of type `ℕ` to an expression of type `ℤ`, by pushing the cast through
the operations of `ℕ`. This is used when evaluating a power with an exponent of type `ℕ`, so that
`ring` normalizes the exponent as a polynomial in `ℤ`.

* `↑(a + b) = ↑a + ↑b`
* `↑(a * b) = ↑a * ↑b`
* `↑(a ^ b) = ↑a ^ b`
* `↑(a - a) = ↑a - ↑a` (if the two sides of the subtraction are syntactically equal)

Otherwise the cast `↑e` is kept. In particular `↑(a - b)` is kept: truncated subtraction with a
side condition `b ≤ a` is out of scope for `group`, and an exponent of type `ℤ` should be used
instead.
-/
partial def natExpToInt_eq (e : Q(ℕ)) : MetaM ((eℤ : Q(ℤ)) × Q(($e : ℤ) = $eℤ)) := do
  match e with
  | ~q($a + $b) =>
    let ⟨aℤ, pa⟩ ← natExpToInt_eq a
    let ⟨bℤ, pb⟩ ← natExpToInt_eq b
    pure ⟨q($aℤ + $bℤ), q(natCast_add_of $pa $pb)⟩
  | ~q($a * $b) =>
    let ⟨aℤ, pa⟩ ← natExpToInt_eq a
    let ⟨bℤ, pb⟩ ← natExpToInt_eq b
    pure ⟨q($aℤ * $bℤ), q(natCast_mul_of $pa $pb)⟩
  | ~q($a - $b) =>
    let ⟨aℤ, pa⟩ ← natExpToInt_eq a
    if a.equal b then
      have : $a =Q $b := ⟨⟩
      pure ⟨q($aℤ - $aℤ), q(natCast_sub_self_of $pa)⟩
    else
      pure ⟨q(($e : ℤ)), q(rfl)⟩
  | ~q($a ^ $b) =>
    let ⟨aℤ, pa⟩ ← natExpToInt_eq a
    pure ⟨q($aℤ ^ $b), q(natCast_pow_of $pa)⟩
  | _ => pure ⟨q(($e : ℤ)), q(rfl)⟩

@[to_additive]
theorem pow_eq_of_zpow_eq {n : ℕ} {n' : ℤ}
    (ha : a = a') (hn : (n : ℤ) = n') (hc : a' ^ n' = c) : a ^ n = c := by
  rw [← zpow_natCast, ha, hn, hc]

@[to_additive]
theorem inv_congr (ha : a = a') (hc : a'⁻¹ = c) : a⁻¹ = c := by
  rw [ha, hc]

@[to_additive]
theorem div_congr (ha : a = a') (hb : b = b') (hd : b'⁻¹ = d) (hc : a' * d = c) : a / b = c := by
  rw [ha, hb, div_eq_mul_inv, hd, hc]

/--
Evaluates expression `e` of type `α` into a normalized representation as a word.
This is the main driver of `group`, which calls out to `evalMul`, `evalInv` and `evalPow`.

* `1` is the empty word.
* `a * b`, `a⁻¹` and `a ^ n` are evaluated by `evalMul`, `evalInv` and `evalPow`.
* `a / b` is evaluated as `a * b⁻¹`.
* An exponent `n` of type `ℤ` is normalized by `ring`.
  An exponent of type `ℕ` is first converted by `natExpToInt_eq`.
* Any other expression is rewritten by the lemmas tagged `@[group_simps]`, such as
  `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`, and is an atom if none applies.

This only builds the structure of the word. The powers are normalised by the steps after `eval`.
For example:

* `a * b * b⁻¹ = a`
* `(a ^ 2) ^ n = a ^ (n * 2)`
* `(a * b) ^ n * c` is a word of two syllables, the first with a compound base
* `(a * b)⁻¹ = b⁻¹ * a⁻¹`
-/
partial def eval (e : Q($α)) : AtomM (Result (ExProd gα) e) := Lean.withIncRecDepth do
  withTraceStep "eval" (pure m!"{e}") (cls := `Tactic.group.detail) do
    match e with
    | ~q(1) => return ⟨_, .one, q(rfl)⟩
    | _ =>
      -- not a product, a quotient, an inverse or a power: unfolded by the lemmas tagged
      -- `@[group_simps]`, such as `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`, and an atom if none applies
      let els : AtomM (Result (ExProd gα) e) := do
        let some ext ← getSimpExtension? `group_simps | evalAtom e
        let ctx ← Simp.mkContext {} (simpTheorems := #[← ext.getTheorems])
          (congrTheorems := ← getSimpCongrTheorems)
        let r := (← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore {})).1
        if r.expr == e then return ← evalAtom e
        have e' : Q($α) := r.expr
        let p : Q($e = $e') := ← r.getProof
        let ⟨_, va, pa⟩ ← eval e'
        pure ⟨_, va, q(Eq.trans $p $pa)⟩
      let .const n _ := (← withReducible <| whnf e).getAppFn | els
      match n with
      | ``HMul.hMul | ``Mul.mul => match e with
        | ~q($a * $b) =>
          let ⟨_, va, pa⟩ ← eval a
          let ⟨_, vb, pb⟩ ← eval b
          let ⟨_, vc, p⟩ ← evalMul va vb
          pure ⟨_, vc, q(mul_congr $pa $pb $p)⟩
        | _ => els
      | ``HPow.hPow | ``Pow.pow => match e with
        | ~q($a ^ ($n : ℤ)) =>
          let ⟨_, va, pa⟩ ← eval a
          let ⟨_, vn, pn⟩ ← Mathlib.Tactic.Ring.Common.eval rcℕ rcℤ Cache.int n
          let ⟨_, vc, pc⟩ ← evalPow va vn
          pure ⟨_, vc, q(zpow_congr $pa $pn $pc)⟩
        | ~q($a ^ ($n : ℕ)) =>
          let ⟨_, va, pa⟩ ← eval a
          let ⟨nℤ, pnat⟩ ← natExpToInt_eq n
          let ⟨_, vn, pn⟩ ← Mathlib.Tactic.Ring.Common.eval rcℕ rcℤ Cache.int nℤ
          let ⟨_, vc, pc⟩ ← evalPow va vn
          pure ⟨_, vc, q(pow_eq_of_zpow_eq $pa (Eq.trans «$pnat» «$pn») $pc)⟩
        | _ => els
      | ``Inv.inv => match e with
        | ~q($a⁻¹) =>
          let ⟨_, va, pa⟩ ← eval a
          let ⟨_, vc, pc⟩ ← evalInv va
          pure ⟨_, vc, q(inv_congr $pa $pc)⟩
        | _ => els
      | ``HDiv.hDiv | ``Div.div => match e with
        | ~q($a / $b) =>
          let ⟨_, va, pa⟩ ← eval a
          let ⟨_, vb, pb⟩ ← eval b
          let ⟨_, vd, pd⟩ ← evalInv vb
          let ⟨_, vc, pc⟩ ← evalMul va vd
          pure ⟨_, vc, q(div_congr $pa $pb $pd $pc)⟩
        | _ => els
      | _ => els

/-! ### The steps after evaluation -/

/-- The way in which `evalCompression` writes a stretch of syllables of a word. -/
inductive Piece where
  /-- The stretch is a single syllable, which is kept as it is. -/
  | syllable
  /-- The stretch is split in two at the syllable `mid`. -/
  | split (mid : ℕ)
  /-- The stretch is written as a power of its first `period` syllables. -/
  | power (period : ℕ)
  deriving Inhabited

@[to_additive]
theorem mul_zpow_congr {n : ℤ} (hp : x ^ n = p) (hb : b = b') (hd : p * b' = d) :
    x ^ n * b = d := by rw [hp, hb, hd]

@[to_additive]
theorem zpow_eq_mul_of {k s k' : ℤ} (hk : k - s = k') (h₁ : x ^ s = a)
    (h₂ : x ^ k' = b) (hc : a * b = c) : x ^ k = c := by
  rw [← hc, ← h₁, ← h₂, ← hk, ← zpow_add, add_sub_cancel]

@[to_additive]
theorem zpow_eq_mul_of' {k s k' : ℤ} (hk : k - s = k') (h₁ : x ^ s = a)
    (h₂ : x ^ k' = b) (hc : b * a = c) : x ^ k = c := by
  rw [← hc, ← h₁, ← h₂, ← hk, ← zpow_add, sub_add_cancel]

@[to_additive]
theorem mul_split_congr (ha : a = p * s) (hs : s = b) (hd : p * b = d) :
    a = d := by
  rw [ha, hs, hd]

@[to_additive]
theorem mul_split_step (x : G) (n : ℤ) (h : b = p * s) :
    x ^ n * b = (x ^ n * p) * s := by rw [h, mul_assoc]

/-- Splits a word `va` after its first `n` syllables, into a prefix `p` and a suffix `s` with a
proof of `a = p * s`.

* `a * b * c = (a * b) * c` (for `n = 2`)
* `a * b = (a * b) * 1` (if `n` is at least the number of syllables)
-/
def ExProd.splitAt {a : Q($α)} : ℕ → ExProd gα a →
    Σ (p s : Q($α)), ExProd gα p × ExProd gα s × Q($a = $p * $s)
  | 0, va => ⟨_, _, .one, va, q((one_mul $a).symm)⟩
  | _, .one => ⟨_, _, .one, .one, q((one_mul (1 : $α)).symm)⟩
  | n + 1, .mul (x := x) (e := e) vx ve vb =>
    let ⟨_, _, vp, vs, pf⟩ := vb.splitAt n
    ⟨_, _, .mul vx ve vp, vs, q(mul_split_step $x $e $pf)⟩

/-- Splits one copy `x ^ s` off the `i`-th syllable `x ^ k` of the word `va`, and multiplies it
to the syllables before it, or after it if `copyAfter` is set.

* `p * (x ^ k * r) = (p * x ^ s) * x ^ (k - s) * r`
* `p * (x ^ k * r) = p * x ^ (k - s) * (x ^ s * r)` (if `copyAfter`)

Returns `none` if the `i`-th syllable is not a compound power, or if the copy and its neighbour
do not share a base where they meet (see `touches`). If `letters` is set, the latter test is
instead whether their letters cancel where they meet (see `ExProd.meets`). -/
def split {a : Q($α)} (va : ExProd gα a) (i : ℕ) {s : Q(ℤ)} (vs : ExSum RatCoeff sℤ s)
    (copyAfter : Bool) (letters := false) : AtomM (Option (Result (ExProd gα) a)) := do
  let ⟨_, _, vpref, vsuf, pw⟩ := va.splitAt i
  match (dependent := true) vsuf with
  | .mul (x := x) (e := k) (.prod vx) vk vr =>
    let ⟨_, vc₁, pc₁⟩ ← evalPow vx vs
    let meet := if letters then (if copyAfter then vc₁.meets vr else vpref.meets vc₁)
      else if copyAfter then touches vc₁ vr else touches vpref vc₁
    unless meet do return none
    let ⟨_, vk', pk'⟩ ← evalSub rcℤ rcℕ rℤ vk vs
    let ⟨_, vc₂, pc₂⟩ ← evalPow vx vk'
    let ⟨_, vc, pc⟩ ← show AtomM (Result (ExProd gα) q($x ^ $k)) from do
      if copyAfter then
        let ⟨_, vc, pc⟩ ← evalMul vc₂ vc₁
        return ⟨_, vc, q(zpow_eq_mul_of' $pk' $pc₁ $pc₂ $pc)⟩
      else
        let ⟨_, vc, pc⟩ ← evalMul vc₁ vc₂
        return ⟨_, vc, q(zpow_eq_mul_of $pk' $pc₁ $pc₂ $pc)⟩
    let ⟨_, vt, pt⟩ ← evalMul vc vr
    let ⟨_, vd, pd⟩ ← evalMul vpref vt
    return some ⟨_, vd, q(mul_split_congr $pw (mul_zpow_congr $pc rfl $pt) $pd)⟩
  | _ => return none
where
  /-- Decides whether two words `va, vb` share a base where they meet: whether the last syllable of
  `va` and the first syllable of `vb` have the same base, by `ExBase.cmp`. The exponents are
  ignored, and the word `1` touches nothing.

  * `a * b` touches `b⁻¹`
  * `b⁻¹ * a⁻¹` touches `a * b`
  * `a * b` does not touch `(a * b) ^ n` (an atom against a compound base)
  * `1` does not touch `a * b`
  -/
  touches {a b : Q($α)} (va : ExProd gα a) (vb : ExProd gα b) : Bool :=
    match va.syllables.back?, vb with
    | some ⟨_, .mul vx _ .one⟩, .mul vy _ _ => vx.cmp vy == .eq
    | _, _ => false

@[to_additive]
theorem eq_conj_of_rotate (ha : a = p * s) (hr : s * p = r) : a = p * r * p⁻¹ := by
  subst ha hr; simp [mul_assoc]

@[to_additive]
theorem eq_conj_inv_of_rotate (ha : a = p * s) (hr : s * p = r) (hs : s⁻¹ = gi) :
    a = gi * r * gi⁻¹ := by
  subst ha hr hs; simp

@[to_additive]
theorem eq_conj_congr (h : a = b) (hb : b = g * r * g⁻¹) (hr : r = c) : a = g * c * g⁻¹ := by
  rw [h, hb, hr]

@[to_additive]
theorem zpow_add_of {k₁ k₂ k : ℤ} (h₁ : r ^ k₁ = a) (h₂ : r ^ k₂ = b)
    (hk : k₁ + k₂ = k) (hd : a * b = d) : r ^ k = d := by
  rw [← hk, zpow_add, h₁, h₂, hd]

@[to_additive]
theorem zpow_eq_of_inv_zpow_eq {n m : ℤ} (hc : c⁻¹ = d) (hm : -n = m)
    (hp : d ^ m = p) : c ^ n = p := by
  subst hc hm hp; rw [inv_zpow', neg_neg]

@[to_additive]
theorem conj_zpow_of {n : ℤ} (ha : a = g * c * g⁻¹) (hb : c ^ n = b)
    (hgi : g⁻¹ = gi) (hd : g * b = d) (he : d * gi = e) : a ^ n = e := by
  subst hgi hd he; rw [ha, conj_zpow, hb]

@[to_additive]
theorem mul_tail_congr {n : ℤ} (h : b = b') (hd : (x ^ n * 1) * b' = d) :
    x ^ n * b = d := by rw [h, ← hd, mul_one]

@[to_additive]
theorem zpow_congr_of {n : ℤ} (h : a = a') (h' : a' ^ n = e) : a ^ n = e := by
  rw [h, h']

@[to_additive]
theorem mul_congr_of (h₁ : a = a') (h₂ : b = b') (hc : a * b = c)
    (hd : a' * b' = d) : c = d := by
  rw [← hc, ← hd, h₁, h₂]

/-- Opens one copy at each end of every compound power with a constant exponent in the word `va`,
so that `evalCompression` sees the runs of copies which the power is part of.

* `r ^ k = r ^ s * r ^ (k - 2 * s) * r ^ s` (if `k` is a constant; `s = 1` if `k` is positive
  and `s = -1` if `k` is negative)

The two copies `r ^ s` are opened in turn. So is the middle `r ^ (k - 2 * s)`, if `evalPow` has
written it out because its exponent is `0` or `±1`. For example:

* `(a * b) ^ 5 * c = a * b * (a * b) ^ 3 * a * b * c`
* `((a * b) ^ 2 * c) ^ 3 = a * b * a * b * c * a * b * a * b * c * a * b * a * b * c`
-/
partial def openEnds {a : Q($α)} (va : ExProd gα a) : AtomM (Result (ExProd gα) a) := do
  match (dependent := true) va with
  | .one => return ⟨_, .one, q(rfl)⟩
  | .mul (x := x) (e := k) vx@(.prod vw) vk vb =>
    let ⟨_, vb', pb⟩ ← openEnds vb
    if vk matches .add (.const _) .zero then
      let ⟨o, vo, _⟩ ← oneℤ
      let ⟨no, vno, _⟩ ← evalNeg rcℤ rℤ vo
      let ⟨_, vs⟩ : (s : Q(ℤ)) × ExSum RatCoeff sℤ s :=
        if vk.sign > 0 then ⟨o, vo⟩ else ⟨no, vno⟩
      let ⟨_, ve, pe⟩ ← evalPow vw vs
      let ⟨_, ve', pe'⟩ ← openEnds ve
      let ⟨_, vk₁, pk₁⟩ ← evalSub rcℤ rcℕ rℤ vk vs
      let ⟨_, vk₂, pk₂⟩ ← evalSub rcℤ rcℕ rℤ vk₁ vs
      let ⟨_, vmid, pmid⟩ ← evalPow vw vk₂
      let ⟨_, vmid', pmid'⟩ ← if vmid.length == 1 then pure ⟨_, vmid, q(rfl)⟩ else openEnds vmid
      let ⟨_, vme, pme⟩ ← evalMul vmid' ve'
      let ⟨_, vc, pc⟩ ← evalMul ve' vme
      let ⟨_, vd, pd⟩ ← evalMul vc vb'
      return ⟨_, vd, q(mul_zpow_congr (zpow_eq_mul_of $pk₁ (Eq.trans $pe $pe')
        (zpow_eq_mul_of' $pk₂ (Eq.trans $pe $pe') (Eq.trans $pmid $pmid') $pme) $pc) $pb $pd)⟩
    let ⟨_, vd, pd⟩ ← evalMul (.mul vx vk .one) vb'
    return ⟨_, vd, q(mul_tail_congr $pb $pd)⟩
  | .mul vx vk vb =>
    let ⟨_, vb', pb⟩ ← openEnds vb
    let ⟨_, vd, pd⟩ ← evalMul (.mul vx vk .one) vb'
    return ⟨_, vd, q(mul_tail_congr $pb $pd)⟩

/-- Writes the runs of copies in a word `vx` as powers with a constant exponent, such that the
result has the fewest syllables, where the syllables of the base of a power are counted too.

* `a * b * a * b * a * b = (a * b) ^ 3`
* `a * b * a * b * c * a * b * a * b * c = ((a * b) ^ 2 * c) ^ 2`

This is an interval dynamic program over the syllables of `vx`: each stretch of syllables is
written as the syllable itself, as a split in two, or as a power of its first `period` syllables
(see `Piece`). The result is multiplied back out, and it is only kept if this gives `vx` again.
-/
partial def evalCompression {x : Q($α)} (vx : ExProd gα x) : AtomM (Result (ExProd gα) x) := do
  let syls := vx.syllables
  let size := syls.size
  if size ≤ 1 then return ⟨x, vx, q(rfl)⟩
  -- `table[lo][hi]`: the least cost of the syllables from `lo` to `hi`, and a piece attaining it
  let mut table : Array (Array (ℕ × Piece)) :=
    .replicate (size + 1) (.replicate (size + 1) (1, .syllable))
  for len in [2 : size + 1] do
    for lo in [0 : size + 1 - len] do
      let hi := lo + len
      let cost (lo hi : ℕ) := table[lo]![hi]!.1
      let price : Piece → ℕ
        | .syllable => 1
        | .split mid => cost lo mid + cost mid hi
        | .power period => cost lo (lo + period)
      let fits : Piece → Bool
        -- whether the syllables from `lo` to `hi` repeat with period `period`, at least twice
        | .power period =>
          len % period == 0 && len / period ≥ 2 &&
            (List.range' lo (len - period)).all fun s =>
              (syls.getD s ⟨_, .one⟩).2.cmp (syls.getD (s + period) ⟨_, .one⟩).2 == .eq
        | _ => true
      let candidates : List Piece := (List.range' (lo + 1) (len - 1)).map .split ++
        (List.range' 2 (len - 2)).reverse.map .power
      let best := candidates.foldl (init := (len, .split (lo + 1))) fun best piece =>
        if price piece ≤ best.1 && fits piece then (price piece, piece) else best
      table := table.modify lo (·.set! hi best)
  let ⟨e, ve, x', vx', pe⟩ ← buildRuns syls table 0 size
  if vx'.cmp vx != .eq then return ⟨x, vx, q(rfl)⟩
  have : $x' =Q $x := ⟨⟩
  return ⟨e, ve, q(Eq.symm $pe)⟩
where
  /-- Constructs the word which `evalCompression` chose in `table` for the syllables from `lo` to
  `hi`. Returns it together with the same syllables multiplied back out, and a proof that the two
  are equal. -/
  buildRuns (syls : Array ((s : Q($α)) × ExProd gα s)) (table : Array (Array (ℕ × Piece)))
      (lo hi : ℕ) :
      AtomM ((e : Q($α)) × ExProd gα e × (x : Q($α)) × ExProd gα x × Q($e = $x)) := do
    match table[lo]![hi]!.2 with
    | .syllable =>
      let ⟨s, vs⟩ := syls.getD lo ⟨_, .one⟩
      return ⟨s, vs, s, vs, q(rfl)⟩
    | .split mid =>
      let ⟨_, vel, _, vxl, pl⟩ ← buildRuns syls table lo mid
      let ⟨_, ver, _, vxr, pr⟩ ← buildRuns syls table mid hi
      let ⟨_, ve, pe⟩ ← evalMul vel ver
      let ⟨_, vx, px⟩ ← evalMul vxl vxr
      return ⟨_, ve, _, vx, q(mul_congr_of $pl $pr $pe $px)⟩
    | .power period =>
      let ⟨er, ver, _, vxr, pr⟩ ← buildRuns syls table lo (lo + period)
      let ⟨k, vk, _, vb, pb⟩ ← replicate vxr ((hi - lo) / period)
      -- the lesser of the base and its inverse is raised, as the walk does for a power
      let ⟨_, vi, pi⟩ ← evalInv ver
      let ⟨_, ve, pe⟩ ← show AtomM (Result (ExProd gα) q($er ^ $k)) from do
        unless vi.cmpShortlex ver == .lt do return ← evalPow ver vk
        let ⟨_, vm, pm⟩ ← evalNeg rcℤ rℤ vk
        let ⟨_, ve, pe⟩ ← evalPow vi vm
        return ⟨_, ve, q(zpow_eq_of_inv_zpow_eq $pi $pm $pe)⟩
      return ⟨_, ve, _, vb, q(Eq.trans (Eq.symm $pe) (zpow_congr_of $pr $pb))⟩
  /-- Multiplies out the power `t ^ k` of a word `vt`, for a literal `k ≥ 1`. Returns the
  exponent `k` and the product, with a proof that `t ^ k` is equal to the product.

  * `t ^ 1 = t`
  * `t ^ (1 + k) = t * t ^ k`

  For example, `(a * b) ^ 3 = a * b * a * b * a * b`.
  -/
  replicate {t : Q($α)} (vt : ExProd gα t) :
      ℕ → AtomM ((k : Q(ℤ)) × ExSum RatCoeff sℤ k × (b : Q($α)) × ExProd gα b × Q($t ^ $k = $b))
    | 0 | 1 => do
      let ⟨o, vo, po⟩ ← oneℤ
      return ⟨o, vo, t, vt, q(zpow_one_of $t $po)⟩
    | k + 2 => do
      let ⟨_, vk, _, vb, pb⟩ ← replicate vt (k + 1)
      let ⟨_, vo, po⟩ ← oneℤ
      let ⟨_, vk', pk'⟩ ← evalAdd rcℤ rcℕ vo vk
      let ⟨_, vb', pb'⟩ ← evalMul vt vb
      return ⟨_, vk', _, vb', q(zpow_add_of (zpow_one_of $t $po) $pb $pk' $pb')⟩

/-- Applies the seam rule to a word `va`, for at most `rounds` rounds: one copy of the base of a
compound power is moved across one of the ends of the power, where it is multiplied to the
neighbouring syllables.

* `x ^ k = x ^ s * x ^ (k - s)` (for `s = ±1`)
* `x ^ k = x ^ (k - s) * x ^ s` (for `s = ±1`)
* either of these, where the next compound power on the side of the copy gives up a copy towards
  it too

In each round the move which leaves the least word by `ExProd.cmpShortlex` is made, if that word
is less than `va`. For example:

* `(a * b) ^ n * b⁻¹ = (a * b) ^ (n - 1) * a`
* `(a * b) ^ 100 * a * b = (a * b) ^ 101`
* `(c * a * b) ^ 99 * c * (a * b) ^ 3 = (c * a * b) ^ 100 * (a * b) ^ 2`

A copy is only split off where its end syllable and that of its neighbour have the same base
(see `split.touches`): `evalMul` merges nothing else, and this guard is what keeps the rule cheap.
So a copy which its neighbour holds in another spelling is not seen, be it written out where the
base holds a power, or written as a power of another base:

* `c * a * b * a * b * (c * (a * b) ^ 2) ^ n` is unchanged, although `c * a * b * a * b` is a copy
  of the base
* `(a⁻¹ * b⁻¹) ^ 2 * (b * a) ^ n` is unchanged, although `(a⁻¹ * b⁻¹) ^ 2 = (b * a) ^ (-2)`

If `compress` is set, these copies are seen too: a copy is split off wherever it cancels a letter
of its neighbour (see `ExProd.meets`), and the word which the move leaves is rewritten by
`openEnds`, `evalSeams` and `evalCompression` before it is ranked, so that a move is made even if
it only pays after a second one. Only the first two moves above are tried then. For example:

* `b⁻¹ * a⁻¹ * c⁻¹ * (c * (a * b) ^ (m + 1)) ^ n`
  `= (a * b) ^ m * (c * (a * b) ^ (m + 1)) ^ (n - 1)`
* `(c * (a * b) ^ 2) ^ (n + 1) * (b⁻¹ * a⁻¹) ^ 2 = (c * (a * b) ^ 2) ^ n * c`
-/
partial def evalSeams {a : Q($α)} (va : ExProd gα a) (rounds := va.size) (compress := false) :
    AtomM (Result (ExProd gα) a) := do
  let rounds + 1 := rounds | return ⟨_, va, q(rfl)⟩
  let ⟨o, vo, _⟩ ← oneℤ
  let ⟨no, vno, _⟩ ← evalNeg rcℤ rℤ vo
  let signs : List ((s : Q(ℤ)) × ExSum RatCoeff sℤ s) := [⟨o, vo⟩, ⟨no, vno⟩]
  let syls := va.syllables
  let pows := (List.range syls.size).filter fun i =>
    syls.getD i ⟨_, .one⟩ matches ⟨_, .mul (.prod _) _ .one⟩
  let mut best : Result (ExProd gα) a := ⟨_, va, q(rfl)⟩
  for
    current in pows,
    before in none :: pows.map some,
    after in pows.tail.map some ++ [none] do
    for ⟨_, vs⟩ in signs do
      for copyAfter in [false, true] do
        let some ⟨_, vd, pd⟩ ← split va current vs copyAfter (letters := compress) | continue
        if compress then
          -- the node is marked as rejected unless the move beats the best one so far
          let some r ← withTraceNode `Tactic.group (fun _ => return m!"move: {← ppWord vd}") do
              let ⟨_, ve, pe⟩ ← withTraceStep "openEnds" (ppWord vd) (openEnds vd)
              let ⟨_, vf, pf⟩ ← evalSeams ve
              let ⟨_, vg, pg⟩ ← withTraceStep "compression" (ppWord vf) (evalCompression vf)
              if vg.cmpShortlex best.val == .lt then
                return (some ⟨_, vg, q(Eq.trans $pd (Eq.trans $pe (Eq.trans $pf $pg)))⟩ :
                  Option (Result (ExProd gα) a))
              return none
            | continue
          best := r
          continue
        if vd.cmpShortlex best.val == .lt then best := ⟨_, vd, pd⟩
        -- the joint shift: the next power on the copy's side gives up a copy too
        let some neighbour := if copyAfter then after.map (· + vd.length - va.length) else before
          | continue
        for ⟨_, vt⟩ in signs do
          let some ⟨_, ve, pe⟩ ← split vd neighbour vt (!copyAfter) | continue
          if ve.cmpShortlex best.val == .lt then best := ⟨_, ve, q(Eq.trans $pd $pe)⟩
  let ⟨_, vb, pb⟩ := best
  unless vb.cmpShortlex va == .lt do return ⟨_, va, q(rfl)⟩
  traceGroup do
    let tie := vb.size == va.size
    return m!"seam: {← ppWord va} ↝ {← ppWord vb}
      {if tie then ", syllable length tie broken by cmp" else ""}"
  let ⟨_, vc, pc⟩ ← evalSeams vb rounds compress
  return ⟨_, vc, q(Eq.trans $pb $pc)⟩

/-- Rewrites every compound power in a word `va`, innermost first, as a conjugate of a power of the
least rotation of its base or of its inverse. This is step 1 of `steps`.

* `w ^ n = g * r ^ n * g⁻¹` (if `w = g * r * g⁻¹` by `leastRotation`)
* `w ^ n = g * r ^ (-n) * g⁻¹` (if `w⁻¹ = g * r * g⁻¹` by `leastRotation`, and `ExProd.netSign`
  of `w` is negative; or it is `0`, and this `r` is less than that of `w` by `ExProd.cmpShortlex`)

For example:

* `(a⁻¹ * b * a) ^ n * c = a⁻¹ * b ^ n * a * c`
* `(b⁻¹ * a⁻¹) ^ n = (a * b) ^ (-n)`
* `(b * a) ^ n = b * (a * b) ^ n * b⁻¹`
-/
partial def evalLeastRotation {a : Q($α)} (va : ExProd gα a) : AtomM (Result (ExProd gα) a) := do
  match (dependent := true) va with
  | .one => return ⟨_, .one, q(rfl)⟩
  | .mul (x := x) (e := n) vx vn vb =>
    let ⟨_, vb', pb⟩ ← evalLeastRotation vb
    match vx with
    | .atom _ =>
      let ⟨_, vd, pd⟩ ← evalMul (.mul vx vn .one) vb'
      return ⟨_, vd, q(mul_tail_congr $pb $pd)⟩
    | .prod vw =>
      -- `w ^ n = w⁻¹ ^ (-n)`. If the sign is `0` both are split, and they never tie: in a free
      -- group no element but `1` is conjugate to its inverse
      let ⟨_, vd, pd⟩ ← withTraceStep "power" (ppWord (.mul vx vn .one)) (e := q($x ^ $n)) do
        let ⟨w', vw', pw⟩ ← evalLeastRotation vw
        let ⟨_, vwi, pwi⟩ ← evalInv vw'
        -- `w ^ n` by the least rotation `r` of `w`, returned with `r`
        let direct : AtomM ((r : Q($α)) × ExProd gα r × Result (ExProd gα) q($w' ^ $n)) := do
          let ⟨_, vg, _, vr, pr⟩ ← leastRotation vw'
          return ⟨_, vr, ← conjPow vg pr (← evalPow vr vn)⟩
        -- `w ^ n = w⁻¹ ^ (-n)` by the least rotation `r` of `w⁻¹`, returned with `r`
        let inverse : AtomM ((r : Q($α)) × ExProd gα r × Result (ExProd gα) q($w' ^ $n)) := do
          let ⟨_, vgi, _, vri, pri⟩ ← leastRotation vwi
          let ⟨_, vm, pm⟩ ← evalNeg rcℤ rℤ vn
          let ⟨_, vd, pd⟩ ← conjPow vgi pri (← evalPow vri vm)
          return ⟨_, vri, _, vd, q(zpow_eq_of_inv_zpow_eq $pwi $pm $pd)⟩
        let sign ← vw'.netSign
        let ⟨_, vd, pd⟩ ← show AtomM (Result (ExProd gα) q($w' ^ $n)) from do
          if sign > 0 then return (← direct).2.2
          if sign < 0 then return (← inverse).2.2
          let ⟨_, vr, d⟩ ← direct
          let ⟨_, vri, i⟩ ← inverse
          return if vri.cmpShortlex vr == .lt then i else d
        return ⟨_, vd, q(zpow_congr_of $pw $pd)⟩
      let ⟨_, ve, pe⟩ ← evalMul vd vb'
      return ⟨_, ve, q(mul_zpow_congr $pd $pb $pe)⟩
  where
  /-- Exponentiates a conjugate. Given a proof of `a = g * r * g⁻¹` and the normalized power
  `r ^ e = q`, multiplies out `g * q * g⁻¹`.

  * `(g * r * g⁻¹) ^ e = g * r ^ e * g⁻¹`
  -/
  conjPow {a g r : Q($α)} {e : Q(ℤ)} (vg : ExProd gα g) (pa : Q($a = $g * $r * $g⁻¹))
      (rq : Result (ExProd gα) q($r ^ $e)) : AtomM (Result (ExProd gα) q($a ^ $e)) := do
    let ⟨_, vq, pq⟩ := rq
    let ⟨_, vgi, pgi⟩ ← evalInv vg
    let ⟨_, vgq, pgq⟩ ← evalMul vg vq
    let ⟨_, vd, pd⟩ ← evalMul vgq vgi
    return ⟨_, vd, q(conj_zpow_of $pa $pq $pgi $pgq $pd)⟩
  /-- Splits a word `va` as `a = g * r * g⁻¹`, where `r` is the least rotation of `a` by
  `ExProd.cmpShortlex`, and `g` the least conjugator that gives it.

  * The word is rewritten by `openEnds`, `evalSeams` and `evalCompression`, so that two spellings
    of it have the same rotations, and then opened by `openEnds` again.
  * Each rotation `s * p` of `p * s` is multiplied out by `evalMul` and rewritten by `evalSeams`
    and `evalCompression`. Its conjugators are `p` and `s⁻¹`.
  * The least rotation is rewritten by `evalSeams` with `compress` set.

  For example, with the atoms in the order `a < b < c`:

  * `a * b * c * b⁻¹ * a⁻¹ = (a * b) * c * (a * b)⁻¹`
  * `a * b * a = a⁻¹ * (a ^ 2 * b) * a`
  * `b * a * c = b * (a * c * b) * b⁻¹`

  This runs in a trace node, which shows the rotation and the conjugator that are returned.
  -/
  leastRotation {a : Q($α)} (va : ExProd gα a) :
      AtomM ((g : Q($α)) × ExProd gα g × (r : Q($α)) × ExProd gα r × Q($a = $g * $r * $g⁻¹)) :=
    withTraceNode `Tactic.group (fun
      | .ok ⟨_, vg, _, vr, _⟩ => return m!"rotations of {← ppWord va}: least {← ppWord vr}, \
          conjugator {← ppWord vg}"
      | .error _ => return m!"rotations of {← ppWord va}") do
      let ⟨_, ve, pe⟩ ← withTraceStep "openEnds" (ppWord va) (openEnds va)
      let ⟨_, vf, pf⟩ ← evalSeams ve
      let ⟨_, vb, pb⟩ ← withTraceStep "compression" (ppWord vf) (evalCompression vf)
      let ⟨o, vo, po⟩ ← openEnds vb
      let ⟨_, _, vp₀, vs₀, pw₀⟩ := vo.splitAt 0
      let ⟨_, vr₀, pr₀⟩ ← evalMul vs₀ vp₀
      let mut best : (g : Q($α)) × ExProd gα g × (r : Q($α)) × ExProd gα r ×
          Q($o = $g * $r * $g⁻¹) := ⟨_, vp₀, _, vr₀, q(eq_conj_of_rotate $pw₀ $pr₀)⟩
      -- the rotations and the index of the best one, for the trace
      let mut tried : Array (AtomM MessageData) := #[]
      let mut bestIdx := 0
      for i in [0:vo.length] do
        let ⟨p, s, vp, vs, pw⟩ := vo.splitAt i
        let ⟨_, vc, pc⟩ ← evalMul vs vp
        let ⟨_, vd, pd⟩ ← evalSeams vc
        let ⟨r, vr, pr⟩ ← evalCompression vd
        have pr : Q($s * $p = $r) := q(Eq.trans $pc (Eq.trans $pd $pr))
        let ⟨_, vsi, psi⟩ ← evalInv vs
        tried := tried.push do
          return m!"rotation {← ppWord vc} ↝ {← ppWord vr}, conjugator {← ppWord vp} or \
            {← ppWord vsi}"
        for ⟨_, vg, pg⟩ in ([⟨_, vp, q(eq_conj_of_rotate $pw $pr)⟩,
            ⟨_, vsi, q(eq_conj_inv_of_rotate $pw $pr $psi)⟩] :
            List ((g : Q($α)) × ExProd gα g × Q($o = $g * $r * $g⁻¹))) do
          let ⟨_, vg', _, vr', _⟩ := best
          if (vr.cmpShortlex vr').then (vg.cmpShortlex vg') == .lt then
            best := ⟨_, vg, _, vr, pg⟩
            bestIdx := i
      for msg in tried, i in [0:tried.size] do
        traceGroup do
          return m!"{if i == bestIdx then checkEmoji else crossEmoji} {← msg}"
      let ⟨_, vg, _, vr, pr⟩ := best
      let ⟨_, vr', pr'⟩ ← evalSeams vr (compress := true)
      return ⟨_, vg, _, vr',
        q(eq_conj_congr (Eq.trans $pe (Eq.trans $pf (Eq.trans $pb $po))) $pr $pr')⟩

/-! ### The `group1` tactic -/

/-- The steps of the normalisation after `eval`, in order, with the names they have in the trace.
Each step rewrites a word to another word for the same group element. `group1` compares the two
sides of the goal after each step, and `group_nf` runs all of them. -/
def steps : List (String × ({a : Q($α)} → ExProd gα a → AtomM (Result (ExProd gα) a))) :=
  [("least rotation", evalLeastRotation),
    ("open ends", openEnds), ("seams", fun va => evalSeams va),
    ("compression", evalCompression), ("seams again", fun va => evalSeams va)]

/-- Frontend of `group1`: attempt to close a goal `g`, assuming it is an equation in a group.
Fails with the two normal forms if they are not equal. -/
def proveEq (g : MVarId) : AtomM Unit := do
  let some (α, e₁, e₂) := (← whnfR <|← instantiateMVars <|← g.getType).eq?
    | throwError "group failed: not an equality"
  let ⟨v, α⟩ ← getLevelQ' α
  have α : Q(Type v) := α
  let gα ← synthInstanceQ q(Group $α)
  have e₁ : Q($α) := e₁; have e₂ : Q($α) := e₂
  profileitM Exception "group" (← getOptions) do
    -- the two sides are compared after each step, and the later steps skipped once they agree
    let close {a b : Q($α)} (stage : String) (va : ExProd gα a) (vb : ExProd gα b)
        (pa : Q($e₁ = $a)) (pb : Q($e₂ = $b)) : AtomM Bool := do
      let agree := va.cmp vb == .eq
      traceGroup do
        return m!"{stage}: {← ppWord va} {if agree then "=" else "≠"} {← ppWord vb}"
      unless agree do return false
      have : $a =Q $b := ⟨⟩
      g.assign q(Eq.trans $pa (Eq.symm $pb))
      return true
    let ⟨_, va₁, pa₁⟩ ← eval (gα := gα) e₁
    let ⟨_, vb₁, pb₁⟩ ← eval (gα := gα) e₂
    if ← close "evaluation" va₁ vb₁ pa₁ pb₁ then return
    let mut l : (a : Q($α)) × ExProd gα a × Q($e₁ = $a) := ⟨_, va₁, pa₁⟩
    let mut r : (b : Q($α)) × ExProd gα b × Q($e₂ = $b) := ⟨_, vb₁, pb₁⟩
    for (stage, step) in steps (gα := gα) do
      let ⟨_, va, pa⟩ := l
      let ⟨_, vb, pb⟩ := r
      let ⟨a', va', pa'⟩ ← withTraceStep s!"lhs, {stage}" (ppWord va) (step va)
      let ⟨b', vb', pb'⟩ ← withTraceStep s!"rhs, {stage}" (ppWord vb) (step vb)
      have pa' : Q($e₁ = $a') := q(Eq.trans $pa $pa')
      have pb' : Q($e₂ = $b') := q(Eq.trans $pb $pb')
      if ← close stage va' vb' pa' pb' then return
      l := ⟨a', va', pa'⟩
      r := ⟨b', vb', pb'⟩
    -- printed only if shown: `group` discards it when it falls back to `group_nf`; `ofLazyM`
    -- restores the local context but not its instances, which the cleanup needs
    let lctx ← getLCtx; let insts ← getLocalInstances
    let pp (m : AtomM MessageData) :=
      MessageData.ofLazyM (withLCtx lctx insts (AtomM.run .reducible m))
    let ⟨_, va, _⟩ := l
    let ⟨_, vb, _⟩ := r
    throwError "group failed, normal forms not equal:\n{pp (ppWord va)} ≠ {pp (ppWord vb)}"

/--
`group1` solves the goal when it is an equality in a *group*,
allowing variables in the exponent.

This version of `group` fails if it cannot close the goal, rather than falling back to `group_nf`.
-/
elab (name := group1) "group1" : tactic => liftMetaMAtMain fun g ↦ do
  AtomM.run .reducible (proveEq g)

end

end Mathlib.Tactic.Group
