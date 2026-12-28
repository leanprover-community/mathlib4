/-
Copyright (c) 2020 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Massot, Alex Brodbelt
-/
module

public meta import Mathlib.Util.Qq
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Common

/-!
# The normal form of `group`, and its order

The normal form which the `group` tactic computes, and the order which it uses to choose between
normal forms of the same group element.

The outline of the file:
- Define the data which `ring` needs to normalize exponents in `ℤ`: `sℤ`, `Cache.int` and `rcℤ`.
- Define a mutual inductive family of types `ExProd`, `ExBase`, which can represent expressions
  with `*`, `⁻¹` and `^`. An `ExProd` is a *word*: a product of *syllables* `x ^ e`, where the base
  `x` is an `ExBase`, which is an atom or again a word, and the exponent `e` is a polynomial in `ℤ`,
  stored in the normal form `ExSum` of `ring`.
- Define the total orders `ExBase.cmp` and `ExProd.cmp` on these, which also decide whether two
  normal forms are the same expression.
- Define `ExProd.cmpShortlex`, the order by which `group` ranks words that are equal as group
  elements.
- Define functions on words which do not need the evaluator: `ExProd.length` and
  `ExProd.syllables`; `ExProd.meets`, which decides whether two words cancel where they meet, as
  they are written out; and `ExProd.netSign`, which decides between a word and its inverse. Also
  `oneℤ`, the exponent `1` in the normal form of `ring`.
-/

public section

namespace Mathlib.Tactic.Group

open Qq
open Mathlib.Tactic.Ring (RatCoeff rcℕ ringCompare)
open Mathlib.Tactic.Ring.Common (ExSum Cache Result evalAdd)

meta section

/-- A typed expression of type `CommSemiring ℤ`, the semiring of the exponents. -/
@[expose] def sℤ : Q(CommSemiring ℤ) := q(Int.instCommSemiring)

/-- The `Cache` which the `eval` of `ring` needs to normalize exponents. -/
def Cache.int : Cache sℤ :=
  { rα := some q(Int.instCommRing), dsα := none, czα := some q(Int.instCharZero) }

/-- The data used by `ring` to normalize the constant coefficients of exponents. -/
def rcℤ : Mathlib.Tactic.Ring.Common.RingCompute (u := 0) (RatCoeff (α := q(ℤ))) sℤ :=
  Mathlib.Tactic.Ring.ringCompute Cache.int

mutual

/-- `ExBase gα e` stores the structure of a normalized expression `e`, which appears
as the base of a power `e ^ n`. The `prod` constructor is only used when `e` is a word of at least
two syllables (see `evalPow`). -/
inductive ExBase {u : Lean.Level} {α : Q(Type u)}
    (gα : Q(Group $α)) : (e : Q($α)) → Type
  /--
  An atomic expression `e` with id `id`.

  Atomic expressions are those which `group` cannot parse any further.
  For instance, `a * (b / c)` has `a` and `b / c` as atoms.

  Atoms in fact represent equivalence classes of expressions, modulo definitional equality.
  The field `id : ℕ` should be a unique number for each class.
  -/
  | atom {e} (id : ℕ) : ExBase gα e
  /-- A word, which is a *compound* base. -/
  | prod {e} (va : ExProd gα e) : ExBase gα e

/-- `ExProd gα e` stores the structure of a normalized word `e`.
A word here is a product of powers of `ExBase` expressions, its *syllables*, terminated by `1`. -/
inductive ExProd {u : Lean.Level} {α : Q(Type u)}
    (gα : Q(Group $α)) : (e : Q($α)) → Type
  /-- The empty word. `e` is the expression `1`. -/
  | one : ExProd gα q(1)
  /-- A product `x ^ e * b` is a word if `b` is a word. Here `x` is an `ExBase`
  and `e` is an `ExSum` representing a polynomial expression in `ℤ`. -/
  | mul {x b : Q($α)} {e : Q(ℤ)} :
    ExBase gα x → ExSum RatCoeff sℤ e → ExProd gα b → ExProd gα q($x ^ $e * $b)

end

variable {u : Lean.Level} {α : Q(Type u)} {gα : Q(Group $α)}

/-- Returns the sign of an exponent: that of the coefficient of its last monomial, in the order in
which `ring` stores them. The inverse of a power has the opposite sign.

* the sign of `2 * n - 5` is `1`, that of `2 * n`
* the sign of `n * m - m` is `-1`, that of `-m` (if `n` comes before `m`)
* the sign of `0` is `0`
-/
def _root_.Mathlib.Tactic.Ring.Common.ExSum.sign {e : Q(ℤ)} : ExSum RatCoeff sℤ e → Int
  | .zero => 0
  | .add vp .zero => vp.coeff.2.value.num.sign
  | .add _ vs => vs.sign

mutual

/--
A total order on normalized bases.
This is not an `Ord` instance because it is heterogeneous.

* Atoms are ordered by their id, which is their order of first appearance.
* An atom is less than a compound base.
* Compound bases are ordered by `ExProd.cmp`.

Returns `.eq` exactly when the two bases are the same expression.
-/
partial def ExBase.cmp {a b : Q($α)} : ExBase gα a → ExBase gα b → Ordering
  | .atom i, .atom j => compare i j
  | .atom .., .prod .. => .lt
  | .prod .., .atom .. => .gt
  | .prod a, .prod b => a.cmp b

/--
A total order on normalized words, which compares them syllable by syllable.
This is not an `Ord` instance because it is heterogeneous.

* `1 < x ^ e * b`, so a word that has ended is less.
* `x₁ ^ e₁ * b₁` and `x₂ ^ e₂ * b₂` are compared by their bases `x₁`, `x₂` (using `ExBase.cmp`),
  then by the signs of `e₁`, `e₂` (a positive exponent is less than a negative one), then by
  `b₁`, `b₂`, and last by `e₁`, `e₂` in the order of `ring`. The exponents come last so that
  `(a * b) ^ n * a < (a * b) ^ (1 + n) * b⁻¹` is decided by the letters `a < b⁻¹`, not by the
  order of `ring` on `n` and `1 + n`.

Returns `.eq` exactly when the two words are the same expression. The words are not compared as
they are written out: a compound base counts as one letter, which is greater than every atom.

For example, with the atoms in the order `a < b < c`:
`a < a⁻¹ < b`, `a * b < a * c`, `a < a * b`, `c < (a * b) ^ 2`.
-/
partial def ExProd.cmp {a b : Q($α)} : ExProd gα a → ExProd gα b → Ordering
  | .one, .one => .eq
  | .one, .mul .. => .lt
  | .mul .., .one => .gt
  | .mul vx₁ ve₁ vt₁, .mul vx₂ ve₂ vt₂ =>
    (vx₁.cmp vx₂).then (compare ve₂.sign ve₁.sign) |>.then
      (vt₁.cmp vt₂) |>.then (ve₁.cmp rcℕ ringCompare ve₂)

end

/-- Returns the number of syllables of a word, counted at every level of nesting.

* `size 1 = 0`
* `size (x ^ e * b) = 1 + size b` (if `x` is an atom)
* `size (x ^ e * b) = size x + 1 + size b` (if `x` is a compound base)

For example, `size (a * (b * c) ^ n) = 4`.
-/
partial def ExProd.size {a : Q($α)} : ExProd gα a → ℕ
  | .one => 0
  | .mul (.prod vw) _ vb => vw.size + 1 + vb.size
  | .mul (.atom _) _ vb => 1 + vb.size

/--
The order by which `group` ranks the normalized words of one group element, and the rotations of
one base. This is not an `Ord` instance because it is heterogeneous.

* A word of smaller `ExProd.size` is less.
* Words of the same size are compared by `ExProd.cmp`.

For example, `(a * b) ^ (n + 1) < (a * b) ^ n * a * b`
and `a * b * c < (a * b) ^ n * c * (a * b) ^ (1 - n)`.
-/
def ExProd.cmpShortlex {a b : Q($α)} (va : ExProd gα a) (vb : ExProd gα b) : Ordering :=
  (compare va.size vb.size).then (va.cmp vb)

/-- Returns the number of syllables of a word. A compound power counts as one syllable.

* `length 1 = 0`
* `length (x ^ e * b) = length b + 1`

For example, `length (a * b ^ 2 * a) = 3` and `length ((a * b) ^ n * c) = 2`.
-/
def ExProd.length {a : Q($α)} : ExProd gα a → ℕ
  | .one => 0
  | .mul _ _ vb => vb.length + 1

/-- Returns the syllables of a word, each as a word of one syllable.

* `syllables (a * b ^ 2 * (a * b) ^ n) = #[a, b ^ 2, (a * b) ^ n]`
-/
def ExProd.syllables {a : Q($α)} : ExProd gα a → Array ((x : Q($α)) × ExProd gα x)
  | .one => #[]
  | .mul vx ve vb => #[⟨_, .mul vx ve .one⟩] ++ vb.syllables

/-- Decides whether the last letter of the word `va` cancels the first letter of the word `vb`,
as the two words are written out (see `ends`). Unlike `split.touches`, this does not depend on
how the two words are spelled.

* `b⁻¹ * a⁻¹ * c⁻¹` meets `c * (a * b) ^ n`
* `c * (a * b) ^ 2` meets `(b⁻¹ * a⁻¹) ^ 2`
-/
partial def ExProd.meets {a b : Q($α)} (va : ExProd gα a) (vb : ExProd gα b) : Bool :=
  match ends va, ends vb with
  | some (_, l), some (f, _) => l.1 == f.1 && l.2 != f.2
  | _, _ => false
where
  /-- Returns the first and the last letter of a word as it is written out, or `none` for the
  word `1`. A letter is the id of an atom, together with whether the atom is inverted.

  * The ends of `x ^ e`, for `x` an atom, are both `x` (if `e` is positive) or `x⁻¹` (if `e` is
    negative).
  * The ends of `w ^ e`, for `w` a compound base, are those of `w` (if `e` is positive), or those
    of `w` exchanged and inverted (if `e` is negative).

  For example, the ends of `a * (b * c) ^ 2` are `a` and `c`, and the ends of `(a * b) ^ (-n)`
  are `b⁻¹` and `a⁻¹`.
  -/
  ends {a : Q($α)} (va : ExProd gα a) : Option ((ℕ × Bool) × (ℕ × Bool)) := do
    let syl : (x : Q($α)) × ExProd gα x → Option ((ℕ × Bool) × (ℕ × Bool))
      | ⟨_, .mul (.atom i) ve _⟩ => let n := decide (ve.sign < 0); some ((i, n), (i, n))
      | ⟨_, .mul (.prod vw) ve _⟩ => (ends vw).map fun (f, l) =>
        if ve.sign < 0 then ((l.1, !l.2), (f.1, !f.2)) else (f, l)
      | ⟨_, .one⟩ => none
    let (f, _) ← syl ⟨_, va⟩
    let (_, l) ← syl (← va.syllables.back?)
    return (f, l)

theorem one_eq_rawCast_add {c : ℤ} (h : (nat_lit 1).rawCast = c) : (1 : ℤ) = c + 0 := by
  rw [← h, Nat.rawCast, Nat.cast_one, add_zero]

/--
The exponent `(1 : ℤ)` in the normal form of `ring`.

`ring` does not normalize `(1 : ℤ)` to the literal `1`, so callers cannot just write `q(1)`.
The result is constructed directly rather than by the `eval` of `ring`, which cost every `evalPow`
about 66 µs.

The result should be destructured (`let ⟨o, vo, po⟩ ← oneℤ`) rather than projected with `.expr` or
`.proof`: `Qq` tracks types through bound identifiers, not through projections, so `$(one.proof)`
splices in as `1 = unknown` and the quotation fails to elaborate.
-/
def oneℤ : AtomM (Result (ExSum RatCoeff sℤ) q((1 : ℤ))) :=
  let ⟨_, vc, pc⟩ := rcℤ.one
  pure ⟨_, (Mathlib.Tactic.Ring.Common.ExProd.const vc).toSum, q(one_eq_rawCast_add $pc)⟩

/-- Returns the sign of the net exponent of the first atom whose net exponent in the word `va` is
not zero: `1`, `-1`, or `0` if every net exponent is zero. The net exponent of an atom is the sum
of its exponents, where a compound power `w ^ e` counts the net exponents of `w`, times `e`.

The net exponents are those of the element, however it is spelled, and conjugate elements have the
same. Those of the inverse are their negations, so this decides between a word and its inverse.

* the sign of `b * a` is `1`, and that of `a⁻¹ * b⁻¹` is `-1`
* the sign of `(a * b) ^ n * a⁻¹` is `1`, that of `n - 1`
* the sign of `a * b⁻¹ * a⁻¹ * b ^ 2` is `1`: the net exponent of `a` is zero, that of `b` is `1`
* the sign of `a * b * a⁻¹ * b⁻¹` is `0`
-/
partial def ExProd.netSign {a : Q($α)} (va : ExProd gα a) : AtomM Int := do
  let ⟨_, vo, _⟩ ← oneℤ
  let sums ← netExponents va vo {}
  for (_, ⟨_, vs⟩) in sums do
    if vs.sign != 0 then return vs.sign
  return 0
where
  /-- Adds the net exponents of the word `va`, times `k`, to `sums`, which maps the id of an atom
  to its net exponent so far. -/
  netExponents {a : Q($α)} (va : ExProd gα a) {k : Q(ℤ)} (vk : ExSum RatCoeff sℤ k)
      (sums : Std.TreeMap ℕ ((e : Q(ℤ)) × ExSum RatCoeff sℤ e) compare) :
      AtomM (Std.TreeMap ℕ ((e : Q(ℤ)) × ExSum RatCoeff sℤ e) compare) := do
    match (dependent := true) va with
    | .one => return sums
    | .mul vx ve vb =>
      let ⟨_, vek, _⟩ ← Mathlib.Tactic.Ring.Common.evalMul rcℤ rcℕ ve vk
      let sums ← match vx with
        | .prod vw => netExponents vw vek sums
        | .atom i =>
          let ⟨_, vs⟩ := sums.getD i ⟨_, .zero⟩
          pure (sums.insert i ⟨_, (← evalAdd rcℤ rcℕ vs vek).val⟩)
      netExponents vb vk sums

end

end Mathlib.Tactic.Group
