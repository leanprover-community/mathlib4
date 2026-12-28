module
public meta import Mathlib.Tactic.Group

variable {G : Type} [Group G]

/-!
The goals `group` should close are grouped by the step at which `group1` closes them. After `eval`
it runs the steps in `steps`, and compares the two sides after each: the least rotation, `openEnds`,
`evalSeams`, `evalCompression`, and `evalSeams` again. `set_option trace.Tactic.group true` shows
the step.
-/

/-! ### Evaluation (`eval`) -/

-- Cancellation and collection of like bases.

example (a : G) : a = a := by group

example (a : G) : a * a⁻¹ = 1 := by group

example (a : G) : a * a = a ^ 2 := by group

example (a : G) : a ^ 2 * a = a ^ 3 := by group

example (a : G) : a ^ 2 * a⁻¹ * a⁻¹ = 1 := by group

-- Two adjacent copies of the same element are combined.

example (b : G) : b * b = b ^ 2 := by group

example (a b : G) : a * b * b = a * b ^ 2 := by group

example (b : G) : b * b * b = b ^ 3 := by group

example (a b : G) : b * b * a = b ^ 2 * a := by group

example (b : G) (h : b * b = 1) : b ^ 2 = 1 := by
  group_nf at h ⊢
  exact h

example (a b c : G) : a * a * b * c ^ 2 = a ^ 2 * b * c ^ 2 := by group

example (a b c : G) : a ^ 2 * a * b * c ^ 2 = a ^ 3 * b * c ^ 2 := by group

example (a b c : G) : c * (a * b) * (b⁻¹ * a⁻¹) * c = c * c := by group

example (a b c : G) : (b * c⁻¹) * c * (a * b) * (b⁻¹ * a⁻¹) * c = b * c := by group

example (a b c : G) : c⁻¹ * (b * c⁻¹) * c * (a * b) * (b⁻¹ * a⁻¹ * b⁻¹) * c = 1 := by group

example (a b c : G) : c * (a * b ^ 2) * ((b * b)⁻¹ * a⁻¹) * c = c * c := by group

-- `1⁻¹` is handled properly.

example : 1⁻¹ = (1 : G) := by group

example (x y : G) : (x⁻¹ * (x * y) * y⁻¹)⁻¹ = 1 := by group

-- Variables in the exponent. The exponent arithmetic goes through `ring`'s normalizer, so it
-- needs no alternation between `simp` and `ring`.

example (n : ℤ) (a : G) : a * a⁻¹ * a * a ^ n = a ^ (n + 1) := by group

example (a : G) : a ^ (-2 : ℤ) * a = a⁻¹ := by group

example (n m : ℤ) (a : G) : a * a⁻¹ * a ^ m * a ^ m * a ^ n = a ^ (m * 2 + n) := by group

example (n m : ℕ) (a : G) : a ^ n * a ^ m = a ^ (n + m) := by group

example (n m : ℕ) (a : G) : a ^ n * a ^ m = a ^ (m + n) := by group

example (n : ℕ) (a : G) : a ^ n * (a⁻¹) ^ n = 1 := by group

example (n : ℕ) (a : G) : a ^ (n - n) = 1 := by group

example (n : ℤ) (a : G) : a ^ (n - n) = 1 := by group

example (n m : ℕ) (a : G) : a ^ n * a ^ (-m : ℤ) = a ^ (n - m : ℤ) := by group

example (n m : ℕ) (a : G) : a ^ n * a ^ (-m : ℤ) * a ^ n = a ^ (2 * n - m : ℤ) := by group

example (n m : ℤ) (a b : G) : a ^ (m - n) * b ^ (m - n) * b ^ (n - m) * a ^ (n - m) = 1 := by group

example (n : ℤ) (a b : G) :
    a ^ n * b ^ n * a ^ n * a ^ n * a ^ (-n) * a ^ (-n) * b ^ (-n) * a ^ (-n) = 1 := by group

-- Powers of a compound base.

example (n : ℤ) (a b : G) : ((a * b) ^ 2) ^ n = (a * b) ^ (2 * n) := by group

example (n m : ℤ) (a b : G) : (a * b) ^ n * (a * b) ^ m = (a * b) ^ (n + m) := by group

example (n : ℤ) (a b : G) : ((a * b) ^ n)⁻¹ * (a * b) ^ n = 1 := by group

example (n : ℤ) (a b c : G) : c * (a * b) ^ n * (a * b) ^ (-n) * c⁻¹ = 1 := by group


example (a b : G) : (a * b) ^ (-100 : ℤ) * (a * b) ^ 100 = 1 := by group

-- a power of a compound base with exponent `±1` is written out, however it arises
example (a b : G) : (a * b) ^ (-1 : ℤ) = (a * b)⁻¹ := by group

example (a b : G) : ((a * b) ^ (-1 : ℤ)) ^ (-1 : ℤ) = a * b := by group

example (n : ℤ) (a b : G) : (a * b) ^ n * (a * b) ^ (1 - n) = a * b := by group

example (n : ℤ) (a b : G) : (a * b) ^ n * (a * b) ^ (-1 - n) = b⁻¹ * a⁻¹ := by group

example (a b : G) : (a * b) ^ 1 = a * b := by group

example (n : ℤ) (b c : G) :
    c * b ^ (3 * n) =
      c ^ 3 * b ^ (-2 : ℤ) * (b ^ 2 * c * b ^ (-2 : ℤ)) ^ 1 * b ^ 2 * c ^ (-3 : ℤ) *
        b ^ (3 * n) := by group

-- Lyndon's vicious circle (p. 522) must not turn into one here.
example (n m : ℤ) (a b : G) : a ^ n * (a * b) ^ m = a ^ n * (a * b) ^ m := by group

-- Definitions unfolded by the lemmas tagged `@[group_simps]`: commutators.
open scoped commutatorElement in
example (a b : G) : ⁅a, b⁆ = a * b * a⁻¹ * b⁻¹ := by group

-- `Mathlib/Topology/Algebra/Group/TopologicalAbelianization.lean`
open scoped commutatorElement in
example (a b : G) : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by group

open scoped commutatorElement in
example (a b c : G) : ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by group

-- The Hall-Witt identity,
-- see https://en.wikipedia.org/wiki/Three_subgroups_lemma#Proof_and_the_Hall%E2%80%93Witt_identity
open scoped commutatorElement in
example (g h k : G) :
    g * ⁅⁅g⁻¹, h⁆, k⁆ * g⁻¹ * k * ⁅⁅k⁻¹, g⁆, h⁆ * k⁻¹ * h * ⁅⁅h⁻¹, k⁆, g⁆ * h⁻¹ = 1 := by group

-- inside an atom too
open scoped commutatorElement in
example (f : G → G) (a b : G) : f ⁅a, b⁆ = f (a * b * a⁻¹ * b⁻¹) := by group

-- Division is multiplication by the inverse.
example (a b : G) : a / b = a * b⁻¹ := by group1

example (a b c : G) : a / (b / c) * b = a * c := by group1

example (a b c : G) (h : a * b⁻¹ = c) : a / b = c := by
  group_nf
  exact h

-- `group_nf` rewrites a division under a function which is not a group operation.
example {α : Type} (f : G → α) (a b : G) : f (a / b) = f (a * b⁻¹) := by group_nf

/-!
### Least rotation (`evalLeastRotation`)

Every power is rewritten as a conjugate of a power of the least rotation of its base, or of the
base's inverse. The base is itself opened, passed through the seam rule and compressed on the way,
so a goal whose bases need compression can close here.
-/

-- Cyclic reduction (`leastRotation`): `(g * c * g⁻¹) ^ n = g * c ^ n * g⁻¹`.

example (n : ℤ) (a b : G) : (a⁻¹ * b * a) ^ n = a⁻¹ * b ^ n * a := by group

example (n : ℤ) (a b : G) : (a⁻¹ * b ^ 2 * a) ^ n = a⁻¹ * b ^ (2 * n) * a := by group

example (n : ℤ) (a b : G) : (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹ := by group

example (a b c : G) : (a⁻¹ * b * c * c⁻¹ * a) ^ 300 = a⁻¹ * b ^ 300 * a := by group

-- partial cancellation: the smaller end is the conjugator
example (x : ℤ) (a b : G) : (a ^ 2 * b * a⁻¹) ^ x = a * (a * b) ^ x * a⁻¹ := by group

example (x : ℤ) (a b : G) : (a ^ 3 * b * a⁻¹) ^ x = a * (a ^ 2 * b) ^ x * a⁻¹ := by group

example (x : ℤ) (a b : G) : (a * b * a ^ (-3 : ℤ)) ^ x = a * (b * a ^ (-2 : ℤ)) ^ x * a⁻¹ := by
  group

example (x : ℤ) (a b : G) : (a ^ x * b * a⁻¹) ^ 2 = a * (a ^ (x - 1) * b) ^ 2 * a⁻¹ := by group

-- conjugation by a compound syllable: the two ends are powers of one base, which merge to `1`
example (n m : ℤ) (a b c d e : G) :
    ((a * b * d * e) ^ n * c * (a * b * d * e) ^ (-n)) ^ m =
      (a * b * d * e) ^ n * c ^ m * (a * b * d * e) ^ (-n) := by group

-- the same with the inverse spelled out: the ends cancel only once the inner power is written with
-- the lesser of its base and the base's inverse, `(a * b * d * e) ^ (-n)`
example (n m : ℤ) (a b c d e : G) :
    ((a * b * d * e) ^ n * c * (e⁻¹ * d⁻¹ * b⁻¹ * a⁻¹) ^ n) ^ m =
      (a * b * d * e) ^ n * c ^ m * (a * b * d * e) ^ (-n) := by group

-- The lesser of a core and its inverse: a power is raised as `c⁻¹ ^ (-n)` when `c⁻¹` is the lesser
-- word, which is what lets `evalExBaseMul` cancel `(a * b) ^ n` against `(b⁻¹ * a⁻¹) ^ n`.

example (n : ℤ) (a b : G) : (a * b) ^ n * (b⁻¹ * a⁻¹) ^ n = 1 := by group

example (n : ℤ) (a b : G) : (a * b) ^ (-n) = (b⁻¹ * a⁻¹) ^ n := by group

example (n : ℤ) (a b : G) : (b⁻¹ * a⁻¹) ^ n * (a * b) ^ n = 1 := by group

-- the same with divisions
example (n : ℤ) (a b : G) : (a / b) ^ n * (b / a) ^ n = 1 := by group1

example (a b : G) : (b⁻¹ * a⁻¹) ^ 2 * (a * b) ^ 2 = 1 := by group

-- Potential bug: the inner `(a * b) ^ (-1)` is written out as `b⁻¹ * a⁻¹` before the outer `^ n` is
-- seen, so this closes only in the least rotation, by the choice between a base and its inverse. It
-- closed at evaluation before `±1` powers were written out; multiplying the exponents first might
-- be better.
example (n : ℤ) (a b : G) : ((a * b) ^ (-1 : ℤ)) ^ n = (a * b) ^ (-n) := by group

example (n m : ℤ) (a b c : G) :
    (c⁻¹ * b⁻¹ * a⁻¹) ^ n * (a * b * c) ^ m = (a * b * c) ^ (m - n) := by group

example (n : ℤ) (a b c : G) : (c⁻¹ * b⁻¹ * a⁻¹) ^ n * (a * b * c) ^ 5 = (a * b * c) ^ (5 - n) := by
  group

example (n : ℤ) (a b c : G) :
    (c⁻¹ * b⁻¹ * a⁻¹) ^ n * (a * b * c) ^ 100 = (a * b * c) ^ (100 - n) := by group

example (a b c : G) : (c⁻¹ * b⁻¹ * a⁻¹) ^ 100 * (a * b * c) ^ 107 = (a * b * c) ^ 7 := by group

-- a base is written without inverses where it can be, so the two powers merge, leaving
-- `(a * b) ^ (-1)`
example (a b : G) : (b⁻¹ * a⁻¹) ^ 100 * (a * b) ^ 99 = b⁻¹ * a⁻¹ := by group

-- The least rotation (`leastRotation`): a power is spelled with the least rotation of its base or
-- of the base's inverse.

-- a rotation outside the power: `(a * b) ^ n = b⁻¹ * (b * a) ^ n * b`, whose conjugator cancels
-- against the letters beside the power

example (n : ℤ) (a b : G) : a * (b * a) ^ n = (a * b) ^ n * a := by group

example (a b : G) : a * (b * a) ^ 2 = (a * b) ^ 2 * a := by group

example (n : ℤ) (a b : G) : (b * a) ^ n = b * (a * b) ^ n * b⁻¹ := by group

example (a b : G) : (b * a) ^ 100 * b = b * (a * b) ^ 100 := by group

-- the power, once rotated, merges with a neighbouring power of the same base
example (n : ℤ) (a b c : G) : (a * b) ^ n * a * (b * a) ^ 49 * c = (a * b) ^ (n + 49) * a * c := by
  group

-- Ends that merge, with a constant exponent.

example (x : ℤ) (a b : G) : (a * b * a) ^ x = a * (b * a ^ 2) ^ x * a⁻¹ := by group

-- Ends that merge, with a parametric exponent: `a ^ n * b * a` folds to
-- `a⁻¹ * (a ^ (n + 1) * b) * a`, the form `leastRotation` and `conjPow` produce.

example (n m : ℤ) (a b : G) : (a ^ n * b * a) ^ m = a⁻¹ * (a ^ (n + 1) * b) ^ m * a := by group

example (n m : ℤ) (a b : G) : a * (a ^ n * b * a) ^ m = (a ^ (n + 1) * b) ^ m * a := by group

example (n m k : ℤ) (a b : G) :
    (a ^ n * b * a ^ k) ^ m = a ^ (-k) * (a ^ (n + k) * b) ^ m * a ^ k := by group

-- both sides reach `a ^ (n + 1) * b`, by conjugators that differ by one copy of it:
-- `a ^ n * b = a⁻¹ * (a ^ (n + 1) * b)`
example (n m : ℤ) (a b : G) : (a ^ n * b * a) ^ m = a ^ n * (b * a ^ (n + 1)) ^ m * a ^ (-n) := by
  group

example (n m : ℤ) (a b : G) : (a * b * a ^ n) ^ m = a * (b * a ^ (n + 1)) ^ m * a⁻¹ := by group

-- with `b` first, the least rotation is `b * a ^ (n + 1)`
example (n m : ℤ) (a b : G) : b⁻¹ * (b * a ^ (n + 1)) ^ m * b = (a ^ (n + 1) * b) ^ m := by group

-- the ends `d ^ m` and `d` merge across the base's seam
example (n m : ℤ) (c d : G) : (d * c * d ^ m) ^ n = d * (c * d ^ (m + 1)) ^ n * d⁻¹ := by group

-- compound ends that merge to a power of exponent `1`, which `evalPow` writes out: the fold leaves
-- the word no shorter, `(a * b) ^ n * c * (a * b) ^ (1 - n) ↝ a * b * c`, or longer for a longer
-- base, but smaller in `ExProd.size`
example (n m : ℤ) (a b c : G) :
    ((a * b) ^ n * c * (a * b) ^ (1 - n)) ^ m =
      (a * b) ^ (n - 1) * (a * b * c) ^ m * (a * b) ^ (1 - n) := by group

example (n m : ℤ) (a b c d e : G) :
    ((a * b * d * e) ^ n * c * (a * b * d * e) ^ (1 - n)) ^ m =
      (a * b * d * e) ^ (n - 1) * (a * b * d * e * c) ^ m * (a * b * d * e) ^ (1 - n) := by
  group

example (n m : ℤ) (a b c d : G) :
    ((a * b * d) ^ n * c * (a * b * d) ^ (1 - n)) ^ m =
      (a * b * d) ^ (n - 1) * (a * b * d * c) ^ m * (a * b * d) ^ (1 - n) := by group

-- of the base's two spellings of one size, the seam rule keeps `(c * b) ^ n * c`, not
-- `(c * b) ^ (1 + n) * b⁻¹`: `ExProd.cmp` compares the letters `c < b⁻¹` before the exponents. So
-- both sides can cut it to the least rotation `c * (c * b) ^ n`
example (n m : ℤ) (b c : G) : (c * (b * c) ^ n) ^ m = c * ((b * c) ^ n * c) ^ m * c⁻¹ := by group

-- inside ends that cancel, the conjugator gathers three syllables: `x`, then `y`, then
-- `(a * b) ^ (n - 1)`; also when the outer ends cancel only in part
example (n m : ℤ) (a b c x y : G) :
    (x * y * (a * b) ^ n * c * (a * b) ^ (1 - n) * y⁻¹ * x⁻¹) ^ m =
      x * y * (a * b) ^ (n - 1) * (a * b * c) ^ m * (a * b) ^ (1 - n) * y⁻¹ * x⁻¹ := by group

example (n m : ℤ) (a b c x y : G) :
    (x ^ 2 * y * (a * b) ^ n * c * (a * b) ^ (1 - n) * y⁻¹ * x⁻¹) ^ m =
      x * (x * y * (a * b) ^ n * c * (a * b) ^ (1 - n) * y⁻¹) ^ m * x⁻¹ := by
  group

-- The primitive root: a base that is a power of its primitive root is written as one.

example (n : ℤ) (a b : G) : (a * b * a * b) ^ n = ((a * b) ^ 2) ^ n := by group

example (n : ℤ) (a b : G) : (b * a * b * a) ^ n = (b * a) ^ (2 * n) := by group

example (n : ℤ) (a b : G) : (a * b * a * b * a * b * (a * b)⁻¹) ^ n = ((a * b) ^ 2) ^ n := by group

-- the root is found first, and then rotated
example (n : ℤ) (a b : G) : (b * a * b * a) ^ n = b * (a * b) ^ (2 * n) * b⁻¹ := by group

-- the primitive root of `a * b * a ^ 2 * b * a` shows once its ends merge
example (n : ℤ) (a b : G) : (a * b * a * a * b * a) ^ n = ((a * b * a) ^ 2) ^ n := by group

-- Bases that hold a constant power, or a run of copies.

-- a base spelled compressed against one spelled flat
example (n : ℤ) (a b c : G) : ((a * b) ^ 2 * c) ^ n = (a * b * a * b * c) ^ n := by group

-- compression writes both bases as rotations of `c * (a * b) ^ 2`
example (n : ℤ) (a b c : G) : (c * (a * b) ^ 2) ^ n = c * (a * b * a * b * c) ^ n * c⁻¹ := by group

-- a letter that cancels against the base's constant power: `(a * b) ^ 2 * b⁻¹ = a * b * a`
example (n : ℤ) (a b : G) : ((a * b) ^ 2 * b⁻¹) ^ n = (a * b * a) ^ n := by group

-- a cancellation hidden inside the base's constant power, `b⁻¹ * (b * a) ^ 3 = a * b * a * b * a`:
-- `openEnds` writes the power out before the least rotation can replace the base by a rotation of
-- its inverse, where the cancellation no longer shows

example (m : ℤ) (a b : G) : (b⁻¹ * (b * a) ^ 3) ^ m = (a * b * a * b * a) ^ m := by group

example (n : ℤ) (a b : G) : (b⁻¹ * (b * a) ^ 2) ^ n = (a * b * a) ^ n := by group

example (n : ℤ) (a b : G) : (a⁻¹ * (a * b) ^ 2) ^ n = (b * a * b) ^ n := by group

-- a cancellation across the base's cyclic seam, `(b * a) ^ 2 * b⁻¹`, shows once the base is opened
-- and rotated
example (n : ℤ) (a b : G) : (b * a * b * a * b⁻¹) ^ n = b * (a * b * a) ^ n * b⁻¹ := by group

-- the least rotation of `(b * a) ^ 2 * c` starts inside the constant power
example (n : ℤ) (a b c : G) :
    a * ((b * a) ^ 2 * c) ^ n = a * b * (a * b * a * c * b) ^ n * b⁻¹ := by group

-- set_option trace.Tactic.group true in
-- the same across the seam of a symbolic power; `evalSeams` with `compress` set respells the chosen
-- rotation
example (n m : ℤ) (a b c : G) :
    (((b * a) ^ 2 * c) ^ m * b⁻¹) ^ n =
      b * ((a * b * a * c * b) ^ (m - 1) * a * b * a * c) ^ n * b⁻¹ := by group

-- the unsplit base `(a * b) ^ 2 * a` has ends that merge; spelled `a * (a * b) ^ 2`, it opens to
-- `a ^ 2 * b * a * b`
example (m : ℤ) (a b : G) :
    ((a * b) ^ 2 * a) ^ m = a⁻¹ * (a * (a * b) ^ 2) ^ m * a := by group

-- `(b * a) ^ 4` becomes a power of `a * b` before `evalCompression` runs on the whole word
example (a b c : G) : (a * b) ^ 4 * a * (b * c) ^ 2 = a * (b * a) ^ 4 * (b * c) ^ 2 := by group

-- Bases that hold a parametric power beside flat copies of its base.

-- the flat `a * b` meets `(a * b) ^ m` across the base's cyclic seam
example (n m : ℤ) (a b c : G) :
    (a * b * c * (a * b) ^ m) ^ n = a * b * (c * (a * b) ^ (m + 1)) ^ n * (a * b)⁻¹ := by group

-- set_option trace.Tactic.group true in
-- the seam rule, run on each rotation, absorbs the flat `a * b` of the rotation
-- `c * a * b * (a * b) ^ m` into `(a * b) ^ (1 + m)`
example (n m : ℤ) (a b c : G) :
    ((a * b) ^ m * c * a * b) ^ n = (a * b)⁻¹ * ((a * b) ^ (m + 1) * c) ^ n * (a * b) := by group

/-!
### Open ends (`openEnds`)

Once each side's constant powers are opened, the two sides are the same word.
-/

example (a b : G) : (a * b) ^ 3 = (a * b) ^ 2 * a * b := by group

example (a b c : G) : b * (c ^ 2 * a) ^ (-2 : ℤ) = b * c ^ 2 * a * (c ^ 2 * a) ^ (-3 : ℤ) := by
  group

example (a b : G) : (a * b) ^ 3 * b⁻¹ = (a * b) ^ 2 * a := by group

example (a b : G) : (a * b) ^ 3 * b⁻¹ = a * b * a * b * a := by group

-- a single run, against a constant power
example (a b : G) : a * b * a * b = (a * b) ^ 2 := by group

example (a b : G) : (a * b) ^ 3 = a * b * a * b * a * b := by group

example (a b : G) : a * b * a * b * a * b = (a * b) ^ 3 := by group

-- a power of exponent `1` is its base, already in `evalPow`
example (a b c : G) : (a * b * a * b) ^ 1 * c = (a * b) ^ 2 * c := by group

example (a b c d : G) : d * a * b * c * a * b * c * a * b * c = d * (a * b * c) ^ 3 := by group

example (a b c d : G) : a * b * c * a * b * c * a * b * c * d = (a * b * c) ^ 3 * d := by group

-- copies that merge at the seam, `a * b * a * a * b * a = a * b * a ^ 2 * b * a`
example (a b : G) : a * b * a * a * b * a = (a * b * a) ^ 2 := by group

-- several runs, and runs inside runs

example (a b c d e f g h : G) :
    c * a * b * a * b * d * e * f * g * h * f * g * h * f * g =
      c * (a * b) ^ 2 * d * e * (f * g * h) ^ 2 * f * g := by group

-- copies that merge at the seam, `g * d * g * g * d * g = g * d * g ^ 2 * d * g`, beside runs that
-- do not
example (a b d g h : G) :
    a * b * a * b * g * h * h * g * d * g * g * d * g =
      (a * b) ^ 2 * g * h ^ 2 * (g * d * g) ^ 2 := by group

-- a run inside a run
example (a b c : G) : a * b * a * b * c * a * b * a * b * c = ((a * b) ^ 2 * c) ^ 2 := by group

-- three levels, against the word written out
example (a b c : G) :
    (((a * b) ^ 2 * c) ^ 2 * a) ^ 2 =
      a * b * a * b * c * a * b * a * b * c * a * a * b * a * b * c * a * b * a * b * c * a := by
  group

-- runs whose period holds a large constant power

example (a b c : G) : (a * b) ^ 50 * c * (a * b) ^ 50 * c = ((a * b) ^ 50 * c) ^ 2 := by group

example (a b c d : G) : d * (a * b) ^ 50 * c * (a * b) ^ 50 * c = d * ((a * b) ^ 50 * c) ^ 2 := by
  group

example (a b c d : G) : (a * b) ^ 50 * c * (a * b) ^ 50 * c * d = ((a * b) ^ 50 * c) ^ 2 * d := by
  group

-- two runs compete for the shared `a * b`; the sides agree once `(a * b) ^ 2` is opened, before
-- `evalCompression` has to choose between them
example (a b c : G) : a * b * a * b * c * a * b * c = (a * b) ^ 2 * c * a * b * c := by group

/-!
### Seams (`evalSeams`)

Copies of a power's base beside it are absorbed into it, or a power gives copies up to its
neighbours.
-/

-- whole copies beside a power, to be absorbed into it

example (n : ℤ) (a b : G) : (a * b) ^ (n + 1) = (a * b) ^ n * a * b := by group

example (a b : G) : (a * b) ^ 100 * a * b = (a * b) ^ 101 := by group

example (n : ℤ) (a b c : G) : (a * b) ^ n * a * b ^ 2 * c = (a * b) ^ (n + 1) * b * c := by group

example (a b c : G) : (a * b) ^ 100 * a * b ^ 2 * c = (a * b) ^ 101 * b * c := by group

example (n m : ℤ) (a b c : G) :
    (a * b) ^ n * b⁻¹ * c⁻¹ * (c * b) ^ m = (a * b) ^ n * (c * b) ^ (m - 1) := by group

-- a motivating case: once `(b * c * a) ^ m` is rotated, a whole copy of `a * b * c` stands between
-- two of its powers
example (a b c : G) (n m : ℤ) :
    (a * b * c) ^ n * a * (b * c * a) ^ m * b * c = (a * b * c) ^ (n + m + 1) := by
  group

-- a remainder chosen between two equally short ones, `b⁻¹` or `a`

example (n : ℤ) (a b : G) : (a * b) ^ n * b⁻¹ = (a * b) ^ (n - 1) * a := by group

example (a b : G) : (a * b) ^ 100 * b⁻¹ = (a * b) ^ 99 * a := by group

-- a remainder chosen between two equally short ones, `b⁻¹` or `a`, beside a rotated power

example (a b : G) : (a * b) ^ 7 * (b * a) ^ 7 = (a * b) ^ 7 * b * (a * b) ^ 6 * a := by group

example (a b : G) : (a * b) ^ 50 * (b * a) ^ 50 = (a * b) ^ 50 * b * (a * b) ^ 49 * a := by group

-- copies left beside a power by its rotation

-- a rotation of the inverse, with the conjugator outside
example (n : ℤ) (a b : G) : (a⁻¹ * b⁻¹) ^ n = b * (a * b) ^ (-n) * b⁻¹ := by group

-- adjacent powers: the outer ones are copies of the middle one's rotated base, absorbed into it
example (n m : ℤ) (a b c : G) :
    ((a * b) ^ m * c * b⁻¹) ^ n = (a * b) ^ m * (c * b⁻¹ * (a * b) ^ m) ^ n * (a * b) ^ (-m) := by
  group

-- a conjugator that differs by one copy of the core, `a ^ n * b = a⁻¹ * (a ^ (n + 1) * b)`

example (n m : ℤ) (a b : G) :
    a ^ n * b * (a ^ (n + 1) * b) ^ m * b⁻¹ * a ^ (-n) = a⁻¹ * (a ^ (n + 1) * b) ^ m * a := by group

example (n m : ℤ) (a b : G) :
    (a ^ n * b * a) ^ m = a ^ n * b * (a ^ (n + 1) * b) ^ (m - 1) * a := by group

-- compound ends that merge: `(a * b) ^ n * c = (a * b) ^ (n - 1) * (a * b * c)`
example (n m : ℤ) (a b c : G) :
    ((a * b) ^ n * c * (a * b) ^ (1 - n)) ^ m = (a * b) ^ n * (c * a * b) ^ m * (a * b) ^ (-n) := by
  group

-- the ends of the base merge through a compound power, `c * c ^ (-2) = c⁻¹`
example (m : ℤ) (a b c : G) :
    ((a * c) ^ 2 * c ^ (-2 : ℤ) * b) ^ m =
      (a * c) ^ 2 * (c ^ (-2 : ℤ) * b * (a * c) ^ 2) ^ m * (a * c) ^ (-2 : ℤ) := by group

-- copies taken from a constant power

-- the period's power cut out of a larger one, `(a * b) ^ 50 = (a * b) ^ 30 * (a * b) ^ 20`
-- set_option trace.Tactic.group true in
example (a b c d : G) :
    (a * b) ^ 50 * (c * d) ^ 3 * (a * b) ^ 20 * (c * d) ^ 3 =
      (a * b) ^ 29 * a * b * ((a * b) ^ 20 * (c * d) ^ 3) ^ 2 := by group

-- both shifts at once, `(c * a * b)⁻¹ * c * (a * b) = 1`
example (a b c : G) : (c * a * b) ^ 100 * a * b * a * b = (c * a * b) ^ 99 * c * (a * b) ^ 3 := by
  group

-- two copies taken from a constant power to form another run
example (a b c : G) :
    (a * b) ^ 10 * c * a * b * a * b * c = (a * b) ^ 8 * (a * b * a * b * c) ^ 2 := by group

-- a copy opened from a constant power completes a run of another base, `b * c * b * c`
example (a b c : G) : (a * b) ^ 5 * c * b * c = (a * b) ^ 4 * a * (b * c) ^ 2 := by group

/-! ### Compression (`evalCompression`) -/

-- a run is written as a power of the lesser of its base and the base's inverse: the flat run of
-- `c * a⁻¹` becomes `(a * c⁻¹) ^ (-4)`, the spelling the least rotation gives the other side
example (a b c : G) :
    b * (a * c⁻¹) ^ (-4 : ℤ) * b = b * c * a⁻¹ * c * a⁻¹ * c * a⁻¹ * c * a⁻¹ * b := by group

/-! ### Seams again (`evalSeams`, after compression) -/

-- both bases rotate to `c * (a * b) ^ 2`; the conjugator `a * b * a * b` left on the right is
-- compressed to `(a * b) ^ 2`, which the seam rule then moves across the power
example (n : ℤ) (a b c : G) :
    (a * b * a * b * c) ^ n = a * b * (a * b * c * a * b) ^ n * b⁻¹ * a⁻¹ := by group

/-!
### Goals that must fail

These are *not* theorems, so `group` is required to reject them however good it gets. While
an earlier version of the tactic was unsound it closed both, which is what these guard against.
-/

example (_a _b : G) : True := by
  fail_if_success (have : (_a * _b) ^ 2 = _a * _b := by group)
  trivial

example (_n : ℤ) (_a _b : G) : True := by
  fail_if_success (have : (_a * _b) ^ _n = _a * _b := by group)
  trivial

-- False goals for the run compression: a run must not be over-counted, rotated into a different
-- element, or reordered.
example (_a _b : G) : True := by
  fail_if_success (have : (_a * _b) ^ 2 * _a = (_a * _b) ^ 3 := by group)
  trivial

example (_a _b : G) : True := by
  fail_if_success (have : (_a * _b) ^ 2 = (_b * _a) ^ 2 := by group)
  trivial

example (_a _b _c : G) : True := by
  fail_if_success (have : _a * _b * _c * _a * _b * _c = (_a * _c * _b) ^ 2 := by group)
  trivial

example (_a _b : G) : True := by
  fail_if_success (have : (_a * _b) ^ 3 = _a * _b * _a * _b := by group)
  trivial

-- a base and its rotation give conjugate, not equal, powers
example (_n : ℤ) (_a _b : G) : True := by
  fail_if_success (have : (_b * _a) ^ _n = (_a * _b) ^ _n := by group)
  trivial

example (_n : ℤ) (_a _b _c : G) : True := by
  fail_if_success (have : ((_a * _b) ^ 2 * _c) ^ _n = (_c * (_a * _b) ^ 2) ^ _n := by group)
  trivial

example (_n _m : ℤ) (_a _b _c : G) : True := by
  fail_if_success
    (have : ((_a * _b) ^ _m * _c * _a * _b) ^ _n = ((_a * _b) ^ (_m + 1) * _c) ^ _n := by group)
  trivial

/-! ### `group1`, `group_nf`, and `group` falling back to it -/

-- `group1` closes the goal when the normal forms agree, and otherwise fails with them.
example (a b : G) (n : ℤ) : a * b ^ n * b⁻¹ * b = a * b ^ n := by group1

/--
error: group failed, normal forms not equal:
a ^ 2 ≠ b
-/
#guard_msgs (error, drop info) in
example (a b : G) : a * b * b⁻¹ * a = b := by group1

-- `group_nf` closes the goal when the normal forms agree.
example (a b : G) (n : ℤ) : a * b ^ n * b⁻¹ * b = a * b ^ n := by group

-- When they do not, it leaves the equality of the two cleaned-up normal forms instead of failing.
example (a b : G) (h : a ^ (2 : ℤ) = b) : a * b * b⁻¹ * a = b := by
  group_nf
  exact h

-- The ends the two sides share are cancelled: whole syllables, then the shorter of two runs of one
-- letter going the same way.
example (a b c : G) (h : b = c) : a * b = a * c := by
  group_nf
  exact h

example (a b c d : G) (h : c = b ^ (6 : ℤ)) : a * b * c * d = a * b ^ 7 * d := by
  group_nf
  exact h

example (a c d : G) (n : ℤ) (h : c = a * d) : a ^ n * c = a ^ (n + 1) * d := by
  group_nf
  exact h

example (b c d : G) (h : c = b ^ (-2 : ℤ) * d) : b⁻¹ * c = b ^ (-3 : ℤ) * d := by
  group_nf
  exact h

example (a b : G) (h : b = 1) : a * b = a := by
  group_nf
  exact h

example (a b c d : G) (n : ℤ) (h : c = d) : (a * b) ^ n * c = (a * b) ^ n * d := by
  group_nf
  exact h

example (a b c d : G) (n : ℤ) (h : c = d) : (a * b) ^ n * c * a = (a * b) ^ n * d * a := by
  group_nf
  exact h

-- Runs going opposite ways are moved across, leaving a positive run, at either end.
example (a c d : G) (h : a ^ (2 : ℤ) * c = d) : a * c = a⁻¹ * d := by
  group_nf
  exact h

example (a c d : G) (h : c = a ^ (2 : ℤ) * d) : a⁻¹ * c = a * d := by
  group_nf
  exact h

example (a c d : G) (h : c * a ^ (2 : ℤ) = d) : c * a = d * a⁻¹ := by
  group_nf
  exact h

example (a c d : G) (n : ℤ) (h : a ^ (1 + n) * c = d) : a ^ n * c = a⁻¹ * d := by
  group_nf
  exact h

-- Exponents are cleaned up as by `ring_nf`, and `x ^ (-1)` is shown as `x⁻¹`.
example (a b c : G) (n : ℤ) (h : a⁻¹ * b ^ (-3 + n * 2) * c ^ (-2 : ℤ) = b) :
    a⁻¹ * b ^ (2 * n - 3) * c⁻¹ ^ 2 = b := by
  group_nf
  exact h

-- `group` suggests `group_nf` when it cannot close the goal, and leaves the cleaned-up goal.
/--
info: Try this:
  [apply] group_nf
  ⏎
  The `group` tactic failed to close the goal. Use `group_nf` to obtain a normal form.
---
error: unsolved goals
G : Type
inst✝ : Group G
a b : G
⊢ a ^ 2 = b
-/
#guard_msgs in
example (a b : G) : a * b * b⁻¹ * a = b := by group

-- A goal already in normal form: `group_nf` makes no progress, so `group` fails, as `ring` does.
/-- error: `group_nf` made no progress on the goal -/
#guard_msgs in
example (x : G) (h : x = 1) : x = 1 := by
  group

-- `group_nf` rewrites the group expressions inside any goal, as `ring_nf` does.
example (P : G → Prop) (a : G) (h : P 1) : P (a * a⁻¹) := by
  group_nf
  exact h

-- `group_nf` unfolds a commutator inside a product, a power or an inverse, but leaves a bare one:
-- `evalExpr` only takes those three as group expressions.
open scoped commutatorElement in
example (P : G → Prop) (a b c : G) (h : P (a * b * a⁻¹ * b⁻¹ * c)) : P (⁅a, b⁆ * c) := by
  group_nf
  guard_target = P (a * b * a⁻¹ * b⁻¹ * c)
  exact h

open scoped commutatorElement in
example (P : G → Prop) (a b : G) (h : P ⁅a, b⁆) : P ⁅a, b⁆ := by
  fail_if_success group_nf
  exact h

-- `group_nf at h` normalizes a hypothesis.
example (n : ℤ) (a : G) (h : a ^ (n * (n + 1) - n - n ^ 2) = a) : a = 1 := by
  group_nf at h
  exact h.symm

example (a b c d : G) (h : c = (a * b ^ 2) * ((b * b)⁻¹ * a⁻¹) * d) : a * c * d⁻¹ = a := by
  group_nf at h
  rw [h]
  group

/-!
### Additive versions

`@[to_additive]` translates a theorem proved by `group` proof and all, so every lemma the tactic
cites needs an additive version. Between them these proofs cite all the tactic's lemmas but
`zpow_zero_mul_one`, which no goal tried reaches.
-/

-- `eval`, two powers of one compound base merging
@[to_additive]
theorem mul_eval (n m : ℤ) (a b : G) : (a * b) ^ n * (a * b) ^ m = (a * b) ^ (n + m) := by group

-- the primitive root
@[to_additive]
theorem mul_compression (n : ℤ) (a b : G) : (a * b * a * b) ^ n = ((a * b) ^ 2) ^ n := by group

@[to_additive]
theorem mul_least_rotation (n : ℤ) (a b : G) : (a * b * a) ^ n = a * (b * a ^ 2) ^ n * a⁻¹ := by
  group

-- the base's inverse chosen
@[to_additive]
theorem inv_least_rotation (n : ℤ) (a b : G) : (a⁻¹ * b⁻¹) ^ n = b * (a * b) ^ (-n) * b⁻¹ := by
  group

-- `group_nf` cancelling the shared ends
@[to_additive]
theorem mul_cancel_shared_ends (a b c : G) (h : a * b = a * c) : b = c := by
  group_nf at h
  exact h
