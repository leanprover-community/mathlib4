module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option doc.verso true
set_option doc.verso.suggestions false

private axiom test_sorry : ∀ {α}, α
set_option autoImplicit true

-- We deliberately mock R here so that we don't have to import the deps
public axiom Real : Type
notation "ℝ" => Real
@[instance] axiom Real.field : Field ℝ
@[instance] axiom Real.linearOrder : LinearOrder ℝ
@[instance] axiom Real.isStrictOrderedRing : IsStrictOrderedRing ℝ

example {a b c : ℝ} {f : ℝ → ℝ} (h : f (a * c * b) * f (c + b + a) = 1) :
    f (a + b + c) * f (b * a * c) = 1 := by
  ring_nf at *
  exact h

example (x y : ℕ) : x + y = y + x := by ring
example (x y : ℕ) : x + y + y = 2 * y + x := by ring
example (x y : ℕ) : x + id y = y + id x := by ring!
example (x y : ℕ+) : x + y = y + x := by ring
example {α} [CommRing α] (x y : α) : x + y + y - x = 2 * y := by ring
example {α} [CommSemiring α] (x y : α) : (x + y)^2 = x^2 + 2 • x * y + y^2 := by ring

example (x y : ℕ) : (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * (x * y ^ 2 + x ^ 2 * y) := by ring
example (x y : ℕ+) : (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * (x * y ^ 2 + x ^ 2 * y) := by ring
example (x y : ℝ) : (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * (x * y ^ 2 + x ^ 2 * y) := by ring
example {α} [CommSemiring α] (x : α) : (x + 1) ^ 6 = (1 + x) ^ 6 := by ring
example (n : ℕ) : (n / 2) + (n / 2) = 2 * (n / 2) := by ring
example {α} [Field α] [CharZero α] (a : α) : a / 2 = a / 2 := by ring
example {α} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (a b c : α) :
  a * (-c / b) * (-c / b) + -c + c = a * (c / b * (c / b)) := by ring
example {α} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (a b c : α) :
  b ^ 2 - 4 * c * a = -(4 * c * a) + b ^ 2 := by ring
example {α} [CommSemiring α] (x : α) : x ^ (2 + 2) = x^4 := by ring1
example {α} [CommSemiring α] (x : α) : x ^ (2 + 2) = x^4 := by ring
example {α} [CommRing α] (x : α) : x ^ 2 = x * x := by ring
-- example {α} [CommRing α] (x : α) : x ^ (2 : ℤ) = x * x := by ring
example {α} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (a b c : α) :
  b ^ 2 - 4 * c * a = -(4 * c * a) + b ^ 2 := by ring
example {α} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (a b c : α) :
  b ^ 2 - 4 * a * c = 4 * a * 0 + b * b - 4 * a * c := by ring
example {α} [CommSemiring α] (x y z : α) (n : ℕ) :
  (x + y) * (z * (y * y) + (x * x ^ n + (1 + ↑n) * x ^ n * y)) =
  x * (x * x ^ n) + ((2 + ↑n) * (x * x ^ n) * y +
    (x * z + (z * y + (1 + ↑n) * x ^ n)) * (y * y)) := by ring
example {α} [CommRing α] (a b c d e : α) :
  (-(a * b) + c + d) * e = (c + (d + -a * b)) * e := by ring
example (a n s : ℕ) : a * (n - s) = (n - s) * a := by ring

example {α} [CommRing α] (x : α) : (2 : ℕ) • x = x + x := by ring
example {α} [CommRing α] (x : α) : (2 : ℤ) • x = x + x := by ring
example {α} [CommRing α] (x : α) : (-2 : ℤ) • x = -x - x := by ring
example (x y : ℕ) : x • y = y • x := by ring
example (x y : ℤ) : x • y = y • x := by ring

section Rat

variable [Field α]

example (x : ℚ) : x / 2 + x / 2 = x := by ring
example (x : α) : x / 2 = x / 2 := by ring1
example : (1 + 1)⁻¹ = (2⁻¹ : α) := by ring1
example (x : α) : x⁻¹ ^ 2 = (x ^ 2)⁻¹ := by ring1
example (x : α) : x⁻¹ ^ 2 = (x ^ 2)⁻¹ := by ring1
example (x y : α) : x * y⁻¹ = y⁻¹ * x := by ring1

example (x y : α) : (x^2 * y)⁻¹ = (y * x^2)⁻¹ := by ring1
example (x y : α) : (x^2)⁻¹ / y = (y * x^2)⁻¹ := by ring1
example (x y : α) : 3 / (x - x + y)⁻¹ = 3 * (x + y⁻¹ - x)⁻¹ := by ring1

variable [CharZero α]

example (x : α) : x / 2 = x / 2 := by ring
example (x : α) : (x : α) = x * (5/3)*(3/5) := by ring1

end Rat

example (A : ℕ) : (2 * A) ^ 2 = (2 * A) ^ 2 := by ring

example (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x / (y / z) + y ⁻¹ + 1 / (y * -x) = -1/ (x * y) + (x * z + 1) / y := by
  field_simp
  ring

example (a b c d x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    a + b / x - c / x^2 + d / x^3 = a + x⁻¹ * (y * b / y + (d / x - c) / x) := by
  field_simp
  ring

example : (876544 : ℤ) * -1 + (1000000 - 123456) = 0 := by ring

example (x : ℝ) (hx : x ≠ 0) :
    2 * x ^ 3 * 2 / (24 * x) = x ^ 2 / 6 := by
  field_simp
  ring

-- As reported at
-- https://leanprover.zulipchat.com/#narrow/stream/287929-mathlib4/topic/ring_nf.20failing.20to.20fully.20normalize
example (x : ℤ) (h : x - x + x = 0) : x = 0 := by
  ring_nf at h
  exact h

-- this proof style is not recommended practice
example (A B : ℕ) (H : B * A = 2) : A * B = 2 := by ring_nf at H ⊢; exact H

example (f : ℕ → ℕ) :
  2 + f (2 * f 3 * f 3) + f 3 = 1 + f (f 3 ^ 2 + f 3 * f 3) + 1 + f (2 + 1) := by ring_nf

example (n : ℕ) (m : ℤ) : 2^(n + 1) * m = 2 * 2^n * m := by ring
example (a b : ℤ) (n : ℕ) : (a + b)^(n + 2) = (a^2 + b^2 + a * b + b * a) * (a + b)^n := by ring
example (x y : ℕ) : x + id y = y + id x := by ring!

-- Example with ring discharging the goal
example : 22 + 7 * 4 + 3 * 8 = 0 + 7 * 4 + 46 := by
  conv => ring
  trivial -- FIXME: not needed in lean 3

-- Example with ring failing to discharge, to normalizing the goal

/--
info: Try this:
  [apply] ring_nf
  ⏎
  The `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
    ⏎
  Note that `ring` works primarily in *commutative* rings. If you have a noncommutative ring, abelian group or module, consider using `noncomm_ring`, `abel` or `module` instead.
-/
#guard_msgs in
example : (22 + 7 * 4 + 3 * 8 = 0 + 7 * 4 + 47) = (74 = 75) := by
  conv => ring
  trivial

-- Example with ring discharging the goal
example (x : ℕ) : 22 + 7 * x + 3 * 8 = 0 + 7 * x + 46 := by
  conv => ring
  trivial

-- Example with ring failing to discharge, to normalizing the goal

/--
info: Try this:
  [apply] ring_nf
  ⏎
  The `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
    ⏎
  Note that `ring` works primarily in *commutative* rings. If you have a noncommutative ring, abelian group or module, consider using `noncomm_ring`, `abel` or `module` instead.
-/
#guard_msgs in
example (x : ℕ) : (22 + 7 * x + 3 * 8 = 0 + 7 * x + 46 + 1)
                    = (7 * x + 46 = 7 * x + 47) := by
  conv => ring
  trivial

-- check that mdata is consumed
noncomputable def f : Nat → Nat := test_sorry

example (a : Nat) : 1 * f a * 1 = f (a + 0) := by
  have ha : a + 0 = a := by ring
  rw [ha] -- goal has mdata
  ring1

-- check that mdata is consumed by ring_nf
example (a b : ℤ) : a+b=0 ↔ b+a=0 := by
  have : 3 = 3 := rfl
  ring_nf -- reduced to `True` with mdata

-- Powers in the exponent get evaluated correctly
example (X : ℤ) : (X^5 + 1) * (X^2^3 + X) = X^13 + X^8 + X^6 + X := by ring
example (a : ℚ) (m n : ℕ) : (a ^ (m + 1)) ^ n = a ^ (n * (m + 1)) := by ring

-- simulate the type of MvPolynomial
def R : Type u → Type v → Sort (max (u+1) (v+1)) := test_sorry
noncomputable instance : CommRing (R a b) := test_sorry

example (p : R PUnit.{u + 1} PUnit.{v + 1}) : p + 0 = p := by
  ring
example (p q : R PUnit.{u + 1} PUnit.{v + 1}) : p + q = q + p := by
  ring

example (p : R PUnit.{u + 1} PUnit.{v + 1}) : p + 0 = p := by
  ring_nf
example (p q : R PUnit.{u + 1} PUnit.{v + 1}) : p + q = q + p := by
  ring_nf

-- https://leanprover.zulipchat.com/#narrow/stream/287929-mathlib4/topic/ring_nf.20returns.20ugly.20literals/near/400988184
example {n : ℝ} :
    (n + 1 / 2) ^ 2 * (n + 1 + 1 / 3) = 1 / 3 + n * (19 / 12) + n ^ 2 * (7 / 3) + n ^ 3 := by
  -- `conv_lhs` prevents `ring_nf` picking a bad normalization for both sides.
  conv_lhs => ring_nf

-- We can't use `guard_target =ₛ` here, as while it does detect stray `OfNat`s, it also complains
-- about differing instance paths.
/--
trace: n : ℝ
_hn : 0 ≤ n
⊢ 1 / 3 + n * (19 / 12) + n ^ 2 * (7 / 3) + n ^ 3 ≤ 1 / 3 + n * (5 / 3) + n ^ 2 * (7 / 3) + n ^ 3
-/
#guard_msgs (trace) in
example {n : ℝ} (_hn : 0 ≤ n) : (n + 1 / 2) ^ 2 * (n + 1 + 1 / 3) ≤ (n + 1 / 3) * (n + 1) ^ 2 := by
  ring_nf
  trace_state
  exact test_sorry

section
abbrev myId (a : ℤ) : ℤ := a

/-
Test that when `ring_nf` normalizes multiple expressions which contain a particular atom, it uses a
form for that atom which is consistent between expressions.

We can't use `guard_hyp h :ₛ` here, as while it does tell apart `x` and `myId x`, it also complains
about differing instance paths.
-/
/--
trace: x : ℤ
R : ℤ → ℤ → Prop
h : R (myId x * 2) (myId x * 2)
⊢ True
-/
#guard_msgs (trace) in
example (x : ℤ) (R : ℤ → ℤ → Prop) : True := by
  have h : R (myId x + x) (x + myId x) := test_sorry
  ring_nf at h
  trace_state
  trivial

end

example (n : ℕ) (r : ℝ) : n • r = n * r := by
  ring

example (n : ℕ) (r : ℝ) : n • r = n * r := by
  ring_nf

example (n : ℤ) (r : ℝ) : n • r = n * r := by
  ring

example (n : ℤ) (r : ℝ) : n • r = n * r := by
  ring_nf

-- new behaviour as of https://github.com/leanprover-community/mathlib4/issues/27562
-- (Previously, because of a metavariable instantiation issue, the tactic succeeded as a no-op.)
/-- error: `ring_nf` made no progress at `h` -/
#guard_msgs in
example {R : Type*} [CommSemiring R] {x y : R} : True := by
  have h : x + y = 3 := test_sorry
  ring_nf at h

-- Test that `ring_nf` doesn't unfold local let expressions, and `ring_nf!` does
set_option linter.unusedTactic false in
example (x : ℝ) (f : ℝ → ℝ) : True := by
  let y := x
  /-
  Two of these fail, and two of these succeed in rewriting the instance, so it's not a good idea
  to use `fail_if_success` since the instances could change without warning.
  -/
  have : x = y := by
    ring_nf (ifUnchanged := .silent)
    ring_nf!
  have : x - y = 0 := by
    ring_nf (ifUnchanged := .silent)
    ring_nf!
  have : f x = f y := by
    ring_nf (ifUnchanged := .silent)
    ring_nf!
  have : f x - f y = 0 := by
    ring_nf (ifUnchanged := .silent)
    ring_nf!
  trivial

-- Test that `ring_nf` doesn't get confused about bound variables
example : (fun x : ℝ => x * x^2) = (fun y => y^2 * y) := by
  ring_nf

-- Test that `ring` works for division without subtraction
example {R : Type} [Semifield R] [CharZero R] {x : R} : x / 2 + x / 2 = x := by ring

public theorem test_axioms {R : Type} [CommRing R] (a b : R) :
    (a + b) ^ 2 + (a * b) ^ 3 = a ^ 2 + (2 : R) * a * b + b ^ 2 + a ^ 3 * b ^ 3 := by
  ring

/-!
Test that `ring` does not depend on the axiom of choice.
-/
/--
info: 'test_axioms' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms test_axioms

-- Test that the normalization of `ring_nf` does the right thing
/--
trace: a b c d : ℝ
⊢ a - b - c - d = 0
-/
#guard_msgs in
example (a b c d : ℝ) : a + -b + -c + -d = 0 := by
  ring_nf
  trace_state
  exact test_sorry

section ClosedNatTerms

/-- `4294967296 = 2 ^ 32` exceeds a 32-bit unsigned integer, so the kernel's `reduce_nat`
immediately rejects `Nat.pow` instead of hanging if an instance mismatch forces evaluation. -/
private def big : ℕ := 2 ^ 4294967296
private def big₂ : ℕ := 3 ^ 4294967296

private abbrev MyNat := ℕ
@[reducible] private def altAdd : HAdd ℕ ℕ ℕ := ⟨Nat.add⟩
@[reducible] private def altMul : HMul ℕ ℕ ℕ := ⟨Nat.mul⟩
@[reducible] private def altPow : HPow ℕ ℕ ℕ := ⟨Nat.pow⟩
@[reducible] private def altRPow {R : Type} [CommSemiring R] : HPow R ℕ R := ⟨(· ^ ·)⟩
private abbrev myPow {R : Type} [CommSemiring R] (x : R) (n : ℕ) : R :=
  @HPow.hPow R ℕ R altRPow x n

example : big + 0 = big := by ring
example : big + big = 2 * big := by ring
example {R : Type} [CommRing R] (x : R) : big • x = big • x := by ring
example {R : Type} [CommRing R] (x : R) : (big + big) • x = (2 * big) • x := by ring
example {R : Type} [CommRing R] (x : R) : x ^ big = x ^ big := by ring
example {R : Type} [CommRing R] (x : R) : x ^ big * x ^ big = x ^ (2 * big) := by ring
example {R : Type} [CommRing R] (x : R) : (x ^ big) ^ big = x ^ (big * big) := by ring
example {R : Type} [CommRing R] : (0 : R) ^ (big + 1) = 0 := by ring
example {R : Type} [CommSemiring R] : (0 : R) ^ (big + 2) = 0 := by ring
example {R : Type} [CommSemiring R] : (0 : R) ^ ((big + 1) ^ big) = 0 := by ring
example {R : Type} [CommSemiring R] : (0 : R) ^ ((big + (big + 1) ^ big) ^ big) = 0 := by ring
example {R : Type} [CommRing R] (x y : R) : (x + y) ^ (2 * big) = ((x + y) ^ big) ^ 2 := by ring
example {R : Type} [CommRing R] (x : R) : x ^ (big + big) = x ^ (2 * big) := by ring
example {R : Type} [CommRing R] (x : R) : x ^ (big ^ 2) = x ^ (big * big) := by ring
example {R : Type} [CommRing R] (x : R) :
    x ^ (big ^ big) * x ^ (big ^ big) = x ^ (2 * big ^ big) := by ring
example {R : Type} [CommSemiring R] (x : R) :
    x ^ (big + big₂) = x ^ big * x ^ big₂ := by ring
example {R : Type} [CommSemiring R] (x : R) :
    (x ^ big) ^ big₂ = (x ^ big₂) ^ big := by ring
example {R : Type} [CommSemiring R] (x : R) :
    x ^ (@HAdd.hAdd ℕ ℕ ℕ altAdd big big) = x ^ (@HMul.hMul ℕ ℕ ℕ altMul 2 big) := by ring
example {R : Type} [CommSemiring R] (x : R) :
    x ^ (@HPow.hPow ℕ ℕ ℕ altPow big 2) = x ^ (big * big) := by ring
example {R : Type} [CommSemiring R] (x : R) :
    x ^ (@HAdd.hAdd MyNat MyNat MyNat (@instHAdd MyNat instAddNat) big big) =
      x ^ (2 * big) := by ring
example {R : Type} [CommSemiring R] (x : R) : myPow x (big + big) = x ^ (2 * big) := by ring
example {K : Type} [Field K] (x : K) : (x ^ big)⁻¹ = x⁻¹ ^ big := by ring
example (x : ℕ+) : x ^ big * x ^ big = x ^ (2 * big) := by ring
example {R : Type} [CommRing R] (x : R) : x ^ big * x ^ big = x ^ (2 * big) := by ring_nf
example {R : Type} [CommRing R] (x : R) : x ^ big * x ^ big = x ^ (big * 2) := by ring_nf
example {R : Type} [CommRing R] (x : R) : (x ^ big) ^ big = x ^ (big ^ 2) := by ring_nf
example {R : Type} [CommRing R] (f : R → R) (x : R) :
    f (x ^ big * x ^ big) = f (x ^ (2 * big)) := by ring1_nf
example {R : Type} [CommRing R] (f : R → R) (x : R) :
    f (x ^ big * x ^ big) = f (x ^ (big * 2)) := by ring1_nf
example {R : Type} [CommRing R] (P : R → Prop) (x : R) (h : P (x ^ (2 * big))) :
    P (x ^ big * x ^ big) := by
  ring_nf at h ⊢
  exact h
example {R : Type} [CommRing R] (u : ℤˣ) (x t1 t0 : R) :
    2 * -x * (-(((u * 1 : ℤˣ) : ℤ) : R) * t1) - ((u : ℤ) : R) * t0 =
      (((u * 1 : ℤˣ) : ℤ) : R) * (2 * x * t1 - t0) := by ring_nf

private def keepLast (_ n : ℕ) := n

-- Both atom orders and nested identity wrappers must avoid reducing `big`.
example : big + id big = 2 * big := by ring!
example : id big + big = 2 * big := by ring!
example : keepLast 7 (id (big + big)) = 2 * big := by ring!
example (P : ℕ → Prop) (h : P (2 * big)) : P (id (big + big)) := by
  ring_nf! at h ⊢
  exact h
example (n : ℕ) : n + big + id big = n + 2 * big := by ring!
example {R : Type} [CommSemiring R] (x : R) :
    x ^ (big + id big) = x ^ (2 * big) := by ring!

private def bigAlias : MyNat := 2 ^ 4294967296
private abbrev plusNat (a b : ℕ) := a + b
private abbrev timesNat (a b : ℕ) := a * b
private abbrev powNat (a b : ℕ) := a ^ b

example (n : ℕ) : n + bigAlias = bigAlias + n := by ring!
example (n : MyNat) : bigAlias + n = n + bigAlias := by ring!
example : plusNat big big = 2 * big := by ring!
example : timesNat big 2 = big + big := by ring!
example : powNat big 2 = big * big := by ring!
example : (let _u := 1; @HAdd.hAdd ℕ ℕ ℕ altAdd big big) = 2 * big := by ring!
example : (fun x => @HAdd.hAdd ℕ ℕ ℕ altAdd x x) big = 2 * big := by ring!
example (n : ℕ) : id (n + big) + (n + big) = 2 * (n + big) := by ring!

private abbrev revAdd (a b : ℕ) := b + a
private abbrev twiceArg (a : ℕ) := a + a
private def idAlias : ℕ → ℕ := id
private def idApp (n : ℕ) := id n
private def firstArg (x _ : ℕ) := x

example : revAdd big big = 2 * big := by ring!
example : twiceArg big = 2 * big := by ring!
example : big + idAlias big = 2 * big := by ring!
example : big + idApp big = 2 * big := by ring!
example : big + firstArg big 0 = 2 * big := by ring!
-- Distinct arguments make the order observable for exponentiation and projection.
private abbrev revPow (n x : ℕ) := x ^ n
example (x : ℕ) : revPow big x * x = x ^ (big + 1) := by ring_nf!
example : firstArg big big₂ + big = 2 * big := by ring!

-- A reducible wrapper must still respect the transparency of the inner `id`.
private abbrev viaId (n : ℕ) := id n
example : big + viaId big = 2 * big := by
  fail_if_success ring1
  ring!

-- The two occurrences of the same atom have different syntax.
example {R : Type} [CommSemiring R] (x : R) :
    x ^ (big + (let k := big; k)) = x ^ (2 * big) := by ring
example {R : Type} [CommSemiring R] (x : R) :
    x ^ (big + (let k := big; k)) = x ^ (2 * big) := by ring_nf

-- Cleanup also visits casts inside user atoms. Their arguments can be variables.
local notation "rawN" => @Nat.rawCast ℕ
  (@AddCommMonoidWithOne.toAddMonoidWithOne ℕ
    (@NonAssocSemiring.toAddCommMonoidWithOne ℕ
      (@Semiring.toNonAssocSemiring ℕ (@CommSemiring.toSemiring ℕ Nat.instCommSemiring))))
example (n : ℕ) (f : ℕ → ℕ) : f (rawN n) + 0 = f (rawN n) := by ring_nf

end ClosedNatTerms
