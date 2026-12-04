/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Anne Baanen
-/
module

public meta import Mathlib.Util.AtomM.Recurse
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.TryThis
public import Mathlib.Util.AtomM.Recurse

/-!
# `ring_nf` tactic

A tactic which uses `ring` to rewrite expressions. This can be used non-terminally to normalize
ring expressions in the goal such as `⊢ P (x + x + x)` ~> `⊢ P (x * 3)`, as well as being able to
prove some equations that `ring` cannot because they involve ring reasoning inside a subterm,
such as `sin (x + y) + sin (y + x) = 2 * sin (x + y)`.
-/

public meta section

namespace Mathlib.Tactic
open Lean Meta Qq

namespace RingNF
open Mathlib.Tactic.Ring

/-- The normalization style for `ring_nf`. -/
inductive RingMode where
  /-- Sum-of-products form, like `x + x * y * 2 + z ^ 2`. -/
  | SOP
  /-- Raw form: the representation `ring` uses internally. -/
  | raw
  deriving Inhabited, BEq, Repr

/-- Configuration for `ring_nf`. -/
structure Config extends AtomM.Recurse.Config where
  /-- How to behave if no progress is made: warn, error or keep silent. Default to error -/
  ifUnchanged := BehaviorIfUnchanged.error
  /-- The normalization style. -/
  mode := RingMode.SOP
  deriving Inhabited, BEq, Repr

-- See https://github.com/leanprover/lean4/issues/10295
attribute [nolint unusedArguments] Mathlib.Tactic.RingNF.instReprConfig.repr

/-- Function elaborating `RingNF.Config`. -/
declare_config_elab elabConfig Config

/--
Evaluates an expression `e` into a normalized representation as a polynomial, returning `none` when
the type of `e` is not a commutative semiring, or when `e` is an atom for the `ring` tactic.

This is a variant of `Mathlib.Tactic.Ring.eval`, the main driver of the `ring` tactic, operating on
`Expr` (input) and `Simp.Result` (output) rather than typed `Qq` versions of these.
-/
def evalExpr? (e : Expr) : AtomM (Option Simp.Result) := do
  let e ← withReducible <| whnf e
  unless e.isApp do return none -- all interesting ring expressions are applications
  let ⟨u, α, e⟩ ← inferTypeQ' e
  let .some sαe ← trySynthInstance q(CommSemiring $α) | return none
  have sα : Q(CommSemiring $α) := sαe
  let c ← Common.mkCache sα
  let ⟨a, _, pa⟩ ← match
    (← Common.isAtomOrDerivable (ringCompute c) c q($e)) with
  | none => Common.eval rcℕ (ringCompute c) c e
    -- `none` indicates that `eval` will find something algebraic.
  | some none => return none -- No point rewriting atoms
  | some (some r) => pure r -- Nothing algebraic for `eval` to use, but `norm_num` simplifies.
  return some { expr := a, proof? := pa }

/--
Evaluates an expression `e` into a normalized representation as a polynomial.

This is a variant of `Mathlib.Tactic.Ring.eval`, the main driver of the `ring` tactic.
It differs in
* operating on `Expr` (input) and `Simp.Result` (output), rather than typed `Qq` versions of these;
* throwing an error if the expression `e` is an atom for the `ring` tactic.
-/
def evalExpr (e : Expr) : AtomM Simp.Result := do
  let some r ← evalExpr? e | failure
  pure r

variable {R : Type*} [CommSemiring R] {n d : ℕ}

theorem add_zero_cs (a : R) : a + 0 = a := _root_.add_zero a
theorem mul_one_cs (a : R) : a * 1 = a := _root_.mul_one a
theorem pow_one_cs (a : R) : a ^ 1 = a := _root_.pow_one a
theorem pow_rawCast_1 (a : R) :
    a ^ @Nat.rawCast ℕ (@AddCommMonoidWithOne.toAddMonoidWithOne ℕ
      (@NonAssocSemiring.toAddCommMonoidWithOne ℕ
        (@Semiring.toNonAssocSemiring ℕ (@CommSemiring.toSemiring ℕ Nat.instCommSemiring))))
      (nat_lit 1) = a := by simp
theorem add_assoc_rev (a b c : R) : a + (b + c) = a + b + c := (add_assoc ..).symm
theorem mul_assoc_rev (a b c : R) : a * (b * c) = a * b * c := (mul_assoc ..).symm
theorem mul_neg {R} [Ring R] (a b : R) : a * -b = -(a * b) := by simp
theorem add_neg {R} [Ring R] (a b : R) : a + -b = a - b := (sub_eq_add_neg ..).symm
theorem nat_rawCast_0 : (Nat.rawCast 0 : R) = 0 := by simp
theorem nat_rawCast_1 : (Nat.rawCast 1 : R) = 1 := by simp
theorem nat_rawCast_2 [Nat.AtLeastTwo n] : (Nat.rawCast n : R) = OfNat.ofNat n := rfl
theorem sNat_rawCast_2 [h : Nat.AtLeastTwo n] :
    @Nat.rawCast ℕ (@AddCommMonoidWithOne.toAddMonoidWithOne ℕ
      (@NonAssocSemiring.toAddCommMonoidWithOne ℕ
        (@Semiring.toNonAssocSemiring ℕ (@CommSemiring.toSemiring ℕ Nat.instCommSemiring)))) n =
      @OfNat.ofNat ℕ n (@instOfNatAtLeastTwo ℕ n
        (@AddMonoidWithOne.toNatCast ℕ (@AddCommMonoidWithOne.toAddMonoidWithOne ℕ
          (@NonAssocSemiring.toAddCommMonoidWithOne ℕ
            (@Semiring.toNonAssocSemiring ℕ (@CommSemiring.toSemiring ℕ Nat.instCommSemiring)))))
        h) :=
  Eq.symm rfl
theorem int_rawCast_neg {R} [Ring R] : (Int.rawCast (.negOfNat n) : R) = -Nat.rawCast n := by simp
theorem nnrat_rawCast {R} [DivisionSemiring R] :
    (NNRat.rawCast n d : R) = Nat.rawCast n / Nat.rawCast d := by simp
theorem rat_rawCast_neg {R} [DivisionRing R] :
    (Rat.rawCast (.negOfNat n) d : R) = Int.rawCast (.negOfNat n) / Nat.rawCast d := by simp

private def sNatAMWOInst : Expr :=
  q(@AddCommMonoidWithOne.toAddMonoidWithOne ℕ
    (@NonAssocSemiring.toAddCommMonoidWithOne ℕ
      (@Semiring.toNonAssocSemiring ℕ (@CommSemiring.toSemiring ℕ Nat.instCommSemiring))))

/-- Simproc rewriting `@Nat.rawCast ℕ _ n` (`n ≥ 2`) with an explicit proof so `simp` does not rely
on kernel definitional equality on sibling closed `ℕ` operands. -/
def rawCastNat2Simproc : Simp.Simproc := fun e => do
  let e' := e.consumeMData
  if e'.isAppOfArity ``Nat.rawCast 3 && e'.getArg! 1 == sNatAMWOInst then
    have n : Q(ℕ) := e'.getArg! 2
    let some k := n.rawNatLit? | return .continue
    if k ≥ 2 then
      let h ← synthInstanceQ q(Nat.AtLeastTwo $n)
      let rhs : Q(ℕ) := q(@OfNat.ofNat ℕ $n (@instOfNatAtLeastTwo ℕ $n
        (@AddMonoidWithOne.toNatCast ℕ (@AddCommMonoidWithOne.toAddMonoidWithOne ℕ
          (@NonAssocSemiring.toAddCommMonoidWithOne ℕ
            (@Semiring.toNonAssocSemiring ℕ (@CommSemiring.toSemiring ℕ Nat.instCommSemiring)))))
        $h))
      return .done { expr := rhs, proof? := some q(@sNat_rawCast_2 $n $h) }
  return .continue

/-- A cleanup routine, which simplifies normalized polynomials to a more human-friendly format. -/
def cleanup (cfg : RingNF.Config) (r : Simp.Result) : MetaM Simp.Result := do
  match cfg.mode with
  | .raw => pure r
  | .SOP => do
    let thms : SimpTheorems := {}
    let thms ← [``add_zero, ``_root_.mul_one, ``_root_.pow_one, ``mul_neg, ``add_neg
      ].foldlM (·.addConst ·) thms
    let thms ← [``add_zero_cs, ``mul_one_cs, ``pow_one_cs
      ].foldlM (·.addConst · (prio := 2000)) thms
    let thms ← [``pow_rawCast_1, ``nat_rawCast_0, ``nat_rawCast_1, ``nat_rawCast_2,
      ``int_rawCast_neg, ``nnrat_rawCast, ``rat_rawCast_neg, ``add_assoc_rev, ``mul_assoc_rev
      ].foldlM (·.addConst · (post := false)) thms
    let ctx ← Simp.mkContext { zetaDelta := cfg.zetaDelta }
      (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    let methods := { Lean.Meta.Simp.mkDefaultMethodsCore {} with
      pre := Simp.andThen rawCastNat2Simproc (Simp.preDefault #[]) }
    pure <| ←
      r.mkEqTrans (← Simp.main r.expr ctx (methods := methods)).1

/-- Overrides the default error message in `ring1` to use a prettified version of the goal. -/
initialize ringCleanupRef.set fun e => do
  return (← cleanup {} { expr := e }).expr

open Elab.Tactic Parser.Tactic

/--
`ring_nf` simplifies expressions in the language of commutative (semi)rings,
which rewrites all ring expressions into a normal form, allowing variables in the exponents.

`ring_nf` works as both a tactic and a conv tactic.

See also the `ring` tactic for solving a goal which is an equation in the language
of commutative (semi)rings.

* `ring_nf!` will use a more aggressive reducibility setting to identify atoms.
* `ring_nf (config := cfg)` allows for additional configuration (see `RingNF.Config`):
  * `red`: the reducibility setting (overridden by `!`)
  * `zetaDelta`: if true, local let variables can be unfolded (overridden by `!`)
  * `recursive`: if true, `ring_nf` will also recurse into atoms
* `ring_nf at l1 l2 ...` can be used to rewrite at the given locations.

Examples:
This can be used non-terminally to normalize ring expressions in the goal such as
`⊢ P (x + x + x)` ~> `⊢ P (x * 3)`, as well as being able to prove some equations that
`ring` cannot because they involve ring reasoning inside a subterm, such as
`sin (x + y) + sin (y + x) = 2 * sin (x + y)`.
-/
elab (name := ringNF) "ring_nf" tk:"!"? cfg:optConfig loc:(location)? : tactic => do
  let mut cfg ← elabConfig cfg
  if tk.isSome then cfg := { cfg with red := .default, zetaDelta := true }
  let loc := (loc.map expandLocation).getD (.targets #[] true)
  let s ← IO.mkRef {}
  let m := AtomM.recurse s cfg.toConfig (wellBehavedDischarge := true) evalExpr (cleanup cfg)
  transformAtLocation (m ·) "ring_nf" loc cfg.ifUnchanged false

@[tactic_alt ringNF] macro "ring_nf!" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| ring_nf ! $cfg:optConfig $(loc)?)

@[inherit_doc ringNF] syntax (name := ringNFConv) "ring_nf" "!"? optConfig : conv

/--
* `ring1_nf` additionally uses `ring_nf` to simplify in atoms.
* `ring1_nf!` will use a more aggressive reducibility setting
  to determine equality of atoms.
-/
tactic_extension ring1

@[tactic_alt ring1]
elab (name := ring1NF) "ring1_nf" tk:"!"? cfg:optConfig : tactic => do
  let mut cfg ← elabConfig cfg
  if tk.isSome then cfg := { cfg with red := .default, zetaDelta := true }
  let s ← IO.mkRef {}
  liftMetaMAtMain fun g ↦ AtomM.RecurseM.run s cfg.toConfig
    (wellBehavedDischarge := true) evalExpr (cleanup cfg) <| proveEq g

@[tactic_alt ring1]
macro "ring1_nf!" cfg:optConfig : tactic =>
  `(tactic| ring1_nf ! $cfg:optConfig)

/-- Elaborator for the `ring_nf` tactic. -/
@[tactic ringNFConv] def elabRingNFConv : Tactic := fun stx ↦ match stx with
  | `(conv| ring_nf $[!%$tk]? $cfg:optConfig) => withMainContext do
    let mut cfg ← elabConfig cfg
    if tk.isSome then cfg := { cfg with red := .default, zetaDelta := true }
    let s ← IO.mkRef {}
    Conv.applySimpResult
      (← AtomM.recurse s cfg.toConfig (wellBehavedDischarge := true) evalExpr (cleanup cfg)
        (← instantiateMVars (← Conv.getLhs)))
  | _ => Elab.throwUnsupportedSyntax

@[inherit_doc ringNF] macro "ring_nf!" cfg:optConfig : conv =>
  `(conv| ring_nf ! $cfg:optConfig)

/--
`ring` solves equations in *commutative* (semi)rings, allowing for variables in the
exponent. If the goal is not appropriate for `ring` (e.g. not an equality) `ring_nf` will be
suggested. See also `ring1`, which fails if the goal is not an equality.

* `ring!` will use a more aggressive reducibility setting to determine equality of atoms.

Examples:
```
example (n : ℕ) (m : ℤ) : 2^(n+1) * m = 2 * 2^n * m := by ring
example (a b : ℤ) (n : ℕ) : (a + b)^(n + 2) = (a^2 + b^2 + a * b + b * a) * (a + b)^n := by ring
example (x y : ℕ) : x + id y = y + id x := by ring!
example (x : ℕ) (h : x * 2 > 5): x + x > 5 := by ring; assumption -- suggests ring_nf
```
-/
macro (name := ring) "ring" : tactic =>
  `(tactic| first | ring1 | try_this ring_nf
  "\n\nThe `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
  \nNote that `ring` works primarily in *commutative* rings. \
  If you have a noncommutative ring, abelian group or module, consider using \
  `noncomm_ring`, `abel` or `module` instead.")
@[tactic_alt ring] macro "ring!" : tactic =>
  `(tactic| first | ring1! | try_this ring_nf!
  "\n\nThe `ring!` tactic failed to close the goal. Use `ring_nf!` to obtain a normal form.
  \nNote that `ring!` works primarily in *commutative* rings. \
  If you have a noncommutative ring, abelian group or module, consider using \
  `noncomm_ring`, `abel` or `module` instead.")

/--
The tactic `ring` evaluates expressions in *commutative* (semi)rings.
This is the conv tactic version, which rewrites a target which is a ring equality to `True`.

See also the `ring` tactic.
-/
macro (name := ringConv) "ring" : conv =>
  `(conv| first | discharge => ring1 | try_this ring_nf
  "\n\nThe `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
  \nNote that `ring` works primarily in *commutative* rings. \
  If you have a noncommutative ring, abelian group or module, consider using \
  `noncomm_ring`, `abel` or `module` instead.")
@[inherit_doc ringConv] macro "ring!" : conv =>
  `(conv| first | discharge => ring1! | try_this ring_nf!
  "\n\nThe `ring!` tactic failed to close the goal. Use `ring_nf!` to obtain a normal form.
  \nNote that `ring!` works primarily in *commutative* rings. \
  If you have a noncommutative ring, abelian group or module, consider using \
  `noncomm_ring`, `abel` or `module` instead.")

end RingNF

end Mathlib.Tactic

/-!
We register `ring` with the `hint` tactic.
-/

register_hint 1000 ring
