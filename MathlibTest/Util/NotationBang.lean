module

public import Mathlib.Util.NotationBang
public import Mathlib.Data.Nat.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

set_option linter.style.setOption false
set_option pp.unicode.fun true
set_option autoImplicit true

namespace Test

-- set_option trace.notationBang true

def Filter (α : Type) : Type := (α → Prop) → Prop
def Filter.atTop [Preorder α] : Filter α := fun _ => True
def Filter.eventually (p : α → Prop) (f : Filter α) := f p

notation! "∀ᶠ " (...) " in " f ", " r:(scoped p => Filter.eventually p f) => r

/-- info: ∀ᶠ (x : ℕ) (y : ℕ) in Filter.atTop, x < y : Prop -/
#guard_msgs in #check ∀ᶠ (x : Nat) (y) in Filter.atTop, x < y
/-- info: ∀ᶠ (x : ℕ) in Filter.atTop, x < 3 : Prop -/
#guard_msgs in #check ∀ᶠ x in Filter.atTop, x < 3

/-!
Test that `pp.tagAppFns` causes tokens to be tagged with head constant.
-/

open Lean in
meta def findWithTag (tag : Nat) (f : Format) : List Format :=
  match f with
  | .nil => []
  | .line => []
  | .align _ => []
  | .text _ => []
  | .nest _ f' => findWithTag tag f'
  | .append f' f'' => findWithTag tag f' ++ findWithTag tag f''
  | .group f' _ => findWithTag tag f'
  | .tag t f' => (if t = tag then [f'] else []) ++ findWithTag tag f'

open Lean Elab Term in
meta def testTagAppFns (n : Name) : TermElabM Unit := do
  let stx ← `(∀ᶠ x in Filter.atTop, x < 3)
  let e ← elabTermAndSynthesize stx none
  let f ← Meta.ppExprWithInfos e
  -- Find tags for the constant `n`
  let tags : Array Nat := f.infos.foldl (init := #[]) fun tags tag info =>
    match info with
    | .ofTermInfo info | .ofDelabTermInfo info =>
      if info.expr.isConstOf n then
        tags.push tag
      else
        tags
    | _ => tags
  let fmts := tags.map (findWithTag · f.fmt)
  unless fmts.all (!·.isEmpty) do throwError "missing tag"
  let fmts := fmts.toList.flatten
  logInfo m!"{repr <| fmts.map (·.pretty.trimAscii.copy)}"

section
/-- info: [] -/
#guard_msgs in #eval testTagAppFns ``Filter.eventually
set_option pp.tagAppFns true
/-- info: ["∀ᶠ", "in", ","] -/
#guard_msgs in #eval testTagAppFns ``Filter.eventually
end

-- Testing lambda expressions:
notation! "∀ᶠ' " f ", " p => Filter.eventually (fun x => (p : _ → _) x) f
/-- info: ∀ᶠ' Filter.atTop, fun x ↦ x < 3 : Prop -/
#guard_msgs in #check ∀ᶠ' Filter.atTop, fun x => x < 3

def foobar (p : α → Prop) (f : Prop) := ∀ x, p x = f

notation! "∀ᶠᶠ " (...) " in " f ": "
  r1:(scoped p => Filter.eventually p f) ", " r2:(scoped p => foobar p r1) => r2

/-- info: ∀ᶠᶠ (x : ℕ) (y : ℕ) in Filter.atTop: x < y, x = y : Prop -/
#guard_msgs in #check ∀ᶠᶠ (x : Nat) (y) in Filter.atTop: x < y, x = y
/-- info: ∀ᶠᶠ (x : ℕ) in Filter.atTop: x < 3, x = 1 : Prop -/
#guard_msgs in #check ∀ᶠᶠ x in Filter.atTop: x < 3, x = 1
/-- info: ∀ᶠᶠ (x : ℕ) in Filter.atTop: x < 3, x = 1 : Prop -/
#guard_msgs in #check foobar (fun x ↦ Eq x 1) (Filter.atTop.eventually fun x ↦ LT.lt x 3)
/-- info: foobar (fun y ↦ y = 1) (∀ᶠ (x : ℕ) in Filter.atTop, x < 3) : Prop -/
#guard_msgs in #check foobar (fun y ↦ Eq y 1) (Filter.atTop.eventually fun x ↦ LT.lt x 3)

notation! "∃' " (...) ", " r:(scoped p => Exists p) => r
/-- info: ∃' (a : ℕ) (_ : a < 3), a < 3 : Prop -/
#guard_msgs in #check ∃' a < 3, a < 3
/-- info: ∃' (x : ℕ) (_ : x < 3), True : Prop -/
#guard_msgs in #check ∃' _ < 3, True
/-- info: ∃' (x : ℕ) (_ : x < 1) (x_1 : ℕ) (_ : x_1 < 2), x = 0 : Prop -/
#guard_msgs in #check ∃' (x < 1) (_ < 2), x = 0

def func (x : α) : α := x
notation! "func! " (...) ", " r:(scoped p => func p) => r
/-- info: (func! (x : ℕ → ℕ), x) fun x ↦ x * 2 : ℕ → ℕ -/
#guard_msgs in #check (func! (x : Nat → Nat), x) (· * 2)

structure MyUnit where
notation! "~{" (x"; "* => foldl (a b => (a, b)) MyUnit) "}~" => x
/-- info: ~{1; true; ~{2}~}~ : ((Type × ℕ) × Bool) × Type × ℕ -/
#guard_msgs in #check ~{1; true; ~{2}~}~
/-- info: ~{}~ : Type -/
#guard_msgs in #check ~{}~

structure MyUnit' where
instance : OfNat MyUnit' (nat_lit 0) := ⟨{}⟩
notation! "MyUnit'0" => (0 : MyUnit')
/-- info: MyUnit'0 : MyUnit' -/
#guard_msgs in #check (0 : MyUnit')
/-- info: 0 : ℕ -/
#guard_msgs in #check 0

-- `%[...]` is core's auxiliary syntax for long list literals, so pick a free token here.
notation! "%%[" (x", "* => foldr (a b => a :: b) []) "]" => x
/-- info: %%[1, 2, 3] : List ℕ -/
#guard_msgs in #check %%[1, 2, 3]

def foo (a : Nat) (f : Nat → Nat) := a + f a
def bar (a b : Nat) := a * b
notation! "*[" x "] " (...) ", " v:(scoped c => bar x (foo x c)) => v
/-- info: *[1] (x : ℕ) (y : ℕ), x + y : ℕ -/
#guard_msgs in #check *[1] (x) (y), x + y
/-- info: bar 1 : ℕ → ℕ -/
#guard_msgs in #check bar 1

-- Checking that the `<|` macro is expanded when making matcher
def foo' (a : Nat) (f : Nat → Nat) := a + f a
def bar' (a b : Nat) := a * b
notation! "*'[" x "] " (...) ", " v:(scoped c => bar' x <| foo' x c) => v
/-- info: *'[1] (x : ℕ) (y : ℕ), x + y : ℕ -/
#guard_msgs in #check *'[1] (x) (y), x + y
/-- info: bar' 1 : ℕ → ℕ -/
#guard_msgs in #check bar' 1

-- Need to give type ascription to `p` so that `p x` elaborates when making matcher
notation! "MyPi " (...) ", " r:(scoped p => (x : _) → (p : _ → _) x) => r
/-- info: MyPi (x : ℕ) (y : ℕ), x < y : Prop -/
#guard_msgs in #check MyPi (x : Nat) (y : Nat), x < y

-- The notation parses fine, but the delaborator never succeeds, which is expected
def myId (x : α) := x
notation! "BAD " c "; " (x", "* => foldl (a b => b) c) " DAB" => myId x
/-- info: myId 3 : ℕ -/
#guard_msgs in #check BAD 1; 2, 3 DAB

section
variable (x : Nat)
local notation! "y" => x + 1
/-- info: y : ℕ -/
#guard_msgs in #check y
/-- info: y : ℕ -/
#guard_msgs in #check x + 1
end

section
variable (α : Type u) [Add α]
local notation! x " +α " y => (x + y : α)
variable (x y : α)
/-- info: x +α y : α -/
#guard_msgs in #check x +α y
/-- info: x +α y : α -/
#guard_msgs in #check x + y
/-- info: 1 + 2 : ℕ -/
#guard_msgs in #check 1 + 2
end

def idStr : String → String := id

/--
error: Application type mismatch: The argument
  Nat.zero
has type
  ℕ
but is expected to have type
  String
in the application
  idStr Nat.zero
---
warning: Was not able to generate a pretty printer for this notation. If you do not expect it to be pretty printable, then you can use `macro` or `syntax` and `macro_rules` instead. If the notation expansion refers to section variables, be sure to do `local notation!`. Otherwise, you might be able to adjust the notation expansion to make it matchable; pretty printing relies on deriving an expression matcher from the expansion. (Use `set_option trace.notationBang true` to get some debug information.)
-/
#guard_msgs in
notation! "error" => idStr Nat.zero

section
-- Tactic blocks in the expansion are ignored when generating the pretty printer.
set_option linter.unusedTactic false
local notation! "#" n => Fin.mk n (by decide)

/-- info: #1 : Fin 5 -/
#guard_msgs in #check (#1 : Fin 5)

-- Since proofs are not matched, this also applies to proofs not produced by the tactic block.
/-- info: fun h ↦ #1 : 1 < 5 → Fin 5 -/
#guard_msgs in #check fun h : 1 < 5 => (Fin.mk 1 h : Fin 5)

-- In particular, this does not round-trip, since `decide` cannot prove `n < 5`.
/-- info: fun n h ↦ #n : (n : ℕ) → n < 5 → Fin 5 -/
#guard_msgs in #check fun (n : ℕ) (h : n < 5) => (Fin.mk n h : Fin 5)

-- Setting `pp.proofs` turns this off, so that proofs are not hidden by the notation.
/-- info: fun n h ↦ ⟨n, h⟩ : (n : ℕ) → n < 5 → Fin 5 -/
#guard_msgs in
set_option pp.proofs true in
#check fun (n : ℕ) (h : n < 5) => (Fin.mk n h : Fin 5)

def addLt (n : ℕ) (_ : n < 5) (m : ℕ) : ℕ := n + m

-- Tactic blocks producing data are not ignored, since the notation would then match any value.
/--
warning: Was not able to generate a pretty printer for this notation. If you do not expect it to be
pretty printable, then you can use `macro` or `syntax` and `macro_rules` instead. If the notation
expansion refers to section variables, be sure to do `local notation!`. Otherwise, you might
be able to adjust the notation expansion to make it matchable; pretty printing relies on deriving an expression
matcher from the expansion. (Use `set_option trace.notationBang true` to get some debug information.)
-/
#guard_msgs (warning, drop error) in
local notation! "addLt3" n => addLt n (by decide) (by exact 3)

/-- info: addLt 1 ⋯ 7 : ℕ -/
#guard_msgs in #check addLt 1 (by decide) 7
end

section
set_option linter.unusedTactic false
local macro "#" n:term : term => `(Fin.mk $n (by decide))

example : Fin 5 := #1

/--
error: Tactic `decide` proved that the proposition
  6 < 5
is false
-/
#guard_msgs in example : Fin 5 := #6

end

section test_scoped

scoped[MyNotation] notation! "π" => (3 : Nat)

/-- error: Unknown identifier `π` -/
#guard_msgs in #check π

open scoped MyNotation

/-- info: π : ℕ -/
#guard_msgs in #check π

end test_scoped

/-!
Verifying that delaborator does not match the exact `Inhabited` instance.
Instead, it matches that it's an application of `Inhabited.default` whose first argument is `Nat`.
-/
/--
trace: [notationBang] syntax declaration has name Test.termδNat
---
trace: [notationBang] Generating matcher for pattern default
[notationBang] Matcher creation succeeded; assembling delaborator
[notationBang] matcher:
      matchApp✝ (matchApp✝ (matchExpr✝ (Expr.isConstOf✝ · `Inhabited.default)) (matchExpr✝ (Expr.isConstOf✝ · `Nat)))
          pure✝ >=>
        pure✝
[notationBang] Creating delaborator for key Mathlib.NotationBang.DelabKey.app (some `Inhabited.default) 2
-/
#guard_msgs in
set_option trace.notationBang true in
notation! "δNat" => (default : Nat)

/-- info: δNat : ℕ -/
#guard_msgs in #check (default : Nat)
/-- info: δNat : ℕ -/
#guard_msgs in #check @default Nat (Inhabited.mk 5)

notation! "(" "ignorez " "SVP" ")" => Sort _
notation! "Objet " "mathématique " "supérieur" => Type _
notation! "Énoncé" => Prop
notation! "Objet " "mathématique" => Type
/-- info: 1 = 1 : Énoncé -/
#guard_msgs in #check 1 = 1
/-- info: Énoncé : Objet mathématique -/
#guard_msgs in #check Prop
/-- info: Nat : Objet mathématique -/
#guard_msgs in #check Nat
/-- info: Objet mathématique : Objet mathématique supérieur -/
#guard_msgs in #check Type
/-- info: PSum.{u, v} (α : (ignorez SVP)) (β : (ignorez SVP)) : (ignorez SVP) -/
#guard_msgs in #check PSum

end Test

/--
warning: syntax 'Mathlib.NotationBang.notation3' has been deprecated: use `notation!` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
notation3 "deprecatedNotation3" => (0 : Nat)

/--
warning: macro 'Mathlib.Tactic.scopedNS' produces deprecated syntax 'Mathlib.NotationBang.notation3': use `notation!` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
scoped[MyNotation] notation3 "deprecatedScopedNotation3" => (0 : Nat)

section noWs

def noWsTest (a b : Nat) : Nat := a + b

local notation!:max a (noWs) "[|" b "]" => noWsTest a b

variable (m n : Nat)

/-- info: m[|n] : ℕ -/
#guard_msgs in #check m[|n]

/-- info: (m + 1)[|n] : ℕ -/
#guard_msgs in #check (m + 1)[|n]

-- Whitespace before `[|` is rejected.
/-- info: false -/
#guard_msgs in
run_cmd Lean.logInfo m!"{(Lean.Parser.runParserCategory (← Lean.getEnv) `term "m [|n]").toBool}"

-- Test the pretty-printing of `notation!` itself.
/-- info: `notation!:max a (noWs) "[|" b "]" => noWsTest a b` -/
#guard_msgs in
run_cmd do
  let .ok stx := Lean.Parser.runParserCategory (← Lean.getEnv) `command
    "notation!:max a (noWs) \"[|\" b \"]\" => noWsTest a b" | unreachable!
  Lean.logInfo m!"`{← Lean.Elab.Command.liftCoreM <| Lean.PrettyPrinter.ppCommand ⟨stx⟩}`"

end noWs
