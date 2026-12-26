module
import Mathlib.Tactic.TermCongr
import Mathlib.Tactic.Basic
import Batteries.Logic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
`congr(...)` tests needing no additional imports
-/

namespace Tests

set_option autoImplicit true

--set_option trace.Elab.congr true

section congr_thms
/-! Tests that `congr(...)` subsumes `congr_arg`/`congr_fun`/`congr`.
Uses `(... :)` to make sure `congr(...)` is not seeing expected types. -/

example {α β : Sort _} (f : α → β) (x y : α) (h : x = y) :
    f x = f y := (congr(f $h) :)

example {α : Sort _} {β : α → Sort _} (f g : (x : α) → β x) (h : f = g) (x : α) :
    f x = g x := (congr($h x) :)

example {α β : Sort _} (f g : α → β) (hf : f = g) (x y : α) (hx : x = y) :
    f x = g y := (congr($hf $hx) :)

example {α β : Sort _} (f : α → β) (x y : α) (h : x = y) :
    congr_arg f h = congr(f $h) := rfl

example {α : Sort _} {β : α → Sort _} (f g : (x : α) → β x) (h : f = g) (x : α) :
    congr_fun h x = congr($h x) := rfl

example {α β : Sort _} (f g : α → β) (hf : f = g) (x y : α) (hx : x = y) :
    congr hf hx = congr($hf $hx) := rfl

end congr_thms

example (f : Nat → Nat) (x y : Nat) (h : x = y) : f x = f y := by
  have h := congr(f $h) -- if `replace` instead of `have`, like `apply_fun f at h`
  guard_hyp h :ₛ f x = f y
  exact h

example (x y : Nat) (h : x = y) : 1 + x = 1 + y := congr(_ + $h)

example (x y : Nat) (h : x = y) : True := by
  have : 1 + x = _ := congr(_ + $h)
  guard_hyp this : 1 + x = 1 + y
  trivial

example : 0 + 1 = 1 := congr(_)

example : 0 + 1 = 1 := congr(_ + 1)

example [Decidable p] (x y : Nat) (h : x = y) : True := by
  have := congr(if p then 1 else $h)
  guard_hyp this :ₛ (if p then 1 else x) = (if p then 1 else y)
  trivial

example [Decidable p] (x y : Nat) (h : x = y) : True := by
  have := congr(if p then $h else 1)
  guard_hyp this :ₛ (if p then x else 1) = (if p then y else 1)
  trivial

example (x y z w : Nat) (h : x = y) (h' : z = w) : 1 + x * z^2 = 1 + y * w^2 := by
  refine congr(1 + $(?_) * $(?_)^2)
  · exact h
  · exact h'

example (x y z w : Nat) (h : x = y) (h' : z = w) : 1 + x * z^2 = 1 + y * w^2 := by
  refine congr(1 + $(?foo) * $(?bar)^2)
  case foo => exact h
  case bar => exact h'

example (p q : Prop) (h : p = q) : p ↔ q := congr($h)

example (p q : Prop) (h : p = q) : p ↔ q := by
  refine congr($(?_))
  guard_target = p ↔ q
  exact congr($h)

example (p p' q q' : Prop) (hp : p ↔ p') (hq : q ↔ q') : (p → q) ↔ (p' → q') :=
  congr($hp → $hq)

example (p q : Prop) (h : p = q) : Nonempty p = Nonempty q := congr(Nonempty $h)

example (p q : Prop) (h : p ↔ q) : Nonempty p = Nonempty q := congr(Nonempty $h)

example (p q : Prop) (h : p ↔ q) : Nonempty p ↔ Nonempty q := Iff.of_eq <| congr(Nonempty $h)

example (p q : Prop) (h : p ↔ q) : Nonempty p ↔ Nonempty q := congr(Nonempty $h)

example (a b c d e f : Nat) (hab : a = b) (hcd : c = d) (hef : e = f) : True := by
  have := congr(1 + $hab + $hcd * $hef)
  guard_hyp this : 1 + a + c * e = 1 + b + d * f
  trivial

example (f g : Nat → Nat) (h : ∀ n, f n = g n) :
    (fun n => 1 + f n) = (fun n => 1 + g n) :=
  congr(fun n => 1 + $(h n))

example (f g : Nat → Nat) (h : ∀ n, f n = g n) :
    (fun n => 1 + f n) = (fun n => 1 + g n) := by
  refine congr(fun n => 1 + $(?_))
  guard_target = f n = g n
  apply h

structure Foo where
  (x y : Nat)

example (s : Foo) (h : 1 = 2) : True := by
  have := congr(({s with x := $h} : Foo))
  guard_hyp this : ({ x := 1, y := s.y } : Foo) = { x := 2, y := s.y }
  trivial

example {s t : α → Prop} (h : s = t) :
    (∀ (_ : Subtype s), True) ↔ (∀ (_ : Subtype t), True) :=
  congr(∀ (_ : Subtype $h), True)

example (f g : Nat → Nat → Prop) (h : f = g) :
    (∀ x, ∃ y, f x y) ↔ (∀ x, ∃ y, g x y) :=
  congr(∀ x, ∃ y, $h x y)

example (f g : Nat → Nat → Prop) (h : f = g) :
    (∀ x, ∃ y, f x y) ↔ (∀ x, ∃ y, g x y) :=
  congr(∀ _, ∃ _, $h _ _)

example (f g : Nat → Nat → Prop) (h : f = g) :
    (∀ x, ∃ y, f x y) ↔ (∀ x, ∃ y, g x y) :=
  congr(∀ _, ∃ _, $(by rw [h]))

namespace Overapplied
/-!
Overapplied functions need to be handled too. This one is for `Subtype.val`, which has arity 3,
but in examples (3) and (4) it's used with arity 4.
-/

def T1 (A : Nat → Type) := ∀ n, A n
def T2 (A : Nat → Type) := { f : ∀ n, A n // f = f }

example {A : Nat → Type} (f g : ∀ n, A n) (h : f = g) (n : Nat) : f n = g n := by
  have := congr($h n) -- (1) worked, not overapplied
  exact this

example {A : Nat → Type} (f g : T1 A) (h : f = g) (n : Nat) : f n = g n := by
  have := congr($h n) -- (2) worked, not overapplied
  exact this

example {A : Nat → Type} (f g : T2 A) (h : f = g) (n : Nat) : f.1 n = g.1 n := by
  have := congr($h.1 n) -- (3) didn't work, is overapplied
  exact this

example {A : Nat → Type} (f g : T2 A) (h : f = g) (n : Nat) : f.1 n = g.1 n := by
  have hh := congr($h.1) -- works
  have := congr($hh n) -- (4) didn't work, is overapplied
  exact this

/-!
A couple more over-applied functions.
-/
axiom fn {α : Type} (x : α) (h : x = x) : α

example (f g : Nat → Nat) (h : f = g) (m n : Nat) (h' : m = n) :
    fn f rfl m = fn g rfl n :=
  congr(fn $h _ $h')

example (f g : Nat → Nat) (h : f = g) (m n : Nat) (h' : m = n) :
    fn (fn f rfl) rfl m = fn (fn g rfl) rfl n :=
  congr(fn (fn $h _) _ $h')

end Overapplied

namespace SubsingletonDependence
/-!
The congruence theorem generator had a bug that leaked fvars.
Reported at {url}`https://leanprover.zulipchat.com/#narrow/stream/113489-new-members/topic/what.20the.20heq.2C.20PosSemidef/near/434202080`
-/

def f {α : Type} [DecidableEq α] (n : α) (_ : n = n) : α := n

lemma test (n n' : Nat) (h : n = n') (hn : n = n) (hn' : n' = n') :
    f n hn = f n' hn' := by
  have := congr(f $h ‹_›) -- without expected type
  guard_hyp this :ₛ f n hn = f n' hn'
  exact congr(f $h _) -- with expected type

/-!
Regression test for {url}`https://github.com/leanprover-community/mathlib4/issues/25851`. Make sure hcongr doesn't force the final result to be an equality.
-/
example (a a' : Nat) (h : a = a') (n : Fin a) (n' : Fin a') (hn : HEq n n') :
    HEq (f n rfl) (f n' rfl) :=
  congr(f (α := Fin $h) $hn rfl)

end SubsingletonDependence

section DependentPi
/-! Tests for congruence in the binding domain of dependent pi types. -/

-- Issue #45265
example {α α' : Type} {β : (α : Type) → α → Type} (h : α = α') :
    ((a : α) → β α a) = ((a : α') → β α' a) :=
  congr((a : $h) → β $h a)

-- Without expected type
example {α α' : Type} {β : (α : Type) → α → Type} (h : α = α') : True := by
  have := congr((a : $h) → β $h a)
  guard_hyp this :ₛ ((a : α) → β α a) = ((a : α') → β α' a)
  trivial

-- Universe polymorphism: Sort u → Sort v
example {α α' : Sort u} {β : (α : Sort u) → α → Sort v} (h : α = α') :
    ((a : α) → β α a) = ((a' : α') → β α' a') :=
  congr((a : $h) → β $h a)

-- `Type u → Prop` with `Iff` and `Eq`
example {α α' : Type u} {P : (α : Type u) → α → Prop} (h : α = α') :
    (∀ a : α, P α a) ↔ (∀ a' : α', P α' a') :=
  congr(∀ a : $h, P $h a)

example {α α' : Type u} {P : (α : Type u) → α → Prop} (h : α = α') :
    (∀ a : α, P α a) = (∀ a' : α', P α' a') :=
  congr(∀ a : $h, P $h a)

-- `Prop` domain with `Iff` hole
example {p q : Prop} {β : (p : Prop) → p → Type u} (h : p ↔ q) :
    ((hp : p) → β p hp) = ((hq : q) → β q hq) :=
  congr((hp : $h) → β $h hp)

example {p q : Prop} {P : (p : Prop) → p → Prop} (h : p ↔ q) :
    (∀ hp : p, P p hp) ↔ (∀ hq : q, P q hq) :=
  congr(∀ hp : $h, P $h hp)

-- `Subtype` domain
example {s t : α → Prop} (h : s = t) (p : α → Prop) :
    (∀ (n : Subtype s), p n) ↔ (∀ (n : Subtype t), p n) :=
  congr(∀ (n : Subtype $h), p n)

-- Body depending on bound variable directly (`Fin`, `Eq`, `Fin.mk`)
example {n m : Nat} (h : n = m) :
    ((a : Fin n) → Fin a.val) = ((a' : Fin m) → Fin a'.val) :=
  congr((a : Fin $h) → Fin a.val)

example {α α' : Type} (h : α = α') :
    (∀ a : α, a = a) ↔ (∀ a' : α', a' = a') :=
  congr(∀ a : $h, a = a)

example {n m : Nat} (h : n = m) :
    (∀ (k : Nat) (hk : k < n), (⟨k, hk⟩ : Fin n).val = k) ↔
    (∀ (k : Nat) (hk : k < m), (⟨k, hk⟩ : Fin m).val = k) :=
  congr(∀ (k : Nat) (hk : k < $h), (⟨k, hk⟩ : Fin $h).val = k)

-- Nested dependent pi types
example {α α' : Type u} {β : (α : Type u) → α → Type v}
    {γ : (α : Type u) → (a : α) → β α a → Type w} (h : α = α') :
    ((a : α) → (b : β α a) → γ α a b) =
    ((a' : α') → (b' : β α' a') → γ α' a' b') :=
  congr((a : $h) → (b : β $h a) → γ $h a b)

example {α α' : Type} {β : (α : Type) → α → Type}
    {P : (α : Type) → (a : α) → β α a → Prop} (h : α = α') :
    (∀ (a : α) (b : β α a), P α a b) ↔ (∀ (a' : α') (b' : β α' a'), P α' a' b') :=
  congr(∀ (a : $h) (b : β $h a), P $h a b)

-- Dependent pi whose domain is itself a dependent pi
example {α α' : Type} {β : (α : Type) → α → Type}
    (P : (T : Type) → T → Prop) (h : α = α') :
    (∀ f : (a : α) → β α a, P _ f) ↔ (∀ f' : (a' : α') → β α' a', P _ f') :=
  congr(∀ f : ((a : $h) → β $h a), P _ f)

-- Bound variable is itself a `Type`
example {P Q : Type → Prop} (h : P = Q) (F : (α : Type) → α → Type) :
    ((α : {T : Type // P T}) → (a : α.val) → F α.val a) =
    ((α : {T : Type // Q T}) → (a : α.val) → F α.val a) :=
  congr((α : {T : Type // $h T}) → (a : α.val) → F α.val a)

-- Implicit, strict implicit, and instance implicit binders
example {α α' : Type} {β : (α : Type) → α → Type} (h : α = α') :
    ({a : α} → β α a) = ({a' : α'} → β α' a') :=
  congr({a : $h} → β $h a)

example {α α' : Type} {β : (α : Type) → α → Type} (h : α = α') :
    (⦃a : α⦄ → β α a) = (⦃a' : α'⦄ → β α' a') :=
  congr(⦃a : $h⦄ → β $h a)

example {α α' : Type} {β : (α : Type) → [Subsingleton α] → Type} (h : α = α') :
    ([Subsingleton α] → β α) = ([Subsingleton α'] → β α') :=
  congr([Subsingleton $h] → β $h)

example {p q : Prop} (h : p ↔ q) :
    (∀ [Decidable p], (if p then 1 else 2) = 1) ↔
    (∀ [Decidable q], (if q then 1 else 2) = 1) :=
  congr(∀ [Decidable $h], (if $h then 1 else 2) = 1)

-- `HEq` expected type
example {α α' : Type} {β : (α : Type) → α → Type} (h : α = α') :
    ((a : α) → β α a) ≍ ((a' : α') → β α' a') :=
  congr((a : $h) → β $h a)

-- Subsingleton-derived domain congruence
example (f : Unit → Nat) (u v : Unit) (P : ∀ n, Fin n → Prop) :
    (∀ x : Fin (f u), P (f u) x) ↔ (∀ x : Fin (f v), P (f v) x) :=
  congr(∀ x : Fin (f _), P (f _) x)

-- Inside an application
example {α α' : Type} {β : (α : Type) → α → Type} (h : α = α') :
    Nonempty ((a : α) → β α a) ↔ Nonempty ((a' : α') → β α' a') :=
  congr(Nonempty ((a : $h) → β $h a))

-- `let` expression inside body
example {α α' : Type} {β : (α : Type) → α → Type} (h : α = α') :
    ((a : α) → let x := a; β α x) = ((a' : α') → let x := a'; β α' x) :=
  congr((a : $h) → let x := a; β $h x)

/--
error: Could not generate congruence between
  α
and
  α'
-/
#guard_msgs in
example {α α' : Type} {β : (α : Type) → α → Type} :
    ((a : α) → β α a) = ((a' : α') → β α' a') :=
  congr((a : _) → β _ a)

end DependentPi

section limitations
/-! Tests to document current limitations. -/

/--
error: Cannot generate congruence because we need
  Subtype s
to be definitionally equal to
  Subtype t
-/
#guard_msgs in
example {s t : α → Prop} (h : s = t) :
    (fun (n : Subtype s) => true) ≍ (fun (n : Subtype t) => true) :=
  congr(fun (n : Subtype $h) => true)

end limitations

end Tests
