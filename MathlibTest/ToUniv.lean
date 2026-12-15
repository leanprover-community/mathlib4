module

import Mathlib.Tactic.ToUniv
public import Mathlib.Data.Set.Operations
import Mathlib.Tactic.ToAdditive

open Set

set_option linter.unusedVariables false

variable {X Y : Type*}

/-! Toy versions of `CompactSpace`, `IsCompact`, `ContinuousOn`, `Continuous`. -/

class MySpace (X : Type*) : Prop where
  out : True

def MyCompact (s : Set X) : Prop := True
def MyContOn (f : X → Y) (s : Set X) : Prop := True
def MyCont (f : X → Y) : Prop := True

@[univ_simps] theorem myCompact_univ_iff : MyCompact (univ : Set X) ↔ MySpace X :=
  ⟨fun _ => ⟨trivial⟩, fun _ => trivial⟩
@[univ_simps] theorem myContOn_univ {f : X → Y} : MyContOn f univ ↔ MyCont f := .rfl
@[univ_simps] theorem mem_univ' (x : X) : x ∈ (univ : Set X) ↔ True := iff_of_true trivial trivial
@[univ_simps] theorem image_univ' (f : X → Y) : f '' univ = range f := by
  ext; simp [mem_image, mem_range]


/-! Basic usage: `hs` becomes an instance, `hf` is simplified. -/

/--
info: myCompact_range.{u_1, u_2} {X : Type u_1} [MySpace X] {Y : Type u_2} {f : X → Y} (hf : MyCont f) :
  MyCompact (range f)
-/
#guard_msgs (whitespace := lax) in
@[to_univ? _root_.myCompact_range]
theorem MyCompact.image_of_contOn {f : X → Y} {s : Set X} (hs : MyCompact s)
    (hf : MyContOn f s) : MyCompact (f '' s) := trivial

/-! The new name is relative to the namespace of the original declaration. -/

@[to_univ range]
theorem MyCompact.image {f : X → Y} {s : Set X} (hs : MyCompact s) : MyCompact (f '' s) := trivial

/-- info: MyCompact.range.{u_1, u_2} {X : Type u_1} [MySpace X] {Y : Type u_2} {f : X → Y} :
  MyCompact (range f) -/
#guard_msgs (whitespace := lax) in #check MyCompact.range

/-! Hypotheses that become `True` are dropped. -/

@[to_univ foo_univ (drop := hx)]
theorem foo {f : X → Y} {s : Set X} (hx : ∀ x ∈ s, f x = f x) (hf : MyContOn f s) :
    MyCompact (f '' s) := trivial

/-- info: foo_univ.{u_1, u_2} {X : Type u_1} {Y : Type u_2} {f : X → Y} (hf : MyCont f) :
  MyCompact (range f) -/
#guard_msgs (whitespace := lax) in #check foo_univ

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  foo_univ' ̲(̲d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲
-/
#guard_msgs in
attribute [to_univ foo_univ'] foo

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists [hx, hf]

Hint: Update the list of dropped hypotheses:
   ̲(drop := h̵x̵ ̵h̵f̵)̵h̲x̲)̲
-/
#guard_msgs in
attribute [to_univ foo_univ'' (drop := hx hf)] foo

/-! Several `Set` arguments. -/

theorem two {s t : Set X} (hs : MyCompact s) (ht : MyCompact t) : MyCompact (s ∩ t) := trivial

/--
error: `to_univ`: the declaration has several arguments of type `Set _`: [s, t]; use `(sets := ...)` to choose some of them
-/
#guard_msgs in
attribute [to_univ two_univ] two

attribute [to_univ two_univ_right (sets := t)] two

/-- info: two_univ_right.{u_1} {X : Type u_1} [MySpace X] {s : Set X} (hs : MyCompact s) :
  MyCompact (s ∩ univ) -/
#guard_msgs (whitespace := lax) in #check two_univ_right

/-! The second hypothesis becomes an instance that is already available, so it is dropped. -/

attribute [to_univ two_univ_univ (sets := s t) (drop := ht)] two

/-- info: two_univ_univ.{u_1} {X : Type u_1} [MySpace X] : MyCompact (univ ∩ univ) -/
#guard_msgs (whitespace := lax) in #check two_univ_univ

/--
error: `to_univ`: u is not an argument of type `Set _`; available arguments: [s, t]
-/
#guard_msgs in
attribute [to_univ two_univ_u (sets := u)] two

/-! Instance arguments are moved after existing instance arguments. -/

class MyTop (X : Type*) where
  out : True

@[to_univ inst_univ]
theorem inst [MyTop X] {s : Set X} (x : X) (hs : MyCompact s) (hf : MyContOn (id : X → X) s) :
    Nonempty X := ⟨x⟩

/-- info: inst_univ.{u_1} {X : Type u_1} [MyTop X] [MySpace X] (x : X) (hf : MyCont id) :
  Nonempty X -/
#guard_msgs (whitespace := lax) in #check inst_univ

/-! Errors. -/

/-- error: `to_univ`: the declaration has no arguments of type `Set _` -/
#guard_msgs in
@[to_univ no_set_univ]
theorem no_set (x : X) : x = x := rfl

/-- error: `to_univ` can only be used on theorems (proofs of propositions) -/
#guard_msgs in
@[to_univ some_def_univ]
def someDef (s : Set X) : Set X := s

/-! Privacy: the new declaration is private iff the original one is. -/

@[to_univ priv_univ]
private theorem priv {s : Set X} (hs : MyCompact s) : MyCompact s := hs

@[to_univ pub_univ]
public theorem pub {X : Type*} {s : Set X} (hs : s.Nonempty) : s.Nonempty := hs

/-- info: priv_univ.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check priv_univ

open Lean in
run_meta do
  let n ← realizeGlobalConstNoOverload (mkIdent `priv_univ)
  guard <| isPrivateName n
  guard <| !isPrivateName (← realizeGlobalConstNoOverload (mkIdent `pub_univ))

/-! `(attr := ...)` applies attributes to both the original and the new declaration. -/

theorem mul_comm_of_mem [Mul X] {s : Set X} (hc : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : x * y = y * x :=
  hc x hx y hy

attribute [to_univ mul_comm_of_forall (drop := hx hy) (attr := to_additive)] mul_comm_of_mem

/--
info: mul_comm_of_forall.{u_1} {X : Type u_1} [Mul X] (hc : ∀ (a b : X), a * b = b * a) {x y : X} : x * y = y * x
-/
#guard_msgs (whitespace := lax) in #check mul_comm_of_forall

/--
info: add_comm_of_forall.{u_1} {X : Type u_1} [Add X] (hc : ∀ (a b : X), a + b = b + a) {x y : X} : x + y = y + x
-/
#guard_msgs (whitespace := lax) in #check add_comm_of_forall

/--
info: add_comm_of_mem.{u_1} {X : Type u_1} [Add X] {s : Set X} (hc : ∀ (a : X), a ∈ s → ∀ (b : X), b ∈ s → a + b = b + a)
  {x y : X} (hx : x ∈ s) (hy : y ∈ s) : x + y = y + x
-/
#guard_msgs (whitespace := lax) in #check add_comm_of_mem

@[to_univ mul_idem (drop := hx) (attr := simp)]
theorem mul_idem_of_mem [Mul X] {s : Set X} (h : ∀ x ∈ s, x * x = x) {x : X} (hx : x ∈ s) :
    x * x = x := h x hx

-- Both lemmas are `simp` lemmas.
open Lean Meta in
run_meta do
  let simpThms ← getSimpTheorems
  for n in [``mul_idem_of_mem, ``mul_idem] do
    let n ← realizeGlobalConstNoOverload (mkIdent n)
    unless simpThms.lemmaNames.contains (.decl n) do throwError "{n} is not a simp lemma"

/-! `to_univ?` also prints the statement together with other messages; `to_univ ?` works too. -/

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  verbose_univ ̲(̲d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲
---
info: verbose_univ.{u_1} {X : Type u_1} (x : X) : MySpace X
-/
#guard_msgs in
@[to_univ ? verbose_univ]
theorem verbose {s : Set X} (x : X) (hx : x ∈ s) : MyCompact s := trivial
