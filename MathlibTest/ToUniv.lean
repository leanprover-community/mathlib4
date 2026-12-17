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

/-! Default names: `NS.thm` becomes `NS'.thm` if `NS ↦ NS'` is registered. -/

to_univ_ns IsCompact => CompactSpace
to_univ_ns ContinuousOn => Continuous
to_univ_ns ContinuousWithinAt => ContinuousAt

@[to_univ]
theorem IsCompact.toUnivTest {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: CompactSpace.toUnivTest.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check CompactSpace.toUnivTest

@[to_univ (drop := hx)]
theorem ContinuousOn.toUnivTest {f : X → Y} {s : Set X} (hx : ∀ x ∈ s, f x = f x)
    (hf : MyContOn f s) : MyCont f := hf

/-- info: Continuous.toUnivTest.{u_1, u_2} {X : Type u_1} {Y : Type u_2} {f : X → Y} (hf : MyCont f) :
  MyCont f -/
#guard_msgs (whitespace := lax) in #check Continuous.toUnivTest

/--
error: `to_univ`: the namespace `MyCompact` has no default replacement in `@[to_univ_ns]`; provide a name: `@[to_univ newName]` or a namespace: `@[to_univ (ns := Foo)]`
-/
#guard_msgs in
@[to_univ]
theorem MyCompact.noDefault {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/--
error: `to_univ`: the root namespace has no default replacement in `@[to_univ_ns]`; provide a name: `@[to_univ newName]` or a namespace: `@[to_univ (ns := Foo)]`
-/
#guard_msgs in
@[to_univ]
theorem rootNoDefault {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  to_univ (d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲ ̲(̲attr := simp)
-/
#guard_msgs in
@[to_univ (attr := simp)]
theorem ContinuousWithinAt.toUnivTest {s : Set X} (x : X) (hx : x ∈ s) : MyCompact s := trivial

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  to_univ? ̲(̲d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲
---
info: ContinuousAt.toUnivTest'.{u_1} {X : Type u_1} (x : X) : MySpace X
-/
#guard_msgs in
@[to_univ?]
theorem ContinuousWithinAt.toUnivTest' {s : Set X} (x : X) (hx : x ∈ s) : MyCompact s := trivial

/-! An explicit name is resolved relative to the mapped namespace, unless it starts with `_root_`. -/

@[to_univ renamedTest]
theorem IsCompact.toUnivTest₂ {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: CompactSpace.renamedTest.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check CompactSpace.renamedTest

@[to_univ _root_.IsCompact.rootTest]
theorem IsCompact.toUnivTest₃ {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: IsCompact.rootTest.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check IsCompact.rootTest

/-! Docstrings. -/

@[to_univ docTest_univ /-- A custom docstring. -/]
theorem docTest {s : Set X} (hs : MyCompact s) : MyCompact s := hs

@[to_univ (attr := simp) /-- Another docstring. -/]
theorem IsCompact.docTest {s : Set X} (hs : MyCompact s) : MyCompact s := hs

@[to_univ noDocTest_univ]
theorem noDocTest {s : Set X} (hs : MyCompact s) : MyCompact s := hs

open Lean in
meta def docOf (n : Name) : MetaM (Option String) := do
  findDocString? (← getEnv) (← realizeGlobalConstNoOverload (mkIdent n))

/-- info: [some "A custom docstring.", some "Another docstring.",
 some "Specialization of `noDocTest` to `Set.univ`, generated by the `@[to_univ]` attribute."] -/
#guard_msgs (whitespace := lax) in
run_meta do
  Lean.logInfo m!"{repr (← [`docTest_univ, `CompactSpace.docTest, `noDocTest_univ].mapM docOf)}"

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  docDrop_univ ̲(̲d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲
-/
#guard_msgs in
@[to_univ docDrop_univ /-- Doc. -/]
theorem docDrop {s : Set X} (x : X) (hx : x ∈ s) : MyCompact s := trivial

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  to_univ (̲d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲ ̲/-- Doc. -/
-/
#guard_msgs in
@[to_univ /-- Doc. -/]
theorem ContinuousOn.docDrop {s : Set X} (x : X) (hx : x ∈ s) : MyCompact s := trivial

/-! `(explicit := ...)` makes arguments of the new lemma explicit. -/

/--
info: explicit_univ.{u_1} {X : Type u_1} [MySpace X] (p : X → Prop) {x : X} (hp : p x) : ∃ x, p x
-/
#guard_msgs (whitespace := lax) in
@[to_univ? explicit_univ (drop := hx) (explicit := p)]
theorem explicitTest {s : Set X} (hs : MyCompact s) {p : X → Prop} {x : X} (hx : x ∈ s)
    (hp : p x) : ∃ x ∈ s, p x := ⟨x, hx, hp⟩

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  explicit_univ' ̲(̲d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲
---
info: explicit_univ'.{u_1} {X : Type u_1} [MySpace X] (p : X → Prop) (x : X) (hp : p x) : ∃ x, p x
-/
#guard_msgs (whitespace := lax) in
attribute [to_univ? explicit_univ' (explicit := p x)] explicitTest

/--
error: `to_univ`: hx is not an argument of the generated lemma
  ∀ {X : Type u_1} [MySpace X] {p : X → Prop} {x : X}, p x → ∃ x, p x
-/
#guard_msgs in
attribute [to_univ explicit_univ'' (drop := hx) (explicit := hx)] explicitTest

/-! `(ns := ...)` overrides the namespace of the new lemma. -/

@[to_univ (ns := _root_) nsTest_of_mySpace]
theorem IsCompact.nsTest {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: nsTest_of_mySpace.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check nsTest_of_mySpace

@[to_univ (ns := MySpace)]
theorem MyCompact.nsTest {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: MySpace.nsTest.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check MySpace.nsTest

@[to_univ (ns := _root_)]
theorem IsCompact.nsTest₂ {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: nsTest₂.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check nsTest₂

-- An explicit `_root_` in the name still wins.
@[to_univ (ns := MySpace) _root_.IsCompact.nsTest₃']
theorem IsCompact.nsTest₃ {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: IsCompact.nsTest₃'.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check IsCompact.nsTest₃'

/--
warning: `to_univ` dropped the hypotheses [hx], but `(drop := ...)` lists []

Hint: Update the list of dropped hypotheses:
  to_univ (ns := MySpace) ̲(̲d̲r̲o̲p̲ ̲:̲=̲ ̲h̲x̲)̲
-/
#guard_msgs in
@[to_univ (ns := MySpace)]
theorem MyCompact.nsDrop {s : Set X} (x : X) (hx : x ∈ s) : MyCompact s := trivial

/-! Registering default namespaces. -/

-- Registering the same entry again is fine.
to_univ_ns IsCompact => CompactSpace

/-- error: `to_univ_ns`: the namespace `IsCompact` is already mapped to `CompactSpace` -/
#guard_msgs in
to_univ_ns IsCompact => MySpace

def MyLind (s : Set X) : Prop := True
class MyLindSpace (X : Type*) : Prop where
  out : True

@[univ_simps, to_univ_ns]
theorem myLind_univ_iff : MyLind (univ : Set X) ↔ MyLindSpace X :=
  ⟨fun _ => ⟨trivial⟩, fun _ => trivial⟩

@[to_univ]
theorem MyLind.nsAttrTest {s : Set X} (hs : MyLind s) : MyLind s := hs

/-- info: MyLindSpace.nsAttrTest.{u_1} {X : Type u_1} [MyLindSpace X] : MyLindSpace X -/
#guard_msgs in #check MyLindSpace.nsAttrTest

-- `=` lemmas work too.
def MyNhdsWithin (x : X) (s : Set X) : Set X := s
def MyNhds (x : X) : Set X := univ

@[to_univ_ns]
theorem myNhdsWithin_univ (x : X) : MyNhdsWithin x univ = MyNhds x := rfl

/-- info: some `MyNhds -/
#guard_msgs in
open Lean Mathlib.Tactic.ToUniv in
run_meta logInfo m!"{repr (namespaceMap? (← getEnv) `MyNhdsWithin)}"

-- Mapping to the root namespace.
to_univ_ns MyRootTest => _root_

@[to_univ]
theorem MyRootTest.rootNsTest {s : Set X} (hs : MyCompact s) : MyCompact s := hs

/-- info: rootNsTest.{u_1} {X : Type u_1} [MySpace X] : MySpace X -/
#guard_msgs in #check rootNsTest

/--
error: `to_univ_ns`: the conclusion of `noIff` is not an `↔` or an `=`:
  MyCompact univ
-/
#guard_msgs in
@[to_univ_ns]
theorem noIff : MyCompact (univ : Set X) := trivial

/--
error: `to_univ_ns`: the left-hand side does not mention `Set.univ`:
  MyCompact s
-/
#guard_msgs in
@[to_univ_ns]
theorem noUniv {s : Set X} : MyCompact s ↔ MyCompact s := .rfl

/--
error: `to_univ_ns`: the right-hand side is not an application of a constant:
  p
-/
#guard_msgs in
@[to_univ_ns]
theorem noConst {p : Prop} (h : p) : MyCompact (univ : Set X) ↔ p := iff_of_true trivial h
