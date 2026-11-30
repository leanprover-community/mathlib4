/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public meta import Mathlib.Util.Qq
public import Mathlib.Data.Set.Card

/-!
# A simproc recognizing `Set.univ` and `Finset.univ` written out as literals

`recognizeUniv` rewrites a literal `{x₀, x₁, …, xₙ}` that lists every element of its (finite)
type to `Set.univ` or `Finset.univ`, e.g. `({0, 2, 1} : Set (Fin 3)) = Set.univ`.

## Implementation notes

Both cases go through the `Finset`, whose cardinality is decidable:

* a `Finset` literal `s` is `univ` when `#s = Nat.card α`;
* a `Set` literal `{x₀, …, xₙ}` is the coercion of the `Finset` literal `{x₀, …, xₙ}`, with one
  `Finset.coe_insert` per element (so without deciding anything), and a finite set is `univ`
  when its `ncard`, here `#s`, is `Nat.card α`.

`#s = n` is proved by `decide`, which deduplicates the elements, so this needs `DecidableEq α`
and elements on which it computes, such as numerals. `Nat.card α` is evaluated by the ambient
`simp` call (`Nat.card_eq_fintype_card` and `Fintype.card_fin` are `simp` lemmas, for
instance), so it must simplify to a numeral. A literal with fewer syntactic elements than that
is skipped before deciding anything, so that the tails `{xᵢ, …, xₙ}` of a literal, which `simp`
visits first, cost almost nothing.
-/

namespace Mathlib.Tactic.Simp.LiteralUniv

variable {α : Type*}

/-! The lemmas the proofs produced by `recognizeUniv` are built from. -/

public theorem finset_eq_univ [Fintype α] {s : Finset α} {n : ℕ} (hs : s.card = n)
    (hn : Nat.card α = n) : s = Finset.univ :=
  Finset.eq_univ_of_card s (hs.trans (hn.symm.trans Nat.card_eq_fintype_card))

public theorem set_eq_univ [Finite α] {s : Finset α} {t : Set α} {n : ℕ} (h : (s : Set α) = t)
    (hs : s.card = n) (hn : Nat.card α = n) : t = Set.univ := by
  subst h; rw [Set.eq_univ_iff_ncard, Set.ncard_coe_finset, hs, hn]

public theorem coe_insert_eq [DecidableEq α] (a : α) {s : Finset α} {t : Set α}
    (h : (s : Set α) = t) : ((insert a s : Finset α) : Set α) = insert a t := by
  rw [Finset.coe_insert, h]

public meta section

open Lean Meta Simp Qq

/-- The number of elements listed in a literal `{x₀, …, xₙ}` (of any type), counted with
multiplicity, or `none` if `e` is not a chain of `insert`s ending in `singleton` or `∅`. -/
partial def literalSize? (e : Expr) : Option ℕ :=
  if e.isAppOfArity ``Insert.insert 5 then (literalSize? e.appArg!).map (· + 1)
  else if e.isAppOfArity ``Singleton.singleton 4 then some 1
  else if e.isAppOfArity ``EmptyCollection.emptyCollection 2 then some 0
  else none

/-- The `Finset` literal listing the same elements as the `Set` literal `s`, with a proof that
its coercion is `s`. -/
partial def finsetOfSetLiteral? {u : Level} {α : Q(Type u)} (inst : Q(DecidableEq $α))
    (s : Q(Set $α)) : MetaM (Option ((t : Q(Finset $α)) × Q(($t : Set $α) = $s))) := do
  match s with
  | ~q(insert $x $s') =>
    let some ⟨t, h⟩ ← finsetOfSetLiteral? inst s' | return none
    return some ⟨q(insert $x $t), q(coe_insert_eq $x $h)⟩
  | ~q({$x}) => return some ⟨q({$x}), q(Finset.coe_singleton $x)⟩
  | ~q(∅) => return some ⟨q(∅), q(Finset.coe_empty)⟩
  | _ => return none

/-- `Nat.card α` as a numeral `n`, computed by the ambient `simp` call, with a proof. -/
def natCard? {u : Level} (α : Q(Type u)) :
    SimpM (Option ((n : Q(ℕ)) × ℕ × Q(Nat.card $α = $n))) := do
  let r ← Simp.simp q(Nat.card $α)
  let some k := r.expr.nat? | return none
  have n : Q(ℕ) := r.expr
  return some ⟨n, k, ← r.getProof⟩

/-- A proof of `p` by `decide`, if `decide p` evaluates to `true`. -/
def decide? (p : Q(Prop)) : MetaM (Option Q($p)) := do
  try
    let d ← mkDecide p
    let r ← withAtLeastTransparency .default <| whnf d
    if r.isConstOf ``true then return some (← mkDecideProof p) else return none
  catch _ => return none

end

end Mathlib.Tactic.Simp.LiteralUniv

public meta section

open Lean Meta Simp Qq

open Mathlib.Tactic.Simp.LiteralUniv in
/-- Rewrites a `Set` or `Finset` literal `{x₀, x₁, …, xₙ}` that lists every element of its type
to `Set.univ` or `Finset.univ`. The type must be finite with decidable equality, `simp` must be
able to evaluate `Nat.card α` to a numeral, and `decide` must be able to count the distinct
elements of the literal. -/
simproc_decl recognizeUniv (insert _ _) := .ofQ fun
  | .succ u, ~q(Set.{u} $α), ~q(($s : Set «$α»)) => do
    let some k := literalSize? s | return .continue
    let .some ~q($fin) ← trySynthInstanceQ q(Finite $α) | return .continue
    let .some ~q($inst) ← trySynthInstanceQ q(DecidableEq $α) | return .continue
    let some ⟨n, card, hn⟩ ← natCard? α | return .continue
    if k < card then return .continue
    let some ⟨t, ht⟩ ← finsetOfSetLiteral? inst s | return .continue
    let some hs ← decide? q(Finset.card $t = $n) | return .continue
    return .done { expr := q((Set.univ : Set $α)), proof? := q(set_eq_univ $ht $hs $hn) }
  | .succ u, ~q(Finset.{u} $α), ~q(($s : Finset «$α»)) => do
    let some k := literalSize? s | return .continue
    let .some ~q($fin) ← trySynthInstanceQ q(Fintype $α) | return .continue
    let some ⟨n, card, hn⟩ ← natCard? α | return .continue
    if k < card then return .continue
    let some hs ← decide? q(Finset.card $s = $n) | return .continue
    return .done { expr := q((Finset.univ : Finset $α)), proof? := q(finset_eq_univ $hs $hn) }
  | _, _, _ => return .continue

