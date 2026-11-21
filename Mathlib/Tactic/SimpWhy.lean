/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Simp

import Mathlib.Init

/-!
# `#simp_why` and `simp_why`: why doesn't my simp lemma fire?

`#simp_why foo => e` (command) and `simp_why foo => e` (tactic) check whether `simp` would rewrite
the term `e` with the lemma `foo`, in three stages:

1. **Discrimination tree lookup.** The lemma's keys are computed exactly as `simp [foo]` computes
   them, and looked up against `e` with core's `DiscrTree.getMatchWithExtra` under `simp`'s index
   configuration. If the lookup fails, the report names the first key of the lemma that does not
   match, the position of the corresponding subterm of `e`, and what that subterm reduces to at
   reducible transparency (which is what the index actually sees).
2. **Unification.** If the lookup succeeds, the lemma's left-hand side is unified with `e` at
   `simp`'s transparency; on failure, the report descends through matching heads to the smallest
   pair of subterms that do not unify.
3. **Side conditions.** If unification succeeds, instance arguments are synthesized and
   propositional hypotheses are given to the default discharger (with the default simp set), and
   the report says which ones fail; a successful rewrite reports its result.

The tactic form `simp_why foo` (no `=> e`) runs the check on every subterm of the goal whose head
symbol agrees with the head of the lemma's left-hand side.

The verdicts of stages 1 and 2 are computed by the same functions `simp` uses. The report checks
`e` in isolation, though: `simp` may still never visit `e` in context (for instance when `e` sits
in an implicit argument or instance that `simp`'s congruence lemmas do not rewrite), and stage 3
uses the default simp set as the discharger's simp set, not the one of a particular `simp` call.
-/

public meta section

namespace Mathlib.Tactic.SimpWhy

open Lean Meta Elab Term DiscrTree

/-! ### Mirrors of private `DiscrTree` helpers (used for locating mismatches only) -/

/-- Mirror of the private `Lean.Meta.DiscrTree.isNumeral`. -/
private partial def isNumeral (e : Expr) : Bool :=
  if e.isRawNatLit then true
  else
    let f := e.getAppFn
    if !f.isConst then false
    else
      let fName := f.constName!
      if fName == ``Nat.succ && e.getAppNumArgs == 1 then isNumeral e.appArg!
      else if fName == ``OfNat.ofNat && e.getAppNumArgs == 3 then isNumeral (e.getArg! 1)
      else if fName == ``Nat.zero && e.getAppNumArgs == 0 then true
      else false

/-- Mirror of the private `Lean.Meta.DiscrTree.toNatLit?`. -/
private partial def toNatLit? (e : Expr) : Option Literal :=
  if isNumeral e then (loop e).map .natVal else none
where
  loop (e : Expr) : Option Nat :=
    match e.getAppFn with
    | .lit (.natVal n) => some n
    | .const fName .. =>
      if fName == ``Nat.succ && e.getAppNumArgs == 1 then (loop e.appArg!).map (· + 1)
      else if fName == ``OfNat.ofNat && e.getAppNumArgs == 3 then loop (e.getArg! 1)
      else if fName == ``Nat.zero && e.getAppNumArgs == 0 then some 0
      else none
    | _ => none

/-- Mirror of the private `DiscrTree.getKeyArgs` in match mode (without the `isDefEqStuck`
handling): the key of `e` as the matcher sees it, the reduced term, and the children of `e` in the
order in which the matcher visits them. -/
def matchKeyArgs (e : Expr) (root : Bool) : MetaM (Key × Expr × Array Expr) := do
  let e ← reduceDT e root
  unless root do
    if let some v := toNatLit? e then return (.lit v, e, #[])
  match e.getAppFn with
  | .lit v => return (.lit v, e, #[])
  | .const c _ => return (.const c e.getAppNumArgs, e, e.getAppArgs)
  | .fvar f => return (.fvar f e.getAppNumArgs, e, e.getAppArgs)
  -- `getKeyArgs` returns `#[a] ++ e.getAppRevArgs`, which the matcher pops from the back.
  | .proj s i a => return (.proj s i e.getAppNumArgs, e, e.getAppArgs.push a)
  | .forallE _ d _ _ => return (.arrow, e, #[d])
  | _ => return (.other, e, #[])

/-! ### Key arithmetic -/

/-- The number of subterms still to be matched after the keys `keys[:i]` have been consumed. -/
def pending (keys : Array Key) (i : Nat) : Nat :=
  (keys.extract 0 i).foldl (fun n k => n + k.arity - 1) 1

/-- The index one past the end of the subpattern starting at `keys[i]`. -/
def subpatternEnd (keys : Array Key) (i : Nat) : Nat := Id.run do
  let mut need := 1
  for h : j in [i:keys.size] do
    need := need + keys[j].arity - 1
    if need == 0 then return j + 1
  return keys.size

/-- The position of the subpattern starting at `keys[i]`, as a list of child indices from the
root (children numbered in the matcher's visiting order). -/
def keyPosition (keys : Array Key) (i : Nat) : List Nat := Id.run do
  let mut todo : Array (List Nat) := #[[]]
  for j in [0:i] do
    let p := todo.back!
    todo := todo.pop
    let a := keys[j]!.arity
    for k' in [0:a] do
      todo := todo.push (p ++ [a - 1 - k'])
  return todo.back!

/-- Whether the first `i` keys of `keys` match `e`, the remaining subterms being wildcards.
Decided by core's `DiscrTree.getMatch`. -/
def prefixMatches (keys : Array Key) (i : Nat) (e : Expr) : MetaM Bool := do
  let pat := keys.extract 0 i ++ .replicate (pending keys i) .star
  let d : DiscrTree Unit := DiscrTree.empty.insertKeyValue pat ()
  return !(← d.getMatch e).isEmpty

/-- The largest `i` such that the first `i` keys of `keys` match `e`. -/
def longestPrefix (keys : Array Key) (e : Expr) : MetaM Nat := do
  let mut i := 0
  while i < keys.size do
    unless ← prefixMatches keys (i + 1) e do return i
    i := i + 1
  return i

/-! ### Rendering -/

/-- A description of a single key. -/
def keyDescr : Key → MessageData
  | .const c n => m!"`{.ofConstName c}` applied to {n} argument(s)"
  | .fvar f n => m!"local `{mkFVar f}` applied to {n} argument(s)"
  | .proj s i n => m!"projection `{s}.{i + 1}` applied to {n} argument(s)"
  | .lit (.natVal v) => m!"literal `{v}`"
  | .lit (.strVal v) => m!"literal {repr v}"
  | .star => "the wildcard `*`"
  | .other => "`◾` (a λ, sort, metavariable, or other non-indexable term)"
  | .arrow => "an arrow `∀`/`→`"

/-- Description of a step "child `k` of a term with key `key`" in a path. -/
def stepDescr (key : Key) (k : Nat) : MessageData :=
  match key with
  | .const c n => if k < n then m!"argument {k + 1} of `{.ofConstName c}`" else m!"?{k}"
  | .fvar f _ => m!"argument {k + 1} of `{mkFVar f}`"
  | .proj s i n =>
    if k < n then m!"argument {k + 1} of `{s}.{i + 1}`" else m!"the structure in `{s}.{i + 1}`"
  | .arrow => "the domain of `∀`"
  | _ => m!"child {k + 1}"

/-- Description of a path given root first, rendered innermost step first:
"argument 2 of `g`, inside argument 1 of `f`". -/
def pathDescr (steps : Array MessageData) : MessageData :=
  if steps.isEmpty then "the root"
  else MessageData.joinSep steps.reverse.toList ", inside "

/-- Pretty-prints `p` and `t`; if they look identical, also with `pp.explicit` and
`pp.universes`. -/
def ppPair (lp : MessageData) (p : Expr) (lt : MessageData) (t : Expr) : MetaM MessageData := do
  let p ← instantiateMVars p
  let t ← instantiateMVars t
  let base := m!"{lp}{indentExpr p}\n{lt}{indentExpr t}"
  if (← ppExpr p).pretty == (← ppExpr t).pretty then
    let explicit (x : Expr) : MetaM Format :=
      withOptions (fun o => (o.setBool `pp.explicit true).setBool `pp.universes true) (ppExpr x)
    return base ++ m!"\nThese print identically; with `pp.explicit` and `pp.universes`:\
      {indentD (← explicit p)}\nvs{indentD (← explicit t)}"
  return base

/-- Follows `pos` into `e` as the matcher would, returning the steps taken and the subterm
reached. -/
def navigate (e : Expr) (pos : List Nat) : MetaM (Array MessageData × Expr) := do
  let mut cur := e
  let mut steps := #[]
  let mut root := true
  for k in pos do
    let (key, _, args) ← matchKeyArgs cur root
    root := false
    let some c := args[k]? | throwError "simp_why: internal error, position out of range"
    steps := steps.push (stepDescr key k)
    cur := c
  return (steps, cur)

/-- The left-hand side, right-hand side, arguments and binder infos of a simp theorem, with
fresh metavariables, as `Simp.tryTheorem?` computes them. Run inside `withNewMCtxDepth`. -/
def openTheorem (thm : SimpTheorem) : MetaM (Expr × Expr × Array Expr × Array BinderInfo) := do
  let val ← thm.getValue
  let type ← inferType val
  let (xs, bis, type) ← forallMetaTelescopeReducing type
  let type ← whnf (← instantiateMVars type)
  return (type.appFn!.appArg!, type.appArg!, xs, bis)

/-- If `dsimp` (with the default simp set, minus `thm` itself) changes the left-hand side of
`thm`, a note saying so and whether the dsimp'd left-hand side would pass the discrimination tree
lookup against `e`; otherwise empty. A left-hand side that is not in `dsimp` normal form is a common
reason for a lemma not firing: `simp` normalizes subterms before it visits their parent, so the
target has usually lost the shape the lemma expects by the time the lemma is tried. -/
def dsimpHint (thm : SimpTheorem) (e : Expr) : Simp.SimpM MessageData := do
  let ctx ← Simp.getContext
  let ctx := ctx.setSimpTheorems (ctx.simpTheorems.eraseTheorem thm.origin)
  let simprocs ← if Simp.simprocs.get (← getOptions) then pure #[← Simp.getSimprocs] else pure #[]
  let r? ← withNewMCtxDepth do
    let type ← inferType (← thm.getValue)
    forallTelescopeReducing type fun xs body => do
      let body ← whnf body
      let some (_, lhs, _) := body.eq? | return none
      let (lhs', _) ← dsimp lhs ctx simprocs
      if lhs' == lhs then return none
      -- Re-open the binders as metavariables to compute the keys of the dsimp'd lhs.
      let (ms, _, _) ← forallMetaTelescopeReducing type (some xs.size)
      let lhsM := (lhs'.abstract xs).instantiateRev ms
      let noIndexAtArgs := !(thm.origin matches .decl ..)
      let keys ← withSimpGlobalConfig <| mkPath lhsM noIndexAtArgs
      let d : DiscrTree Unit := DiscrTree.empty.insertKeyValue keys ()
      let ok := !(← Simp.withSimpIndexConfig <| d.getMatchWithExtra e).isEmpty
      return some (← addMessageContext m!"{indentExpr lhs'}", ok)
  let some (lhs', ok) := r? | return m!""
  let simps := if thm.origin matches .decl .. then
    m!"\nIf the lemma is generated by `@[simps]`, the `dsimpLhs` option \
      (`@[simps +dsimpLhs]`) makes it generate the dsimp'd left-hand side instead." else m!""
  return m!"\nNote: the lemma's left-hand side is not in `dsimp` normal form; `dsimp` with the \
    default simp set rewrites it to{lhs'}\nWith that left-hand side, the discrimination tree \
    lookup {if ok then "would succeed" else "would still fail"}.{simps}"

/-! ### Stage 1: discrimination tree -/

/-- Explains why the discrimination tree lookup of `thm` against `e` fails. -/
def explainKeyMismatch (thm : SimpTheorem) (e : Expr) : Simp.SimpM MessageData := do
  let keys := thm.keys
  -- Find the longest matched prefix, over all numbers of dropped trailing arguments
  -- (mirroring `getMatchWithExtra`).
  let mut best := (0, 0)
  for extra in [0:e.getAppNumArgs + 1] do
    let i ← Simp.withSimpIndexConfig <| longestPrefix keys (e.stripArgsN extra)
    if i > best.1 then best := (i, extra)
  let (f, extra) := best
  let e' := e.stripArgsN extra
  let pos := keyPosition keys f
  let isRoot := pos.isEmpty
  let (steps, sub) ← Simp.withSimpIndexConfig <| withReducible <| navigate e' pos
  let (found, reduced, _) ← Simp.withSimpIndexConfig <| withReducible <| matchKeyArgs sub isRoot
  let expected := keys[f]!
  let expectedPat ← keysAsPattern (keys.extract f (subpatternEnd keys f))
  let lemmaSub ← if isRoot then pure m!"" else withNewMCtxDepth do
    let (lhs, _) ← openTheorem thm
    let (_, s) ← Simp.withSimpIndexConfig <| withReducible <| navigate lhs pos
    addMessageContext m!"\n(lemma subterm:{indentExpr (← instantiateMVars s)})"
  let mut msg := m!"{crossEmoji} discrimination tree lookup fails.\n\
    The first {f} of {keys.size} key(s) match\
    {if extra > 0 then m!" (after dropping {extra} trailing argument(s) of the target)" else ""}; \
    the first mismatch is at {pathDescr steps}.\n\
    The lemma expects {keyDescr expected}, i.e. the pattern{indentD expectedPat}{lemmaSub}\n\
    but the target has {keyDescr found}:{indentExpr sub}"
  if reduced != sub then
    msg := msg ++ m!"\nwhich the index sees after reducible unfolding as{indentExpr reduced}"
  match expected, found with
  | .const c n, .const c' n' =>
    if c == c' && n != n' then
      msg := msg ++ m!"\nNote: same head, different number of arguments ({n} in the lemma, \
        {n'} in the target)."
  | .proj s i n, .proj s' i' n' =>
    if s == s' && i == i' && n != n' then
      msg := msg ++ m!"\nNote: same projection, different number of arguments ({n} in the lemma, \
        {n'} in the target)."
  | _, _ => pure ()
  return msg ++ (← dsimpHint thm e)

/-! ### Stages 2 and 3: unification and side conditions -/

/-- If `p` and `t` do not unify, descend through matching heads to a smallest non-unifying pair.
Returns the path (innermost step last), the pair, and whether the failure is at a pair whose
arguments all unify (e.g. a universe mismatch). -/
partial def unifyDiff (p t : Expr) (path : Array MessageData := #[]) :
    MetaM (Option (Array MessageData × Expr × Expr)) := do
  if ← isDefEq p t then return none
  let p ← instantiateMVars p
  let sameHead := match p.getAppFn, t.getAppFn with
    | .const a _, .const b _ => a == b
    | .fvar a, .fvar b => a == b
    | _, _ => false
  -- Do not descend into numerals.
  if (toNatLit? p).isSome && (toNatLit? t).isSome then return some (path, p, t)
  if sameHead && p.getAppNumArgs == t.getAppNumArgs then
    let pas := p.getAppArgs
    let tas := t.getAppArgs
    for h : i in [0:pas.size] do
      unless ← isDefEq pas[i] tas[i]! do
        let step := match p.getAppFn with
          | .const c _ => m!"argument {i + 1} of `{.ofConstName c}`"
          | f => m!"argument {i + 1} of `{f}`"
        return (← unifyDiff pas[i] tas[i]! (path.push step)).getD (path.push step, pas[i], tas[i]!)
    return some (path, p, t)
  -- Heads differ: try unfolding reducible definitions on both sides.
  let p' ← whnfR p
  let t' ← whnfR t
  if p' != p || t' != t then
    if let some r ← unifyDiff p' t' (path.push "(after `whnfR`)") then return r
  return some (path, p, t)

/-- Explains whether `simp` rewrites `e` with `thm`, given that the discrimination tree lookup
succeeded with `extra` dropped trailing arguments. -/
def explainRewrite (thm : SimpTheorem) (e : Expr) (extra : Nat) : Simp.SimpM MessageData := do
  if let some r ← Simp.tryTheoremWithExtraArgs? e thm extra then
    return m!"{checkEmoji} simp rewrites the target to{indentExpr r.expr}"
  withNewMCtxDepth do
    let (lhs, rhs, xs, bis) ← openTheorem thm
    let e' := e.stripArgsN extra
    if let some (path, p, t) ← Simp.withSimpMetaConfig <| unifyDiff lhs e' then
      return m!"{crossEmoji} unification of the lemma's left-hand side with the target fails \
        (at simp's transparency), at {pathDescr path}:\n\
        {← ppPair "lemma has (metavariables instantiated by unification so far)" p
          "target has" t}\n\
        Use `set_option trace.Meta.isDefEq true` to see the full unification trace." ++
        (← dsimpHint thm e)
    -- Unification succeeded; replay `Simp.synthesizeArgs`.
    let skipAssigned := tactic.skipAssignedInstances.get (← getOptions)
    let mut failures : Array MessageData := #[]
    for x in xs, bi in bis do
      let type ← instantiateMVars (← inferType x)
      if !skipAssigned && bi.isInstImplicit then
        match ← trySynthInstance type with
        | .some val =>
          unless ← withReducibleAndInstances <| isDefEq x val do
            failures := failures.push m!"instance{indentExpr type}\nis synthesized as\
              {indentExpr val}\nwhich is not reducibly defeq to the one found by unification\
              {indentExpr (← instantiateMVars x)}"
        | _ => failures := failures.push m!"failed to synthesize instance{indentExpr type}"
      if (← instantiateMVars x).isMVar then
        if (← isClass? type).isSome then
          if let .some val ← trySynthInstance type then
            if ← withReducibleAndInstances <| isDefEq x val then continue
        if ← isProp type then
          match ← (← Simp.getMethods).discharge? type with
          | some pf => x.mvarId!.assign pf
          | none => failures := failures.push m!"the discharger fails to prove{indentExpr type}"
        else
          failures := failures.push m!"argument of type{indentExpr type}\n\
            is not determined by unification"
    unless failures.isEmpty do
      return m!"{crossEmoji} unification succeeds, but:\n" ++
        MessageData.joinSep (failures.toList.map (m!"• {·}")) "\n"
    let rhs ← instantiateMVars rhs
    if (← instantiateMVars e') == rhs then
      return m!"{crossEmoji} unification succeeds, but the rewrite is a no-op (the result is \
        syntactically the target), so simp skips it."
    if thm.perm then
      return m!"{crossEmoji} unification succeeds, but this is a permutation lemma and the result\
        {indentExpr rhs}\nis not smaller than the target in simp's AC ordering."
    return m!"{crossEmoji} unification succeeds and side conditions hold, but `tryTheorem?` still \
      fails (perhaps unassigned metavariables in the proof or result); \
      try `set_option trace.Meta.Tactic.simp true`."

/-! ### Entry points -/

/-- The full report for one simp theorem against one target. -/
def explain (thm : SimpTheorem) (e : Expr) : Simp.SimpM MessageData := do
  let header := m!"{← ppSimpTheorem thm}, keys:{indentD (← keysAsPattern thm.keys)}"
  let mut msg := header
  if e.hasMVar then
    msg := msg ++ m!"\nWarning: the target has metavariables; \
      these match only the wildcard `*`."
  let d : SimpTheoremTree := DiscrTree.empty.insertKeyValue thm.keys thm
  let cands ← Simp.withSimpIndexConfig <| d.getMatchWithExtra e
  match cands[0]? with
  | none => return msg ++ "\n" ++ (← explainKeyMismatch thm e)
  | some (_, extra) =>
    let extraMsg := if extra > 0 then
      m!" (with {extra} trailing argument(s) of the target left over)" else ""
    return msg ++ m!"\n{checkEmoji} discrimination tree lookup succeeds{extraMsg}.\n" ++
      (← explainRewrite thm e extra)

/-- Runs `k` in `SimpM` with the default configuration, default simp set, and default
methods (simprocs and discharger). -/
def runSimpM {α : Type} (k : Simp.SimpM α) : MetaM α := do
  let ctx ← Simp.mkContext {} #[← getSimpTheorems]
  let methods ← Simp.mkDefaultMethods
  return (← k.run ctx {} methods).1

/-- The report for several simp theorems (one lemma can give several, e.g. a conjunction)
against one target. -/
def explainAll (thms : Array SimpTheorem) (e : Expr) : MetaM MessageData := do
  let target := m!"target:{indentExpr e}"
  let ms ← runSimpM <| thms.mapM (explain · e)
  return MessageData.joinSep (target :: ms.toList) "\n\n"

/-- Elaborates a simp lemma argument as `simp [stx]` (or `simp [← stx]`) would. -/
def elabSimpLemma (stx : Term) (inv : Bool) : TermElabM (Array SimpTheorem) := do
  if let `($id:ident) := stx then
    if (← Term.isLocalIdent? stx).isNone then
      if let .ok declName ← _root_.observing (realizeGlobalConstNoOverloadWithInfo id) then
        unless ← isProp (← getConstInfo declName).type do
          throwError "`{.ofConstName declName}` is not a proposition; to check how simp unfolds a \
            definition, pass one of its equation lemmas (e.g. `{declName}.eq_1`)"
        return ← mkSimpTheoremFromConst declName (inv := inv)
  let e ← Term.withoutModifyingElabMetaStateWithInfo <| withRef stx do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    return (← instantiateMVars e).eta
  if e.isFVar then
    return ← mkSimpTheoremFromExpr (.fvar e.fvarId!) #[] e (inv := inv)
  let (lps, proof) ← if e.hasMVar then
    let r ← abstractMVars e
    pure (r.paramNames, r.expr)
  else pure (#[], e)
  mkSimpTheoremFromExpr (.stx (← mkFreshUserName `simp_why) stx) lps proof (inv := inv)

/-- Elaborates the target term. -/
def elabTarget (stx : Term) : TermElabM Expr := do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Whether two root keys have the same head symbol (ignoring the number of arguments). -/
def sameHead : Key → Key → Bool
  | .const a _, .const b _ => a == b
  | .fvar a _, .fvar b _ => a == b
  | .proj s i _, .proj s' i' _ => s == s' && i == i'
  | .lit a, .lit b => a == b
  | .arrow, .arrow => true
  | _, _ => false

/-- Runs `explain` on every subterm of `e` whose head agrees with the head of `thm`'s keys,
entering binders. -/
partial def scan (thm : SimpTheorem) (e : Expr) (out : IO.Ref (Array MessageData))
    (seen : IO.Ref (Std.HashSet Expr)) : Simp.SimpM Unit := do
  let some root := thm.keys[0]? | return
  let check (e : Expr) : Simp.SimpM Unit := do
    if (← seen.get).contains e then return
    seen.modify (·.insert e)
    let (k, _) ← Simp.withSimpIndexConfig <| withReducible <| getMatchKeyRootFor e
    if sameHead root k then
      let d : SimpTheoremTree := DiscrTree.empty.insertKeyValue thm.keys thm
      let cands ← Simp.withSimpIndexConfig <| d.getMatchWithExtra e
      let body ← match cands[0]? with
        | none => explainKeyMismatch thm e
        | some (_, extra) => do
          let extraMsg := if extra > 0 then
            m!" (with {extra} trailing argument(s) left over)" else ""
          pure <| m!"{checkEmoji} discrimination tree lookup succeeds{extraMsg}.\n" ++
            (← explainRewrite thm e extra)
      out.modify (·.push <| ← addMessageContext m!"subterm{indentExpr e}\n{body}")
  let rec go (e : Expr) : Simp.SimpM Unit := do
    match e with
    | .app .. =>
      check e
      e.withApp fun f args => do
        unless f.isConst || f.isFVar do go f
        args.forM go
    | .lam n d b bi | .forallE n d b bi =>
      go d
      withLocalDecl n bi d fun x => go (b.instantiate1 x)
    | .letE n t v b _ =>
      go t; go v
      withLetDecl n t v fun x => go (b.instantiate1 x)
    | .mdata _ b => go b
    | .proj _ _ b => check e; go b
    | _ => check e
  go e

/-- `scan` for every theorem, assembled into one report. -/
def scanAll (thms : Array SimpTheorem) (goal : Expr) : MetaM MessageData := runSimpM do
  let mut msgs := #[]
  for thm in thms do
    let header := m!"{← ppSimpTheorem thm}, keys:{indentD (← keysAsPattern thm.keys)}"
    match thm.keys[0]? with
    | some .star | some .other | none =>
      msgs := msgs.push <| header ++ m!"\nThe lemma's head key is not a symbol; checking it \
        against the whole goal.\n" ++ (← explain thm goal)
    | some _ =>
      let out ← IO.mkRef #[]
      scan thm goal out (← IO.mkRef {})
      let found ← out.get
      if found.isEmpty then
        msgs := msgs.push <| header ++ m!"\nNo subterm of the goal has the lemma's head symbol \
          (after reducible unfolding). Use `simp_why {thm.origin.key} => e` to check a \
          specific term."
      else
        msgs := msgs.push <| MessageData.joinSep (header :: found.toList) "\n\n"
  return MessageData.joinSep msgs.toList "\n\n"

/-! ### Syntax -/

/--
`#simp_why foo => e` reports whether `simp [foo]` would rewrite the term `e`, and if not, why:
whether the discrimination tree lookup fails (and at which subterm), whether unification fails
(and at which subterm), or which side conditions fail. `#simp_why ← foo => e` checks `simp [← foo]`.

`foo` can be any simp lemma argument: a declaration name or a proof term. `e` is elaborated in the
current context, including `variable`s.

See also `#discr_tree_simp_key foo` to only print the lemma's keys, and the tactic `simp_why`.
-/
syntax (name := simpWhyCmd) "#simp_why " ("← ")? term " => " term : command

/--
`simp_why foo => e` reports whether `simp [foo]` would rewrite the term `e` (elaborated in the
local context of the main goal), and if not, why; see `#simp_why`.

`simp_why foo` runs the same check on every subterm of the goal whose head symbol agrees with
the head of `foo`'s left-hand side. `foo` can also be a hypothesis. `simp_why ← foo` checks
`simp [← foo]`. The goal is left unchanged.
-/
syntax (name := simpWhyTac) "simp_why " ("← ")? term (" => " term)? : tactic

@[command_elab simpWhyCmd, inherit_doc simpWhyCmd]
def elabSimpWhyCmd : Command.CommandElab := fun stx =>
  Command.runTermElabM fun _ => do
    let inv := !stx[1].isNone
    let thms ← elabSimpLemma ⟨stx[2]⟩ inv
    let e ← elabTarget ⟨stx[4]⟩
    logInfo (← explainAll thms e)

@[tactic simpWhyTac, inherit_doc simpWhyTac]
def evalSimpWhyTac : Tactic.Tactic := fun stx =>
  Tactic.withMainContext do
    let inv := !stx[1].isNone
    let thms ← elabSimpLemma ⟨stx[2]⟩ inv
    if stx[3].isNone then
      logInfo (← scanAll thms (← instantiateMVars (← Tactic.getMainTarget)))
    else
      logInfo (← explainAll thms (← elabTarget ⟨stx[3][1]⟩))

end Mathlib.Tactic.SimpWhy

end

allow_unused_tactic Mathlib.Tactic.SimpWhy.simpWhyTac
