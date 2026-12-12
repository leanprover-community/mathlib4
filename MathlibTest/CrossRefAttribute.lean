module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Util.ParseCommand

@[expose] public section

/-- info: No tags found. -/
#guard_msgs in
#stacks_tags

namespace X

@[stacks A04Q "A comment", kerodon B15R "Also a comment"]
theorem tagged : True := .intro

set_option doc.verso true in
@[stacks A04Q "A comment", kerodon B15R "Also a comment"]
theorem versoTagged : True := .intro

/-- This docstring should appear before any Stacks or Kerodon references. -/
@[stacks A04Q "A comment", kerodon B15R "Also a comment"]
theorem taggedWithOwnDocstring : True := .intro

set_option doc.verso true in
/-- This docstring should appear before any Stacks or Kerodon references. -/
@[stacks A04Q "A comment", kerodon B15R "Also a comment"]
theorem versoTaggedWithOwnDocstring : True := .intro

end X

/--
info: some ([Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) (A comment)

[Kerodon Tag B15R](https://kerodon.net/tag/B15R) (Also a comment))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `X.tagged}"

/--
info: some ([Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) \(A comment\)

[Kerodon Tag B15R](https://kerodon.net/tag/B15R) \(Also a comment\))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `X.versoTagged}"

-- Known issue: due to async elaboration, the stacks / kerodon tags get overwritten by
-- the declaration's own docstring.
/--
info: some (This docstring should appear before any Stacks or Kerodon references.)
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `X.taggedWithOwnDocstring}"

-- Known issue: due to async elaboration, the stacks / kerodon tags get overwritten by
-- the declaration's own docstring.
/--
info: some (This docstring should appear before any Stacks or Kerodon references. )
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `X.versoTaggedWithOwnDocstring}"

#guard_msgs in
@[stacks 0BR2, kerodon 0X12]
example : True := .intro

@[stacks 0BR2, stacks 0X14 "I can also have a comment"]
example : True := .intro

@[stacks 0X14 "I can also have a comment"]
example : True := .intro

@[stacks 0BR2, stacks 0X14 "I can also have a comment"]
example : True := .intro

@[stacks 0X14 "I can also have a comment"]
example : True := .intro

/-- error: <input>:1:3: Stacks tags must be exactly 4 characters -/
#guard_msgs in #parse Mathlib.CrossRef.stacksTagFn => "A05"

/-- error: <input>:1:4: Stacks tags must consist only of digits and uppercase letters. -/
#guard_msgs in #parse Mathlib.CrossRef.stacksTagFn => "A05b"

/-- info: 0BD5 -/
#guard_msgs in #parse Mathlib.CrossRef.stacksTagFn => "0BD5"

/--
info:
[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.tagged`. (A comment)
[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.taggedWithOwnDocstring`. (A comment)
[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.versoTagged`. (A comment)
[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.versoTaggedWithOwnDocstring`. (A comment)
-/
#guard_msgs in
#stacks_tags

/--
info:
[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.tagged`. (A comment)
True

[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.taggedWithOwnDocstring`. (A comment)
True

[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.versoTagged`. (A comment)
True

[Stacks Tag A04Q](https://stacks.math.columbia.edu/tag/A04Q) corresponds to declaration `X.versoTaggedWithOwnDocstring`. (A comment)
True
-/
#guard_msgs in
#stacks_tags!

/--
info:
[Kerodon Tag B15R](https://kerodon.net/tag/B15R) corresponds to declaration `X.taggedWithOwnDocstring`. (Also a comment)
True

[Kerodon Tag B15R](https://kerodon.net/tag/B15R) corresponds to declaration `X.versoTagged`. (Also a comment)
True

[Kerodon Tag B15R](https://kerodon.net/tag/B15R) corresponds to declaration `X.versoTaggedWithOwnDocstring`. (Also a comment)
True

[Kerodon Tag B15R](https://kerodon.net/tag/B15R) corresponds to declaration `X.tagged`. (Also a comment)
True
-/
#guard_msgs in
#kerodon_tags!

namespace W

@[wikidata Q12345 "A Wikidata comment"]
theorem wikiTagged : True := .intro

end W

/-- info: some ([Wikidata Q12345](https://www.wikidata.org/wiki/Q12345) (A Wikidata comment)) -/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `W.wikiTagged}"

/--
info:
[Wikidata Q12345](https://www.wikidata.org/wiki/Q12345) corresponds to declaration `W.wikiTagged`. (A Wikidata comment)
-/
#guard_msgs in
#wikidata_tags

/-- error: <input>:1:5: Wikidata ids must consist of the letter Q followed by digits. -/
#guard_msgs in #parse Mathlib.CrossRef.wikidataIdFn => "Q12X3"

/-- error: <input>:1:6: Wikidata ids must start with the letter Q followed by one or more digits. -/
#guard_msgs in #parse Mathlib.CrossRef.wikidataIdFn => "P12345"

/-- info: Q42 -/
#guard_msgs in #parse Mathlib.CrossRef.wikidataIdFn => "Q42"

namespace LMFDB

@[lmfdb group.abelian "A vacuous comment"]
theorem IsAbelian : 1 + 1 = 2 := by
  rfl

/--
info: some ([LMFDB group\.abelian](https://www.lmfdb.org/knowledge/show/group.abelian) (A vacuous comment))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `LMFDB.IsAbelian}"

/--
error: <input>:1:9: LMFDB ids must consist only of lowercase letters, digits, periods, and underscores.
-/
#guard_msgs in #parse Mathlib.CrossRef.lmfdbIdFn => "LMFDB.tag"

/-- info: lmfdb.tag_99 -/
#guard_msgs in #parse Mathlib.CrossRef.lmfdbIdFn => "lmfdb.tag_99"

/--
error: <input>:1:5: LMFDB ids must consist only of lowercase letters, digits, periods, and underscores.
-/
#guard_msgs in #parse Mathlib.CrossRef.lmfdbIdFn => "LMFDB&tag"

/--
info:
[LMFDB group.abelian](https://www.lmfdb.org/knowledge/show/group.abelian) corresponds to declaration `IsAbelian`. (A vacuous comment)
-/
#guard_msgs in
#lmfdb_tags

-- Ensure Verso does not try to interpret the `_` in the tag name as formatting.
set_option doc.verso true in
@[lmfdb tag_99 "A vacuous comment"]
theorem foo : 1 + 1 = 2 := by
  rfl

-- A period has no special meaning in Verso, but it can still be escaped.
set_option doc.verso true in
@[lmfdb tag.99 "A vacuous comment"]
theorem bar : 1 + 1 = 2 := by
  rfl

end LMFDB

namespace Pibase

@[pibase topology P000001 "A vacuous comment"]
theorem p : True := .intro

@[pibase topology S000023]
theorem s : True := .intro

@[pibase topology T000001]
theorem t : True := .intro

/--
info: some ([π-Base (Topology) P000001](https://topology.pi-base.org/properties/P000001) (A vacuous comment))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `Pibase.p}"

/--
info:
[π-Base (Topology) P000001](https://topology.pi-base.org/properties/P000001) corresponds to declaration `p`. (A vacuous comment)
[π-Base (Topology) S000023](https://topology.pi-base.org/spaces/S000023) corresponds to declaration `s`.
[π-Base (Topology) T000001](https://topology.pi-base.org/theorems/T000001) corresponds to declaration `t`.
-/
#guard_msgs in
#pibase_tags topology

-- The `topology` topic token is non-reserved: `topology` must remain usable as an identifier
-- (it appears as one throughout Mathlib, e.g. `AlgebraicGeometry.ProEt.topology`).
example (topology : Nat) : Nat := topology

/-- error: <input>:1:3: π-Base ids must have exactly six digits after P/S/T. -/
#guard_msgs in #parse Mathlib.CrossRef.pibaseIdFn => "P42"

/-- error: <input>:1:7: π-Base ids must consist of P, S, or T followed by six digits. -/
#guard_msgs in #parse Mathlib.CrossRef.pibaseIdFn => "P00001X"

/-- error: <input>:1:7: π-Base ids must start with P, S, or T. -/
#guard_msgs in #parse Mathlib.CrossRef.pibaseIdFn => "Q000001"

/-- info: S000023 -/
#guard_msgs in #parse Mathlib.CrossRef.pibaseIdFn => "S000023"

end Pibase

namespace DLMF

@[dlmf 5.5.E1 "A vacuous comment"]
theorem test : 1 + 1 = 2 := by
  rfl

/--
info: some ([DLMF 5\.5\.E1](https://dlmf.nist.gov/5.5.E1) (A vacuous comment))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) `DLMF.test}"

/--
error: <input>:1:6: DLMF references must consist only of (lowercase) roman numerals, the letters E/T/F, digits, periods, and underscores.
-/
#guard_msgs in #parse Mathlib.CrossRef.dlmfIdFn => "random*string"

/-- info: 18.30.iv -/
#guard_msgs in #parse Mathlib.CrossRef.dlmfIdFn => "18.30.iv"

/--
info:
[DLMF 5.5.E1](https://dlmf.nist.gov/5.5.E1) corresponds to declaration `test`. (A vacuous comment)
-/
#guard_msgs in
#dlmf_tags

end DLMF

namespace OEIS

@[oeis A123456 "A vacuous comment"]
theorem test : 1 + 1 = 2 := by
  rfl

@[oeis A123456]
theorem test' : 1 + 1 = 2 := by
  rfl

/-- error: <input>:1:11: OEIS ids must be the letter A followed by exactly six digits, e.g. A123456. -/
#guard_msgs in
run_cmd
  Lean.ofExcept <| Lean.Parser.runParserCategory (← Lean.getEnv)
    `command "@[oeis A123] theorem test'' : True := .intro"

/--
info: some ([OEIS A123456](https://oeis.org/A123456) (A vacuous comment))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) ``OEIS.test}"

/-- error: <input>:1:6: OEIS ids must be the letter A followed by exactly six digits, e.g. A123456. -/
#guard_msgs in #parse Mathlib.CrossRef.oeisIdFn => "search"

/-- error: <input>:1:4: OEIS ids must be the letter A followed by exactly six digits, e.g. A123456. -/
#guard_msgs in #parse Mathlib.CrossRef.oeisIdFn => "A123"

/-- error: <input>:1:7: OEIS ids must be the letter A followed by exactly six digits, e.g. A123456. -/
#guard_msgs in #parse Mathlib.CrossRef.oeisIdFn => "A123ABC"

/-- error: <input>:1:7: OEIS ids must be the letter A followed by exactly six digits, e.g. A123456. -/
#guard_msgs in #parse Mathlib.CrossRef.oeisIdFn => "B123456"

/-- info: A123456 -/
#guard_msgs in #parse Mathlib.CrossRef.oeisIdFn => "A123456"

/--
info:
[OEIS A123456](https://oeis.org/A123456) corresponds to declaration `test'`.
[OEIS A123456](https://oeis.org/A123456) corresponds to declaration `test`. (A vacuous comment)
-/
#guard_msgs in
#oeis_tags

end OEIS

namespace Arxiv

@[arxiv 2401.12345 "Theorem 3.2"]
theorem test : 1 + 1 = 2 := by
  rfl

@[arxiv 0706.0001v2]
theorem versioned : True := .intro

@[arxiv math/0211159]
theorem oldStyle : True := .intro

set_option doc.verso true in
@[arxiv hep-th/9901001 "A vacuous comment"]
theorem versoOldStyle : True := .intro

/--
info: some ([arXiv 2401\.12345](https://arxiv.org/abs/2401.12345) (Theorem 3.2))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) ``Arxiv.test}"

/--
info: some ([arXiv hep-th/9901001](https://arxiv.org/abs/hep-th/9901001) \(A vacuous comment\))
-/
#guard_msgs in
run_cmd
  Lean.logInfo m!"{← Lean.findDocString? (← Lean.getEnv) ``Arxiv.versoOldStyle}"

/--
info:
[arXiv 0706.0001v2](https://arxiv.org/abs/0706.0001v2) corresponds to declaration `versioned`.
[arXiv 2401.12345](https://arxiv.org/abs/2401.12345) corresponds to declaration `test`. (Theorem 3.2)
[arXiv hep-th/9901001](https://arxiv.org/abs/hep-th/9901001) corresponds to declaration `versoOldStyle`. (A vacuous comment)
[arXiv math/0211159](https://arxiv.org/abs/math/0211159) corresponds to declaration `oldStyle`.
-/
#guard_msgs in
#arxiv_tags

-- `arxiv` must remain usable as an identifier.
example (arxiv : Nat) : Nat := arxiv

/-- info: 1412.1234 -/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "1412.1234"

/-- info: 1501.00001v12 -/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "1501.00001v12"

/-- info: math-ph/0703001 -/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "math-ph/0703001"

/--
error: <input>:1:9: arXiv ids must be YYMM.NNNN (April 2007 to December 2014) or YYMM.NNNNN (from January 2015), e.g. 2401.12345.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "1501.1234"

/--
error: <input>:1:10: arXiv ids must be YYMM.NNNN (April 2007 to December 2014) or YYMM.NNNNN (from January 2015), e.g. 2401.12345.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "1412.12345"

/--
error: <input>:1:9: arXiv ids must be YYMM.NNNN (April 2007 to December 2014) or YYMM.NNNNN (from January 2015), e.g. 2401.12345.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "0703.1234"

/--
error: <input>:1:10: arXiv ids must be YYMM.NNNN (April 2007 to December 2014) or YYMM.NNNNN (from January 2015), e.g. 2401.12345.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "2413.12345"

/--
error: <input>:1:12: arXiv versions must be the letter v followed by a positive number, e.g. v2.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "2401.12345v0"

/--
error: <input>:1:11: arXiv ids must be YYMM.NNNN (April 2007 to December 2014) or YYMM.NNNNN (from January 2015), e.g. 2401.12345.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "2401.12345v"

/--
error: <input>:1:12: Old-style arXiv ids must be archive/YYMMNNN (until March 2007), e.g. math/0211159.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "math/0804001"

/--
error: <input>:1:11: Old-style arXiv ids must be archive/YYMMNNN (until March 2007), e.g. math/0211159.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "math/021115"

/--
error: <input>:1:15: Old-style arXiv ids are written without the subject class, e.g. math/0211159.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "math.AG/0211159"

/--
error: <input>:1:5: arXiv ids must look like 2401.12345 or math/0211159.
-/
#guard_msgs in #parse Mathlib.CrossRef.arxivIdFn => "arXiv:2401.12345"

end Arxiv

section errors

open Lean Parser Mathlib.CrossRef

meta def captureException (env : Environment) (s : ParserFn) (input : String) : Except String Syntax :=
  let ictx := mkInputContext input "<input>"
  let s := s.run ictx { env, options := {} } (getTokenTable env) (mkParserState input)
  if !s.allErrors.isEmpty then
    .error (s.toErrorMsg ictx)
  else if ictx.atEnd s.pos then
    .ok s.stxStack.back
  else
    .error ((s.mkError "end of input").toErrorMsg ictx)

/-- error: <input>:1:3: Stacks tags must be exactly 4 characters -/
#guard_msgs in
run_cmd do
  let _ ← Lean.ofExcept <| captureException (← getEnv) stacksTagFn "A05"

/-- error: <input>:1:4: Stacks tags must consist only of digits and uppercase letters. -/
#guard_msgs in
run_cmd do
  let _ ← Lean.ofExcept <| captureException (← getEnv) stacksTagFn "aaaa"

/-- error: <input>:1:0: expected stacks tag -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let _ ← Lean.ofExcept <| captureException env stacksTagFn "\"A04Q\""

end errors
