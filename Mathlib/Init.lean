module  -- shake: keep-all, shake: keep-downstream

-- This import makes the `#help` command available globally.
public meta import Batteries.Tactic.HelpCmd
-- This import makes the `#redundant_imports`/`#min_imports`/`#find_home`/`#import_diff` commands
-- available globally.
public meta import ImportGraph.Tools
public meta import Lean.Linter.Sets -- for the definition of linter sets
public meta import Mathlib.Lean.Linter -- linter utilities; will be transitively imported in #31134
public meta import Mathlib.Tactic.AdaptationNote -- make #adaptation_note available everywhere
public meta import Mathlib.Tactic.Lemma
public meta import Mathlib.Tactic.Linter.DeclType
public meta import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
public meta import Mathlib.Tactic.Linter.DirectoryDependency
public meta import Mathlib.Tactic.Linter.DocPrime
public meta import Mathlib.Tactic.Linter.DocString
public meta import Mathlib.Tactic.Linter.EmptyLine
public meta import Mathlib.Tactic.Linter.FlexibleLinter
public meta import Mathlib.Tactic.Linter.HashCommandLinter
public meta import Mathlib.Tactic.Linter.HaveILetI
public meta import Mathlib.Tactic.Linter.Header
public meta import Mathlib.Tactic.Linter.InternalConstructor
-- The following module imports `Batteries.Linter`, where `#lint` is defined.
public meta import Mathlib.Tactic.Linter.Lint
public meta import Mathlib.Tactic.Linter.LongDeclaration
public meta import Mathlib.Tactic.Linter.Multigoal
public meta import Mathlib.Tactic.Linter.NumericProjection
public meta import Mathlib.Tactic.Linter.PrivateModule
public meta import Mathlib.Tactic.Linter.Style
public meta import Mathlib.Tactic.Linter.SyntaxBased
public meta import Mathlib.Tactic.Linter.TacticDocumentation
public meta import Mathlib.Tactic.Linter.UnusedTactic
public meta import Mathlib.Tactic.Linter.Whitespace
-- This import makes the `#min_imports in` command available globally.
public meta import Mathlib.Tactic.MinImports
public meta import Mathlib.Tactic.TacticAnalysis.Declarations
public meta import Mathlib.Tactic.TypeStar
-- This import makes the binder plicity code action available globally
public meta import Mathlib.Util.CodeActions
-- This import makes the custom syntax used in Mathlib's Verso docstrings available globally.
public meta import Mathlib.Util.VersoRoles
-- This import makes the `alias` command available globally.
public import Batteries.Tactic.Alias
-- This import makes the `proof_wanted` command available globally.
public import Batteries.Util.ProofWanted

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
This is the root file in Mathlib: it is imported by virtually _all_ Mathlib files.
For this reason, the imports of this file are carefully curated.
Any modification involving a change in the imports of this file should be discussed beforehand.

Here are some general guidelines:

* no bucket imports (e.g. `Batteries`/`Lean`/etc);
* every import needs to have a comment explaining why the import is there;
* strong preference for avoiding files that themselves have imports beyond `Lean`, and
  any exception to this rule should be accompanied by a comment explaining the transitive imports.

A linter verifies that every file in Mathlib imports `Mathlib.Init`
(perhaps indirectly) --- except for the imports in this file, of course.

If you're adding a new import to ensure that some command is available in all of mathlib,
add a line to `MathlibTest/BasicFiles/Init.lean` to ensure this stays true.

# Linters

All syntax linters defined in Mathlib which are active by default are imported here.
Syntax linters need to be imported to take effect, hence we would like them to be imported
as early as possible.

All linters imported here have no bulk imports;
**Not** imported in this file are
* the text-based linters in `Mathlib/Tactic/Linter/TextBased.lean`, as they can be imported later
* the `haveLet` linter, as it is currently disabled by default due to crashes
* the `ppRoundTrip` linter, which is currently disabled (as this is not mature enough)
* the `minImports` linter, as that linter is disabled by default (and has an informational function;
  it is useful for debugging, but not as a permanently enabled lint)
* the `upstreamableDecls` linter, as it is also mostly informational
-/

public section

section test

open Lean Elab Command

/-- Does nothing. -/
def Mathlib.Init.nullLinter : Linter where
  run := withSetOptionIn fun cmd => pure ()

initialize addLinter Mathlib.Init.nullLinter

end test

/-- Define a linter set of all mathlib syntax linters which are enabled by default.

Projects depending on mathlib can use `set_option linter.mathlibStandardSet true` to enable
all these linters, or add the `weak.linter.mathlibStandardSet` option to their lakefile.
-/
register_linter_set linter.mathlibStandardSet :=
  -- linter.allScriptsDocumented -- disabled, let's not impose this requirement downstream.
  -- linter.checkInitImports -- disabled, not relevant downstream.
  linter.auxLemma
  linter.flexible
  linter.hashCommand
  linter.longDeclaration
  linter.oldObtain
  linter.privateModule
  linter.style.cases
  linter.style.induction
  linter.style.refine
  linter.style.cdot
  linter.style.docString
  linter.style.dollarSyntax
  linter.style.emptyLine
  linter.style.extendedBinder
  linter.style.header
  linter.style.includeStr
  linter.style.lambdaSyntax
  linter.style.longLine
  linter.style.longFile
  linter.style.multiGoal
  linter.style.native
  linter.style.openClassical
  linter.style.maxHeartbeats
  linter.style.missingEnd
  linter.style.numericProjections
  linter.style.setOption
  linter.style.show
  linter.style.whitespace
  linter.unusedDecidableInType
  linter.unusedFintypeInType
  -- The `docPrime` linter is disabled: https://github.com/leanprover-community/mathlib4/issues/20560

/-- Define a set of linters that are used in the `nightly-testing` branch
to catch any regressions.
-/
register_linter_set linter.nightlyRegressionSet :=
  linter.tacticAnalysis.regressions.linarithToGrind
  linter.tacticAnalysis.regressions.omegaToLia
  linter.tacticAnalysis.regressions.ringToGrind
  linter.tacticAnalysis.regressions.tautoToGrind

/-- Define a set of linters that run once a week and get posted to Zulip.
-/
register_linter_set linter.weeklyLintSet :=
  linter.tacticAnalysis.mergeWithGrind
  linter.style.docStringVerso
  linter.tacticAnalysis.verifyGrindOnly

-- Check that all linter options mentioned in the mathlib standard linter set exist.
open Lean Elab.Command Linter Mathlib.Linter Style UnusedInstancesInType

run_cmd liftTermElabM do
  let DefinedInScripts : Array Name :=
    #[`linter.checkInitImports, `linter.allScriptsDocumented]
  let env ← getEnv
  let ls := (linterSetsExt.getState env).localEntries
  let some (_, mlLinters) := ls.find? (·.1 == ``linter.mathlibStandardSet) |
    throwError m!"'linter.mathlibStandardSet' is not defined."
  let some (_, nrLinters) := ls.find? (·.1 == ``linter.nightlyRegressionSet) |
    throwError m!"'linter.nightlyRegressionSet is not defined."
  let some (_, wlLinters) := ls.find? (·.1 == ``linter.weeklyLintSet) |
    throwError m!"'linter.weeklyLintSet is not defined."
  for mll in mlLinters ∪ nrLinters ∪ wlLinters do
    let [(mlRes, _)] ← realizeGlobalName mll |
      if !DefinedInScripts.contains mll then
        throwError "Unknown option '{mll}'!"
    let some cinfo := env.find? mlRes | throwError "{mlRes}: this code should be unreachable."
    if !cinfo.type.isAppOf ``Lean.Option then
      throwError "{.ofConstName mlRes} is not an option, it is a{indentD cinfo.type}"

allow_unused_tactic Mathlib.Linter.Style.show
