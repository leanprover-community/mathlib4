/-
Copyright (c) 2024 Michael Rothgang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Rothgang
-/
module

public meta import Batteries.Linter.Basic
public meta import Lean.Elab.Command
public meta import Lean.Parser.Module
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep
public import Mathlib.Tactic.DeclarationNames

meta import Lean.Parser.Command

/-!
# Style linters

This file contain linters about stylistic aspects: these are only about coding style,
but do not affect correctness nor global coherence of mathlib.

This file defines the following linters:

* the `setOption` linter checks for the presence of `set_option` commands activating
  options disallowed in mathlib: these are meant to be temporary, and not for polished code.
  It also checks for `maxHeartbeats` options being present which are not scoped to single commands.
* the `missingEnd` linter checks for sections or namespaces which are not closed by the end
  of the file: enforcing this invariant makes minimising files or moving code between files easier
* the `inSection` linter checks for commands scoped with `... in section`
* the `longFile` linter checks for files which have more than 1500 lines
* the `longLine` linter checks for lines which have more than 100 characters
* the `openClassical` linter checks for `open (scoped) Classical` statements which are not
  scoped to a single declaration
* the `show` linter checks for `show`s that change the goal and should be replaced by `change`
* the `nameCheck` linter checks for declarations whose names are in non-standard style, such as
  by containing a double underscore. The `defsWithUnderscore` environment linter checks for
  definitions whose name contains an underscore: that is also very likely to be a violation of
  mathlib's naming convention.
  The `badNamingUppercaseComponent` environment linter checks for declarations whose names
  contains an underscore, with an uppercase middle component: this is violation mathlib's naming
  convention.

All of these linters are enabled in mathlib by default, but disabled globally
since they enforce conventions which are inherently subjective.
-/

meta section

open Lean Parser Elab Command Meta Linter

namespace Mathlib.Linter

/-- The `setOption` linter emits a warning on a `set_option` command, term or tactic
which sets a `pp`, `profiler` or `trace` option.
It also warns on an option containing `maxHeartbeats`
(as these should be scoped as `set_option ... in` instead). -/
public register_option linter.style.setOption : Bool := {
  defValue := false
  descr := "enable the `setOption` linter"
}

namespace Style.setOption

/-- Whether a syntax element is a `set_option` command, tactic or term:
Return the name of the option being set, if any. -/
def parseSetOption : Syntax → Option Name
  -- This handles all four possibilities of `_val`: a string, number, `true` and `false`.
  | `(command|set_option $name:ident $_val) => some name.getId
  | `(set_option $name:ident $_val in $_x) => some name.getId
  | `(tactic|set_option $name:ident $_val in $_x) => some name.getId
  | _ => none

/-- Whether a given piece of syntax is a `set_option` command, tactic or term. -/
public def isSetOption : Syntax → Bool :=
  fun stx ↦ parseSetOption stx matches some _name

/-- The `setOption` linter: this lints any `set_option` command, term or tactic
which sets a `debug`, `pp`, `profiler` or `trace` option.
This also warns if an option containing `maxHeartbeats` (typically, the `maxHeartbeats` or
`synthInstance.maxHeartbeats` option) or the `linter.flexible` or
`backward.inferInstanceAs.wrap.reuseSubInstances ` option is set.

**Why is this bad?** The `debug`, `pp`, `profiler` and `trace` options are good for debugging,
but should not be used in production code.

`maxHeartbeats` options should be scoped as `set_option opt in ...` (and be followed by a comment
explaining the need for them; another linter enforces this).
The `linter.flexible` option should be scoped as `set_option opt in ...`.

**How to fix this?** The `maxHeartbeats` and `linter.flexible` option changes can be scoped to
individual commands, if they are truly necessary.
New `backward.inferInstanceAs.wrap.reuseSubInstances` instances are technical debt,
and should not be introduced.

The `debug`, `pp`, `profiler` and `trace` are usually not necessary for production code,
so you can simply remove them. (Some tests will intentionally use one of these options;
in this case, simply allow the linter.)
-/
def setOptionLinter : Linter where run := withSetOptionIn fun stx => do
    unless getLinterValue linter.style.setOption (← getLinterOptions) do
      return
    if (← MonadState.get).messages.hasErrors then
      return
    if let some head := stx.find? isSetOption then
      if let some name := parseSetOption head then
        let forbidden := [`debug, `pp, `profiler, `trace]
        if forbidden.contains name.getRoot then
          Linter.logLint linter.style.setOption head
            m!"Setting options starting with '{"', '".intercalate (forbidden.map (·.toString))}' \
               is only intended for development and not for final code. \
               If you intend to submit this contribution to the Mathlib project, \
               please remove 'set_option {name}'."
        else if name.components.contains `maxHeartbeats || name == `linter.flexible then
          Linter.logLint linter.style.setOption head m!"Unscoped option {name} is not allowed:\n\
          Please scope this to individual declarations, as in\n```\nset_option {name} in\n\
          -- comment explaining why this is necessary\n\
          example : ... := ...\n```"
        else if name == `backward.inferInstanceAs.wrap.reuseSubInstances then
          logWarningAt stx "The `backward.inferInstanceAs.wrap.reuseSubInstances` option \
            marks the introduction of technical debt, so please don't use it."

initialize addLinter setOptionLinter

end Style.setOption

/-- The `inSection` linter warns on any command followed by `in section`.
Put the `section` command first, followed by the command that should apply inside it.
The `... in section` form closes the new section immediately and leaves the generated outer
scope open instead; it also fails when the section has a name. -/
public register_option linter.style.inSection : Bool := {
  defValue := false
  descr := "enable the linter against commands scoped with `in section`"
}

private partial def lintInSection (stx : Syntax) (first? : Option Syntax := none) :
    CommandElabM Unit := do
  if stx.isOfKind ``Parser.Command.in then
    let head := stx[0]
    let first? := first? <|> some head
    if head.isOfKind ``Parser.Command.set_option then
      withSetOptionIn (fun body ↦ lintInSection body first?) stx
    else
      lintInSection stx[2] first?
  else if stx.isOfKind ``Parser.Command.section &&
      getLinterValue linter.style.inSection (← getLinterOptions) then
    if let some head := first? then
      Linter.logLint linter.style.inSection head
        "Please put `section` before the command, rather than using `... in section`."

/-- Warn on commands applied to a section header using `in`, including nested command wrappers.
Only command prefixes are traversed, so quotations and declaration bodies are ignored. -/
def inSectionLinter : Linter where run stx := do
  if (← MonadState.get).messages.hasErrors then
    return
  lintInSection stx

initialize addLinter inSectionLinter

/-!
## The "missing end" linter

The "missing end" linter emits a warning on non-closed `section`s and `namespace`s.
It allows the "outermost" `noncomputable section` to be left open (whether or not it is named).
-/

open Lean Elab Command

/-- The "missing end" linter emits a warning on non-closed `section`s and `namespace`s.
It allows the "outermost" `noncomputable section` to be left open (whether or not it is named).
-/
public register_option linter.style.missingEnd : Bool := {
  defValue := false
  descr := "enable the missing end linter"
}

namespace Style.missingEnd

@[inherit_doc Mathlib.Linter.linter.style.missingEnd]
def missingEndLinter : ModuleLinter where run _ := do
  if getLinterValue linter.style.missingEnd (← getLinterOptions) &&
      !(← MonadState.get).messages.hasErrors then
    let sc ← getScopes
    -- The last scope is always the "base scope", corresponding to no active `section`s or
    -- `namespace`s. We are interested in any *other* unclosed scopes.
    if sc.length == 1 then return
    let ends := sc.dropLast
    -- If the outermost scope(s) correspond to `public/meta/noncomputable section`, we ignore
    -- them.
    let ends := ends.reverse
      |>.dropWhile (fun sc ↦ sc.currNamespace.isAnonymous &&
        (sc.isMeta || sc.isPublic || sc.isNoncomputable))
      |>.reverse
    -- If there are any further un-closed scopes, we emit a warning.
    if !ends.isEmpty then
      let ending := (ends.map (·.header)).foldl (init := "") fun a b ↦
        a ++ s!"\n\nend{if b == "" then "" else " "}{b}"
      let bottom := (← getFileMap).source.utf8ByteSize
      let bottomOfFile := Syntax.atom (.synthetic ⟨bottom⟩ ⟨bottom⟩) ""
      Linter.logLint linter.style.missingEnd bottomOfFile
        m!"unclosed sections or namespaces; expected: '{ending}'"

initialize addModuleLinter missingEndLinter

end Style.missingEnd

/-!
## The "longFile" linter

The "longFile" linter emits a warning on files which are longer than a certain number of lines
(1500 by default).
-/

/--
The "longFile" linter emits a warning on files which are longer than a certain number of lines
(`linter.style.longFileDefValue` by default on mathlib, no limit for downstream projects).
If this option is set to `N` lines, the linter warns once a file has more than `N` lines.
A value of `0` silences the linter entirely.
-/
public register_option linter.style.longFile : Nat := {
  defValue := 0
  descr := "enable the longFile linter"
}

/-- The number of lines that the `longFile` linter considers the default. -/
public register_option linter.style.longFileDefValue : Nat := {
  defValue := 1500
  descr := "a soft upper bound on the number of lines of each file"
}

namespace Style.longFile

@[inherit_doc Mathlib.Linter.linter.style.longFile]
def longFileLinter : Linter where run := withSetOptionIn fun stx ↦ do
  let linterBound := linter.style.longFile.get (← getOptions)
  if linterBound == 0 then
    return
  let defValue := linter.style.longFileDefValue.get (← getOptions)
  let smallOption := match stx with
      | `(set_option linter.style.longFile $x) => TSyntax.getNat ⟨x.raw⟩ ≤ defValue
      | _ => false
  if smallOption then
    logLint0Disable linter.style.longFile stx
      m!"The default value of the `longFile` linter is {defValue}.\n\
        The current value of {linterBound} does not exceed the allowed bound.\n\
        Please, remove the `set_option linter.style.longFile {linterBound}`."
  else
  -- Thanks to the above check, the linter option is either not set (and hence equal
  -- to the default) or set to some value *larger* than the default.
  -- `Parser.isTerminalCommand` allows `stx` to be `#exit`: this is useful for tests.
  unless Parser.isTerminalCommand stx do return
  -- We exclude `Mathlib.lean` from the linter: it exceeds linter's default number of allowed
  -- lines, and it is an auto-generated import-only file.
  -- TODO: if there are more such files, revise the implementation.
  if (← getMainModule) == `Mathlib then return
  if let some init := stx.getTailPos? then
    -- the last line: we subtract 1, since the last line is expected to be empty
    let lastLine := ((← getFileMap).toPosition init).line
    -- In this case, the file has an allowed length, and the linter option is unnecessarily set.
    if lastLine ≤ defValue && defValue < linterBound then
      logLint0Disable linter.style.longFile stx
        m!"The default value of the `longFile` linter is {defValue}.\n\
          This file is {lastLine} lines long which does not exceed the allowed bound.\n\
          Please, remove the `set_option linter.style.longFile {linterBound}`."
    else
    -- `candidate` is divisible by `100` and satisfies `lastLine + 100 < candidate ≤ lastLine + 200`
    -- note that either `lastLine ≤ defValue` and `defValue = linterBound` hold or
    -- `candidate` is necessarily bigger than `lastLine` and hence bigger than `defValue`
    let candidate := (lastLine / 100) * 100 + 200
    let candidate := max candidate defValue
    -- In this case, the file is longer than the default and also than what the option says.
    if defValue ≤ linterBound && linterBound < lastLine then
      logLint0Disable linter.style.longFile stx
        m!"This file is {lastLine} lines long, but the limit is {linterBound}.\n\n\
          You can extend the allowed length of the file using \
          `set_option linter.style.longFile {candidate}`.\n\
          You can completely disable this linter by setting the length limit to `0`."
    else
    -- Finally, the file exceeds the default value, but not the option: we only allow the value
    -- of the option to be `candidate` or `candidate + 100`.
    -- In particular, this flags any option that is set to an unnecessarily high value.
    if linterBound == candidate || linterBound + 100 == candidate then return
    else
      logLint0Disable linter.style.longFile stx
        m!"This file is {lastLine} lines long. \
          The current limit is {linterBound}, but it is expected to be {candidate}:\n\
          `set_option linter.style.longFile {candidate}`."

initialize addLinter longFileLinter

end Style.longFile

/-! ## The "longLine linter" -/

/-- The "longLine" linter emits a warning on lines longer than
`linter.style.longLine.maxLineLength` (which defaults to 100) characters.
We allow lines containing URLs to be longer, though. -/
public register_option linter.style.longLine : Bool := {
  defValue := false
  descr := "enable the longLine linter"
}

/-- Configuration option for the "longLine" linter. This option determines the
maximum allowed length of a line before the linter emits a warning.
This defaults to 100. -/
public register_option linter.style.longLine.maxLineLength : Nat := {
  defValue := 100
  descr := "maximum line length before the longLine linter emits a warning"
}

namespace Style.longLine

def isImport (s : String) : Bool :=
  s.startsWith "import " || s.startsWith "public import " ||
  s.startsWith "meta import " || s.startsWith "public meta import " ||
  s.startsWith "import all " || s.startsWith "meta import all "

@[inherit_doc Mathlib.Linter.linter.style.longLine]
def longLineLinter : Linter where run := withSetOptionIn fun stx ↦ do
    unless getLinterValue linter.style.longLine (← getLinterOptions) do
      return
    if (← MonadState.get).messages.hasErrors then
      return
    -- The linter ignores the `#guard_msgs` command, in particular its doc-string.
    -- The linter still lints the message guarded by `#guard_msgs`.
    if stx.isOfKind ``Lean.guardMsgsCmd then
      return
    if stx.isOfKind ``Lean.Parser.Module.header then return
    -- if the linter reached the end of the file, then we scan the `import` syntax instead
    let stx ← do
      if stx.isOfKind ``Lean.Parser.Command.eoi then
        let fileMap ← getFileMap
        -- `impMods` is the syntax for the modules imported in the current file
        let (impMods, _) ← Parser.parseHeader
          { inputString := fileMap.source, fileName := ← getFileName, fileMap := fileMap }
        pure impMods.raw
      else pure stx
    let sstr := stx.getSubstring?
    let fm ← getFileMap
    let maxLineLength := linter.style.longLine.maxLineLength.get (← getOptions)
    let longLines := ((sstr.getD default).splitOn "\n").filter fun line ↦
      (maxLineLength < (fm.toPosition line.stopPos).column)
    for line in longLines do
      if (line.splitOn "http").length ≤ 1 && !(isImport line.toString) then
        let stringMsg := if line.contains '"' then
          "\nYou can use \"string gaps\" to format long strings: within a string quotation, \
          using a '\\' at the end of a line allows you to continue the string on the following \
          line, removing all intervening whitespace."
        else ""
        Linter.logLint linter.style.longLine
          (.ofRange ⟨(line.drop maxLineLength).startPos, line.stopPos⟩)
          m!"This line exceeds the {maxLineLength} character limit, please shorten it!{stringMsg}"

initialize addLinter longLineLinter

end Style.longLine

/-- The `nameCheck` linter emits a warning on declarations whose name is non-standard style.
(Currently, this only includes declarations whose name includes a double underscore.)

**Why is this bad?** Double underscores in theorem names can be considered non-standard style and
probably have been introduced by accident.
**How to fix this?** Use single underscores to separate parts of a name, following standard naming
conventions.
-/
public register_option linter.style.nameCheck : Bool := {
  defValue := true
  descr := "enable the `nameCheck` linter"
}

namespace Style.nameCheck

/--
Is `s` a string consisting only of digits, uppercase letters and primes?

TODO: This heuristic is not correct and leads to plenty of false-negatives like `_LE` or `_TFAE` which
should indeed be lower-cased as `_le` and `_tfae` following the style convention.
See #34440 for more details.
-/
def isAcronymLike (s : String.Slice) : Bool :=
  -- A single letter is not an acronym.
  s.chars.all (fun c ↦ c.isDigit || (c.isAlpha && c.isUpper) || "'₀₁₂₃₄₅₆₇₈₉".contains c) &&
    s.positions.length != 1

/-- Explicit allow-list of naming components which are allowed to be in uppercase. -/
def allowed : Array String.Slice := #[
  "Icc", "Ico", "Ici", "Ioc", "Ioo", "Ioi", "Iic", "Iio", "Iotop",
  "IicProdIoc", "IocProdIoc", -- all components (Iic, Prod, Ioc etc.) are allowed
  "IccLeftChart", "IccRightChart", -- TODO: should these be exceptions?
  "Lp", "Lq", -- TODO: should Lp and Lq be used in names?
  -- These may refer to explicit one-letter constants (such as `CartanMatrix.A`, `Polynomial.C`,
  -- `Polynomial.X`, `Complex.I`, `CliffordAlgebra.Q`, `ModularGroup.T` or `Action.V`):
  -- always allow for now to avoid false positives.
  -- A more thorough check would verify if these constants are actually used.
  "A", "B", "C", "D", "E", "C", "X", "I", "V", "Q", "T",
  -- For now: just allow any one-letter word.
  "F", "G", "H", "J", "K", "L", "M", "N", "O", "P", "R", "S", "U", "W", "Y", "Z",
]

/-- Whether a string `s` is uppercased and not an exception to mathlib's naming rules ---
assuming `s` does not contain any underscores. -/
def isWronglyCased (s : String.Slice) : Bool :=
  -- The string starts with an uppercase character, is not like an acronym
  -- and (after removing any trailing primes and subscript digits) is not an allowed exception.
  s.front.isUpper && !(isAcronymLike s) &&
    (!allowed.contains (s.dropEndWhile (fun c : Char ↦ "'₀₁₂₃₄₅₆₇₈₉".contains c)))

/-- Whether a string `s` is uppercased and not an exception to mathlib's naming rules. -/
def isWronglyCasedName (s : String) : Bool :=
  (s.split "_").toList.any (fun t ↦ isWronglyCased t) && !s.startsWith "«term"

@[inherit_doc linter.style.nameCheck]
def doubleUnderscore : Linter where run := withSetOptionIn fun stx => do
    unless getLinterValue linter.style.nameCheck (← getLinterOptions) do
      return
    if (← get).messages.hasErrors then
      return
    let mut aliases := #[]
    if let some exp := stx.find? (·.isOfKind `Lean.Parser.Command.export) then
      aliases ← getAliasSyntax exp
    for id in aliases.push ((stx.find? (·.isOfKind ``declId)).getD default)[0] do
      let declName := id.getId
      if id.getPos? == some default then continue
      if declName.hasMacroScopes then continue
      if id.getKind == `ident then
        -- Check whether the declaration name contains "__".
        if 1 < (declName.toString.splitOn "__").length then
          Linter.logLint linter.style.nameCheck id
            m!"The declaration `{id}` contains '__', which does not follow the mathlib naming \
              conventions. Consider using single underscores instead."
        -- TODO: once the `badNamingUppercaseComponent` linter is free of exceptions,
        -- enable this check and remove `badNamingUppercaseComponent`.
        -- Also check if a name is capitalized after an underscore: this is often wrong.
        -- let parts := declName.toString.splitOn "_" |>.drop 1
        -- let bad := parts.filter (isWronglyCased ·)
        -- for badComponent in bad do
        --   Linter.logLint linter.style.nameCheck id
        --     m!"The component `{bad}` of `{id}` starts in uppercase, but is not an acronym. \
        --     Please follow the mathlib naming convention; use lowerCamelCase or snake_case \
        --     depending on the type of this declaration."

-- Sadly, we cannot disable this environment linter by default while enabling it in mathlib.
-- Rewriting this as a syntax linter will fix it!
/-- Linter that checks for theorems starting with an uppercase name, and for declarations with
uppercase middle components: such naming violates rules 1 and 5 of mathlib's naming convention,
respectively. -/
@[env_linter] public def badNamingUppercaseComponent : Batteries.Linter where
  noErrorsFound := "no declarations with uppercase middle components found."
  errorsFound := "FOUND declaration(s) with underscores with an uppercase middle component. \
    These names violate rule 5 of mathlib's naming convention."
  test declName := do
    if (← Batteries.Linter.isPrivateOrAutoDecl declName) then return none
    -- If a theorem name is uppercased, this is an error (unless it the name starts with an acronym).
    if ((← getEnv).find? declName).get!.isTheorem then
      -- Get the last component of the theorem name (i.e., without any namespaces).
      -- If it is uppercase and (the first component before an underscore) is not an acronym,
      -- this is definitely an error.
      let bareName := declName.components.getLast!.toString
      if isWronglyCasedName (bareName.split "_"|>.toList.head!.toString) then
        return m!"The theorem `{declName}` has an upper-case name: \
          this certainly violates the naming convention: please use `snake_case` instead"
    let parts := declName.toString.splitOn "_" |>.drop 1
    let bad := parts.filter (isWronglyCasedName ·)
    if bad.isEmpty then return none
    let aux := ", ".intercalate bad
    return m!"The component(s) `{aux}` of `{declName}` start(s) in uppercase, but is not an acronym. \
      Please follow the mathlib naming convention; use lowerCamelCase or snake_case \
      depending on the type of this declaration."

initialize addLinter doubleUnderscore

/-- Check `name` is a `Name` containing an underscore that should be linted against
by the `defsWithUnderscore` linter. Namely, we do not lint

* names ending in an underscore, or in a namespace ending with an underscore,
* names containing guillemets `«»` (these tend to be `term<something>` declarations,
  i.e. internal names for notation, not user-facing commands),
* names with a component starting with `term` (e.g. `Nat.term_!`)
* names starting with `Mathlib.Tactic`, `Parser` or containing a `Simps` component
  (these are probably custom simps projections, i.e. affect how `simps` names its auto-generated
  lemmas: we usually prefer a generated name `coe_support` over `coeSupport`, which requires a
  projection named `coe_support`)
* names that end in `_<number>`, and names with any component ending in `_mathlib`
  (an instance name generated by `mkInstanceNameOfType` carries the `_mathlib` project
  suffix, and so do the auxiliary definitions below it),
* library notes.
-/
public def isBadNameWithUnderscore (name : Name) : Bool := Id.run do
  let s := name.toString
  let declName := name
  let last := declName.components.getLast?.getD `Default |>.toString
  if last.endsWith '_' ||
      s.contains '«' || declName.components.any (·.toString.startsWith "term") ||
      (`LibraryNote).isPrefixOf declName ||
      (`Mathlib.Tactic).isPrefixOf declName || (`Parser).isPrefixOf declName ||
      declName.components.any (· == `Simps) ||
      last.endsWith "_1" || last.endsWith "_2" ||
      declName.components.any (·.toString.endsWith "_mathlib") ||
      declName.components.any (·.toString.endsWith '_') then
    return false
  if declName.toString.contains "_" then return true
  else return false

open Batteries.Linter in
/-- Linter that checks for definitions whose name contains an underscore:
such names violate the naming convention. -/
@[env_linter] public def defsWithUnderscore : Batteries.Linter where
  noErrorsFound := "no definitions with an underscore in their name found."
  errorsFound := "FOUND definitions with an underscore in their name."
  test declName := do
    unless ((← getEnv).find? declName).get!.isDefinition &&
        -- TODO: lint private definitions with underscores for readability.
        !(← isPrivateOrAutoDecl declName) do
      return none
    -- We also exclude simprocs: these should be named like normal lemmas.
    -- check if their type is `Lean.Meta.Simp.Simproc`.
    if ((← getEnv).find? declName).get!.type.isConstOf `Lean.Meta.Simp.Simproc then return none
    if isBadNameWithUnderscore declName then
      return m!"The definition `{.ofConstName declName true}` contains an underscore. \
        This almost surely violates mathlib's naming convention; \
        use lowerCamelCase or UpperCamelCase instead."
    else return none

end Style.nameCheck

/-! ## The "openClassical" linter -/

/-- The "openClassical" linter emits a warning on `open Classical` statements which are not
scoped to a single declaration. A non-scoped `open Classical` can hide that some theorem statements
would be better stated with explicit decidability statements.
-/
public register_option linter.style.openClassical : Bool := {
  defValue := false
  descr := "enable the openClassical linter"
}

namespace Style.openClassical

/--
If `stx` is syntax describing an `open` command, `extractOpenNames stx`
returns an array of the syntax corresponding to the opened names,
omitting any renamed or hidden items.

This only checks independent `open` commands: for `open ... in ...` commands,
this linter returns an empty array.
-/
public def extractOpenNames : Syntax → Array (TSyntax `ident)
  | `(command|$_ in $_) => #[] -- redundant, for clarity
  | `(command|open $decl:openDecl) => match decl with
    | `(openDecl| $arg hiding $_*)    => #[arg]
    | `(openDecl| $arg renaming $_,*) => #[arg]
    | `(openDecl| $arg ($_*))         => #[arg]
    | `(openDecl| $args*)             => args
    | `(openDecl| scoped $args*)      => args
    | _ => unreachable!
  | _ => #[]

@[inherit_doc Mathlib.Linter.linter.style.openClassical]
def openClassicalLinter : Linter where run stx := do
    unless getLinterValue linter.style.openClassical (← getLinterOptions) do
      return
    if (← get).messages.hasErrors then
      return
    -- If `stx` describes an `open` command, extract the list of opened namespaces.
    for stxN in (extractOpenNames stx).filter (·.getId == `Classical) do
      Linter.logLint linter.style.openClassical stxN "\
      please avoid 'open (scoped) Classical' statements: this can hide theorem statements \
      which would be better stated with explicit decidability statements.\n\
      Instead, use `open Classical in` for definitions or instances, the `classical` tactic \
      for proofs.\nFor theorem statements, \
      either add missing decidability assumptions or use `open Classical in`."

initialize addLinter openClassicalLinter

end Style.openClassical

/-! ## The "show" linter -/

/--
The "show" linter emits a warning if the `show` tactic changed the goal. `show` should only be used
to indicate intermediate goal states for proof readability. When the goal is actually changed,
`change` should be preferred.
-/
public register_option linter.style.show : Bool := {
  defValue := false
  descr := "enable the show linter"
}

namespace Style

open Tactic

/-- Run the `show` tactic, with a linter warning when one should use `change` instead. -/
def elabShow (newType : Term) : TacticM Unit := do
  let goal :: goals ← getGoals | throwNoGoalsToBeSolved
  let before ← instantiateMVars (← goal.getType)
  evalTactic (← `(tactic| show $newType))
  if getLinterValue linter.style.show (← getLinterOptions) then
    let goal' :: goals' ← getGoals | return
    if goals != goals' then return -- `show` didn't act on first goal -> can't replace with `change`
    let after ← instantiateMVars (← goal'.getType)
    if before != after then
      logLint linter.style.show (← getRef) m!"\
        The `show` tactic should only be used to indicate intermediate goal states for \
        readability.\nHowever, this tactic invocation changed the goal. Please use `change` \
        instead for these purposes."

-- `(priority := high)` ensures we avoid producing choice nodes, and thereby avoid unexpected
-- behavior arising from choice node elaboration
@[tactic_alt Tactic.show]
elab (name := «show») (priority := high) "show " newType:term : tactic => elabShow newType

end Style

end Mathlib.Linter
