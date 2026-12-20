/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Init

/-!
# The `#clear_deprecated_modules` command

This file defines the `#clear_deprecated_modules date₁ date₂ really` command.

This function is intended for automated use by the `remove_deprecated_modules` automation.
It removes modules that have been deprecated in the time range starting from `date₁` and
ending with `date₂`.

See the docstring for the command for more information.
-/

meta section

open Lean Elab Command

namespace Mathlib.Tactic

/--
These are the names of the directories containing all the files that should be inspected.
For reporting, the script assumes there is no sub-dir of the `repo` dir that contains
`repo` as a substring.
However, the script should still remove old deprecations correctly even if that happens.
-/
def repos : NameSet := .ofArray #[`Mathlib, `Archive, `Counterexamples]

/--
The input `oldDate` and `newDate` are strings of the form "YYYY-MM-DD". The output contains
all the deprecated modules that were deprecated after `oldDate` and before `newDate`.
-/
def deprecatedHashMap (oldDate newDate : String) : CommandElabM (Array String) := do
  let env ← getEnv
  let mut fin := #[]
  for h : idx in [:env.header.moduleNames.size] do
    if let some entry := env.getDeprecatedModuleByIdx? idx then
      if let some since := entry.since? then
        let modName := env.header.moduleNames[idx]
        unless repos.contains modName.getRoot do continue
        if !(oldDate ≤ since && since ≤ newDate) then continue
        let lean := (modName.components.foldl (init := "")
          fun a b => (a.push System.FilePath.pathSeparator) ++ b.toString) ++ ".lean" |>.drop 1
            |>.copy
        fin := fin.push lean
  return fin

/--
`#clear_deprecated_modules "YYYY₁-MM₁-DD₁" "YYYY₂-MM₂-DD₂" really` computes and removes
the deprecated modules whose `since` field satisfies `YYYY₁-MM₁-DD₁ ≤ since ≤ YYYY₂-MM₂-DD₂`.
It also verbosely logs various steps of the computation.

Running `#clear_deprecated_modules "YYYY₁-MM₁-DD₁" "YYYY₂-MM₂-DD₂"`, without the trailing `really`,
skips the removal, but still emits the same verbose output.

This function is intended for automated use by the `remove_deprecated_modules` automation.
-/
elab "#clear_deprecated_modules "
    oldDate:str ppSpace newDate:str really?:(&" really")? : command => do
  let oldDate := oldDate.getString
  let newDate := newDate.getString
  for fname in (← deprecatedHashMap oldDate newDate) do
    logInfo m!"Removing the file {fname}"
    if really?.isSome then
      IO.FS.removeFile fname

end Mathlib.Tactic
