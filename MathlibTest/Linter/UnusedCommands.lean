module

import Mathlib.Init
import Mathlib.Tactic.Linter.UnusedCommands
import Mathlib.Util.Notation3
meta import Lean.Parser.Module

/-!
# Tests for the `unusedCommands` linter

The linter runs at the end of a module, where `#guard_msgs` cannot see its messages. For this
reason, the tests parse a string as if it were a module and run the linter on the result.
-/

set_option linter.unusedCommands true

open Lean Elab Command Linter Mathlib.Linter.UnusedCommands in
/-- `lint source` runs the `unusedCommands` linter on the commands in `source`. If the linter flags
some commands, then `lint` also shows the text that remains after removing them. The linter behaves
as on the command line, or as in the editor if `inServer` is `true`, no matter where the test
runs. -/
meta partial def lint (source : String) (inServer : Bool := false) : CommandElabM Unit := do
  let env ← getEnv
  let ictx := Parser.mkInputContext source "<input>"
  let rec parse (state : Parser.ModuleParserState) (messages : MessageLog) (cmds : Array Syntax) :
      Array Syntax :=
    let (cmd, state, messages) := Parser.parseCommand ictx { env, options := {} } state messages
    if Parser.isTerminalCommand cmd then cmds else parse state messages (cmds.push cmd)
  let cmds := parse {} {} #[]
  withScope (fun scope => { scope with opts := Elab.inServer.set scope.opts inServer }) do
    withReader ({ · with fileMap := ictx.fileMap }) <| unusedCommands.run cmds
  -- Apply the last edit first, so that the positions of the other ones stay valid.
  let mut result := source
  let opts ← getLinterOptions
  for block in (unusedBlocks cmds (complete := !inServer)).reverse do
    unless getLinterValue block.option opts do continue
    if let some (range, newText) := block.edit? source then
      result := String.Pos.Raw.extract result 0 range.start ++ newText ++
        String.Pos.Raw.extract result range.stop result.rawEndPos
  if result != source then
    logInfo m!"After the edit:\n{result}<end of file>"

/-! ## A whole section -/

/--
warning: These commands are unused:
  section
  variable (n : Nat)
  open Nat
  end

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
theorem X : True := trivial
<end of file>
-/
#guard_msgs in
run_cmd lint "section
variable (n : Nat)
open Nat
end
theorem X : True := trivial
"

-- Nested scopes give a single warning. Only the first line of each command is printed.
/--
warning: These commands are unused:
  universe u
  @[expose] public noncomputable section A
  namespace B.C
  variable (n : Nat) …
  end B.C
  end A

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
theorem X : True := trivial
<end of file>
-/
#guard_msgs in
run_cmd lint "theorem X : True := trivial
universe u
@[expose] public noncomputable section A
namespace B.C
variable (n : Nat)
  (m : Nat)
end B.C
end A
"

-- An empty namespace is flagged, even if a later command opens it.
/--
warning: These commands are unused:
  namespace A
  end A

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
open A
theorem X : True := trivial
<end of file>
-/
#guard_msgs in
run_cmd lint "namespace A
end A
open A
theorem X : True := trivial
"

/-! ## The end of a scope that is used -/

/--
warning: These commands are unused:
  variable (m : Nat)
  include m
  omit m
  set_option autoImplicit true

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
section
variable (n : Nat)
theorem X : n = n := rfl
end
theorem Y : True := trivial
<end of file>
-/
#guard_msgs in
run_cmd lint "section
variable (n : Nat)
theorem X : n = n := rfl
variable (m : Nat)
include m
omit m
set_option autoImplicit true
end
theorem Y : True := trivial
"

-- A command inside an inner scope uses the outer scopes as well.
#guard_msgs in
run_cmd lint "namespace A
open Nat
section
variable (n : Nat)
theorem X : n = n := rfl
end
end A
"

-- Module docstrings use the scope, since Verso elaborates them.
#guard_msgs in
run_cmd lint "section
open Nat
/-! A module docstring. -/
end
"

/-! ## Scopes with several components -/

-- `end B` and `end A` close the two scopes of `namespace A.B`.
/--
warning: These commands are unused:
  namespace A.B
  end B
  end A

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
theorem X : True := trivial
<end of file>
-/
#guard_msgs in
run_cmd lint "namespace A.B
end B
end A
theorem X : True := trivial
"

-- Here `end B` is needed.
#guard_msgs in
run_cmd lint "namespace A.B
end B
theorem X : True := trivial
end A
"

-- Only the inner scope is unused, so `end A.B` becomes `end A`.
/--
warning: These commands are unused:
  namespace B
  open Nat

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands and write `end A`

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
namespace A
theorem X : True := trivial
end A
<end of file>
-/
#guard_msgs in
run_cmd lint "namespace A
theorem X : True := trivial
namespace B
open Nat
end A.B
"

/-! ## Closing and reopening a namespace -/

-- The edit keeps the comment between the two commands.
/--
warning: These commands are unused:
  end A
  namespace A

Hint: Nothing before them changes the scope, so the namespace can stay open.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
namespace A
theorem X : True := trivial
-- A comment.

theorem Y : True := trivial
end A
<end of file>
-/
#guard_msgs (whitespace := exact) in
run_cmd lint "namespace A
theorem X : True := trivial
end A

-- A comment.
namespace A

theorem Y : True := trivial
end A
"

-- Here, `variable` and `local simp` stop at the end of their blocks, so joining the blocks is not
-- the same.
#guard_msgs in
run_cmd lint "namespace A
variable (n : Nat)
theorem X : n = n := rfl
end A
namespace A
@[local simp] theorem Y : True := trivial
end A
namespace A
theorem Z : True := trivial
end A
"

-- The option `tryHarder` flags them, since we may not need them.
/--
warning: These commands may be unnecessary:
  end A
  namespace A

They end the scope of
  variable (n : Nat)

Hint: If the commands after them do not depend on this, then remove them.
  [apply] Remove the commands

Note: This linter can be disabled with `set_option linter.unusedCommands.tryHarder false`
---
warning: These commands may be unnecessary:
  end A
  namespace A

They end the scope of
  @[local simp] theorem Y : True := trivial

Hint: If the commands after them do not depend on this, then remove them.
  [apply] Remove the commands

Note: This linter can be disabled with `set_option linter.unusedCommands.tryHarder false`
---
info: After the edit:
namespace A
variable (n : Nat)
theorem X : n = n := rfl
@[local simp] theorem Y : True := trivial
theorem Z : True := trivial
end A
<end of file>
-/
#guard_msgs in
set_option linter.unusedCommands.tryHarder true in
run_cmd lint "namespace A
variable (n : Nat)
theorem X : n = n := rfl
end A
namespace A
@[local simp] theorem Y : True := trivial
end A
namespace A
theorem Z : True := trivial
end A
"

-- The second block is empty: there is a single warning.
/--
warning: These commands are unused:
  namespace A
  end A

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
namespace A
variable (n : Nat)
theorem X : n = n := rfl
end A
<end of file>
-/
#guard_msgs in
set_option linter.unusedCommands.tryHarder true in
run_cmd lint "namespace A
variable (n : Nat)
theorem X : n = n := rfl
end A
namespace A
end A
"

/-! ## Commands with `in` -/

-- The variable is only available until the end of the `in`.
/--
warning: This command is unused:
  open Nat in …

Hint: Its scope ends before another command could use it.
  [apply] Remove the unused command

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
theorem X : True := trivial
<end of file>
-/
#guard_msgs in
run_cmd lint "open Nat in
variable (n : Nat)
theorem X : True := trivial
"

#guard_msgs in
run_cmd lint "section
open Nat in
theorem X : True := trivial
end
"

/-! ## Local notations and attributes -/

/--
warning: These commands are unused:
  local notation "N" => Nat
  local infixl:65 " +' " => Nat.add
  local notation3 "N'" => Nat
  attribute [local simp, -instance] Nat.add_comm

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
section
theorem X : True := trivial
end
<end of file>
-/
#guard_msgs in
run_cmd lint "section
theorem X : True := trivial
local notation \"N\" => Nat
local infixl:65 \" +' \" => Nat.add
local notation3 \"N'\" => Nat
attribute [local simp, -instance] Nat.add_comm
end
"

-- These commands have an effect outside of the section, because of `notation` and `instance`.
#guard_msgs in
run_cmd lint "section
notation \"N\" => Nat
end
section
attribute [local simp, instance] Nat.add_comm
end
"

-- A local notation after an `in` is available until the end of the section. Thus, the first one is
-- not flagged, since the theorem could use it.
/--
warning: This command is unused:
  set_option quotPrecheck false in …

Hint: Its scope ends before another command could use it.
  [apply] Remove the unused command

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
section
set_option quotPrecheck false in
local notation "N" => Nat
theorem X : True := trivial
end
<end of file>
-/
#guard_msgs in
run_cmd lint "section
set_option quotPrecheck false in
local notation \"N\" => Nat
theorem X : True := trivial
set_option quotPrecheck false in
local notation \"N'\" => Nat
end
"

/-! ## The end of the module -/

-- The linter does not flag `section` and `set_option` at the end of the module.
/--
warning: This command is unused:
  open Nat

Hint: Its scope ends before another command could use it.
  [apply] Remove the unused command

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
public section
theorem X : True := trivial
section
set_option linter.unusedCommands true
<end of file>
-/
#guard_msgs in
run_cmd lint "public section
theorem X : True := trivial
section
open Nat
set_option linter.unusedCommands true
"

-- In the editor, the linter does not flag the last `open`, since the file may not be finished. It
-- still flags the section.
/--
warning: These commands are unused:
  section
  variable (n : Nat)
  end

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
namespace A
theorem X : True := trivial
variable (m : Nat)
open Nat
<end of file>
-/
#guard_msgs in
run_cmd lint (inServer := true) "namespace A
theorem X : True := trivial
variable (m : Nat)
section
variable (n : Nat)
end
open Nat
"

/-! ## Blank lines and comments -/

-- The edit keeps the comment after the block and one of the two blank lines around the block. The
-- second block is at the end of the file, so its edit does not leave a blank line there.
/--
warning: These commands are unused:
  section
  open Nat
  end

Hint: Their scope ends before another command could use them.
  [apply] Remove the unused commands

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
warning: This command is unused:
  open Nat

Hint: Its scope ends before another command could use it.
  [apply] Remove the unused command

Note: This linter can be disabled with `set_option linter.unusedCommands false`
---
info: After the edit:
theorem X : True := trivial

-- A comment about `Y`.
theorem Y : True := trivial
<end of file>
-/
#guard_msgs (whitespace := exact) in
run_cmd lint "theorem X : True := trivial

section

open Nat

end

-- A comment about `Y`.
theorem Y : True := trivial

open Nat
"

/-! ## Syntax errors -/

-- Lean cannot parse the command inside the section, but the section is not empty.
#guard_msgs in
run_cmd lint "section
thoerem X : True := trivial
end
"

/-! ## The option -/

set_option linter.unusedCommands false in
#guard_msgs in
run_cmd lint "section
end
theorem X : True := trivial
"
