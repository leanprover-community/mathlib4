module
public import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

@[expose] public section

/-- Test that `recall` works inside a `module` file. -/
def recallModuleTest := 42

recall recallModuleTest := 42

recall recallModuleTest : Nat
