/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

import Mathlib.Tactic.Linter.SuperfluousExpose

set_option linter.superfluousExpose true

/-! The inner public section inherits `@[expose]`. Removing the outer attribute would also
hide the body of the explicitly public definition, so the linter must not fire. -/

@[expose] section

namespace SuperfluousExposeTest.ExposeOnNonPublic

public def keeper : Nat := 1

public section

theorem trivial_proof : True := trivial

#guard_msgs in
end

end SuperfluousExposeTest.ExposeOnNonPublic

end
