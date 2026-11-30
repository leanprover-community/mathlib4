module
import Mathlib

variable {K : Type*} [Field K] {x : K}

set_option maxHeartbeats 1000 in -- uses about 850 as of 2025-09-10
/--
error: failed to synthesize
  Lean.Grind.NoNatZeroDivisors K

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Lean.Grind.NoNatZeroDivisors K

set_option maxHeartbeats 3000 in -- uses about 2300 as of 2025-09-11
example : x ^ 3 * x ^ 42 = x ^ 45 := by grind

-- This one is dismally slow (~0.5s, 18_000 heartbeats). However it doesn't affect `grind` directly.
set_option maxHeartbeats 20_000 in
/--
error: failed to synthesize
  NoZeroSMulDivisors ℕ K

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth NoZeroSMulDivisors ℕ K

variable {d : Type*} in
set_option maxHeartbeats 5000 in -- uses about 2400 as of 2026-02-20,
                                 -- and then about 3200 as of 2026-03-04
                                 -- and then about 4400 as of 2026-03-10
/--
error: failed to synthesize
  Lean.Grind.OrderedAdd (Submodule ℂ (WithLp 2 (d → ℂ)))

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Lean.Grind.OrderedAdd (Submodule ℂ (WithLp 2 (d → ℂ)))

/-!
The instances that let a subobject act through the ambient ring (`IntermediateField.instModuleSubtypeMem`,
`Subfield.instModuleSubtypeMem`, `Subalgebra.moduleLeft` and their `MulAction`-style siblings) have
low priority. At the default priority, `Module F N` below first tries the ambient path and has to
refute `Module ℂ N`, a failing search through the normed-space instances that runs over the
default `synthInstance.maxHeartbeats`, before it finds `Submodule.module`.
-/

section AmbientAction

variable (F : IntermediateField ℚ ℂ) (R : Type) [CommRing R] [Algebra F R]
    (B : Subalgebra F R) (N : Submodule F B)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 50000 in -- uses about 11500 as of 2026-11-30
noncomputable example : Module F N := inferInstance

set_option maxSynthPendingDepth 3 in
/-- info: N.module -/
#guard_msgs in
#synth Module F N

-- The search tries `Submodule.module` right after `Semiring.toModule`, without the ambient path.
set_option maxSynthPendingDepth 3 in
/--
trace: [Meta.synthInstance] ✅️ Module ↥F ↥N
  [Meta.synthInstance] ✅️ new goal Module ↥F ↥N
  [Meta.synthInstance.apply] ❌️ apply @Semiring.toModule to Module ↥F ↥N
    [Meta.synthInstance.tryResolve] ❌️ Module ↥F ↥N ≟ Module ?_ ?_
  [Meta.synthInstance.apply] ✅️ apply @Submodule.module to Module ↥F ↥N
    [Meta.synthInstance.tryResolve] ✅️ Module ↥F ↥N ≟ Module ↥F ↥N
    [Meta.synthInstance.answer] ✅️ Module ↥F ↥N
  [Meta.synthInstance] result N.module
-/
#guard_msgs in
noncomputable example : Module F N := by
  set_option trace.Meta.synthInstance true in
  set_option trace.Meta.synthInstance.instances false in
  exact inferInstance

end AmbientAction

section AmbientAction

variable (F : Subfield ℂ) (R : Type) [CommRing R] [Algebra F R]
    (B : Subalgebra F R) (N : Submodule F B)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 6000 in -- uses about 1400 as of 2026-11-30
noncomputable example : Module F N := inferInstance

end AmbientAction

section AmbientAction

variable (p : ℕ) [Fact p.Prime] (O : Subalgebra ℚ_[p] (PadicAlgCl p))
    (R : Type) [CommRing R] [Algebra O R] (A : Subalgebra O R)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 60000 in -- uses about 12100 as of 2026-11-30
noncomputable example : Module O A := inferInstance

end AmbientAction
