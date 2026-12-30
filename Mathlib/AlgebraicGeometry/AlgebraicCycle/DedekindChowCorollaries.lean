module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.ClassGroupIso

/-!
  # PMP 3 — Downstream Corollaries of `WeilChowGroup R ≃+ Additive (ClassGroup R)`
  1. **PID Vanishing (Smoke Test):** `Subsingleton (WeilChowGroup R)` for any PID `R`,
     including `ℤ` and `ℚ[t]`.
  2. **Number Field Finiteness:** `Finite (WeilChowGroup (𝓞 K))` for any number field `K`,
     transported from `Fintype (ClassGroup (𝓞 K))` via `weilChowGroupEquivClassGroup`.

  Scope: codimension one throughout. Pullback is defined for injective ring homomorphisms
  of Dedekind domains, where torsion-freeness gives flatness. Pushforward is defined for
  finite extensions only. Nothing here covers `CHⁱ` for `i > 1`.
-/

@[expose] public section

namespace PMP3

open IsDedekindDomain

/-- **1. PID Vanishing:** `CH¹(Spec R) = 0` for any principal ideal domain `R`. -/
theorem weilChowGroup_subsingleton_of_pid (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : Subsingleton (WeilChowGroup R) := by
  have : Subsingleton (Additive (ClassGroup R)) := ⟨fun x y => by
    apply Additive.toMul.injective
    have h1 : ∀ z : ClassGroup R, z = 1 := fun z => by
      obtain ⟨I, hI⟩ := QuotientGroup.mk'_surjective _ (ClassGroup.equiv (FractionRing R) z)
      have hz : ClassGroup.mk (FractionRing R) I = z :=
        (ClassGroup.equiv (FractionRing R)).injective (by
          rw [ClassGroup.equiv_mk, ← hI]; congr 1; ext a; simp)
      rw [← hz]
      exact ClassGroup.mk_eq_one_iff.mpr (by infer_instance)
    rw [h1 (Additive.toMul x), h1 (Additive.toMul y)]⟩
  exact (weilChowGroupEquivClassGroup R).toEquiv.subsingleton

/-- Smoke test: `CH¹(Spec ℤ) = 0`. -/
example : Subsingleton (WeilChowGroup ℤ) :=
  weilChowGroup_subsingleton_of_pid ℤ

/-- Smoke test: `CH¹(Spec ℚ[t]) = 0`. -/
example : Subsingleton (WeilChowGroup (Polynomial ℚ)) :=
  weilChowGroup_subsingleton_of_pid (Polynomial ℚ)

/-- **2. Number Field Finiteness:** `CH¹(Spec 𝓞_K)` is finite for any number field `K`. -/
theorem weilChowGroup_finite_of_numberField (K : Type*) [Field K] [NumberField K] :
    Finite (WeilChowGroup (NumberField.RingOfIntegers K)) :=
  Equiv.finite_iff (weilChowGroupEquivClassGroup (NumberField.RingOfIntegers K)).toEquiv |>.mpr
    inferInstance

end PMP3
