/-
Copyright (c) 2024 Brendan Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brendan Murphy
-/
module

public import Mathlib.Data.Fin.VecNotation

set_option doc.verso.suggestions false

/-! # Function types of a given heterogeneous arity

This provides `Function.FromTypes`, such that `FromTypes ![α, β] τ = α → β → τ`.
Note that it is often preferable to use `((i : Fin n) → p i) → τ` in place of `FromTypes p τ`.

## Main definitions

* `Function.FromTypes p τ`: `n`-ary function `p 0 → p 1 → ... → p (n - 1) → β`.
-/

@[expose] public section

universe u

namespace Function

open Matrix (vecCons vecHead vecTail vecEmpty)

set_option linter.style.whitespace false in -- manual alignment is not recognised
/-- The type of `n`-ary functions `p 0 → p 1 → ... → p (n - 1) → τ`. -/
def FromTypes : {n : ℕ} → (Fin n → Type u) → Type u → Type u
  | 0    , _, τ => τ
  | n + 1, p, τ => vecHead p → @FromTypes n (vecTail p) τ

theorem fromTypes_zero (p : Fin 0 → Type u) (τ : Type u) : FromTypes p τ = τ := rfl

theorem fromTypes_nil (τ : Type u) : FromTypes ![] τ = τ := fromTypes_zero ![] τ

-- prefer `fromTypes_cons` when it (syntactically) applies
theorem fromTypes_succ {n} (p : Fin (n + 1) → Type u) (τ : Type u) :
    FromTypes p τ = (vecHead p → FromTypes (vecTail p) τ) := rfl

theorem fromTypes_cons {n} (α : Type u) (p : Fin n → Type u) (τ : Type u) :
    FromTypes (vecCons α p) τ = (α → FromTypes p τ) := fromTypes_succ _ τ

/-- The definitional equality between `0`-ary heterogeneous functions into `τ` and `τ`. -/
@[simps!]
def fromTypesZeroEquiv (p : Fin 0 → Type u) (τ : Type u) :
    FromTypes p τ ≃ τ := Equiv.refl _

@[deprecated (since := "2026-12-21")]
alias fromTypes_zero_equiv := fromTypesZeroEquiv

@[deprecated (since := "2026-12-21")]
alias fromTypes_zero_equiv_apply := fromTypesZeroEquiv_apply

@[deprecated (since := "2026-12-21")]
alias fromTypes_zero_equiv_symm_apply := fromTypesZeroEquiv_symm_apply

/-- The definitional equality between `![]`-ary heterogeneous functions into `τ` and `τ`. -/
@[simps!]
def fromTypesNilEquiv (τ : Type u) : FromTypes ![] τ ≃ τ :=
  fromTypesZeroEquiv ![] τ

@[deprecated (since := "2026-12-21")]
alias fromTypes_nil_equiv := fromTypesNilEquiv

@[deprecated (since := "2026-12-21")]
alias fromTypes_nil_equiv_apply := fromTypesNilEquiv_apply

@[deprecated (since := "2026-12-21")]
alias fromTypes_nil_equiv_symm_apply := fromTypesNilEquiv_symm_apply

/-- The definitional equality between `p`-ary heterogeneous functions into `τ`
  and function from `vecHead p` to `(vecTail p)`-ary heterogeneous functions into `τ`. -/
@[simps!]
def fromTypesSuccEquiv {n} (p : Fin (n + 1) → Type u) (τ : Type u) :
    FromTypes p τ ≃ (vecHead p → FromTypes (vecTail p) τ) := Equiv.refl _

@[deprecated (since := "2026-12-21")]
alias fromTypes_succ_equiv := fromTypesSuccEquiv

@[deprecated (since := "2026-12-21")]
alias fromTypes_succ_equiv_apply := fromTypesSuccEquiv_apply

@[deprecated (since := "2026-12-21")]
alias fromTypes_succ_equiv_symm_apply := fromTypesSuccEquiv_symm_apply

/-- The definitional equality between `(vecCons α p)`-ary heterogeneous functions into `τ`
  and function from `α` to `p`-ary heterogeneous functions into `τ`. -/
@[simps!]
def fromTypesConsEquiv {n} (α : Type u) (p : Fin n → Type u) (τ : Type u) :
    FromTypes (vecCons α p) τ ≃ (α → FromTypes p τ) := fromTypesSuccEquiv _ _

@[deprecated (since := "2026-12-21")]
alias fromTypes_cons_equiv := fromTypesConsEquiv

@[deprecated (since := "2026-12-21")]
alias fromTypes_cons_equiv_apply := fromTypesConsEquiv_apply

@[deprecated (since := "2026-12-21")]
alias fromTypes_cons_equiv_symm_apply := fromTypesConsEquiv_symm_apply

namespace FromTypes

set_option linter.style.whitespace false in -- manual alignment is not recognised
/-- Constant `n`-ary function with value `t`. -/
def const : {n : ℕ} → (p : Fin n → Type u) → {τ : Type u} → (t : τ) → FromTypes p τ
  | 0,     _, _, t => t
  | n + 1, p, τ, t => fun _ => @const n (vecTail p) τ t

@[simp]
theorem const_zero (p : Fin 0 → Type u) {τ : Type u} (t : τ) : const p t = t :=
  rfl

@[simp]
theorem const_succ {n} (p : Fin (n + 1) → Type u) {τ : Type u} (t : τ) :
    const p t = fun _ => const (vecTail p) t := rfl

theorem const_succ_apply {n} (p : Fin (n + 1) → Type u) {τ : Type u} (t : τ)
    (x : p 0) : const p t x = const (vecTail p) t := rfl

instance inhabited {n} {p : Fin n → Type u} {τ} [Inhabited τ] :
    Inhabited (FromTypes p τ) := ⟨const p default⟩

end FromTypes

end Function
