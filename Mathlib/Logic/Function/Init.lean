/-
Copyright (c) 2026 Wrenna Robson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wrenna Robson
-/
module

public import Mathlib.Init

/-!
# Dependent composition, pairing, and diagonal for functions

This file develops a small API around pairing and diagonal maps on (possibly dependent) functions,
living in the `Function` namespace so that dot notation is available.

## Main definitions

* `Function.dcomp` (notation `∘'`): dependent composition of functions.
* `Function.prod` (notation `×ᶠ`): given `f : ∀ i, α i` and `g : ∀ i, β i`, the pointwise pair
  `fun i ↦ (f i, g i)`.
* `Function.fstComp`, `Function.sndComp`: the two components of a function `h : ∀ i, α i × β i`,
  inverse to `Function.prod`.
* `Function.diag` with notation `△`, so that the diagonal `△(a) = (a, a)`.
* `Function.prodMap`: `Prod.map` re-exposed under `Function` so that `f.prodMap g` works via dot
  notation.

This file should not depend on anything defined in Mathlib (other than notation), so that it can
be upstreamed to Batteries or the Lean standard library easily.
-/

@[expose] public section

namespace Function

/- ### Dependent composition -/

/-- Composition of dependent functions: `(f ∘' g) x = f (g x)`, where type of `g x` depends on `x`
and type of `f (g x)` depends on `x` and `g x`. -/
@[inline, reducible]
def dcomp {ι} {β : ι → Sort*} {φ : ∀ {x : ι}, β x → Sort*} (f : ∀ {x : ι} (y : β x), φ y)
    (g : ∀ x, β x) : ∀ x, φ (g x) := fun x => f (g x)

@[inherit_doc] infixr:80 " ∘' " => Function.dcomp

section DComp

variable {ι} {β : ι → Sort*} {φ : ∀ {i : ι}, β i → Sort*} (f : ∀ {i : ι} (y : β i), φ y)
    (g : ∀ i, β i) (i : ι)

theorem dcomp_def : @f ∘' g = fun i => f (g i) := rfl

theorem dcomp_apply : dcomp @f g i = f (g i) := rfl

@[simp] theorem dcomp_eq_comp {α β γ} (f : β → γ) (g : α → β) : f ∘' g = f ∘ g := rfl

end DComp

/- ### Product of (dependent) functions -/

/-- Product of functions: `(f ×ᶠ g) i = (f i, g i)`, where the types of `f i` and `g i`
may depend on `i`. -/
@[inline] protected def prod {ι} {α β : ι → Type*} (f : ∀ i, α i) (g : ∀ i, β i) :
    (i : ι) → α i × β i := fun i => Prod.mk (f i) (g i)

@[inherit_doc] infixr:95 " ×ᶠ " => Function.prod

/-- The first component of a map into a product. -/
@[inline] def fstComp {ι} {α β : ι → Type*} (h : (i : ι) → α i × β i) := (h ·|>.1)

@[inherit_doc] postfix:max "₍₁₎" => fstComp

/-- The second component of a map into a product. -/
@[inline] def sndComp {ι} {α β : ι → Type*} (h : (i : ι) → α i × β i) := (h ·|>.2)

@[inherit_doc] postfix:max "₍₂₎" => sndComp

section

variable {ι κ} {α β : ι → Type*} (f f' : ∀ i, α i) (g g' : ∀ i, β i) (h : ∀ i, α i × β i)
  (i : ι)

@[simp, grind =] protected theorem prod_apply : (f ×ᶠ g) i = (f i, g i) := rfl
@[simp, grind =] theorem fstComp_apply : h₍₁₎ i = (h i).1 := rfl
@[simp, grind =] theorem sndComp_apply : h₍₂₎ i = (h i).2 := rfl

theorem prod_def : f ×ᶠ g = fun i => (f i, g i) := rfl

theorem fst_dcomp : Prod.fst ∘' h = h₍₁₎ := rfl
theorem snd_dcomp : Prod.snd ∘' h = h₍₂₎ := rfl

@[simp, grind! .] theorem fstComp_prod {f : ∀ i, α i} {g : ∀ i, β i} :
    (f ×ᶠ g)₍₁₎ = f := by grind
@[simp, grind! .] theorem sndComp_prod {f : ∀ i, α i} {g : ∀ i, β i} :
    (f ×ᶠ g)₍₂₎ = g := rfl
@[simp, grind! .] theorem fstComp_prod_sndComp {h : ∀ i, α i × β i} :
  h₍₁₎ ×ᶠ h₍₂₎ = h := rfl

theorem fstComp_sndComp_ext {h h' : ∀ i, α i × β i} (H₁ : h₍₁₎ = h'₍₁₎)
    (H₂ : h₍₂₎ = h'₍₂₎) : h = h' := by grind

theorem fstComp_sndComp_ext_iff {h h' : ∀ i, α i × β i} :
    h = h' ↔ h₍₁₎ = h'₍₁₎ ∧ h₍₂₎ = h'₍₂₎ := by grind

theorem left_eq_of_prod_eq (H : f ×ᶠ g = f' ×ᶠ g') : f = f' := by grind
theorem right_eq_of_prod_eq (H : f ×ᶠ g = f' ×ᶠ g') : g = g' := by grind

@[simp] theorem prod_inj {f f' : ∀ i, α i} {g g' : ∀ i, β i} :
    f ×ᶠ g = f' ×ᶠ g' ↔ f = f' ∧ g = g' := by grind

theorem prod_eq_iff : f ×ᶠ g = h ↔ f = h₍₁₎ ∧ g = h₍₂₎ := by grind
theorem eq_prod_iff : h = f ×ᶠ g ↔ h₍₁₎ = f ∧ h₍₂₎ = g := by grind

theorem prod_dcomp (h : κ → ι) : (f ×ᶠ g) ∘' h = (f ∘' h) ×ᶠ (g ∘' h) := rfl

theorem dcomp_prod_dcomp {γ : ∀ {i : ι}, α i → Type*} {δ : ∀ {i : ι}, β i → Type*}
    (h : ∀ {i : ι}, (a : α i) → γ a) (k : ∀ {i : ι}, (b : β i) → δ b) :
    (h ∘' f) ×ᶠ (k ∘' g) = (h ∘' Prod.fst) ×ᶠ (k ∘' Prod.snd) ∘' f ×ᶠ g := rfl

@[simp] theorem swap_dcomp_prod : Prod.swap ∘' (f ×ᶠ g) = g ×ᶠ f := rfl

end

section

variable {ι : Type*} {α β : ι → Type*}

theorem leftInverse_uncurry_prod_fstComp_prod_sndComp :
    LeftInverse Function.prod.uncurry (fstComp (α := α) ×ᶠ sndComp (β := β)) := by
  simp [LeftInverse]

theorem rightInverse_uncurry_prod_fstComp_prod_sndComp :
    RightInverse Function.prod.uncurry (fstComp (α := α) ×ᶠ sndComp (β := β)) := by
  simp [RightInverse, LeftInverse]

theorem uncurry_prod_injective : (Function.prod (α := α) (β := β)).uncurry.Injective :=
  rightInverse_uncurry_prod_fstComp_prod_sndComp.injective

theorem uncurry_prod_surjective : (Function.prod (α := α) (β := β)).uncurry.Surjective :=
  RightInverse.surjective leftInverse_uncurry_prod_fstComp_prod_sndComp

end

section

variable {α β γ δ : Type*} {ι κ : Sort*} (f : ι → α) (g : ι → β)
  (a : α) (b : β) (p : α × β)

theorem fst_comp (h : ι → α × β) : Prod.fst ∘ h = h₍₁₎ := rfl
theorem snd_comp (h : ι → α × β) : Prod.snd ∘ h = h₍₂₎ := rfl

theorem prod_ext_iff {h h' : ι → α × β} :
    h = h' ↔ Prod.fst ∘ h = Prod.fst ∘ h' ∧ Prod.snd ∘ h = Prod.snd ∘ h' :=
  fstComp_sndComp_ext_iff

@[simp] theorem fst_comp_prod : Prod.fst ∘ (f ×ᶠ g) = f := rfl
@[simp] theorem snd_comp_prod : Prod.snd ∘ (f ×ᶠ g) = g := rfl

@[simp] theorem prod_fst_comp_snd_comp (h : ι → α × β) :
    (Prod.fst ∘ h) ×ᶠ (Prod.snd ∘ h) = h := rfl

@[simp] theorem fstComp_mk : (Prod.mk a : β → α × β)₍₁₎ = const β a := rfl
@[simp] theorem sndComp_mk : (Prod.mk a : β → α × β)₍₂₎ = id := rfl

@[simp] theorem fstComp_mk_flip : ((Prod.mk · b) : α → α × β)₍₁₎ = id := rfl
@[simp] theorem sndComp_mk_flip : ((Prod.mk · b) : α → α × β)₍₂₎ = const α b := rfl

@[simp] theorem prod_fst_snd : (Prod.fst : _ → α) ×ᶠ (Prod.snd : _ → β) = id := rfl
@[simp] theorem prod_snd_fst : (Prod.snd : _ → β) ×ᶠ (Prod.fst : _ → α) = .swap := rfl

@[simp] theorem prod_const_const : const ι a ×ᶠ const ι b = const ι (a, b) := rfl

theorem const_prod : const ι p = (const ι p.1) ×ᶠ (const ι p.2) := rfl

theorem prod_comp (h : κ → ι) : (f ×ᶠ g) ∘ h = (f ∘ h) ×ᶠ (g ∘ h) := rfl

theorem comp_prod_comp (h : α → γ) (k : β → δ) :
    (h ∘ f) ×ᶠ (k ∘ g) = (h ∘ Prod.fst) ×ᶠ (k ∘ Prod.snd) ∘ f ×ᶠ g := rfl

@[simp] theorem prod_comp_fst_comp_snd {α₁ α₂ β₁ β₂} (f : α₁ → α₂) (g : β₁ → β₂) :
    (f ∘ Prod.fst) ×ᶠ (g ∘ Prod.snd) = Prod.map f g := rfl

@[simp] theorem map_comp_prod (h : α → γ) (k : β → δ) :
    Prod.map h k ∘ f ×ᶠ g = (h ∘ f) ×ᶠ (k ∘ g) := rfl

theorem prod_comp_prod (h : α × β → γ) (k : α × β → δ) :
    (h ×ᶠ k) ∘ (f ×ᶠ g) = (h ∘ (f ×ᶠ g)) ×ᶠ (k ∘ (f ×ᶠ g)) := rfl

@[simp] theorem swap_comp_prod : Prod.swap ∘ (f ×ᶠ g) = g ×ᶠ f := rfl

end

/- ### The diagonal map -/

/-- The diagonal map into `Prod`. -/
@[inline] protected def diag {α} : α → α × α := fun a : α ↦ (a, a)

@[inherit_doc] notation:max "△(" x:max ")" => Function.diag x

section

variable {α β γ} (f : α → β) (g : α → γ) (a : α)

theorem diag_def : Function.diag = fun a : α ↦ (a, a) := rfl

@[simp, grind =] theorem diag_apply : △(a) = (a, a) := rfl

@[simp] theorem prod_id_id : id ×ᶠ id = Function.diag (α := α) := rfl
@[simp] theorem fstComp_diag : (Function.diag (α := α))₍₁₎ = id := rfl
@[simp] theorem sndComp_diag : (Function.diag (α := α))₍₂₎ = id := rfl
@[simp] theorem fst_comp_diag : Prod.fst ∘ Function.diag = @id α := rfl
@[simp] theorem snd_comp_diag : Prod.snd ∘ Function.diag = @id α := rfl

@[simp] theorem diag_comp : Function.diag ∘ f = f ×ᶠ f := rfl

@[simp] theorem map_comp_diag : Prod.map f g ∘ Function.diag = f ×ᶠ g := rfl

theorem diag_injective : Injective (α := α) Function.diag := fun _ _ => congrArg Prod.fst

theorem fst_diag_eq_snd_diag : △(a).1 = △(a).2 := rfl

theorem eq_diag_fst_of_fst_eq_snd {p : α × α} (hp : p.1 = p.2) : p = △(p.1) := by
  simp [Prod.ext_iff, hp]

theorem eq_diag_snd_of_fst_eq_snd {p : α × α} (hp : p.1 = p.2) : p = △(p.2) := by
  simp [Prod.ext_iff, hp]

@[simp] theorem swap_comp_diag : Prod.swap ∘ Function.diag = Function.diag (α := α) := rfl

end

/-- Dot-notation alias for `Prod.map`. Collapses to `Prod.map` under `simp` via
`prodMap_eq_prod_map`, so existing `Prod.map` API applies unchanged. -/
@[inline] def prodMap {α₁ α₂ β₁ β₂} (f : α₁ → α₂) (g : β₁ → β₂) : α₁ × β₁ → α₂ × β₂ :=
  (f ∘ Prod.fst) ×ᶠ (g ∘ Prod.snd)

section

variable {α₁ α₂ α₃ β₁ β₂ β₃} (f f₁ : α₁ → α₂) (f₂ : α₂ → α₃) (g g₁ : β₁ → β₂) (g₂ : β₂ → β₃)
    (p : α₁ × β₁)

theorem prodMap_apply : f.prodMap g p = (f p.1, g p.2) := rfl

theorem prodMap_comp : f₂.prodMap g₂ ∘ f₁.prodMap g₁ = (f₂ ∘ f₁).prodMap (g₂ ∘ g₁) := rfl

@[simp] theorem prodMap_id : (id : α₁ → α₁).prodMap (id : β₁ → β₁) = id := rfl

@[simp, grind =]
theorem prodMap_eq_prod_map : f.prodMap g = Prod.map f g := rfl

end

end Function
