/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Callum Sutton, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.Common

/-!
# Monoids of endomorphisms, groups of automorphisms

This file defines
* the endomorphism monoid structure on `Function.End α := α → α`
* the endomorphism monoid structure on `Monoid.End M := M →* M` and `AddMonoid.End M := M →+ M`
* the automorphism group structure on `Equiv.Perm α := α ≃ α`
* the automorphism group structure on `MulAut M := M ≃* M` and `AddAut M := M ≃+ M`.
* `Equiv.Perm.IsSwap`: `f = swap x y` for `x ≠ y`.

## Implementation notes

The definition of multiplication in the endomorphism monoids and automorphism groups agrees with
function composition, and multiplication in `CategoryTheory.End`, but not with
`CategoryTheory.comp`.

## Tags

end monoid, aut group
-/

@[expose] public section

assert_not_exists HeytingAlgebra MonoidWithZero MulAction RelIso

variable {A M G α β γ : Type*}

/-! ### Type endomorphisms -/

variable (α) in
/-- The monoid of endomorphisms.

Note that this is generalized by `CategoryTheory.End` to categories other than `Type u`. -/
protected def Function.End := α → α

instance : Monoid (Function.End α) where
  one := id
  mul := (· ∘ ·)
  mul_assoc _ _ _ := rfl
  mul_one _ := rfl
  one_mul _ := rfl
  npow n f := f^[n]
  npow_succ _ _ := Function.iterate_succ _ _

instance : Inhabited (Function.End α) := ⟨1⟩

/-! ### Monoid endomorphisms -/

namespace Equiv.Perm

attribute [to_additive_dont_translate] Perm Equiv

instance instOne : One (Perm α) where one := Equiv.refl _
instance instMul : Mul (Perm α) where mul f g := Equiv.trans g f
instance instInv : Inv (Perm α) where inv := Equiv.symm
instance instPowNat : Pow (Perm α) ℕ where
  pow f n := ⟨f^[n], f.symm^[n], f.left_inv.iterate _, f.right_inv.iterate _⟩

instance permGroup : Group (Perm α) where
  mul_assoc _ _ _ := (trans_assoc _ _ _).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := self_trans_symm
  npow n f := f ^ n
  npow_succ _ _ := coe_fn_injective <| Function.iterate_succ _ _
  zpow := zpowRec fun n f ↦ f ^ n
  zpow_succ' _ _ := coe_fn_injective <| Function.iterate_succ _ _

@[simp]
theorem default_eq : (default : Perm α) = 1 :=
  rfl

/-- The permutation of a type is equivalent to the units group of the endomorphisms monoid of this
type. -/
@[simps]
def equivUnitsEnd : Perm α ≃* Units (Function.End α) where
  toFun e := ⟨⇑e, ⇑e.symm, e.self_comp_symm, e.symm_comp_self⟩
  invFun u :=
    ⟨(u : Function.End α), (↑u⁻¹ : Function.End α), congr_fun u.inv_val, congr_fun u.val_inv⟩
  map_mul' _ _ := rfl

/-- Lift a monoid homomorphism `f : G →* Function.End α` to a monoid homomorphism
`f : G →* Equiv.Perm α`. -/
@[simps!]
def _root_.MonoidHom.toHomPerm {G : Type*} [Group G] (f : G →* Function.End α) : G →* Perm α :=
  equivUnitsEnd.symm.toMonoidHom.comp f.toHomUnits

theorem mul_apply (f g : Perm α) (x) : (f * g) x = f (g x) :=
  rfl

theorem one_apply (x) : (1 : Perm α) x = x :=
  rfl

@[pull_end, push_end ←]
theorem one_def : (1 : Perm α) = Equiv.refl α :=
  rfl

@[pull_end, push_end ←]
theorem mul_def (f g : Perm α) : f * g = g.trans f :=
  rfl

@[pull_end, push_end ←]
theorem inv_def (f : Perm α) : f⁻¹ = f.symm :=
  rfl

@[simp] lemma coe_inv (f : Perm α) : ⇑f⁻¹ = ⇑f.symm := rfl

@[simp, norm_cast] lemma coe_one : ⇑(1 : Perm α) = id := rfl

@[simp, norm_cast] lemma coe_mul (f g : Perm α) : ⇑(f * g) = f ∘ g := rfl

@[norm_cast] lemma coe_pow (f : Perm α) (n : ℕ) : ⇑(f ^ n) = f^[n] := rfl

@[pull_end ←, push_end]
lemma iterate_eq_pow (f : Perm α) (n : ℕ) : f^[n] = ⇑(f ^ n) := rfl

theorem eq_inv_iff_eq {f : Perm α} {x y : α} : x = f⁻¹ y ↔ f x = y :=
  f.eq_symm_apply

theorem inv_eq_iff_eq {f : Perm α} {x y : α} : f⁻¹ x = y ↔ x = f y :=
  f.symm_apply_eq

section PowApply

variable {f : Perm α}

theorem pow_apply_eq_self_of_apply_eq_self {x : α} (hfx : f x = x) : ∀ n : ℕ, (f ^ n) x = x
  | 0 => rfl
  | n + 1 => by rw [pow_succ, mul_apply, hfx, pow_apply_eq_self_of_apply_eq_self hfx n]

theorem zpow_apply_eq_self_of_apply_eq_self {x : α} (hfx : f x = x) : ∀ n : ℤ, (f ^ n) x = x
  | (n : ℕ) => pow_apply_eq_self_of_apply_eq_self hfx n
  | Int.negSucc n => by rw [zpow_negSucc, inv_eq_iff_eq, pow_apply_eq_self_of_apply_eq_self hfx]

theorem pow_apply_eq_of_apply_apply_eq_self {x : α} (hffx : f (f x) = x) :
    ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x
  | 0 => Or.inl rfl
  | n + 1 =>
    (pow_apply_eq_of_apply_apply_eq_self hffx n).elim
      (fun h => Or.inr (by rw [pow_succ', mul_apply, h]))
      fun h => Or.inl (by rw [pow_succ', mul_apply, h, hffx])

theorem zpow_apply_eq_of_apply_apply_eq_self {x : α} (hffx : f (f x) = x) :
    ∀ i : ℤ, (f ^ i) x = x ∨ (f ^ i) x = f x
  | (n : ℕ) => pow_apply_eq_of_apply_apply_eq_self hffx n
  | Int.negSucc n => by
    rw [zpow_negSucc, inv_eq_iff_eq, ← f.injective.eq_iff, ← mul_apply, ← pow_succ', eq_comm,
      inv_eq_iff_eq, ← mul_apply, ← pow_succ, @eq_comm _ x, or_comm]
    exact pow_apply_eq_of_apply_apply_eq_self hffx _

@[simp]
theorem apply_pow_apply_eq_iff (f : Perm α) (n : ℕ) {x : α} :
    f ((f ^ n) x) = (f ^ n) x ↔ f x = x := by
  rw [← mul_apply, Commute.self_pow f, mul_apply, apply_eq_iff_eq]

@[simp]
theorem apply_zpow_apply_eq_iff (f : Perm α) (n : ℤ) {x : α} :
    f ((f ^ n) x) = (f ^ n) x ↔ f x = x := by
  rw [← mul_apply, Commute.self_zpow f, mul_apply, apply_eq_iff_eq]

theorem zpow_apply_comm {α : Type*} (σ : Perm α) (m n : ℤ) {x : α} :
    (σ ^ m) ((σ ^ n) x) = (σ ^ n) ((σ ^ m) x) := by
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, zpow_mul_comm]

end PowApply

/-! Lemmas about mixing `Perm` with `Equiv`. Because we have multiple ways to express
`Equiv.refl`, `Equiv.symm`, and `Equiv.trans`, we want simp lemmas for every combination.
The assumption made here is that if you're using the group structure, you want to preserve it after
simp. -/

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem trans_one {α : Sort*} {β : Type*} (e : α ≃ β) : e.trans (1 : Perm β) = e :=
  Equiv.trans_refl e

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem mul_refl (e : Perm α) : e * Equiv.refl α = e :=
  Equiv.trans_refl e

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem one_symm : (1 : Perm α).symm = 1 :=
  rfl

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem refl_inv : (Equiv.refl α : Perm α)⁻¹ = 1 :=
  rfl

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem one_trans {α : Type*} {β : Sort*} (e : α ≃ β) : (1 : Perm α).trans e = e :=
  rfl

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem refl_mul (e : Perm α) : Equiv.refl α * e = e :=
  rfl

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem inv_trans_self (e : Perm α) : e⁻¹.trans e = 1 :=
  Equiv.symm_trans_self e

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem mul_symm (e : Perm α) : e * e.symm = 1 :=
  Equiv.symm_trans_self e

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem self_trans_inv (e : Perm α) : e.trans e⁻¹ = 1 :=
  Equiv.self_trans_symm e

@[deprecated "use `pull_end` simpset instead" (since := "2026-05-13")]
theorem symm_mul (e : Perm α) : e.symm * e = 1 :=
  Equiv.self_trans_symm e

/-! Lemmas about `Equiv.Perm.sumCongr` re-expressed via the group structure. -/

@[simp]
theorem sumCongr_mul {α β : Type*} (e : Perm α) (f : Perm β) (g : Perm α) (h : Perm β) :
    sumCongr e f * sumCongr g h = sumCongr (e * g) (f * h) :=
  sumCongr_trans g h e f

@[simp]
theorem sumCongr_inv {α β : Type*} (e : Perm α) (f : Perm β) :
    (sumCongr e f)⁻¹ = sumCongr e⁻¹ f⁻¹ :=
  rfl

@[simp]
theorem sumCongr_one {α β : Type*} : sumCongr (1 : Perm α) (1 : Perm β) = 1 :=
  sumCongr_refl

/-- `Equiv.Perm.sumCongr` as a `MonoidHom`, with its two arguments bundled into a single `Prod`.

This is particularly useful for its `MonoidHom.range` projection, which is the subgroup of
permutations which do not exchange elements between `α` and `β`. -/
@[simps]
def sumCongrHom (α β : Type*) : Perm α × Perm β →* Perm (α ⊕ β) where
  toFun a := sumCongr a.1 a.2
  map_one' := sumCongr_one
  map_mul' _ _ := (sumCongr_mul _ _ _ _).symm

theorem sumCongrHom_injective {α β : Type*} : Function.Injective (sumCongrHom α β) := by
  rintro ⟨⟩ ⟨⟩ h
  rw [Prod.mk_inj]
  constructor <;> ext i
  · simpa using congr($h (Sum.inl i))
  · simpa using congr($h (Sum.inr i))

@[simp]
theorem sumCongr_swap_one {α β : Type*} [DecidableEq α] [DecidableEq β] (i j : α) :
    sumCongr (Equiv.swap i j) (1 : Perm β) = Equiv.swap (Sum.inl i) (Sum.inl j) :=
  sumCongr_swap_refl i j

@[simp]
theorem sumCongr_one_swap {α β : Type*} [DecidableEq α] [DecidableEq β] (i j : β) :
    sumCongr (1 : Perm α) (Equiv.swap i j) = Equiv.swap (Sum.inr i) (Sum.inr j) :=
  sumCongr_refl_swap i j

/-! Lemmas about `Equiv.Perm.sigmaCongrRight` re-expressed via the group structure. -/

@[simp]
theorem sigmaCongrRight_mul {α : Type*} {β : α → Type*} (F : ∀ a, Perm (β a))
    (G : ∀ a, Perm (β a)) : sigmaCongrRight F * sigmaCongrRight G = sigmaCongrRight (F * G) :=
  rfl

@[simp]
theorem sigmaCongrRight_inv {α : Type*} {β : α → Type*} (F : ∀ a, Perm (β a)) :
    (sigmaCongrRight F)⁻¹ = sigmaCongrRight fun a => (F a)⁻¹ :=
  rfl

@[simp]
theorem sigmaCongrRight_one {α : Type*} {β : α → Type*} :
    sigmaCongrRight (1 : ∀ a, Equiv.Perm <| β a) = 1 :=
  rfl

/-- `Equiv.Perm.sigmaCongrRight` as a `MonoidHom`.

This is particularly useful for its `MonoidHom.range` projection, which is the subgroup of
permutations which do not exchange elements between fibers. -/
@[simps]
def sigmaCongrRightHom {α : Type*} (β : α → Type*) : (∀ a, Perm (β a)) →* Perm (Σ a, β a) where
  toFun := sigmaCongrRight
  map_one' := sigmaCongrRight_one
  map_mul' _ _ := (sigmaCongrRight_mul _ _).symm

theorem sigmaCongrRightHom_injective {α : Type*} {β : α → Type*} :
    Function.Injective (sigmaCongrRightHom β) := by
  intro x y h
  ext a b
  simpa using congr($h ⟨a, b⟩)

/-- `Equiv.Perm.subtypeCongr` as a `MonoidHom`. -/
@[simps]
def subtypeCongrHom (p : α → Prop) [DecidablePred p] :
    Perm { a // p a } × Perm { a // ¬p a } →* Perm α where
  toFun pair := Perm.subtypeCongr pair.fst pair.snd
  map_one' := Perm.subtypeCongr.refl
  map_mul' _ _ := (Perm.subtypeCongr.trans _ _ _ _).symm

theorem subtypeCongrHom_injective (p : α → Prop) [DecidablePred p] :
    Function.Injective (subtypeCongrHom p) := by
  rintro ⟨⟩ ⟨⟩ h
  rw [Prod.mk_inj]
  constructor <;> ext i <;> simpa using congr($h i)

/-- If `e` is also a permutation, we can write `permCongr`
completely in terms of the group structure. -/
@[simp]
theorem _root_.Equiv.permCongr_eq_mul (e p : Perm α) : e.permCongr p = e * p * e⁻¹ :=
  rfl

@[simp]
lemma _root_.Equiv.permCongr_mul (e : α ≃ β) (p q : Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q :=
  permCongr_trans e q p |>.symm

def _root_.Equiv.permCongrHom (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := e.permCongr
  map_mul' p q := e.permCongr_mul p q

attribute [inherit_doc Equiv.permCongr] Equiv.permCongrHom
extend_docs Equiv.permCongrHom after "This is `Equiv.permCongr` as a `MulEquiv`."

@[simp]
theorem _root_.Equiv.permCongrHom_symm (e : α ≃ β) :
    e.permCongrHom.symm = e.symm.permCongrHom :=
  rfl

@[simp]
theorem _root_.Equiv.permCongrHom_trans (e : α ≃ β) (e' : β ≃ γ) :
    e.permCongrHom.trans e'.permCongrHom = (e.trans e').permCongrHom :=
  rfl

@[simp]
lemma _root_.Equiv.permCongrHom_coe_equiv (e : α ≃ β) :
    (↑e.permCongrHom : Perm α ≃ Perm β) = e.permCongr :=
  rfl

@[simp]
lemma _root_.Equiv.permCongrHom_coe (e : α ≃ β) : ⇑e.permCongrHom = ⇑e.permCongr :=
  rfl

section ExtendDomain

/-! Lemmas about `Equiv.Perm.extendDomain` re-expressed via the group structure. -/

variable (e : Perm α) {p : β → Prop} [DecidablePred p] (f : α ≃ Subtype p)

@[simp]
theorem extendDomain_one : extendDomain 1 f = 1 :=
  extendDomain_refl f

@[simp]
theorem extendDomain_inv : (e.extendDomain f)⁻¹ = e⁻¹.extendDomain f :=
  rfl

@[simp]
theorem extendDomain_mul (e e' : Perm α) :
    e.extendDomain f * e'.extendDomain f = (e * e').extendDomain f :=
  extendDomain_trans _ _ _

/-- `extendDomain` as a group homomorphism -/
@[simps]
def extendDomainHom : Perm α →* Perm β where
  toFun e := extendDomain e f
  map_one' := extendDomain_one f
  map_mul' e e' := (extendDomain_mul f e e').symm

theorem extendDomainHom_injective : Function.Injective (extendDomainHom f) :=
  (injective_iff_map_eq_one (extendDomainHom f)).mpr fun e he =>
    ext fun x => f.injective <|
      Subtype.ext ((extendDomain_apply_image e f x).symm.trans (Perm.ext_iff.mp he (f x)))

@[simp]
theorem extendDomain_eq_one_iff {e : Perm α} {f : α ≃ Subtype p} : e.extendDomain f = 1 ↔ e = 1 :=
  (injective_iff_map_eq_one' (extendDomainHom f)).mp (extendDomainHom_injective f) e

@[simp]
lemma extendDomain_pow (n : ℕ) : (e ^ n).extendDomain f = e.extendDomain f ^ n :=
  map_pow (extendDomainHom f) _ _

@[simp]
lemma extendDomain_zpow (n : ℤ) : (e ^ n).extendDomain f = e.extendDomain f ^ n :=
  map_zpow (extendDomainHom f) _ _

end ExtendDomain

section Subtype

variable {p : α → Prop} {f : Perm α}

/-- If the permutation `f` fixes the subtype `{x // p x}`, then this returns the permutation
  on `{x // p x}` induced by `f`. -/
def subtypePerm (f : Perm α) (h : ∀ x, p (f x) ↔ p x) : Perm { x // p x } where
  toFun := fun x => ⟨f x, (h _).2 x.property⟩
  invFun := fun x => ⟨f⁻¹ x, (h (f⁻¹ x)).1 <| by simpa using x.property⟩
  left_inv _ := by simp
  right_inv _ := by simp

@[simp]
theorem subtypePerm_apply (f : Perm α) (h : ∀ x, p (f x) ↔ p x) (x : { x // p x }) :
    subtypePerm f h x = ⟨f x, (h _).2 x.property⟩ :=
  rfl

@[simp]
theorem subtypePerm_one (p : α → Prop) (h := fun _ => Iff.rfl) : @subtypePerm α p 1 h = 1 :=
  rfl

@[simp]
theorem subtypePerm_mul (f g : Perm α) (hf hg) :
    (f.subtypePerm hf * g.subtypePerm hg : Perm { x // p x }) =
      (f * g).subtypePerm fun _ => (hf _).trans <| hg _ :=
  rfl

set_option backward.privateInPublic true in
private theorem inv_aux : (∀ x, p (f x) ↔ p x) ↔ ∀ x, p (f⁻¹ x) ↔ p x :=
  f⁻¹.surjective.forall.trans <| by simp [Iff.comm]

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- See `Equiv.Perm.inv_subtypePerm`. -/
theorem subtypePerm_inv (f : Perm α) (hf) :
    f⁻¹.subtypePerm hf = (f.subtypePerm <| inv_aux.2 hf : Perm { x // p x })⁻¹ :=
  rfl

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- See `Equiv.Perm.subtypePerm_inv`. -/
@[simp]
theorem inv_subtypePerm (f : Perm α) (hf) :
    (f.subtypePerm hf : Perm { x // p x })⁻¹ = f⁻¹.subtypePerm (inv_aux.1 hf) :=
  rfl

set_option backward.privateInPublic true in
private theorem pow_aux (hf : ∀ x, p (f x) ↔ p x) : ∀ {n : ℕ} (x), p ((f ^ n) x) ↔ p x
  | 0, _ => Iff.rfl
  | _ + 1, _ => (pow_aux hf (f _)).trans (hf _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
@[simp]
theorem subtypePerm_pow (f : Perm α) (n : ℕ) (hf) :
    (f.subtypePerm hf : Perm { x // p x }) ^ n = (f ^ n).subtypePerm (pow_aux hf) := by
  induction n with
  | zero => simp
  | succ n ih => simp_rw [pow_succ', ih, subtypePerm_mul]

set_option backward.privateInPublic true in
private theorem zpow_aux (hf : ∀ x, p (f x) ↔ p x) : ∀ {n : ℤ} (x), p ((f ^ n) x) ↔ p x
  | Int.ofNat _ => pow_aux hf
  | Int.negSucc n => by
    rw [zpow_negSucc]
    exact pow_aux (inv_aux.1 hf)

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
@[simp]
theorem subtypePerm_zpow (f : Perm α) (n : ℤ) (hf) :
    (f.subtypePerm hf ^ n : Perm { x // p x }) = (f ^ n).subtypePerm (zpow_aux hf) := by
  cases n with
  | ofNat n => exact subtypePerm_pow _ _ _
  | negSucc n => simp only [zpow_negSucc, subtypePerm_pow, subtypePerm_inv]

variable [DecidablePred p] {a : α}

/-- The inclusion map of permutations on a subtype of `α` into permutations of `α`,
  fixing the other points. -/
def ofSubtype : Perm (Subtype p) →* Perm α where
  toFun f := extendDomain f (Equiv.refl (Subtype p))
  map_one' := Equiv.Perm.extendDomain_one _
  map_mul' f g := (Equiv.Perm.extendDomain_mul _ f g).symm

theorem ofSubtype_subtypePerm {f : Perm α} (h₁ : ∀ x, p (f x) ↔ p x) (h₂ : ∀ x, f x ≠ x → p x) :
    ofSubtype (subtypePerm f h₁) = f :=
  Equiv.ext fun x => by
    by_cases hx : p x
    · exact (subtypePerm f h₁).extendDomain_apply_subtype _ hx
    · rw [ofSubtype, MonoidHom.coe_mk, OneHom.coe_mk,
        Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
      exact not_not.mp fun h => hx (h₂ x (Ne.symm h))

theorem ofSubtype_apply_of_mem (f : Perm (Subtype p)) (ha : p a) : ofSubtype f a = f ⟨a, ha⟩ :=
  extendDomain_apply_subtype _ _ ha

@[simp]
theorem ofSubtype_apply_coe (f : Perm (Subtype p)) (x : Subtype p) : ofSubtype f x = f x :=
  Subtype.casesOn x fun _ => ofSubtype_apply_of_mem f

theorem ofSubtype_apply_of_not_mem (f : Perm (Subtype p)) (ha : ¬p a) : ofSubtype f a = a :=
  extendDomain_apply_not_subtype _ _ ha

theorem ofSubtype_apply_mem_iff_mem (f : Perm (Subtype p)) (x : α) :
    p ((ofSubtype f : α → α) x) ↔ p x :=
  if h : p x then by
    simpa only [h, iff_true, MonoidHom.coe_mk, ofSubtype_apply_of_mem f h] using (f ⟨x, h⟩).property
  else by simp [h, ofSubtype_apply_of_not_mem f h]

theorem ofSubtype_injective : Function.Injective (ofSubtype : Perm (Subtype p) → Perm α) := by
  intro x y h
  rw [Perm.ext_iff] at h ⊢
  intro a
  specialize h a
  rwa [ofSubtype_apply_coe, ofSubtype_apply_coe, SetCoe.ext_iff] at h

@[simp]
theorem subtypePerm_ofSubtype (f : Perm (Subtype p)) :
    f.ofSubtype.subtypePerm f.ofSubtype_apply_mem_iff_mem = f :=
  Equiv.ext fun x => Subtype.coe_injective (f.ofSubtype_apply_coe x)

theorem ofSubtype_subtypePerm_of_mem {p : α → Prop} [DecidablePred p]
    {g : Perm α} (hg : ∀ (x : α), p (g x) ↔ p x)
    {a : α} (ha : p a) : (ofSubtype (g.subtypePerm hg)) a = g a :=
  ofSubtype_apply_of_mem (g.subtypePerm hg) ha

theorem ofSubtype_subtypePerm_of_not_mem {p : α → Prop} [DecidablePred p]
    {g : Perm α} (hg : ∀ (x : α), p (g x) ↔ p x)
    {a : α} (ha : ¬ p a) : (ofSubtype (g.subtypePerm hg)) a = a :=
  ofSubtype_apply_of_not_mem (g.subtypePerm hg) ha

/-- Permutations on a subtype are equivalent to permutations on the original type that fix pointwise
the rest. -/
@[simps]
protected def subtypeEquivSubtypePerm (p : α → Prop) [DecidablePred p] :
    Perm (Subtype p) ≃ { f : Perm α // ∀ a, ¬p a → f a = a } where
  toFun f := ⟨ofSubtype f, fun _ => f.ofSubtype_apply_of_not_mem⟩
  invFun f :=
    (f : Perm α).subtypePerm fun _ =>
      ⟨Decidable.not_imp_not.1 fun hfa => (f.prop _ hfa).symm ▸ hfa,
        Decidable.not_imp_not.1 fun hfa ha => hfa <| f.val.injective (f.prop _ hfa).symm ▸ ha⟩
  left_inv := Equiv.Perm.subtypePerm_ofSubtype
  right_inv f :=
    Subtype.ext ((Equiv.Perm.ofSubtype_subtypePerm _) fun a => Not.decidable_imp_symm <| f.prop a)

theorem subtypeEquivSubtypePerm_apply_of_mem (f : Perm (Subtype p)) (h : p a) :
    (Perm.subtypeEquivSubtypePerm p f).val a = f ⟨a, h⟩ :=
  f.ofSubtype_apply_of_mem h

theorem subtypeEquivSubtypePerm_apply_of_not_mem (f : Perm (Subtype p)) (h : ¬p a) :
    ((Perm.subtypeEquivSubtypePerm p) f).val a = a :=
  f.ofSubtype_apply_of_not_mem h

end Subtype

section IsSwapOf

/-- `f.IsSwapOf x y` states that `f` is the transposition exchanging `x` and `y`: the two are
distinct, `f` swaps them, and `f` fixes every other element. -/
def IsSwapOf (f : Perm α) (x y : α) : Prop :=
  x ≠ y ∧ f x = y ∧ f y = x ∧ ∀ {z}, z ≠ x → z ≠ y → f z = z

variable {f g : Perm α} {x y : α}

theorem isSwapOf_def : f.IsSwapOf x y ↔
    x ≠ y ∧ f x = y ∧ f y = x ∧ ∀ {z}, z ≠ x → z ≠ y → f z = z := Iff.rfl

instance [DecidableEq α] [Decidable (∀ {z}, z ≠ x → z ≠ y → f z = z)] :
    Decidable (f.IsSwapOf x y) :=
  decidable_of_iff (x ≠ y ∧ f x = y ∧ f y = x ∧ ∀ z, z ≠ x → z ≠ y → f z = z) isSwapOf_def

/-- A permutation fixing everything outside `{x, y}` is either the identity or the swap of `x`
and `y`. -/
theorem eq_one_or_isSwapOf (h : ∀ {z}, z ≠ x → z ≠ y → f z = z) : f = 1 ∨ f.IsSwapOf x y :=
  (f.injective.eq_id_or_swap_of_apply_eq_of_ne_of_ne h).imp
    (DFunLike.coe_injective ·) fun ⟨hxy, hx, hy⟩ => ⟨hxy, hx, hy, h⟩

theorem isSwapOf_of_apply_ne_self_of_ne_one (h : ∀ {z}, z ≠ x → z ≠ y → f z = z) (hx : f ≠ 1) :
    f.IsSwapOf x y := (eq_one_or_isSwapOf h).resolve_left hx

theorem isSwapOf_of_apply_ne_self_left (h : ∀ {z}, z ≠ x → z ≠ y → f z = z) (hx : f x ≠ x) :
    f.IsSwapOf x y := isSwapOf_of_apply_ne_self_of_ne_one h <| (Equiv.congr_fun · x).mt hx

theorem isSwapOf_of_apply_ne_self_right (h : ∀ {z}, z ≠ x → z ≠ y → f z = z) (hy : f y ≠ y) :
    f.IsSwapOf x y := isSwapOf_of_apply_ne_self_of_ne_one h <| (Equiv.congr_fun · y).mt hy

theorem isSwapOf_iff_apply_ne_self_iff_eq_or_eq :
    f.IsSwapOf x y ↔ ∀ z, f z ≠ z ↔ z = x ∨ z = y := by
  grind [IsSwapOf, isSwapOf_of_apply_ne_self_left]

theorem isSwapOf_iff_apply_eq_iff_ne_and_ne :
    f.IsSwapOf x y ↔ ∀ z, f z = z ↔ z ≠ x ∧ z ≠ y := by
  grind [IsSwapOf, isSwapOf_of_apply_ne_self_left]

namespace IsSwapOf

theorem congr {f' x' y'} (h : f.IsSwapOf x y) (hf : f = f') (hx : x = x') (hy : y = y') :
    f'.IsSwapOf x' y' := hf ▸ hx ▸ hy ▸ h

@[grind →] theorem ne (h : f.IsSwapOf x y) : x ≠ y := h.left
@[grind →] theorem apply_left (h : f.IsSwapOf x y) : f x = y := h.right.left
@[grind →] theorem apply_right (h : f.IsSwapOf x y) : f y = x := h.right.right.left

@[grind =>] theorem apply_of_ne_of_ne (h : f.IsSwapOf x y) {z : α} :
    z ≠ x → z ≠ y → f z = z := h.right.right.right

theorem apply_of_apply_ne_of_apply_ne (h : f.IsSwapOf x y) {z : α} :
    f z ≠ x → f z ≠ y → f z = z := (f.injective <| h.apply_of_ne_of_ne · ·)

protected theorem symm (h : f.IsSwapOf x y) : f.IsSwapOf y x :=
  ⟨h.ne.symm, h.apply_right, h.apply_left, flip h.apply_of_ne_of_ne⟩

theorem eq_left_or_eq_right_or_apply_eq (h : f.IsSwapOf x y) (z) : z = x ∨ z = y ∨ f z = z := by
  rw [← or_assoc, or_iff_not_imp_left, not_or, and_imp]
  exact h.apply_of_ne_of_ne

theorem _root_.isSwapOf_comm : f.IsSwapOf x y ↔ f.IsSwapOf y x := ⟨IsSwapOf.symm, IsSwapOf.symm⟩

instance {f : Perm α} : Std.Symm f.IsSwapOf := ⟨@IsSwapOf.symm α f⟩

@[simp] theorem not_isSwapOf_self : ¬ f.IsSwapOf x x := fun h => h.ne rfl

instance {f : Perm α} : Std.Irrefl f.IsSwapOf := ⟨@not_isSwapOf_self α f⟩

@[grind =>]
theorem apply_eq_left_iff (h : f.IsSwapOf x y) {z : α} : f z = x ↔ z = y :=
  h.apply_right ▸ f.injective.eq_iff

theorem apply_ne_left_iff (h : f.IsSwapOf x y) {z : α} : f z ≠ x ↔ z ≠ y :=
  h.apply_right ▸ f.injective.ne_iff

@[grind =>]
theorem apply_eq_right_iff (h : f.IsSwapOf x y) {z : α} : f z = y ↔ z = x :=
  h.apply_left ▸ f.injective.eq_iff

theorem apply_ne_right_iff (h : f.IsSwapOf x y) {z : α} : f z ≠ y ↔ z ≠ x :=
  h.apply_left ▸ f.injective.ne_iff

theorem apply_eq_self_iff (h : f.IsSwapOf x y) {z : α} : f z = z ↔ z ≠ x ∧ z ≠ y := by grind
theorem apply_ne_self_iff (h : f.IsSwapOf x y) {z : α} : f z ≠ z ↔ z = x ∨ z = y := by grind

theorem apply_eq (h : f.IsSwapOf x y) {z w : α} : f z = w ↔
    (z = x ∧ w = y) ∨ (z = y ∧ w = x) ∨
    (z ≠ x ∧ z ≠ y ∧ z = w) := by grind

theorem isSwapOf_apply {z : α} (h : f.IsSwapOf x y) (hz : f z ≠ z) : f.IsSwapOf z (f z) := by
  rw [h.apply_ne_self_iff] at hz
  rcases hz with rfl | rfl
  · rwa [h.apply_left]
  · rwa [h.apply_right, isSwapOf_comm]

theorem apply_apply (h : f.IsSwapOf x y) {z : α} : f (f z) = z := by
  rcases h.eq_left_or_eq_right_or_apply_eq z with (rfl | rfl | hz)
  · rw [h.apply_left, h.apply_right]
  · rw [h.apply_right, h.apply_left]
  · rw [hz, hz]

theorem involutive (h : f.IsSwapOf x y) : Function.Involutive f := fun _ => h.apply_apply

theorem mul_self (h : f.IsSwapOf x y) : f * f = 1 := Equiv.ext fun _ => h.apply_apply

theorem pow_two_eq_one (h : f.IsSwapOf x y) : f ^ 2 = 1 := (pow_two f).trans h.mul_self

theorem inv_eq (h : f.IsSwapOf x y) : f⁻¹ = f := inv_eq_of_mul_eq_one_right h.mul_self

theorem inv (h : f.IsSwapOf x y) : f⁻¹.IsSwapOf x y := h.inv_eq ▸ h

@[grind →] theorem ne_one (h : f.IsSwapOf x y) : f ≠ 1 := by
  rintro rfl; exact h.ne (by simpa using h.apply_left)

theorem mul_apply_self (hf : f.IsSwapOf x (g x)) : (f * g) x = x := hf.apply_right

grind_pattern mul_apply_self => (f * g) x, f.IsSwapOf x (g x)

theorem mul_apply_of_apply_eq (hf : f.IsSwapOf x (g x)) {z : α} (hz : g z = x) :
    (f * g) z = g x := hz ▸ hf.apply_left

grind_pattern mul_apply_of_apply_eq => (f * g) z, f.IsSwapOf x (g x)

theorem mul_apply_of_ne (hf : f.IsSwapOf x (g x)) {z : α} (h1 : g z ≠ x) (h2 : z ≠ x) :
    (f * g) z = g z := hf.apply_of_ne_of_ne h1 (g.injective.ne h2)

grind_pattern mul_apply_of_ne => (f * g) z, f.IsSwapOf x (g x)

theorem eq_iff {c d : α} (hf : f.IsSwapOf x y) (hg : g.IsSwapOf c d) :
    f = g ↔ x = c ∧ y = d ∨ x = d ∧ y = c := by grind

theorem eq_pair {c d : α} (h : f.IsSwapOf x y) (h' : f.IsSwapOf c d) :
    x = c ∧ y = d ∨ x = d ∧ y = c := by grind

theorem unique (hf : f.IsSwapOf x y) (hg : g.IsSwapOf x y) : f = g := by grind

/-- Transport a swap along an injective map `ι` that intertwines `f` with `g` and fixes everything
off its range. -/
theorem map {β : Type*} {ι : α → β} (hι : ι.Injective) {g : Perm β}
    (hg : ∀ z, g (ι z) = ι (f z)) (hfix : ∀ z ∉ Set.range ι, g z = z)
    (h : f.IsSwapOf x y) : g.IsSwapOf (ι x) (ι y) := by
  refine ⟨hι.ne h.ne, by rw [hg, h.apply_left], by rw [hg, h.apply_right], fun {z} hzx hzy => ?_⟩
  by_cases hz : z ∈ Set.range ι
  · obtain ⟨w, rfl⟩ := hz
    rw [hg, h.apply_of_ne_of_ne (ne_of_apply_ne ι hzx) (ne_of_apply_ne ι hzy)]
  · exact hfix z hz

theorem map_of_bijective {β : Type*} {ι : α → β} (hι : ι.Bijective) {g : Perm β}
    (hg : ∀ z, g (ι z) = ι (f z)) (h : f.IsSwapOf x y) : g.IsSwapOf (ι x) (ι y) :=
  h.map hι.injective hg (fun b hz => (hz (hι.surjective b)).elim)

theorem map_of_equiv {β : Type*} {ι : α ≃ β} {g : Perm β}
    (hg : ∀ z, g (ι z) = ι (f z)) (h : f.IsSwapOf x y) : g.IsSwapOf (ι x) (ι y) :=
  h.map_of_bijective ι.bijective hg

/-- Pull a swap back along an injective map `ι`  that intertwines `f` with `g`. -/
theorem of_map {β : Type*} {ι : α → β} (hι : ι.Injective) {g : Perm β}
    (hg : ∀ z, g (ι z) = ι (f z)) (h : g.IsSwapOf (ι x) (ι y)) : f.IsSwapOf x y :=
  ⟨ne_of_apply_ne ι h.ne, hι <| by rw [← hg, h.apply_left], hι <| by rw [← hg, h.apply_right],
    fun hzx hzy => hι <| by rw [← hg, h.apply_of_ne_of_ne (hι.ne hzx) (hι.ne hzy)]⟩

theorem conj (σ : Perm α) (h : g.IsSwapOf x y) :
    (σ * g * σ⁻¹).IsSwapOf (σ x) (σ y) := h.map_of_equiv (by simp)

theorem mul_mul {z : α} (hf : f.IsSwapOf x y) (hg : g.IsSwapOf y z) (hxz : x ≠ z) :
    (g * f * g).IsSwapOf z x :=
  (hf.conj g).symm.congr (congrArg _ hg.inv_eq) hg.apply_left (hg.apply_of_ne_of_ne hf.ne hxz)

theorem commute_iff {c d : α} (hf : f.IsSwapOf x y) (hg : g.IsSwapOf c d) :
    Commute f g ↔ x ≠ c ∧ x ≠ d ∧ y ≠ c ∧ y ≠ d ∨ f = g := by
  rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, (hg.conj f).eq_iff hg, hf.eq_iff hg]
  grind

/-- The product of two swaps is never a swap. -/
theorem not_isSwapOf_mul {a b c d : α} (hf : f.IsSwapOf x y) (hg : g.IsSwapOf c d) :
    ¬ (f * g).IsSwapOf a b := fun h => by
  have hc : Commute f g := by
    rw [commute_iff_eq, ← h.inv_eq, mul_inv_rev, hf.inv_eq, hg.inv_eq]
  rcases (hf.commute_iff hg).1 hc with ⟨hxc, hxd, -, hyd⟩ | hfg
  · have : (f * g) x = y := by rw [mul_apply, hg.apply_of_ne_of_ne hxc hxd, hf.apply_left]
    have : (f * g) c = d := by
      rw [mul_apply, hg.apply_left, hf.apply_of_ne_of_ne (Ne.symm hxd) (Ne.symm hyd)]
    grind
  · exact h.ne_one (hfg ▸ hf.pow_two_eq_one)

theorem ofSubtype_coe {p : α → Prop} [DecidablePred p] {x y : Subtype p}
    {f : Perm (Subtype p)} (h : f.IsSwapOf x y) : f.ofSubtype.IsSwapOf ↑x ↑y :=
  h.map Subtype.val_injective f.ofSubtype_apply_coe
    (fun _ hy => f.ofSubtype_apply_of_not_mem (by simpa using hy))

theorem ofSubtype_mem_left {p : α → Prop} [DecidablePred p]
    {f : Perm (Subtype p)} (h : f.ofSubtype.IsSwapOf x y) : p x := by
  by_contra hpx; exact h.ne ((f.ofSubtype_apply_of_not_mem hpx).symm.trans h.apply_left)

theorem ofSubtype_mem_right {p : α → Prop} [DecidablePred p]
    {f : Perm (Subtype p)} (h : f.ofSubtype.IsSwapOf x y) : p y := by
  by_contra hpy; exact h.ne.symm ((f.ofSubtype_apply_of_not_mem hpy).symm.trans h.apply_right)

theorem of_ofSubtype {p : α → Prop} [DecidablePred p]
    {f : Perm (Subtype p)} (h : f.ofSubtype.IsSwapOf x y) :
    f.IsSwapOf ⟨x, h.ofSubtype_mem_left⟩ ⟨y, h.ofSubtype_mem_right⟩ :=
  h.of_map Subtype.val_injective f.ofSubtype_apply_coe

section DecidableEq

variable [DecidableEq α]

theorem eq_swap (h : f.IsSwapOf x y) : f = Equiv.swap x y := by grind

theorem apply_def (h : f.IsSwapOf x y) (z : α) :
    f z = if z = x then y else if z = y then x else z := by
  rw [h.eq_swap, swap_apply_def]

theorem mul_apply_of_swap_apply (hf : f.IsSwapOf x (g x)) (z : α) :
    (f * g) z = if g z = x then g x else if z = x then x else g z := by grind

end DecidableEq

end IsSwapOf

theorem isSwapOf_congr_iff {f' x' y'} (hf : f = f') (hx : x = x') (hy : y = y') :
    f.IsSwapOf x y ↔ f'.IsSwapOf x' y' := hf ▸ hx ▸ hy ▸ Iff.rfl

@[simp] theorem isSwapOf_inv_iff : f⁻¹.IsSwapOf x y ↔ f.IsSwapOf x y :=
  ⟨IsSwapOf.inv, IsSwapOf.inv⟩

theorem isSwapOf_iff_of_equiv {β : Type*} (ι : α ≃ β) {g : Perm β}
    (hg : ∀ z, g (ι z) = ι (f z)) : g.IsSwapOf (ι x) (ι y) ↔ f.IsSwapOf x y :=
  ⟨IsSwapOf.of_map ι.injective hg, IsSwapOf.map_of_equiv hg⟩

@[simp] theorem isSwapOf_permCongr_iff {β : Type*} (ι : α ≃ β) {a b : β} :
    (ι.permCongr f).IsSwapOf a b ↔ f.IsSwapOf (ι.symm a) (ι.symm b) :=
  (isSwapOf_congr_iff rfl (by simp) (by simp)).trans (isSwapOf_iff_of_equiv ι (by simp))

@[simp]
theorem isSwapOf_conj_iff (σ : Perm α) :
    (σ * f * σ⁻¹).IsSwapOf x y ↔ f.IsSwapOf (σ⁻¹ x) (σ⁻¹ y) := isSwapOf_permCongr_iff σ

alias ⟨IsSwapOf.of_conj, _⟩ := isSwapOf_conj_iff

@[simp]
theorem isSwapOf_inv_conj_iff (σ : Perm α) :
    (σ⁻¹ * f * σ).IsSwapOf x y ↔ f.IsSwapOf (σ x) (σ y) := isSwapOf_conj_iff σ⁻¹

alias ⟨IsSwapOf.of_inv_conj, _⟩ := isSwapOf_inv_conj_iff

@[simp]
theorem isSwapOf_ofSubtype_coe_iff {p : α → Prop} [DecidablePred p] {x y : Subtype p}
    {f : Perm (Subtype p)} : f.ofSubtype.IsSwapOf ↑x ↑y ↔ f.IsSwapOf x y :=
  ⟨IsSwapOf.of_ofSubtype, IsSwapOf.ofSubtype_coe⟩

section DecidableEq

variable [DecidableEq α]

theorem isSwapOf_swap (hxy : x ≠ y) : (Equiv.swap x y).IsSwapOf x y :=
  ⟨hxy, swap_apply_left x y, swap_apply_right x y, swap_apply_of_ne_of_ne⟩

theorem isSwapOf_swap_apply (h : g x ≠ x) : (swap x (g x)).IsSwapOf x (g x) :=
  isSwapOf_swap h.symm

theorem isSwapOf_iff_eq_swap : f.IsSwapOf x y ↔ x ≠ y ∧ f = Equiv.swap x y :=
  ⟨fun h => ⟨h.ne, h.eq_swap⟩, fun ⟨hxy, hf⟩ => hf ▸ isSwapOf_swap hxy⟩

theorem isSwapOf_iff_eq_swap_of_ne (hxy : x ≠ y) : f.IsSwapOf x y ↔ f = Equiv.swap x y := by
  simp [isSwapOf_iff_eq_swap, hxy]

theorem eq_swap_iff : f = Equiv.swap x y ↔ x = y ∧ f = 1 ∨ x ≠ y ∧ f.IsSwapOf x y := by
  rw [isSwapOf_iff_eq_swap, and_self_left]
  rcases eq_or_ne x y with (rfl | hxy) <;> [simp [one_def]; simp [hxy]]

end DecidableEq

end IsSwapOf

section IsSwap

variable {f : Perm α}

/-- `f.IsSwap` states that `f` is a transposition: `f.IsSwapOf x y` for some `x` and `y`. -/
def IsSwap (f : Perm α) : Prop := ∃ x y, f.IsSwapOf x y

@[grind =] theorem isSwap_def : f.IsSwap ↔ ∃ x y, f.IsSwapOf x y := Iff.rfl

theorem IsSwapOf.isSwap {x y : α} (h : f.IsSwapOf x y) : f.IsSwap := ⟨x, y, h⟩

namespace IsSwap

theorem congr {f'} (hf : f = f') (h : f.IsSwap) : f'.IsSwap := hf ▸ h

@[grind →] theorem ne_one (h : f.IsSwap) : f ≠ 1 := let ⟨_, _, h⟩ := h; h.ne_one

theorem involutive (h : f.IsSwap) : Function.Involutive f := let ⟨_, _, h⟩ := h; h.involutive

theorem mul_self (h : f.IsSwap) : f * f = 1 := let ⟨_, _, h⟩ := h; h.mul_self

theorem pow_two_eq_one (h : f.IsSwap) : f ^ 2 = 1 := (pow_two f).trans h.mul_self

theorem inv_eq (h : f.IsSwap) : f⁻¹ = f := let ⟨_, _, h⟩ := h; h.inv_eq

theorem inv (h : f.IsSwap) : f⁻¹.IsSwap := h.inv_eq ▸ h

theorem conj (σ : Perm α) (h : f.IsSwap) : (σ * f * σ⁻¹).IsSwap :=
  let ⟨_, _, h⟩ := h; (h.conj σ).isSwap

/-- The product of two swaps is never a swap. -/
theorem not_isSwap_mul {g : Perm α} (hf : f.IsSwap) (hg : g.IsSwap) : ¬ (f * g).IsSwap :=
  fun ⟨_, _, h⟩ => let ⟨_, _, hf⟩ := hf; let ⟨_, _, hg⟩ := hg; hf.not_isSwapOf_mul hg h

theorem ofSubtype {p : α → Prop} [DecidablePred p] {f : Perm (Subtype p)}
    (h : f.IsSwap) : f.ofSubtype.IsSwap :=
  let ⟨_, _, h⟩ := h; h.ofSubtype_coe.isSwap

@[deprecated (since := "2026-12-01")] alias of_subtype_isSwap := ofSubtype

theorem of_ofSubtype {p : α → Prop} [DecidablePred p] {f : Perm (Subtype p)}
    (h : f.ofSubtype.IsSwap) : f.IsSwap :=
  let ⟨_, _, h⟩ := h; h.of_ofSubtype.isSwap

end IsSwap

@[simp] theorem isSwap_inv_iff : f⁻¹.IsSwap ↔ f.IsSwap :=
  ⟨IsSwap.inv, IsSwap.inv⟩

@[simp]
theorem isSwap_conj_iff (σ : Perm α) : (σ * f * σ⁻¹).IsSwap ↔ f.IsSwap :=
  ⟨fun ⟨_, _, h⟩ => h.of_conj.isSwap, IsSwap.conj σ⟩

alias ⟨IsSwap.of_conj, _⟩ := isSwap_conj_iff

@[simp]
theorem isSwap_inv_conj_iff (σ : Perm α) : (σ⁻¹ * f * σ).IsSwap ↔ f.IsSwap := by
  simpa using isSwap_conj_iff σ⁻¹

alias ⟨IsSwap.of_inv_conj, _⟩ := isSwap_inv_conj_iff

@[simp] theorem isSwap_ofSubtype_iff {p : α → Prop} [DecidablePred p] (f : Perm (Subtype p)) :
    f.ofSubtype.IsSwap ↔ f.IsSwap :=
  ⟨IsSwap.of_ofSubtype, IsSwap.ofSubtype⟩

section DecidableEq

variable [DecidableEq α]

theorem isSwap_swap {x y : α} (hxy : x ≠ y) : (swap x y).IsSwap := (isSwapOf_swap hxy).isSwap

theorem isSwap_iff_exists_swap : f.IsSwap ↔ ∃ x y, x ≠ y ∧ f = swap x y := by
  simp [IsSwap, isSwapOf_iff_eq_swap]

@[simp]
theorem ofSubtype_swap_eq {p : α → Prop} [DecidablePred p] (x y : Subtype p) :
    (swap x y).ofSubtype = swap ↑x ↑y := by
  grind [ofSubtype_apply_of_mem, ofSubtype_apply_of_not_mem]

theorem ne_and_ne_of_swap_mul_apply_ne_self {x y : α} (hy : (swap x (f x) * f) y ≠ y) :
    f y ≠ y ∧ y ≠ x := by
  simp only [swap_apply_def, mul_apply, f.injective.eq_iff] at *
  grind

end DecidableEq

end IsSwap

end Perm

section Swap

variable [DecidableEq α]

@[simp]
theorem swap_inv (x y : α) : (swap x y)⁻¹ = swap x y :=
  rfl

@[simp]
theorem swap_mul_self (i j : α) : swap i j * swap i j = 1 :=
  swap_swap i j

theorem swap_mul_eq_mul_swap (f : Perm α) (x y : α) : swap x y * f = f * swap (f⁻¹ x) (f⁻¹ y) :=
  Equiv.ext fun z => by
    simp only [Perm.mul_apply, swap_apply_def]; split_ifs <;> simp_all [eq_symm_apply]

theorem mul_swap_eq_swap_mul (f : Perm α) (x y : α) : f * swap x y = swap (f x) (f y) * f := by
  simp [swap_mul_eq_mul_swap]

theorem swap_apply_apply (f : Perm α) (x y : α) : swap (f x) (f y) = f * swap x y * f⁻¹ := by
  rw [mul_swap_eq_swap_mul, mul_inv_cancel_right]

/-- Left-multiplying a permutation with `swap i j` twice gives the original permutation.

  This specialization of `swap_mul_self` is useful when using cosets of permutations.
-/
@[simp]
theorem swap_mul_self_mul (i j : α) (σ : Perm α) : Equiv.swap i j * (Equiv.swap i j * σ) = σ := by
  simp [← mul_assoc]

/-- Right-multiplying a permutation with `swap i j` twice gives the original permutation.

  This specialization of `swap_mul_self` is useful when using cosets of permutations.
-/
@[simp]
theorem mul_swap_mul_self (i j : α) (σ : Perm α) : σ * Equiv.swap i j * Equiv.swap i j = σ := by
  rw [mul_assoc, swap_mul_self, mul_one]

/-- A stronger version of `mul_right_injective` -/
@[simp]
theorem swap_mul_involutive (i j : α) : Function.Involutive (Equiv.swap i j * ·) :=
  swap_mul_self_mul i j

/-- A stronger version of `mul_left_injective` -/
@[simp]
theorem mul_swap_involutive (i j : α) : Function.Involutive (· * Equiv.swap i j) :=
  mul_swap_mul_self i j

@[simp]
theorem swap_eq_one_iff {i j : α} : swap i j = (1 : Perm α) ↔ i = j :=
  swap_eq_refl_iff

theorem swap_mul_eq_iff {i j : α} {σ : Perm α} : swap i j * σ = σ ↔ i = j := by
  rw [mul_eq_right, swap_eq_one_iff]

theorem mul_swap_eq_iff {i j : α} {σ : Perm α} : σ * swap i j = σ ↔ i = j := by
  rw [mul_eq_left, swap_eq_one_iff]

theorem swap_mul_swap_mul_swap {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) :
    swap y z * swap x y * swap y z = swap z x := by
  nth_rewrite 3 [← swap_inv]
  rw [← swap_apply_apply, swap_apply_left, swap_apply_of_ne_of_ne hxy hxz, swap_comm]

end Swap

section Group
variable [Group α] (a b : α)

@[to_additive (attr := simp)]
lemma mulLeft_one : Equiv.mulLeft (1 : α) = 1 := ext one_mul

@[to_additive (attr := simp)]
lemma mulRight_one : Equiv.mulRight (1 : α) = 1 := ext mul_one

@[to_additive (attr := simp)]
lemma mulLeft_mul : Equiv.mulLeft (a * b) = Equiv.mulLeft a * Equiv.mulLeft b :=
  ext <| mul_assoc _ _

@[to_additive (attr := simp)]
lemma mulRight_mul : Equiv.mulRight (a * b) = Equiv.mulRight b * Equiv.mulRight a :=
  ext fun _ ↦ (mul_assoc _ _ _).symm

@[to_additive (attr := simp)]
lemma inv_mulLeft : (Equiv.mulLeft a)⁻¹ = Equiv.mulLeft a⁻¹ := Equiv.coe_inj.1 rfl

@[to_additive (attr := simp)]
lemma inv_mulRight : (Equiv.mulRight a)⁻¹ = Equiv.mulRight a⁻¹ := Equiv.coe_inj.1 rfl

@[to_additive (attr := simp)]
lemma pow_mulLeft (n : ℕ) : Equiv.mulLeft a ^ n = Equiv.mulLeft (a ^ n) := by
  ext; simp [Perm.coe_pow]

@[to_additive (attr := simp)]
lemma pow_mulRight (n : ℕ) : Equiv.mulRight a ^ n = Equiv.mulRight (a ^ n) := by
  ext; simp [Perm.coe_pow]

@[to_additive (attr := simp)]
lemma zpow_mulLeft : ∀ n : ℤ, Equiv.mulLeft a ^ n = Equiv.mulLeft (a ^ n)
  | Int.ofNat n => by simp
  | Int.negSucc n => by simp

@[to_additive (attr := simp)]
lemma zpow_mulRight : ∀ n : ℤ, Equiv.mulRight a ^ n = Equiv.mulRight (a ^ n)
  | Int.ofNat n => by simp
  | Int.negSucc n => by simp

end Group
end Equiv

/-- The group of multiplicative automorphisms. -/
@[to_additive /-- The group of additive automorphisms. -/]
abbrev MulAut (M : Type*) [Mul M] :=
  M ≃* M

namespace MulAut

variable (M) [Mul M]

/-- If `M` is a type with multiplicative, then multiplicative automorphisms of `M` have the
structure of a group. -/
@[to_additive /-- If `M` is a type with addition, then additive automorphisms of `M` have the
structure of a group.

We give `AddAut M` the structure of an additive group rather than a multiplicative group to help
with `to_additive` translation. Without this, any proof in group theory making use of the
conjugation action `G →* MulAut G` would be impossible to `to_additive`-ize because a correct
additivization would require inserting `Additive` around `AddAut G` and dealing with these extra
`Additive`s in the proof, but `to_additive` is unable to do this automatically. -/]
instance : Group (MulAut M) where
  mul g h := MulEquiv.trans h g
  one := MulEquiv.refl _
  inv := MulEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := MulEquiv.self_trans_symm

@[to_additive]
instance : Inhabited (MulAut M) :=
  ⟨1⟩

@[to_additive (attr := simp)]
theorem coe_mul (e₁ e₂ : MulAut M) : ⇑(e₁ * e₂) = e₁ ∘ e₂ :=
  rfl

@[to_additive (attr := simp)]
theorem coe_one : ⇑(1 : MulAut M) = id :=
  rfl

@[to_additive (attr := simp)]
theorem coe_inv (e : MulAut M) : ⇑e⁻¹ = e.symm := rfl

@[to_additive]
theorem mul_def (e₁ e₂ : MulAut M) : e₁ * e₂ = e₂.trans e₁ :=
  rfl

@[to_additive]
theorem one_def : (1 : MulAut M) = MulEquiv.refl _ :=
  rfl

@[to_additive]
theorem inv_def (e₁ : MulAut M) : e₁⁻¹ = e₁.symm :=
  rfl

@[to_additive (attr := simp)]
theorem inv_symm (e : MulAut M) : e⁻¹.symm = e := rfl

@[to_additive (attr := simp)]
theorem symm_inv (e : MulAut M) : (e.symm)⁻¹ = e := rfl

@[to_additive (attr := simp)]
theorem inv_apply (e : MulAut M) (m : M) : e⁻¹ m = e.symm m := by
  rw [inv_def]

@[to_additive (attr := simp)]
theorem mul_apply (e₁ e₂ : MulAut M) (m : M) : (e₁ * e₂) m = e₁ (e₂ m) :=
  rfl

@[to_additive (attr := simp)]
theorem one_apply (m : M) : (1 : MulAut M) m = m :=
  rfl

@[to_additive]
theorem apply_inv_self (e : MulAut M) (m : M) : e (e⁻¹ m) = m :=
  MulEquiv.apply_symm_apply _ _

@[to_additive]
theorem inv_apply_self (e : MulAut M) (m : M) : e⁻¹ (e m) = m :=
  MulEquiv.apply_symm_apply _ _

/-- Monoid hom from the group of multiplicative automorphisms to the group of permutations. -/
def toPerm : MulAut M →* Equiv.Perm M where
  toFun := MulEquiv.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Group conjugation, `MulAut.conj g h = g * h * g⁻¹`, as a monoid homomorphism
mapping multiplication in `G` into multiplication in the automorphism group `MulAut G`.
See also the type `ConjAct G` for any group `G`, which has a `MulAction (ConjAct G) G` instance
where `conj G` acts on `G` by conjugation. -/
@[to_additive /-- Group conjugation, `AddAut.addConj g h = g + h + -g`, as an additive homomorphism
mapping addition in `G` into addition in the additive automorphism group `AddAut G`. -/]
def conj [Group G] : G →* MulAut G where
  toFun g :=
    { toFun h := g * h * g⁻¹
      invFun h := g⁻¹ * h * g
      left_inv _ := by simp [mul_assoc]
      right_inv _ := by simp [mul_assoc]
      map_mul' := by simp [mul_assoc] }
  map_mul' _ _ := by ext; simp [mul_assoc]
  map_one' := by ext; simp

@[to_additive (attr := simp)]
theorem conj_apply [Group G] (g h : G) : conj g h = g * h * g⁻¹ :=
  rfl

@[to_additive (attr := simp)]
theorem conj_symm_apply [Group G] (g h : G) : (conj g).symm h = g⁻¹ * h * g :=
  rfl

@[to_additive]
theorem conj_inv_apply [Group G] (g h : G) : (conj g)⁻¹ h = g⁻¹ * h * g :=
  rfl

/-- Isomorphic groups have isomorphic automorphism groups. -/
@[to_additive (attr := simps) /-- Isomorphic groups have isomorphic automorphism groups. -/]
def congr [Group G] {H : Type*} [Group H] (ϕ : G ≃* H) :
    MulAut G ≃* MulAut H where
  toFun f := ϕ.symm.trans (f.trans ϕ)
  invFun f := ϕ.trans (f.trans ϕ.symm)
  left_inv _ := by simp [DFunLike.ext_iff]
  right_inv _ := by simp [DFunLike.ext_iff]
  map_mul' := by simp [DFunLike.ext_iff]

end MulAut

namespace AddAut

variable (A) [Add A]

@[deprecated (since := "2026-05-26")] alias coe_mul := coe_add
@[deprecated (since := "2026-05-26")] alias coe_one := coe_zero
@[deprecated (since := "2026-05-26")] alias coe_inv := coe_neg
@[deprecated (since := "2026-05-26")] alias mul_def := add_def
@[deprecated (since := "2026-05-26")] alias one_def := zero_def
@[deprecated (since := "2026-05-26")] alias inv_def := neg_def
@[deprecated (since := "2026-05-26")] alias mul_apply := add_apply
@[deprecated (since := "2026-05-26")] alias one_apply := zero_apply
@[deprecated (since := "2026-05-26")] alias inv_symm := neg_symm
@[deprecated (since := "2026-05-26")] alias symm_inv := symm_neg
@[deprecated (since := "2026-05-26")] alias inv_apply := neg_apply
@[deprecated (since := "2026-05-26")] alias inv_apply_self := neg_apply_self
@[deprecated (since := "2026-05-26")] alias apply_inv_self := apply_neg_self

/-- Monoid hom from the group of multiplicative automorphisms to the group of permutations. -/
def toPerm : AddAut A →+ Additive (Equiv.Perm A) where
  toFun := AddEquiv.toEquiv
  map_zero' := rfl
  map_add' _ _ := rfl

@[deprecated (since := "2026-05-26")] alias conj := addConj
@[deprecated (since := "2026-05-26")] alias conj_apply := addConj_apply
@[deprecated (since := "2026-05-26")] alias conj_symm_apply := addConj_symm_apply
@[deprecated (since := "2026-05-26")] alias conj_inv_apply := addConj_neg_apply

@[deprecated "use `addConj_neg_apply` instead" (since := "2026-05-26")]
theorem neg_conj_apply [AddGroup G] (g h : G) : (-addConj g) h = -g + h + g := by
  simp

end AddAut

variable (G)

/-- `Multiplicative G` and `G` have isomorphic automorphism groups. -/
@[simps!]
def MulAutMultiplicative [AddGroup G] : MulAut (Multiplicative G) ≃* Multiplicative (AddAut G) :=
  { AddEquiv.toMultiplicative.symm with map_mul' := fun _ _ ↦ rfl }

/-- `Additive G` and `G` have isomorphic automorphism groups. -/
@[simps!]
def AddAutAdditive [Group G] : AddAut (Additive G) ≃+ Additive (MulAut G) :=
  { MulEquiv.toAdditive.symm with map_add' := fun _ _ ↦ rfl }
