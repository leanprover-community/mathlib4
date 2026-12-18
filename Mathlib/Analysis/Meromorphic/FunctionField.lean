/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Order.Filter.Germ.Algebra
public import Mathlib.Topology.Perfect

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The Function Field of Meromorphic Functions on a Preconnected Set

Functions meromorphic on a set `U` with values in a normed field `𝕜'` form a subalgebra
`MeromorphicOn.subalgebra 𝕜 𝕜' U` of the algebra of all functions `𝕜 → 𝕜'`. This algebra is
never a field: functions supported on discrete sets are zero divisors. Classically, meromorphic
functions that agree outside a discrete set are identified. We realize this identification by
passing to germs along the filter `Filter.codiscreteWithin U`: the image of the subalgebra in the
algebra of germs is the ring `MeromorphicOn.functionRing 𝕜 𝕜' U` of meromorphic functions modulo
equality along `codiscreteWithin U`. This ring carries a natural pointwise inverse. If `U` is
preconnected with at least two points, it is a field, the function field of `U`, with instance
`MeromorphicOn.FunctionRing.instField` available under `Fact` assumptions on `U`.

The key input is the identity theorem for meromorphic functions, in the form of
`MeromorphicOn.mul_inv_eventuallyEq`: on a preconnected set, a meromorphic function `f` that does
not vanish along `codiscreteWithin U` satisfies `f * f⁻¹ =ᶠ[codiscreteWithin U] 1`, so that the
pointwise inverse is a genuine inverse.
-/

@[expose] public section

open Filter Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝕜' : Type*} [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {U : Set 𝕜} {f g : 𝕜 → 𝕜'}

namespace MeromorphicOn

/-!
## The Algebra of Meromorphic Functions
-/

variable (𝕜 𝕜' U) in
/-- Functions meromorphic on `U`, as a subalgebra of the algebra of all functions `𝕜 → 𝕜'`. -/
def subalgebra : Subalgebra 𝕜 (𝕜 → 𝕜') where
  carrier := {f | MeromorphicOn f U}
  zero_mem' := const 0
  one_mem' := const 1
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  algebraMap_mem' c := const (algebraMap 𝕜 𝕜' c)

@[simp]
theorem mem_subalgebra_iff : f ∈ subalgebra 𝕜 𝕜' U ↔ MeromorphicOn f U := Iff.rfl

/-!
## The Ring of Meromorphic Functions Modulo Equality Along `codiscreteWithin U`
-/

variable (𝕜 𝕜' U) in
/--
The ring of meromorphic functions modulo equality along `codiscreteWithin U`: functions meromorphic
on `U`, modulo equality along the filter `codiscreteWithin U`, realized as a subalgebra of the
algebra of germs along that filter. If `U` is preconnected with at least two points, this ring is a
field, the function field of `U`, see `MeromorphicOn.FunctionRing.instField`.
-/
def functionRing : Subalgebra 𝕜 (Germ (codiscreteWithin U) 𝕜') :=
  (subalgebra 𝕜 𝕜' U).map (Germ.coeAlgHom 𝕜 _)

/--
A germ belongs to the ring of meromorphic functions modulo equality along `codiscreteWithin U` iff
it has a representative that is meromorphic on `U`.
-/
theorem mem_functionRing_iff {γ : Germ (codiscreteWithin U) 𝕜'} :
    γ ∈ functionRing 𝕜 𝕜' U ↔
      ∃ f : 𝕜 → 𝕜', MeromorphicOn f U ∧ (f : Germ (codiscreteWithin U) 𝕜') = γ :=
  Subalgebra.mem_map

/--
The germ of a function meromorphic on `U` belongs to the ring of meromorphic functions modulo
equality along `codiscreteWithin U`.
-/
theorem coe_mem_functionRing (hf : MeromorphicOn f U) :
    (f : Germ (codiscreteWithin U) 𝕜') ∈ functionRing 𝕜 𝕜' U :=
  mem_functionRing_iff.2 ⟨f, hf, rfl⟩

/--
The surjective algebra homomorphism mapping a function meromorphic on `U` to the element that it
represents in the ring of meromorphic functions modulo equality along `codiscreteWithin U`.
-/
@[simps!]
def toFunctionRingAlgHom : subalgebra 𝕜 𝕜' U →ₐ[𝕜] functionRing 𝕜 𝕜' U :=
  ((Germ.coeAlgHom 𝕜 _).comp (subalgebra 𝕜 𝕜' U).val).codRestrict _
    fun f ↦ coe_mem_functionRing f.property

/--
Every element of the ring of meromorphic functions modulo equality along `codiscreteWithin U` is
represented by a function meromorphic on `U`.
-/
theorem toFunctionRingAlgHom_surjective :
    Function.Surjective (toFunctionRingAlgHom (𝕜 := 𝕜) (𝕜' := 𝕜') (U := U)) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨f, hf, rfl⟩ := mem_functionRing_iff.1 hγ
  exact ⟨⟨f, hf⟩, rfl⟩

namespace FunctionRing

/-!
### Inverses, Quotients and Integer Powers

The ring of meromorphic functions modulo equality along `codiscreteWithin U` inherits the pointwise
inverse of germs, using the junk-value convention `(0 : 𝕜')⁻¹ = 0`: the inverse of a function
meromorphic on `U` is meromorphic on `U`, so the subalgebra is closed under `Inv` without any
hypotheses on `U`. The same holds for quotients and integer powers.
-/

noncomputable instance : Inv (functionRing 𝕜 𝕜' U) where
  inv a := ⟨(a : Germ (codiscreteWithin U) 𝕜')⁻¹, by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    exact mem_functionRing_iff.2 ⟨f⁻¹, hf.inv, by rw [Germ.coe_inv, hfa]⟩⟩

@[simp, norm_cast]
theorem coe_inv (a : functionRing 𝕜 𝕜' U) :
    ((a⁻¹ : functionRing 𝕜 𝕜' U) : Germ (codiscreteWithin U) 𝕜') =
      (a : Germ (codiscreteWithin U) 𝕜')⁻¹ := rfl

noncomputable instance : Div (functionRing 𝕜 𝕜' U) where
  div a b := a * b⁻¹

protected theorem div_eq_mul_inv (a b : functionRing 𝕜 𝕜' U) : a / b = a * b⁻¹ := rfl

@[simp, norm_cast]
theorem coe_div (a b : functionRing 𝕜 𝕜' U) :
    ((a / b : functionRing 𝕜 𝕜' U) : Germ (codiscreteWithin U) 𝕜') =
      (a : Germ (codiscreteWithin U) 𝕜') / (b : Germ (codiscreteWithin U) 𝕜') :=
  (div_eq_mul_inv _ _).symm

protected theorem inv_zero : (0 : functionRing 𝕜 𝕜' U)⁻¹ = 0 :=
  Subtype.ext (congrArg Germ.ofFun (funext fun _ ↦ inv_zero))

/--
The ring of meromorphic functions modulo equality along `codiscreteWithin U` is a `DivInvMonoid`,
without any hypotheses on `U`. Integer powers are defined pointwise on representatives, so that they
agree definitionally with integer powers of germs.
-/
noncomputable instance instDivInvMonoid : DivInvMonoid (functionRing 𝕜 𝕜' U) where
  zpow n a := ⟨(a : Germ (codiscreteWithin U) 𝕜') ^ n, by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    exact mem_functionRing_iff.2 ⟨f ^ n, hf.zpow n, by rw [← hfa]; rfl⟩⟩
  zpow_zero' a := Subtype.ext (DivInvMonoid.zpow_zero' (a : Germ (codiscreteWithin U) 𝕜'))
  zpow_succ' n a := Subtype.ext (DivInvMonoid.zpow_succ' n (a : Germ (codiscreteWithin U) 𝕜'))
  zpow_neg' n a := Subtype.ext (DivInvMonoid.zpow_neg' n (a : Germ (codiscreteWithin U) 𝕜'))

@[simp, norm_cast]
theorem coe_zpow (a : functionRing 𝕜 𝕜' U) (n : ℤ) :
    ((a ^ n : functionRing 𝕜 𝕜' U) : Germ (codiscreteWithin U) 𝕜') =
      (a : Germ (codiscreteWithin U) 𝕜') ^ n := rfl

/-!
### Nontriviality
-/

/--
The ring of meromorphic functions modulo equality along `codiscreteWithin U` is nontrivial whenever
`codiscreteWithin U` is nontrivial.
-/
theorem nontrivial (h : (codiscreteWithin U).NeBot) : Nontrivial (functionRing 𝕜 𝕜' U) :=
  ⟨0, 1, fun hcon ↦ zero_ne_one (α := 𝕜') (Germ.const_inj.1 (congrArg Subtype.val hcon))⟩

/--
If `U` is preconnected with at least two points, then the ring of meromorphic functions modulo
equality along `codiscreteWithin U` is nontrivial.
-/
instance [h₁U : Fact (IsPreconnected U)] [h₂U : Fact U.Nontrivial] :
    Nontrivial (functionRing 𝕜 𝕜' U) :=
  nontrivial (h₁U.out.codiscreteWithin_neBot h₂U.out)

/-!
## The Function Field

If `U` is preconnected with at least two points, then the ring of meromorphic functions modulo
equality along `codiscreteWithin U` is a field, the function field of `U`.
-/

/--
If `U` is preconnected, then every nonzero element of the ring of meromorphic functions modulo
equality along `codiscreteWithin U` is invertible, with the pointwise inverse as its inverse.
-/
protected theorem mul_inv_cancel (hU : IsPreconnected U) {a : functionRing 𝕜 𝕜' U} (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
  have h0 : ¬ f =ᶠ[codiscreteWithin U] 0 := fun h ↦ ha (Subtype.ext (hfa ▸ Germ.coe_eq.2 h))
  apply Subtype.ext
  push_cast
  rw [← hfa, ← Germ.coe_inv, ← Germ.coe_mul]
  exact Germ.coe_eq.2 (hf.mul_inv_eventuallyEq hU h0)

/--
If `U` is preconnected with at least two points, then the ring of meromorphic functions modulo
equality along `codiscreteWithin U` is a field.
-/
theorem isField (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) : IsField (functionRing 𝕜 𝕜' U) where
  exists_pair_ne := (nontrivial (h₁U.codiscreteWithin_neBot h₂U)).exists_pair_ne
  mul_comm := mul_comm
  mul_inv_cancel ha := ⟨_, FunctionRing.mul_inv_cancel h₁U ha⟩

/--
The function field of a preconnected set `U` with at least two points: field instance for the ring
of meromorphic functions modulo equality along `codiscreteWithin U`, with the pointwise inverse.

The rational casts and the scalar multiplications by rational numbers are defined pointwise on
representatives. This ensures that they agree definitionally with the structures that
`functionRing 𝕜 𝕜' U` inherits from the algebra of germs.
-/
noncomputable instance instField [h₁U : Fact (IsPreconnected U)] [h₂U : Fact U.Nontrivial] :
    Field (functionRing 𝕜 𝕜' U) where
  mul_inv_cancel _ ha := FunctionRing.mul_inv_cancel h₁U.out ha
  inv_zero := FunctionRing.inv_zero
  nnratCast q := ⟨((fun _ ↦ (q : 𝕜') : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜'),
    coe_mem_functionRing (const _)⟩
  nnratCast_def q := Subtype.ext <| congrArg Germ.ofFun <| funext fun _ ↦
    (NNRat.cast_def q).trans (div_eq_mul_inv _ _)
  nnqsmul q a := ⟨q • (a : Germ (codiscreteWithin U) 𝕜'), by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    refine mem_functionRing_iff.2 ⟨fun z ↦ (q : 𝕜') * f z, (const _).mul hf, ?_⟩
    rw [← hfa]
    exact congrArg Germ.ofFun (funext fun z ↦ (NNRat.smul_def q (f z)).symm)⟩
  nnqsmul_def q a := by
    obtain ⟨a, ha⟩ := a
    induction a using Germ.inductionOn with | _ f =>
    exact Subtype.ext (congrArg Germ.ofFun (funext fun z ↦ NNRat.smul_def q (f z)))
  ratCast q := ⟨((fun _ ↦ (q : 𝕜') : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜'),
    coe_mem_functionRing (const _)⟩
  ratCast_def q := Subtype.ext <| congrArg Germ.ofFun <| funext fun _ ↦
    (Rat.cast_def q).trans (div_eq_mul_inv _ _)
  qsmul q a := ⟨q • (a : Germ (codiscreteWithin U) 𝕜'), by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    refine mem_functionRing_iff.2 ⟨fun z ↦ (q : 𝕜') * f z, (const _).mul hf, ?_⟩
    rw [← hfa]
    exact congrArg Germ.ofFun (funext fun z ↦ (Rat.smul_def q (f z)).symm)⟩
  qsmul_def q a := by
    obtain ⟨a, ha⟩ := a
    induction a using Germ.inductionOn with | _ f =>
    exact Subtype.ext (congrArg Germ.ofFun (funext fun z ↦ Rat.smul_def q (f z)))

/--
If `U` is preconnected with at least two points, then the ring of meromorphic functions modulo
equality along `codiscreteWithin U` is a domain.
-/
theorem isDomain (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) : IsDomain (functionRing 𝕜 𝕜' U) :=
  (isField h₁U h₂U).isDomain

end FunctionRing

/-!
## The Element Represented by a Meromorphic Function
-/

/--
The element of `functionRing 𝕜 𝕜' U` represented by a function meromorphic on `U`. See
`MeromorphicOn.toFunctionRingAlgHom` for the bundled version, as an algebra homomorphism.
-/
def toFunctionRing (hf : MeromorphicOn f U) : functionRing 𝕜 𝕜' U :=
  ⟨(f : Germ (codiscreteWithin U) 𝕜'), coe_mem_functionRing hf⟩

@[simp]
theorem coe_toFunctionRing (hf : MeromorphicOn f U) :
    (hf.toFunctionRing : Germ (codiscreteWithin U) 𝕜') = f := rfl

/--
Two meromorphic functions represent the same element of `functionRing 𝕜 𝕜' U` iff they agree along
`codiscreteWithin U`.
-/
theorem toFunctionRing_eq_iff (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    hf.toFunctionRing = hg.toFunctionRing ↔ f =ᶠ[codiscreteWithin U] g :=
  Subtype.ext_iff.trans Germ.coe_eq

namespace FunctionRing

/-!
### The Normal Form Representative

Every element of `functionRing 𝕜 𝕜' U` has a representative that is meromorphic on `U`. The
function `MeromorphicOn.FunctionRing.toNF` chooses one that is in normal form on `U`. On preperfect
sets, this determines the representative on `U`. The choice is compatible with the algebraic
operations along `codiscreteWithin U`: the representative of a sum agrees with the sum of the
representatives, and similarly for products, powers, inverses and quotients.
-/

/--
The canonical representative of an element of `functionRing 𝕜 𝕜' U`: a representative that is in
normal form on `U`. On preperfect sets, this is the unique representative in normal form, up to
values outside of `U`, see `MeromorphicOn.FunctionRing.eqOn_toNF`.

Since functions in normal form are not stable under addition or multiplication, `toNF` is a section
of `MeromorphicOn.toFunctionRingAlgHom` as a map of sets, not an algebra homomorphism.
-/
noncomputable def toNF (a : functionRing 𝕜 𝕜' U) : 𝕜 → 𝕜' :=
  toMeromorphicNFOn (mem_functionRing_iff.1 a.property).choose U

/-- The canonical representative is in normal form. -/
theorem meromorphicNFOn_toNF (a : functionRing 𝕜 𝕜' U) : MeromorphicNFOn (toNF a) U :=
  meromorphicNFOn_toMeromorphicNFOn _ U

/-- The canonical representative is meromorphic on `U`. -/
theorem meromorphicOn_toNF (a : functionRing 𝕜 𝕜' U) : MeromorphicOn (toNF a) U :=
  (meromorphicNFOn_toNF a).meromorphicOn

/-- The canonical representative represents the element. -/
@[simp]
theorem coe_toNF (a : functionRing 𝕜 𝕜' U) :
    ((toNF a : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜') = a :=
  have h := (mem_functionRing_iff.1 a.property).choose_spec
  (Germ.coe_eq.2 (toMeromorphicNFOn_eqOn_codiscrete h.1)).symm.trans h.2

/-- Any representative of an element agrees with the canonical one along `codiscreteWithin U`. -/
theorem toNF_eventuallyEq {a : functionRing 𝕜 𝕜' U}
    (hfa : (f : Germ (codiscreteWithin U) 𝕜') = a) : toNF a =ᶠ[codiscreteWithin U] f :=
  Germ.coe_eq.1 (by rw [hfa, coe_toNF])

/--
The canonical representative of the element represented by `f` agrees with `f` along
`codiscreteWithin U`. If `f` is in normal form and `U` is preperfect, the two agree on `U`, see
`MeromorphicOn.FunctionRing.eqOn_toNF_toFunctionRing`.
-/
theorem toNF_toFunctionRing (hf : MeromorphicOn f U) :
    toNF hf.toFunctionRing =ᶠ[codiscreteWithin U] f := toNF_eventuallyEq rfl

/--
The canonical representative of an element is zero along `codiscreteWithin U` iff the element
vanishes.
-/
theorem toNF_eventuallyEq_zero_iff {a : functionRing 𝕜 𝕜' U} :
    toNF a =ᶠ[codiscreteWithin U] 0 ↔ a = 0 := by
  rw [← Germ.coe_eq, coe_toNF, Germ.coe_zero, ZeroMemClass.coe_eq_zero]

/--
On preperfect sets, any normal-form representative of an element agrees with the canonical
representative on `U`.
-/
theorem eqOn_toNF (hU : Preperfect U) {a : functionRing 𝕜 𝕜' U}
    (h₁g : MeromorphicNFOn g U) (h₂g : (g : Germ (codiscreteWithin U) 𝕜') = a) :
    EqOn g (toNF a) U := fun x hx ↦
  (((h₁g hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (meromorphicNFOn_toNF a hx)).1
    (MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (h₁g.meromorphicOn x hx) (meromorphicOn_toNF a x hx) hx hU
      (Germ.coe_eq.1 (by rw [h₂g, coe_toNF])))).eq_of_nhds

/--
On preperfect sets, the canonical representative of the element represented by a function `f` in
normal form agrees with `f` on `U`.
-/
theorem eqOn_toNF_toFunctionRing (hU : Preperfect U) (hf : MeromorphicNFOn f U) :
    EqOn (toNF hf.meromorphicOn.toFunctionRing) f U :=
  (eqOn_toNF hU hf rfl).symm

theorem toNF_zero : toNF (0 : functionRing 𝕜 𝕜' U) =ᶠ[codiscreteWithin U] 0 :=
  toNF_eventuallyEq rfl

/-- On preperfect sets, the canonical representative of zero vanishes on `U`. -/
theorem eqOn_toNF_zero (hU : Preperfect U) : EqOn (toNF (0 : functionRing 𝕜 𝕜' U)) 0 U :=
  (eqOn_toNF hU (g := 0) analyticOnNhd_const.meromorphicNFOn rfl).symm

theorem toNF_one : toNF (1 : functionRing 𝕜 𝕜' U) =ᶠ[codiscreteWithin U] 1 :=
  toNF_eventuallyEq rfl

/-- On preperfect sets, the canonical representative of one is constant one on `U`. -/
theorem eqOn_toNF_one (hU : Preperfect U) : EqOn (toNF (1 : functionRing 𝕜 𝕜' U)) 1 U :=
  (eqOn_toNF hU (g := 1) analyticOnNhd_const.meromorphicNFOn rfl).symm

theorem toNF_add (a b : functionRing 𝕜 𝕜' U) :
    toNF (a + b) =ᶠ[codiscreteWithin U] toNF a + toNF b :=
  toNF_eventuallyEq (by simp)

theorem toNF_neg (a : functionRing 𝕜 𝕜' U) : toNF (-a) =ᶠ[codiscreteWithin U] -toNF a :=
  toNF_eventuallyEq (by simp)

theorem toNF_sub (a b : functionRing 𝕜 𝕜' U) :
    toNF (a - b) =ᶠ[codiscreteWithin U] toNF a - toNF b :=
  toNF_eventuallyEq (by simp)

theorem toNF_mul (a b : functionRing 𝕜 𝕜' U) :
    toNF (a * b) =ᶠ[codiscreteWithin U] toNF a * toNF b :=
  toNF_eventuallyEq (by simp)

theorem toNF_inv (a : functionRing 𝕜 𝕜' U) : toNF a⁻¹ =ᶠ[codiscreteWithin U] (toNF a)⁻¹ :=
  toNF_eventuallyEq (by simp)

/--
On preperfect sets, the canonical representative of an inverse is the inverse of the canonical
representative on `U`.
-/
theorem eqOn_toNF_inv (hU : Preperfect U) (a : functionRing 𝕜 𝕜 U) :
    EqOn (toNF a⁻¹) (toNF a)⁻¹ U :=
  (eqOn_toNF hU (meromorphicNFOn_inv.2 (meromorphicNFOn_toNF a)) (by simp)).symm

theorem toNF_div (a b : functionRing 𝕜 𝕜' U) :
    toNF (a / b) =ᶠ[codiscreteWithin U] toNF a / toNF b :=
  toNF_eventuallyEq (by simp)

theorem toNF_pow (a : functionRing 𝕜 𝕜' U) (n : ℕ) :
    toNF (a ^ n) =ᶠ[codiscreteWithin U] toNF a ^ n :=
  toNF_eventuallyEq (by simp)

theorem toNF_zpow (a : functionRing 𝕜 𝕜' U) (n : ℤ) :
    toNF (a ^ n) =ᶠ[codiscreteWithin U] toNF a ^ n :=
  toNF_eventuallyEq (by simp)

/--
On preperfect sets, the canonical representative of an integer power is the power of the canonical
representative on `U`.
-/
theorem eqOn_toNF_zpow (hU : Preperfect U) (a : functionRing 𝕜 𝕜 U) (n : ℤ) :
    EqOn (toNF (a ^ n)) (toNF a ^ n) U :=
  (eqOn_toNF hU (meromorphicNFOn_toNF a).zpow (by simp)).symm

theorem toNF_sum {ι : Type*} (s : Finset ι) (c : ι → functionRing 𝕜 𝕜' U) :
    toNF (∑ i ∈ s, c i) =ᶠ[codiscreteWithin U] ∑ i ∈ s, toNF (c i) :=
  toNF_eventuallyEq ((map_sum (Germ.coeRingHom _) _ s).trans (by simp))

/-!
### The Algebra Structure over the Field of Constants

The ring `functionRing 𝕜 𝕜' U` is an algebra over `𝕜'`: the algebra map sends a constant to the
element represented by the corresponding constant function. If `functionRing 𝕜 𝕜' U` is a field,
this makes it a field extension of the field `𝕜'` of constants.
-/

/--
The ring of meromorphic functions modulo equality along `codiscreteWithin U` is stable under
multiplication with constants.
-/
theorem smul_mem (c : 𝕜') {γ : Germ (codiscreteWithin U) 𝕜'} (hγ : γ ∈ functionRing 𝕜 𝕜' U) :
    c • γ ∈ functionRing 𝕜 𝕜' U := by
  obtain ⟨f, hf, rfl⟩ := mem_functionRing_iff.1 hγ
  exact coe_mem_functionRing ((const c).mul hf)

/--
The ring of meromorphic functions modulo equality along `codiscreteWithin U` is an algebra over
`𝕜'`. The algebra map sends a constant to the element represented by the corresponding constant
function. The structure is the restriction of the algebra structure on germs; if `𝕜' = 𝕜`, this
ensures that the instance agrees definitionally with the algebra structure that
`functionRing 𝕜 𝕜 U` carries as a subalgebra.
-/
instance instAlgebra : Algebra 𝕜' (functionRing 𝕜 𝕜' U) where
  smul c a := ⟨c • (a : Germ (codiscreteWithin U) 𝕜'), smul_mem c a.property⟩
  algebraMap := (algebraMap 𝕜' (Germ (codiscreteWithin U) 𝕜')).codRestrict
    (functionRing 𝕜 𝕜' U) fun c ↦ coe_mem_functionRing (const c)
  commutes' c a := Subtype.ext (Algebra.commutes c (a : Germ (codiscreteWithin U) 𝕜'))
  smul_def' c a := Subtype.ext (Algebra.smul_def c (a : Germ (codiscreteWithin U) 𝕜'))

instance : IsScalarTower 𝕜 𝕜' (functionRing 𝕜 𝕜' U) where
  smul_assoc a c := by
    rintro ⟨γ, hγ⟩
    induction γ using Germ.inductionOn with | _ f
    exact Subtype.ext (congrArg Germ.ofFun (smul_assoc a c f))

@[simp, norm_cast]
theorem coe_smul (c : 𝕜') (a : functionRing 𝕜 𝕜' U) :
    ((c • a : functionRing 𝕜 𝕜' U) : Germ (codiscreteWithin U) 𝕜') = c • a := rfl

@[simp, norm_cast]
theorem coe_algebraMap (c : 𝕜') :
    (algebraMap 𝕜' (functionRing 𝕜 𝕜' U) c : Germ (codiscreteWithin U) 𝕜') =
      algebraMap 𝕜' (Germ (codiscreteWithin U) 𝕜') c := rfl

/-- The image of a constant is the element represented by the corresponding constant function. -/
theorem algebraMap_eq_toFunctionRing (c : 𝕜') :
    algebraMap 𝕜' (functionRing 𝕜 𝕜' U) c =
      (const c : MeromorphicOn (fun _ ↦ c : 𝕜 → 𝕜') U).toFunctionRing := rfl

/--
If `codiscreteWithin U` is nontrivial, the embedding of constants is injective. If
`functionRing 𝕜 𝕜' U` is a field, no assumption is needed, see `RingHom.injective`.
-/
theorem algebraMap_injective (h : (codiscreteWithin U).NeBot) :
    Function.Injective (algebraMap 𝕜' (functionRing 𝕜 𝕜' U)) :=
  fun _ _ hcd ↦ Germ.const_inj.1 (congrArg Subtype.val hcd)

/--
The canonical representative of a constant is the constant function along `codiscreteWithin U`.
-/
theorem toNF_algebraMap (c : 𝕜') :
    toNF (algebraMap 𝕜' (functionRing 𝕜 𝕜' U) c) =ᶠ[codiscreteWithin U] fun _ ↦ c :=
  toNF_eventuallyEq rfl

/-- On preperfect sets, the canonical representative of a constant is constant on `U`. -/
theorem eqOn_toNF_algebraMap (hU : Preperfect U) (c : 𝕜') :
    EqOn (toNF (algebraMap 𝕜' (functionRing 𝕜 𝕜' U) c)) (fun _ ↦ c) U :=
  (eqOn_toNF hU analyticOnNhd_const.meromorphicNFOn rfl).symm

/--
Variant of `MeromorphicOn.FunctionRing.toNF_algebraMap` for scalars in `𝕜`: the canonical
representative of a scalar is the constant function along `codiscreteWithin U`.
-/
theorem toNF_algebraMap' (c : 𝕜) :
    toNF (algebraMap 𝕜 (functionRing 𝕜 𝕜' U) c) =ᶠ[codiscreteWithin U]
      fun _ ↦ algebraMap 𝕜 𝕜' c :=
  toNF_eventuallyEq rfl

theorem toNF_smul (c : 𝕜') (a : functionRing 𝕜 𝕜' U) :
    toNF (c • a) =ᶠ[codiscreteWithin U] c • toNF a :=
  toNF_eventuallyEq (by simp)

end FunctionRing

end MeromorphicOn

/-!
## The Global Case

For `U = univ`, the ring `MeromorphicOn.functionRing 𝕜 𝕜' univ` is the ring of meromorphic
functions on `𝕜`, modulo equality away from a discrete set. It is a field whenever `𝕜` is
preconnected, for instance if `𝕜` is `ℝ` or `ℂ`.
-/

/--
If `𝕜` is preconnected, then the ring of meromorphic functions on `𝕜` modulo equality away from a
discrete set is a field. This is `MeromorphicOn.FunctionRing.instField` for `U = univ`, stated
separately so that no `Fact` assumptions are needed.
-/
noncomputable instance MeromorphicOn.FunctionRing.instFieldUniv [PreconnectedSpace 𝕜] :
    Field (functionRing 𝕜 𝕜' univ) :=
  instField (h₁U := ⟨isPreconnected_univ⟩) (h₂U := ⟨nontrivial_univ⟩)

/-- The canonical representative of an element of `functionRing 𝕜 𝕜' univ` is meromorphic. -/
theorem MeromorphicOn.FunctionRing.meromorphic_toNF (a : functionRing 𝕜 𝕜' univ) :
    Meromorphic (toNF a) := meromorphicOn_univ.1 (meromorphicOn_toNF a)

/-- The element of `functionRing 𝕜 𝕜' univ` represented by a meromorphic function. -/
def Meromorphic.toFunctionRing (hf : Meromorphic f) : MeromorphicOn.functionRing 𝕜 𝕜' univ :=
  hf.meromorphicOn.toFunctionRing

@[simp]
theorem Meromorphic.coe_toFunctionRing (hf : Meromorphic f) :
    (hf.toFunctionRing : Germ (codiscreteWithin (univ : Set 𝕜)) 𝕜') = f := rfl
