/-
Copyright (c) 2026 Jiaxi Mo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiaxi Mo
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Trace representatives of algebra modules

Fix a functional `Φ : A →ₗ[k] k`. An element `f` represents the trace of a module `V` if
`Φ (f * a)` is the trace of the action of `a` on `V` for every `a`. We allow infinite-dimensional
algebras. For instance, taking the coefficient of the identity in a group algebra gives a
separating pairing even for infinite groups. In this case every representable functional
has finite support on the group basis.

Left separation gives uniqueness and implies that `f` kills the annihilator of `V` on the left.
It also lets us transfer identities of the form `Φ (a * x) = Φ (x * b)` to `a * f = f * b`.
This covers both symmetric pairings and pairings twisted by an automorphism.

If every left factor can be moved to the right, a trace representative of a finite-dimensional
simple module with `f * f ≠ 0` yields a central idempotent.
The proof inverts the action of the representative in the image algebra.
-/

public section

section Pairing

variable {k : Type*} (A : Type*) [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (Φ : A →ₗ[k] k)

/-- The multiplication pairing induced by `Φ` separates elements in its left argument. -/
class IsSeparatingLeftAlg : Prop where
  separatingLeft : ∀ a : A, (∀ b : A, Φ (a * b) = 0) → a = 0

lemma isSeparatingLeftAlg_iff :
    IsSeparatingLeftAlg A Φ ↔ ((LinearMap.mul k A).compr₂ Φ).SeparatingLeft :=
  ⟨fun h => h.separatingLeft, fun h => ⟨h⟩⟩

end Pairing

lemma IsSeparatingLeftAlg.eq_iff {k A : Type*} [CommRing k] [NonUnitalNonAssocRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (Φ : A →ₗ[k] k) [IsSeparatingLeftAlg A Φ]
    {a b : A} : a = b ↔ ∀ c, Φ (a * c) = Φ (b * c) :=
  ⟨by rintro rfl _; rfl, fun h =>
    ((isSeparatingLeftAlg_iff A Φ).mp inferInstance).injective (LinearMap.ext h)⟩

/-- A vector of a nonisomorphic simple module is fixed by some element annihilating
the given simple module, provided the latter is finite over its endomorphism ring. -/
theorem IsSimpleModule.exists_smul_eq_zero_and_smul_eq_self
    {A V W : Type*} [Ring A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    [IsSimpleModule A V] [IsSimpleModule A W] [IsEmpty (V ≃ₗ[A] W)]
    [Module.Finite (Module.End A V) V] (w : W) : ∃ a : A, (∀ v : V, a • v = 0) ∧ a • w = w := by
  -- Evaluation on a finite basis detects the annihilator of V.
  let B := Module.finBasis (Module.End A V) V
  let E : A →ₗ[A] (Fin (Module.finrank (Module.End A V) V) → V) :=
    LinearMap.pi fun i => LinearMap.toSpanSingleton A V (B i)
  let L := LinearMap.toSpanSingleton A W w
  suffices w ∈ Submodule.map L E.ker by
    obtain ⟨a, ha, haw⟩ := this
    have he : Module.toModuleEnd (Module.End A V) V a = 0 :=
      B.ext fun i => congrFun (LinearMap.mem_ker.mp ha) i
    exact ⟨a, fun v => LinearMap.congr_fun he v, haw⟩
  -- If L vanishes on the kernel, it extends along E to a map from a finite power of V.
  rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.map L E.ker) with h | h
  · have hk : E.ker ≤ L.ker := Submodule.map_le_iff_le_comap.mp h.le
    let ι := E.range.subtype.comp E.quotKerEquivRange.toLinearMap
    have hi : Function.Injective ι :=
      E.range.subtype_injective.comp E.quotKerEquivRange.injective
    obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property ι hi (E.ker.liftQ L hk)
    have hz : g = 0 := by
      ext i v
      exact LinearMap.congr_fun ((LinearMap.bijective_or_eq_zero
        (g.comp (LinearMap.single A (fun _ => V) i))).resolve_left fun h =>
          IsEmpty.false (LinearEquiv.ofBijective _ h)) v
    have hw := LinearMap.congr_fun hg (Submodule.Quotient.mk (1 : A))
    rw [hz, LinearMap.zero_comp, LinearMap.zero_apply, Submodule.liftQ_apply] at hw
    rw [← (hw.trans (one_smul A w))]
    exact zero_mem _
  · simp [h]

section Trace

variable {k A V : Type*} [CommRing k] [Semiring A] [Algebra k A] {Φ : A →ₗ[k] k}
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

variable (Φ V) in
/-- The linear functional defined by left multiplication by `f` followed by `Φ`
is the trace of the action of `A` on `V`. -/
@[expose] def IsTraceRepresentative (f : A) : Prop :=
  ∀ a, Φ (f * a) = LinearMap.trace k V (Algebra.lsmul k k V a)

lemma isTraceRepresentative_iff {f : A} :
    IsTraceRepresentative V Φ f ↔ ∀ a, Φ (f * a) = LinearMap.trace k V (Algebra.lsmul k k V a) :=
  Iff.rfl

/-- Evaluating at the identity gives the dimension of a finite free module. -/
lemma IsTraceRepresentative.apply_eq_finrank [Module.Finite k V] [Module.Free k V]
    {f : A} (hf : IsTraceRepresentative V Φ f) : Φ f = Module.finrank k V := by
  simpa using hf 1

lemma IsTraceRepresentative.ne_zero_of_charZero [CharZero k] [Nontrivial V] [Module.Finite k V]
    [Module.Free k V] {f : A} (hf : IsTraceRepresentative V Φ f) : Φ f ≠ 0 := by
  simp [hf.apply_eq_finrank, Module.finrank_eq_zero_iff_of_free, ← not_nontrivial_iff_subsingleton,
    ‹Nontrivial V›]

end Trace

namespace IsTraceRepresentative

section Ring

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] {Φ : A →ₗ[k] k}
    [IsSeparatingLeftAlg A Φ] [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    {f : A}

lemma unique {g : A} (hf : IsTraceRepresentative V Φ f) (hg : IsTraceRepresentative V Φ g) :
    f = g := (IsSeparatingLeftAlg.eq_iff Φ).mpr fun c => by rw [hf c, hg c]

/-- Moving a factor across the pairing moves it across the trace representative. -/
lemma mul_eq_mul_of_apply_mul_eq {a b : A} (hf : IsTraceRepresentative V Φ f)
    (hab : ∀ x, Φ (a * x) = Φ (x * b)) : a * f = f * b := by
  refine (IsSeparatingLeftAlg.eq_iff Φ).mpr fun x => ?_
  rw [mul_assoc a, hab, mul_assoc f, mul_assoc f, hf (x * b), hf (b * x),
    map_mul (Algebra.lsmul k k V) x b, map_mul (Algebra.lsmul k k V) b x, LinearMap.trace_mul_comm]

/-- The trace representative kills the annihilator of its module on the left. -/
lemma mul_eq_zero_of_forall_smul_eq_zero {a : A}
    (hf : IsTraceRepresentative V Φ f) (ha : ∀ v : V, a • v = 0) : f * a = 0 := by
  have ha' : Algebra.lsmul k k V a = 0 := LinearMap.ext ha
  apply IsSeparatingLeftAlg.separatingLeft (Φ := Φ)
  intro b
  rw [mul_assoc, hf _, map_mul, ha', zero_mul, map_zero]

/-- A trace representative vanishes on every nonisomorphic simple module.
Only the source module needs to be finite over its endomorphism ring. -/
theorem smul_eq_zero_of_isEmpty {W : Type*} [AddCommGroup W] [Module A W]
    [IsSimpleModule A V] [IsSimpleModule A W] [IsEmpty (V ≃ₗ[A] W)]
    [Module.Finite (Module.End A V) V] (hf : IsTraceRepresentative V Φ f) (w : W) :
    f • w = 0 := by
  obtain ⟨a, ha, haw⟩ := IsSimpleModule.exists_smul_eq_zero_and_smul_eq_self (A := A) (V := V) w
  rw [← haw, ← mul_smul, hf.mul_eq_zero_of_forall_smul_eq_zero ha, zero_smul]

end Ring

section Field

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] {Φ : A →ₗ[k] k}
    [AddCommGroup V] [Module k V] [Module.Finite k V] {f : A}

/-- Find a preimage of the inverse in the finite-dimensional image algebra.
This needs no algebraic closure or density theorem. -/
private lemma exists_mul_eq_one_of_injective {t : A} (f : A →ₐ[k] Module.End k V)
    (hi : Function.Injective (f t)) : ∃ b : A, f (t * b) = 1 := by
  let T : f.range := ⟨f t, (AlgHom.mem_range f).mpr ⟨t, rfl⟩⟩
  let L := Algebra.lmul k f.range T
  have hinj : Function.Injective L := by
    intro x y h
    refine Subtype.ext (LinearMap.ext fun v => hi ?_)
    exact DFunLike.congr_fun (congrArg Subtype.val h) v
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj (1 : f.range)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range f).mp y.property
  refine ⟨b, ?_⟩
  rw [map_mul, hb]
  exact congrArg Subtype.val hy

variable [Module A V] [IsScalarTower k A V] [IsSimpleModule A V] [IsSeparatingLeftAlg A Φ]

/-- If left factors can be moved across the pairing, the image of `f` is stable under
the action of `A`. Simplicity and finite dimensionality make this action invertible. -/
lemma bijective_lsmul_of_mul_self_ne_zero (hf : IsTraceRepresentative V Φ f)
    (hΦ : ∀ a : A, ∃ b : A, ∀ x : A, Φ (a * x) = Φ (x * b)) (hff : f * f ≠ 0) :
    Function.Bijective (Algebra.lsmul k k V f) := by
  have hv : ∃ v : V, f • v ≠ 0 := by
    by_contra! h
    exact hff (hf.mul_eq_zero_of_forall_smul_eq_zero h)
  obtain ⟨v, hv⟩ := hv
  suffices hs : Function.Surjective (Algebra.lsmul k k V f) from
    ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
  intro w
  obtain ⟨a, ha : a • f • v = w⟩ := IsSimpleModule.toSpanSingleton_surjective A hv w
  obtain ⟨b, hb⟩ := hΦ a
  refine ⟨b • v, ?_⟩
  change f • b • v = w
  rw [← mul_smul, ← hf.mul_eq_mul_of_apply_mul_eq hb, mul_smul, ha]

/-- Inverting the action of a trace representative in the image algebra produces a central
idempotent. This works over arbitrary fields and does not require `f` itself to be central. -/
theorem exists_isIdempotentElem_of_mul_self_ne_zero (hf : IsTraceRepresentative V Φ f)
    (hΦ : ∀ a : A, ∃ b : A, ∀ x : A, Φ (a * x) = Φ (x * b)) (hff : f * f ≠ 0) :
    ∃ e : A, e ∈ Set.center A ∧ IsIdempotentElem e ∧ (∀ v : V, e • v = v) ∧
      ∀ a : A, (∀ v : V, a • v = 0) → a * e = 0 := by
  let ρ := Algebra.lsmul k k V (A := A)
  have hi : Function.Injective (ρ f) := (hf.bijective_lsmul_of_mul_self_ne_zero hΦ hff).1
  obtain ⟨b, hb⟩ := exists_mul_eq_one_of_injective ρ hi
  -- The action on V is faithful on the right ideal generated by f.
  have hu (a c : A) (h : ρ (f * a) = ρ (f * c)) : f * a = f * c := by
    rw [map_mul, map_mul] at h
    have hac : ρ a = ρ c := LinearMap.ext fun v => hi (DFunLike.congr_fun h v)
    have h0 : ρ (a - c) = 0 := by rw [map_sub, hac, sub_self]
    have hp := hf.mul_eq_zero_of_forall_smul_eq_zero (a := a - c) fun v =>
      DFunLike.congr_fun h0 v
    rwa [mul_sub, sub_eq_zero] at hp
  have hc (a : A) : f * b * a = a * (f * b) := by
    have h : ρ (f * b * a) = ρ (a * (f * b)) := by
      rw [map_mul, hb, map_mul, hb, one_mul, mul_one]
    obtain ⟨d, hd⟩ := hΦ a
    rw [mul_assoc, ← mul_assoc a, hf.mul_eq_mul_of_apply_mul_eq hd, mul_assoc] at h ⊢
    exact hu _ _ h
  refine ⟨f * b, Semigroup.mem_center_iff.mpr fun a => (hc a).symm, ?_,
    fun v => DFunLike.congr_fun hb v, fun a ha => ?_⟩
  · change f * b * (f * b) = f * b
    rw [mul_assoc]
    apply hu
    rw [← mul_assoc, map_mul, hb, one_mul]
  · rw [← hc, mul_assoc]
    exact hf.mul_eq_zero_of_forall_smul_eq_zero fun v => by rw [mul_smul, ha, smul_zero]

end Field

end IsTraceRepresentative
