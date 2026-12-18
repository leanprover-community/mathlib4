/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
module

public import Mathlib.Data.PFunctor.Univariate.Basic
public import Mathlib.Order.Setoid.Basic

import Mathlib.SetTheory.Cardinal.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Quotients of Polynomial Functors

This file defines a type of quotients of polynomial functors `QPF`,
and defines its action on types and on functions between them.
-/

universe u v w uA uB

section QPFType

variable (P : PFunctor.{uA, uB})

/--
Auxiliary definition used to implement `QPF.Type`
without making any particular choice about its value.
-/
opaque QPF.TypeImpl :
    { T : Type (max uA uB) // Nonempty T ∧ ∀ i j, Nonempty (P.B i ⊕ P.B j ↪ T) } :=
  ⟨Option (Sigma P.B ⊕ Sigma P.B), ⟨none⟩, fun i j =>
    ⟨.trans (.sumMap (.sigmaMk i) (.sigmaMk j)) .some⟩⟩

/--
`QPF.Type P` is a type large enough such that a quotient of `P` can be specified by defining
a quotient relation on only subsets of `QPF.Type P`, since the value of the quotient relation
on all other types would then be determined uniquely by naturality of the quotient map.

In fact for the type to be large enough it suffices to be nonempty and admit injections from
`P.B i ⊕ P.B j` for each `i j : P.A`.
-/
public def QPF.Type : Type (max uA uB) := QPF.TypeImpl P

public instance QPF.Type.nonempty : Nonempty (QPF.Type P) :=
  (QPF.TypeImpl P).property.left

public theorem QPF.Type.spec (i j : P.A) : Nonempty (P.B i ⊕ P.B j ↪ QPF.Type P) :=
  (QPF.TypeImpl P).property.right i j

end QPFType

/--
A `QPF` is a quotient of a polynomial functor, which is a functor `F` for which there is some
polynomial functor `P` and a family of surjective maps `mk : P α → F α` such that the square
```
     P.map f
    P α → P β
  mk ↓     ↓ mk
    F α → F β
     F.map f
```
commutes for all choices of `f : α → β`.
-/
@[pp_with_univ]
public structure QPF : Type (max uA uB + 1) where
  /--
  The underlying polynomial functor of a `QPF`, which `F` is a quotient of.
  The types `F α` are quotients of `P α`.
  -/
  P : PFunctor.{uA, uB}
  /--
  The `Setoid.ker` of the map `QPF.Obj.mk : P s → F s`.

  Due to limitations with Lean's type theory,
  it is not actually possible to construct a structure containing the kernels of
  all of the maps `mk : P α → F α` for all the possible values of `α : Type u`
  in every universe `u` all at once.
  So, `QPF` only retains this data for `s : Set (QPF.Type P)`,
  which is enough to reconstruct its value on every other type.
  -/
  setoid (s : Set (QPF.Type P)) : Setoid (P s)
  /--
  `F.setoid` is coherent with respect to `P.map`. This ensures that `F.map` is well-defined.
  -/
  mapsto (s t : Set (QPF.Type P)) (f : s → t) : setoid s ≤ (setoid t).comap (P.map f)

namespace QPF

variable (F : QPF.{uA, uB}) {α : Type u} {β : Type v} {γ : Type w}

section inducedSetoid

open Cardinal Set Setoid

-- see lean4#14894
@[macro_inline]
def setoidComputableHack {α : Type*} (s : Setoid α) : Setoid α := Setoid.mk s.r s.iseqv
theorem setoidComputableHack_eq {α : Type*} (s : Setoid α) : setoidComputableHack s = s := rfl

variable (α) in
/--
The unique extension of `QPF.setoid` to a type `α` in an arbitrary universe,
which is compatible with `P.map`. This is the kernel of the map `mk : P α → F α`.
-/
public def inducedSetoid : Setoid (F.P α) :=
  ⨆ (s : Set (QPF.Type F.P)) (f : s → α), (F.setoid s).map (F.P.map f)

/--
`F.inducedSetoid` is coherent with respect to `P.map`.
This ensures that `F.map` is well-defined.
-/
public theorem inducedSetoid_coherent (f : α → β) :
    F.inducedSetoid α ≤ (F.inducedSetoid β).comap (F.P.map f) := by
  unfold inducedSetoid
  apply iSup₂_le
  intro s g
  apply gc_map_comap.le_u
  rw [Setoid.map_map, F.P.map_comp_map]
  apply le_iSup₂_of_le s (f ∘ g)
  rfl

/--
`F.inducedSetoid` agrees with `F.setoid` whenever both are defined.
-/
public theorem inducedSetoid_eq_setoid (s : Set (QPF.Type F.P)) :
    F.inducedSetoid s = F.setoid s := by
  unfold inducedSetoid
  apply le_antisymm
  · apply iSup₂_le
    intro t f
    exact gc_map_comap.l_le (F.mapsto t s f)
  · apply le_iSup₂_of_le s id
    simp

theorem inducedSetoid_unique''_aux (P : PFunctor.{uA, uB})
    (S : Type v) (T : Type w) [Nonempty S] [Nonempty T]
    (hS : ∀ i j, Nonempty (P.B i ⊕ P.B j ↪ S))
    (hT : ∀ i j, Nonempty (P.B i ⊕ P.B j ↪ T))
    (setoid₁ : ∀ α : Type u, Setoid (P α))
    (setoid₂ : ∀ α : Type u, Setoid (P α))
    (mapsto₁ : ∀ α β : Type u, ∀ f : α → β, setoid₁ α ≤ (setoid₁ β).comap (P.map f))
    (mapsto₂ : ∀ α β : Type u, ∀ f : α → β, setoid₂ α ≤ (setoid₂ β).comap (P.map f))
    (agrees : ∀ (α : Type u) (s : Set S) (t : Set T),
      (e₁ : α ≃ s) → (e₂ : α ≃ t) → setoid₁ α = setoid₂ α) :
    setoid₁ ≤ setoid₂ := by
  intro α x y hxy
  induction x with | mk ix ux
  induction y with | mk iy uy
  let i := Set.range ux ∪ Set.range uy
  let kx (o : P.B ix) : i :=
    ⟨ux o, Set.mem_union_left (Set.range uy) (Set.mem_range_self o)⟩
  let ky (o : P.B iy) : i :=
    ⟨uy o, Set.mem_union_right (Set.range ux) (Set.mem_range_self o)⟩
  obtain _ | _ := isEmpty_or_nonempty i
  · have hx : IsEmpty (P.B ix) := kx.isEmpty
    have hy : IsEmpty (P.B iy) := ky.isEmpty
    obtain ⟨q, ⟨kq⟩, hq₁, hq₂⟩ : ∃ q : Set α, Nonempty (α → q) ∧
        lift.{v} #q ≤ lift.{u} #S ∧ lift.{w} #q ≤ lift.{u} #T := by
      obtain _ | _ := isEmpty_or_nonempty α
      · exact ⟨∅, inferInstance, by simp⟩
      · exact ⟨{Classical.arbitrary α}, inferInstance, by simp [Cardinal.one_le_iff_ne_zero]⟩
    apply @mapsto₂ q α (↑)
      (.mk ix (fun o => ⟨ux o, hx.elim o⟩)) (.mk iy (fun o => ⟨uy o, hy.elim o⟩))
    rw [← agrees q _ _
      (Equiv.ofInjective _ (lift_mk_le'.1 hq₁).some.injective)
      (Equiv.ofInjective _ (lift_mk_le'.1 hq₂).some.injective)]
    exact congr(setoid₁ q
      (.mk ix $(Subsingleton.elim _ _))
      (.mk iy $(Subsingleton.elim _ _))).mp (mapsto₁ α q kq hxy)
  have hi₁ : lift.{v} #i ≤ lift.{u} #S := by
    apply (lift_monotone (mk_union_le _ _)).trans
    rw [← lift_le.{uB}, lift_lift, ← lift_lift.{uB}, lift_add]
    apply (lift_monotone (add_le_add mk_range_le_lift mk_range_le_lift)).trans
    rw [← lift_add, lift_lift, lift_lift, Cardinal.add_def, ← lift_lift.{v},
      ← lift_lift.{uB, u}, lift_le, lift_mk_le']
    exact hS ix iy
  have hi₂ : lift.{w} #i ≤ lift.{u} #T := by
    apply (lift_monotone (mk_union_le _ _)).trans
    rw [← lift_le.{uB}, lift_lift, ← lift_lift.{uB}, lift_add]
    apply (lift_monotone (add_le_add mk_range_le_lift mk_range_le_lift)).trans
    rw [← lift_add, lift_lift, lift_lift, Cardinal.add_def, ← lift_lift.{w},
      ← lift_lift.{uB, u}, lift_le, lift_mk_le']
    exact hT ix iy
  apply @mapsto₂ i α (↑) (.mk ix kx) (.mk iy ky)
  obtain ⟨ii, hii⟩ : Function.HasLeftInverse ((↑) : i → α) :=
    Subtype.val_injective.hasLeftInverse
  rw [← agrees i _ _
      (Equiv.ofInjective _ (lift_mk_le'.1 hi₁).some.injective)
      (Equiv.ofInjective _ (lift_mk_le'.1 hi₂).some.injective)]
  exact congr(setoid₁ i
    (.mk ix fun o => $(hii (kx o)))
    (.mk iy fun o => $(hii (ky o)))).mp (mapsto₁ α i ii hxy)

/--
If two families of equivalence relations `setoid₁` and `setoid₂` on the family of types `P α`
are both coherent with respect to `P.map`, and they agree on types of size not more than
`S` and `T`, where `S` and `T` are both nonempty and admit injections from every `P.B i ⊕ P.B j`,
then `setoid₁` and `setoid₂` are in fact equal.

This can be used to show that `QPF.inducedSetoid` is in fact unique in
coherently extending `QPF.setoid`.
-/
public theorem inducedSetoid_unique'' (P : PFunctor.{uA, uB})
    (S : Type v) (T : Type w) [Nonempty S] [Nonempty T]
    (hS : ∀ i j, Nonempty (P.B i ⊕ P.B j ↪ S))
    (hT : ∀ i j, Nonempty (P.B i ⊕ P.B j ↪ T))
    (setoid₁ : ∀ α : Type u, Setoid (P α))
    (setoid₂ : ∀ α : Type u, Setoid (P α))
    (mapsto₁ : ∀ α β : Type u, ∀ f : α → β, setoid₁ α ≤ (setoid₁ β).comap (P.map f))
    (mapsto₂ : ∀ α β : Type u, ∀ f : α → β, setoid₂ α ≤ (setoid₂ β).comap (P.map f))
    (agrees : ∀ (α : Type u) (s : Set S) (t : Set T),
      (e₁ : α ≃ s) → (e₂ : α ≃ t) → setoid₁ α = setoid₂ α) :
    setoid₁ = setoid₂ :=
  le_antisymm (inducedSetoid_unique''_aux P S T hS hT setoid₁ setoid₂ mapsto₁ mapsto₂ agrees)
    (inducedSetoid_unique''_aux P T S hT hS setoid₂ setoid₁ mapsto₂ mapsto₁
      fun α t s e₂ e₁ => (agrees α s t e₁ e₂).symm)

/--
If a family of equivalence relations `setoid` on the family of types `P α`
is coherent with respect to `P.map` and agrees with `F.setoid` on types of size not more than
`QPF.Type` and `T`, where `T` is nonempty and admits injections from every `P.B i ⊕ P.B j`,
then `setoid` is actually equal to `F.inducedSetoid`.
-/
public theorem inducedSetoid_unique' (T : Type v) [Nonempty T]
    (hT : ∀ i j, Nonempty (F.P.B i ⊕ F.P.B j ↪ T)) (setoid : ∀ α : Type u, Setoid (F.P α))
    (mapsto : ∀ α β : Type u, ∀ f : α → β, setoid α ≤ (setoid β).comap (F.P.map f))
    (agrees : ∀ (α : Type u) (s : Set T), (e : α ≃ s) → setoid α = F.inducedSetoid α) :
    setoid = F.inducedSetoid :=
  inducedSetoid_unique'' F.P T (QPF.Type F.P) hT (QPF.Type.spec F.P)
    setoid F.inducedSetoid mapsto @F.inducedSetoid_coherent
    fun α s _ e₁ _ => agrees α s e₁

/--
If a family of equivalence relations `setoid` on the family of types `P α`
is coherent with respect to `P.map` and agrees with `F.setoid` on types of size not more than
`QPF.Type` then `setoid` is actually equal to `F.inducedSetoid`.
-/
public theorem inducedSetoid_unique (setoid : ∀ α : Type u, Setoid (F.P α))
    (mapsto : ∀ α β : Type u, ∀ f : α → β, setoid α ≤ (setoid β).comap (F.P.map f))
    (agrees : ∀ (α : Type u) (s : Set (QPF.Type F.P)) (e : α ≃ s),
      setoid α = (F.setoid s).comap (F.P.mapEquiv e)) :
    setoid = F.inducedSetoid := by
  refine F.inducedSetoid_unique' (QPF.Type F.P) (QPF.Type.spec F.P) setoid mapsto
    fun α s e => ?_
  rw [agrees α s e, ← F.inducedSetoid_eq_setoid]
  apply le_antisymm
  · rw [comap_equiv_eq_map_symm, gc_map_comap]
    apply F.inducedSetoid_coherent
  · apply F.inducedSetoid_coherent

end inducedSetoid

@[expose] public section

variable (α) in
/-- Apply a `QPF` to an type. -/
@[coe, implicit_reducible]
def Obj := Quotient (inducedSetoid F α)

instance : CoeFun QPF.{uA, uB} (fun _ => Type u → Type (max u uA uB)) where
  coe := Obj

variable {F} in
/-- Make an element of `F α` from a `F.P α`.

Important: You should use `PFunctor.Obj.mk` instead of the quotient constructor `⟦_⟧`
to avoid abuse of the definitional equality between `F α` and `Quotient (inducedSetoid F α)`. -/
@[implicit_reducible]
def Obj.mk (x : F.P α) : F α := Quotient.mk (inducedSetoid F α) x

variable (α) in
theorem Obj.ker_mk : Setoid.ker QPF.Obj.mk = F.inducedSetoid α :=
  Setoid.ext fun _ _ => Quotient.eq

variable {F} in
@[induction_eliminator, cases_eliminator, elab_as_elim]
theorem Obj.ind {motive : F α → Prop} (mk : ∀ x, motive (Obj.mk x)) (x : F α) : motive x :=
  Quotient.ind mk x

variable {F} in
/-- A version of `Quotient.lift` for `QPF.Obj`. You should use this instead of `Quotient.lift`
in order to avoid defeq abuse. -/
@[implicit_reducible]
def Obj.lift {β : Sort*} (f : F.P α → β) (hf : ∀ x y, F.inducedSetoid α x y → f x = f y)
    (x : F α) : β :=
  Quotient.lift f hf x

variable {F} in
theorem Obj.lift_mk {β : Sort*} (f : F.P α → β) (hf : ∀ x y, F.inducedSetoid α x y → f x = f y)
    (x : F.P α) : Obj.lift f hf (.mk x) = f x :=
  rfl

variable (f : α → β) (g : β → γ) (x : F α)

/-- Apply a `QPF` to a function. -/
def map : F α → F β :=
  Quotient.map (F.P.map f) (F.inducedSetoid_coherent f)

instance : Functor F.Obj where map := @map F

@[simp]
theorem map_eq_map {α β : Type u} (f : α → β) (x : F α) : f <$> x = F.map f x := rfl

@[simp]
protected theorem map_mk (x : F.P α) : F.map f (.mk x) = .mk (F.P.map f x) := rfl

@[simp]
theorem map_id_apply : F.map id x = x := by cases x; rfl

@[simp]
theorem map_id_apply' : F.map (fun x : α => x) x = x := F.map_id_apply x

theorem map_map : F.map g (F.map f x) = F.map (g ∘ f) x := by cases x; rfl

@[simp]
theorem map_id : F.map (@id α) = id := funext F.map_id_apply

@[simp]
theorem map_id' : F.map (fun x : α => x) = fun x => x := funext F.map_id_apply'

theorem map_comp_map : F.map g ∘ F.map f = F.map (g ∘ f) := funext (F.map_map f g)

variable {f} in
theorem map_injective [Nonempty α] (hf : f.Injective) : (F.map f).Injective := by
  intro x y hxy
  apply_fun F.map f.invFun at hxy
  rwa [F.map_map, F.map_map, f.invFun_comp hf, F.map_id_apply, F.map_id_apply] at hxy

variable {f} in
theorem map_surjective (hf : f.Surjective) : (F.map f).Surjective := by
  apply Quotient.map_surjective
  exact F.P.map_surjective hf

end

end QPF
