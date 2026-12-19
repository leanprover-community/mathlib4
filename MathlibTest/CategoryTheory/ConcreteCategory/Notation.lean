module
-- The delaborator tests below define public `meta` declarations mentioning `Delab` and
-- `CategoryTheory.delabOf`, so both must be publicly imported.
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.CoalgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Order.Category.BoolAlg
import Mathlib.Order.Category.Lat
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Category.Stonean.Basic
import Mathlib.Topology.Category.TopCat.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

open CategoryTheory

/-! # Categories whose `of` is the structure constructor -/

example : CommRingCat := ↧ℤ
example : RingCat := ↧ℤ
example : SemiRingCat := ↧ℕ
example : CommSemiRingCat := ↧ℕ
example : TopCat := ↧ℕ
example : Lat := ↧ℕ
example : BoolAlg := ↧Prop

/-! # Categories whose `of` is a def -/

example : GrpCat := ↧(Multiplicative ℤ)
example : CommGrpCat := ↧(Multiplicative ℤ)
example : MonCat := ↧ℕ
example (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : CompHaus := ↧X
example (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] :
    Stonean := ↧X

-- `Profinite` is reducibly `CompHausLike _`, but has its own `Profinite.of`.
section
variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

#guard_expr (↧X : Profinite) =ₛ ↧X

end

/-! # Parameterised categories

The parameters are recovered from the expected type.
-/

example : ModuleCat ℤ := ↧ℤ
example {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] : ModuleCat R := ↧M
example (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A] : CommAlgCat R := ↧A
example (R : Type) [CommRing R] (A : Type) [Ring A] [Algebra R A] : AlgCat R := ↧A
example (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    FGModuleCat R := ↧M
example (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Coalgebra R M] :
    CoalgCat R := ↧M

/-! # Universes -/

example : CommRingCat.{7} := ↧(ULift.{7} ℤ)
example (R : Type) [Ring R] (M : Type 5) [AddCommGroup M] [Module R M] : ModuleCat.{5} R := ↧M

/-! # `↧X` is syntactically `FooCat.of X`

`=ₛ` checks equality of the elaborated terms up to syntax, unlike `rfl`, which would only witness
definitional equality.
-/

#guard_expr (↧ℤ : CommRingCat) =ₛ ↧ℤ
#guard_expr (↧ℤ : ModuleCat ℤ) =ₛ ↧ℤ

-- `rw` needs the term to match `FooCat.of` syntactically.
example : ((↧ℤ : CommRingCat) : Type) = ℤ := by rw [CommRingCat.coe_of]

/-! # The expected type may only be known after postponement -/

example : ModuleCat ℤ := id ↧ℤ
example (f : CommRingCat ⥤ TopCat) : TopCat := f.obj ↧ℤ
example : (↧ℤ : CommRingCat) ⟶ ↧ℤ := CommRingCat.ofHom (RingHom.id _)

/-! # Error messages -/

/-- error: `↧` failed: no bundling map found for the expected type
  ℕ
Expected a type whose head constant `FooCat` has an associated declaration `FooCat.of`. -/
#guard_msgs in
example : ℕ := ↧ℤ

/--
error: `↧` failed: the expected type must be known, but it is
  ?_
-/
#guard_msgs in
example := ↧ℤ

/-! # Delaborator

`CategoryTheory.delabOf` is opt-in per category.
-/

section Delab

@[app_delab CommRingCat.of] public meta def CommRingCat.delabOf' := CategoryTheory.delabOf

/-- info: ↧ℤ : CommRingCat -/
#guard_msgs in
#check (↧ℤ : CommRingCat)

-- A category that has not opted in still prints using `.of`. We use a category local to this file,
-- since every concrete category in Mathlib opts in.
/-- A concrete category that does not opt into the `↧` delaborator. -/
public structure OptOutCat where
  /-- The underlying type. -/
  carrier : Type

/-- Bundle a type as an `OptOutCat`. -/
public def OptOutCat.of (X : Type) : OptOutCat := ⟨X⟩

/-- info: OptOutCat.of ℤ : OptOutCat -/
#guard_msgs in
#check (↧ℤ : OptOutCat)

-- ... unless it is opted in.
@[app_delab OptOutCat.of] public meta def OptOutCat.delabOf := CategoryTheory.delabOf

/-- info: ↧ℤ : OptOutCat -/
#guard_msgs in
#check (↧ℤ : OptOutCat)

-- Opting in also covers the parameterised case.
/-- info: ↧ℤ : ModuleCat ℤ -/
#guard_msgs in
#check (↧ℤ : ModuleCat ℤ)

-- `pp.explicit` falls back to `delabApp`.
/-- info: @CommRingCat.of Int Int.instCommRing : CommRingCat -/
#guard_msgs in
set_option pp.explicit true in
#check (↧ℤ : CommRingCat)

-- `pp.notation false` falls back to `delabApp`, rather than to structure instance notation.
/-- info: CommRingCat.of Int : CommRingCat -/
#guard_msgs in
set_option pp.notation false in
#check (↧ℤ : CommRingCat)

end Delab

/-! # `⇓f` for `FooCat.ofHom f` -/

example : (↧ℤ : CommRingCat) ⟶ ↧ℤ := ⇓(RingHom.id _)
example {R S : CommRingCat} (f : R →+* S) : R ⟶ S := ⇓f
example (f : ℤ →+* ℤ) (g : (↧ℤ : CommRingCat) ⟶ ↧ℤ) : (↧ℤ : CommRingCat) ⟶ ↧ℤ := ⇓f ≫ g
example (f : ℤ →+* ℤ) (g : (↧ℤ : CommRingCat) ⟶ ↧ℤ) : (↧ℤ : CommRingCat) ⟶ ↧ℤ := g ≫ ⇓f
example (f : Multiplicative ℤ →* Multiplicative ℤ) :
    (↧(Multiplicative ℤ) : GrpCat) ⟶ ↧(Multiplicative ℤ) := ⇓f
example (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (↧X : TopCat) ⟶ ↧Y := ⇓f

-- Parameterised categories
example (f : ℤ →ₗ[ℤ] ℤ) : (↧ℤ : ModuleCat ℤ) ⟶ ↧ℤ := ⇓f
example (R : Type) [CommRing R] (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) : (↧A : CommAlgCat R) ⟶ ↧B := ⇓f

-- `Profinite` has no `Profinite.ofHom`, so `CompHausLike.ofHom _` is used.
section
variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

#guard_expr (⇓(ContinuousMap.id X) : (↧X : Profinite) ⟶ ↧X) =ₛ
  CompHausLike.ofHom _ (ContinuousMap.id X)

end

#guard_expr (⇓(RingHom.id ℤ) : (↧ℤ : CommRingCat) ⟶ ↧ℤ) =ₛ CommRingCat.ofHom (RingHom.id ℤ)
#guard_expr (⇓(LinearMap.id : ℤ →ₗ[ℤ] ℤ) : (↧ℤ : ModuleCat ℤ) ⟶ ↧ℤ) =ₛ
  (ModuleCat.ofHom (LinearMap.id : ℤ →ₗ[ℤ] ℤ) : (↧ℤ : ModuleCat ℤ) ⟶ ↧ℤ)

-- `rw` needs the term to match `FooCat.ofHom` syntactically.
example (f : ℤ →+* ℤ) : (⇓f : (↧ℤ : CommRingCat) ⟶ ↧ℤ).hom = f := by rw [CommRingCat.hom_ofHom]

/-- error: `⇓` failed: the expected type must be a morphism type `X ⟶ Y`, but it is
  ℕ -/
#guard_msgs in
example : ℕ := ⇓(RingHom.id ℤ)

/-- error: `⇓` failed: no bundling map found for the category
  Type
Expected a category whose head constant `FooCat` has an associated declaration `FooCat.ofHom`. -/
#guard_msgs in
example : ℕ ⟶ ℕ := ⇓id

/--
error: `⇓` failed: the expected type must be a morphism type `X ⟶ Y`, but it is
  ?_
-/
#guard_msgs in
example := ⇓(RingHom.id ℤ)

section Delab

/-- info: ⇓(RingHom.id ℤ) : ↧ℤ ⟶ ↧ℤ -/
#guard_msgs in
#check (⇓(RingHom.id ℤ) : (↧ℤ : CommRingCat) ⟶ ↧ℤ)

/-- info: ⇓(RingHom.id ℤ) ≫ ⇓(RingHom.id ℤ) : ↧ℤ ⟶ ↧ℤ -/
#guard_msgs in
#check (⇓(RingHom.id ℤ) ≫ ⇓(RingHom.id ℤ) : (↧ℤ : CommRingCat) ⟶ ↧ℤ)

/-- info: ⇓(MonoidHom.id (Multiplicative ℤ)) : ↧(Multiplicative ℤ) ⟶ ↧(Multiplicative ℤ) -/
#guard_msgs in
#check (⇓(MonoidHom.id _) : (↧(Multiplicative ℤ) : GrpCat) ⟶ ↧(Multiplicative ℤ))

-- The parameterised case.
/-- info: ⇓LinearMap.id : ↧ℤ ⟶ ↧ℤ -/
#guard_msgs in
#check (⇓(LinearMap.id : ℤ →ₗ[ℤ] ℤ) : (↧ℤ : ModuleCat ℤ) ⟶ ↧ℤ)

-- A category that has not opted in still prints using `.ofHom`. We use a category local to this
-- file, since every concrete category in Mathlib opts in.
/-- The category of types and functions, as a category that does not opt into the `⇓`
delaborator. -/
structure OptOutHomCat where
  /-- The underlying type. -/
  carrier : Type

instance : Category OptOutHomCat where
  Hom X Y := X.carrier → Y.carrier
  id _ := id
  comp f g := g ∘ f

/-- Bundle a function as a morphism in `OptOutHomCat`. -/
def OptOutHomCat.ofHom {X Y : Type} (f : X → Y) :
    (⟨X⟩ : OptOutHomCat) ⟶ ⟨Y⟩ := f

/-- info: OptOutHomCat.ofHom id : { carrier := ℤ } ⟶ { carrier := ℤ } -/
#guard_msgs in
#check (⇓(id : ℤ → ℤ) : (⟨ℤ⟩ : OptOutHomCat) ⟶ ⟨ℤ⟩)

-- ... unless it is opted in.
@[app_delab OptOutHomCat.ofHom] public meta def OptOutHomCat.delabOfHom :=
  CategoryTheory.delabOfHom

/-- info: ⇓id : { carrier := ℤ } ⟶ { carrier := ℤ } -/
#guard_msgs in
#check (⇓(id : ℤ → ℤ) : (⟨ℤ⟩ : OptOutHomCat) ⟶ ⟨ℤ⟩)

/--
info: CommRingCat.ofHom (RingHom.id Int) : Quiver.Hom (CommRingCat.of Int) (CommRingCat.of Int)
-/
#guard_msgs in
set_option pp.notation false in
#check (⇓(RingHom.id ℤ) : (↧ℤ : CommRingCat) ⟶ ↧ℤ)

end Delab
