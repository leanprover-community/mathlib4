import Mathlib.Tactic.Simps.Generalized
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Tests for `simps!!` with limits -/

open CategoryTheory Limits

namespace SimpsGenTest

variable {C : Type*} [Category* C] {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}

/-! The generalized projections used here are registered in Mathlib, next to `PullbackCone.fst`,
`pullback.fst`, `Fork.ι`, …; see `Mathlib.Tactic.Simps.Generalized`. -/

/-! ### Pullback cones -/

@[simps!!]
def cone {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) : PullbackCone f g :=
  PullbackCone.mk a b w

/-! ### Morphisms into pullbacks -/

@[simps!!]
noncomputable def toPb [HasPullback f g] {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) :
    W ⟶ pullback f g :=
  pullback.lift a b w

/-! ### Isomorphisms of pullbacks -/

@[simps!!]
noncomputable def swap [HasPullback f g] [HasPullback g f] : pullback f g ≅ pullback g f :=
  pullbackSymmetry f g

/-- An isomorphism given by its components. -/
@[simps!!]
noncomputable def swap' [HasPullback f g] [HasPullback g f] : pullback f g ≅ pullback g f where
  hom := pullback.lift (pullback.snd f g) (pullback.fst f g) (pullback.condition).symm
  inv := pullback.lift (pullback.snd g f) (pullback.fst g f) (pullback.condition).symm

/-- An isomorphism between a pullback and an object that is not a limit. -/
@[simps!!]
noncomputable def idPb [HasPullback (𝟙 Z) g] : pullback (𝟙 Z) g ≅ Y where
  hom := pullback.snd _ _
  inv := pullback.lift g (𝟙 Y) (by simp)
  hom_inv_id := by ext <;> simp [← pullback.condition]

/-! ### Forks and limit forks -/

variable {f' g' : X ⟶ Y}


@[simps!!]
def fork {P : C} (ι : P ⟶ X) (w : ι ≫ f' = ι ≫ g') : Fork f' g' := Fork.ofι ι w


@[simps!!]
def forkIsLimit {P : C} (ι : P ⟶ X) (w : ι ≫ f' = ι ≫ g') [Mono ι]
    (lift : ∀ {W : C} (k : W ⟶ X), k ≫ f' = k ≫ g' → (W ⟶ P))
    (fac : ∀ {W : C} (k : W ⟶ X) (hk : k ≫ f' = k ≫ g'), lift k hk ≫ ι = k) :
    IsLimit (Fork.ofι ι w) :=
  Fork.IsLimit.mk _ (fun s => lift s.ι s.condition) (fun s => fac _ _)
    (fun s m hm => by rw [← cancel_mono ι, fac]; exact hm)

/-! ### The generated lemmas -/

section
variable {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g)

example : (cone a b w).pt = W := cone_pt a b w
example : (cone a b w).fst = a := cone_fst a b w
example : (cone a b w).snd = b := cone_snd a b w
-- `π` is hidden in favor of `fst` and `snd`
#guard_msgs (drop error) in #check cone_π_app

variable [HasPullback f g] [HasPullback g f]

example : toPb a b w ≫ pullback.fst f g = a := toPb_fst a b w
example : toPb a b w ≫ pullback.snd f g = b := toPb_snd a b w
example {V : C} (k : X ⟶ V) : toPb a b w ≫ pullback.fst f g ≫ k = a ≫ k := by simp

example : swap.hom ≫ pullback.fst g f = pullback.snd f g := swap_hom_fst
example : swap.hom ≫ pullback.snd g f = pullback.fst f g := swap_hom_snd
example : swap.inv ≫ pullback.fst f g = pullback.snd g f := swap_inv_fst
example : swap.inv ≫ pullback.snd f g = pullback.fst g f := swap_inv_snd
example : pullback.lift a b w ≫ swap.hom = pullback.lift b a w.symm := swap_lift_hom a b w
example (a : W ⟶ Y) (b : W ⟶ X) (w : a ≫ g = b ≫ f) :
    pullback.lift a b w ≫ swap.inv = pullback.lift b a w.symm := swap_lift_inv a b w
example {V : C} (k : pullback g f ⟶ V) :
    pullback.lift a b w ≫ swap.hom ≫ k = pullback.lift b a w.symm ≫ k := by simp
-- no lemmas about `lift ≫ swap.hom ≫ fst`: they follow from `swap_hom_fst` and `lift_fst`
#guard_msgs (drop error) in #check swap_hom_lift_fst
-- no lemma about `swap.hom` itself: `fst` and `snd` apply to it
#guard_msgs (drop error) in #check swap_hom

example : swap'.hom ≫ pullback.fst g f = pullback.snd f g := swap'_hom_fst

variable [HasPullback (𝟙 Z) g]

example (a : W ⟶ Z) (b : W ⟶ Y) (w : a ≫ 𝟙 Z = b ≫ g) : pullback.lift a b w ≫ idPb.hom = b :=
  idPb_lift_hom a b w
example : idPb.inv ≫ pullback.fst (𝟙 Z) g = g := idPb_inv_fst
example : idPb.inv ≫ pullback.snd (𝟙 Z) g = 𝟙 Y := idPb_inv_snd

end

section
variable {P : C} (ι : P ⟶ X) (w : ι ≫ f' = ι ≫ g')

example : (fork ι w).pt = P := fork_pt ι w
example : (fork ι w).ι = ι := fork_ι ι w

variable [Mono ι] (lift : ∀ {W : C} (k : W ⟶ X), k ≫ f' = k ≫ g' → (W ⟶ P))
    (fac : ∀ {W : C} (k : W ⟶ X) (hk : k ≫ f' = k ≫ g'), lift k hk ≫ ι = k)

example {W : C} (k : W ⟶ X) (hk : k ≫ f' = k ≫ g') :
    Fork.IsLimit.lift (forkIsLimit ι w lift fac) k hk = lift k hk :=
  forkIsLimit_lift ι w lift fac k hk
example {W : C} (k : W ⟶ X) (hk : k ≫ f' = k ≫ g') :
    Fork.IsLimit.lift (forkIsLimit ι w lift fac) k hk = lift k hk := by
  simp

end

/-! ### Arguments that the self argument doesn't determine

In `BinaryFan.IsLimit.lift {W : C} {s : BinaryFan X Y} (h : IsLimit s) (f : W ⟶ X) (g : W ⟶ Y)`,
`W` comes before the self argument `h`, but its type doesn't determine it: `W` is moved after `h`,
with `f` and `g`. -/

section
variable [HasBinaryProduct X Y]

@[simps!!]
noncomputable def fanIsLimit : IsLimit (BinaryFan.mk (prod.fst : X ⨯ Y ⟶ X) prod.snd) :=
  prodIsProd X Y

example {W : C} (a : W ⟶ X) (b : W ⟶ Y) :
    BinaryFan.IsLimit.lift fanIsLimit a b = prod.lift a b :=
  fanIsLimit_lift a b
#guard_msgs (drop error) in #check fanIsLimit_lift_1
end

/-! ### Unfolding definitions

The value that a generalized projection is stuck on is unfolded, one step at a time, until the
generalized projection computes: `myMap ≫ pullback.fst` is computed from
`pullback.lift … ≫ pullback.fst`, and `(myIso).inv ≫ pullback.fst` from
`(pullbackSymmetry f g).inv ≫ pullback.fst` (not from the unfolding of `pullbackSymmetry`). -/

section
variable [HasPullback f g] [HasPullback g f]

noncomputable def myMap (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] [HasPullback g f] :
    pullback f g ⟶ pullback g f :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
noncomputable def myIso (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] [HasPullback g f] :
    pullback f g ≅ pullback g f :=
  pullbackSymmetry f g
noncomputable def myIso' (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] [HasPullback g f] :
    pullback f g ≅ pullback g f :=
  myIso f g

@[simps!!]
noncomputable def unfMap : pullback f g ⟶ pullback g f := myMap f g
@[simps!!]
noncomputable def unfIso : pullback f g ≅ pullback g f := myIso' f g
@[simps!!]
noncomputable def unfIsoMk : pullback f g ≅ pullback g f where
  hom := myMap f g
  inv := myMap g f
  hom_inv_id := by ext <;> simp [myMap]
  inv_hom_id := by ext <;> simp [myMap]
@[simps!!]
noncomputable def unfIsoProj : pullback f g ≅ pullback g f where
  hom := (myIso f g).hom
  inv := (myIso f g).inv
-- in `h ≫ myMap f g ≫ pullback.fst g f`, the projection is stuck on `myMap f g`
@[simps!!]
noncomputable def unfComp (h : pullback f g ⟶ pullback f g) : pullback f g ⟶ pullback g f :=
  h ≫ myMap f g
-- `notUnfold` prevents unfolding
@[simps!! (notUnfold := [``myMap])]
noncomputable def unfNot : pullback f g ⟶ pullback g f := myMap f g

variable {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g)

example : unfMap ≫ pullback.fst g f = pullback.snd f g := unfMap_fst
example : pullback.lift a b w ≫ unfMap = pullback.lift b a w.symm := lift_unfMap a b w
example : unfIso.inv ≫ pullback.fst f g = pullback.snd g f := unfIso_inv_fst
example (a : W ⟶ Y) (b : W ⟶ X) (w : a ≫ g = b ≫ f) :
    pullback.lift a b w ≫ unfIso.inv = pullback.lift b a w.symm := unfIso_lift_inv a b w
example : unfIsoMk.hom ≫ pullback.fst g f = pullback.snd f g := unfIsoMk_hom_fst
example : unfIsoMk.inv ≫ pullback.snd f g = pullback.fst g f := unfIsoMk_inv_snd
example : unfIsoProj.inv ≫ pullback.fst f g = pullback.snd g f := unfIsoProj_inv_fst
example (h : pullback f g ⟶ pullback f g) : unfComp h ≫ pullback.fst g f = h ≫ pullback.snd f g :=
  unfComp_fst h
example : unfNot ≫ pullback.fst g f = myMap f g ≫ pullback.fst g f := unfNot_fst

/-! A lemma whose right-hand side is its left-hand side is not generated, and neither is one
whose right-hand side contains its left-hand side up to associativity, like the η-expansion that
the η-rule then gives (as a `simp` lemma, it would loop). -/

noncomputable def unfTaut : pullback f g ⟶ pullback g f := myMap f g
@[simp] lemma myMap_eq_unfTaut : myMap f g = unfTaut := rfl

/--
warning: `simps!!` did not generate SimpsGenTest.unfTaut_fst: the right-hand side is the left-hand side
  unfTaut ≫ pullback.fst g f
---
warning: `simps!!` did not generate SimpsGenTest.unfTaut_snd: the right-hand side is the left-hand side
  unfTaut ≫ pullback.snd g f
---
warning: `simps!!` did not generate SimpsGenTest.lift_unfTaut: the right-hand side
  pullback.lift (pullback.lift h k w ≫ unfTaut ≫ pullback.fst g f) (pullback.lift h k w ≫ unfTaut ≫ pullback.snd g f) ⋯
contains the left-hand side
  pullback.lift h k w ≫ unfTaut
-/
#guard_msgs in
attribute [simps!!] unfTaut


/-! Recursive definitions are unfolded only as far as they reduce. -/

noncomputable def shift : ℕ → (W ⟶ pullback f g)
  | 0 => pullback.lift a b w
  | n + 1 => shift n
@[simps!!]
noncomputable def unfShift : W ⟶ pullback f g := shift a b w 3

example : unfShift a b w ≫ pullback.fst f g = a := unfShift_fst a b w

variable [HasPullback f f]

noncomputable def sw : pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
noncomputable def iterL : ℕ → (pullback f f ⟶ pullback f f)
  | 0 => 𝟙 _
  | n + 1 => sw ≫ iterL n
noncomputable def iterR : ℕ → (pullback f f ⟶ pullback f f)
  | 0 => sw
  | n + 1 => iterR n ≫ sw
@[simps!!]
noncomputable def unfIterL (n : ℕ) : pullback f f ⟶ pullback f f := iterL n
@[simps!!]
noncomputable def unfIterL' (n : ℕ) : pullback f f ⟶ pullback f f := iterL (n + 1)
@[simps!!]
noncomputable def unfIterR' (n : ℕ) : pullback f f ⟶ pullback f f := iterR (n + 1)

example (n : ℕ) : unfIterL n ≫ pullback.fst f f = iterL n ≫ pullback.fst f f := unfIterL_fst n
example (n : ℕ) : unfIterL' n ≫ pullback.fst f f = sw ≫ iterL n ≫ pullback.fst f f :=
  unfIterL'_fst n
example (n : ℕ) : unfIterR' n ≫ pullback.fst f f = iterR n ≫ pullback.snd f f := unfIterR'_fst n

/-! Reducible definitions are not unfolded: here the right-hand side is
`pullback.fst p q ≫ pullback.fst f g`, not its unfolding with `limit.π`. -/

@[simps!!]
noncomputable def unfIter {S : C} (p : pullback f g ⟶ S) (q : Y ⟶ S) [HasPullback p q] :
    pullback p q ⟶ pullback f g :=
  pullback.fst p q

open Lean Elab Command in
-- check the right-hand sides syntactically, not up to unfolding
run_cmd liftTermElabM do
  -- `unfComp_fst : _ = h ≫ pullback.snd f g`, `unfIter_fst : _ = pullback.fst p q ≫ _`
  for (n, i, c) in [(``unfComp_fst, 6, ``pullback.snd), (``unfIter_fst, 5, ``pullback.fst)] do
    let some (_, _, rhs) := (← Meta.forallTelescope (← getConstInfo n).type
      fun _ b => pure b).eq? | throwError "not an equation"
    unless rhs.getAppArgs[i]!.isAppOf c do
      throwError "unexpected right-hand side of {n}:{indentExpr rhs}"

end

/-! ### Asking for specific lemmas -/

section
variable [HasPullback f g] [HasPullback g f]

-- an intermediate lemma: as with `simps!`, the body is unfolded to a constructor application
@[simps!! hom]
noncomputable def expHom : pullback f g ≅ pullback g f := myIso f g
#guard_msgs (drop error) in #check expHom_hom_fst

-- one lemma, without its siblings
@[simps!! hom_fst]
noncomputable def expFst : pullback f g ≅ pullback g f := myIso f g
example : expFst.hom ≫ pullback.fst g f = pullback.snd f g := expFst_hom_fst
#guard_msgs (drop error) in #check expFst_hom_snd
#guard_msgs (drop error) in #check expFst_hom

-- `precomp` lemmas can be asked for in the order of the name or in that of application; the
-- lemmas about `hom ≫ fst` and `hom ≫ snd` that the right-hand side is computed with are not
-- generated
@[simps!! lift_hom]
noncomputable def expLift : pullback f g ≅ pullback g f := myIso f g
@[simps!! hom_lift]
noncomputable def expLift' : pullback f g ≅ pullback g f := myIso f g

variable {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g)

example : pullback.lift a b w ≫ expLift.hom = pullback.lift b a w.symm := expLift_lift_hom a b w
example : pullback.lift a b w ≫ expLift'.hom = pullback.lift b a w.symm := expLift'_lift_hom a b w
#guard_msgs (drop error) in #check expLift_hom_fst

-- projections replaced by generalized projections can still be asked for
@[simps!! π_app]
def expCone : PullbackCone f g := PullbackCone.mk a b w
#guard_msgs (drop error) in #check expCone_fst

/--
error: Invalid simp lemma SimpsGenTest.expTypo_hom_fts.
There is no projection or generalized projection of
  pullback f g ⟶ pullback g f
leading to it. The known ones are:
  [fst, snd, lift]
-/
#guard_msgs in
@[simps!! hom_fts]
noncomputable def expTypo : pullback f g ≅ pullback g f := myIso f g

end

end SimpsGenTest

/-! Custom projections whose names contain the names of others -/

def expEquiv : Nat ≃ Nat := Equiv.refl _
@[simps!! symm_apply]
def expSymm : Nat ≃ Nat := expEquiv
example (n : Nat) : expSymm.symm n = n := expSymm_symm_apply n
#guard_msgs (drop error) in #check expSymm_apply
