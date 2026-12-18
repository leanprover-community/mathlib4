/-
Copyright (c) 2026 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
module

public import Mathlib.Data.QPF.Univariate.Basic

import Mathlib.Data.PFunctor.Univariate.M

/-!
# Fixpoints of QPFs

For `F : QPF`, we define two types `F.Fix` and `F.Cofix`, which are
the initial algebra and final coalgebra of `F`, respectively.
-/

universe u v w uA uB

public noncomputable section

namespace QPF

variable (F : QPF.{uA, uB})

section Fix

/--
The initial algebra of `F`. This is a type `F.Fix` equipped with a map
`mk : F F.Fix → F.Fix`, and furthermore is _universal_ for this property,
meaning if `α` is any other type with a map `f : F α → α` then there is a unique map
`rec f : F.Fix → α` such that the square
```
                     mk
             F F.Fix → F F.Fix
  F.map (rec f) ↓         ↓ rec f
               F α   →    α
                     f
```
commutes.
-/
def Fix : Type (max uA uB) :=
  Quot fun u v => ∀ r : F.P.W → F.P.W → Prop, (∀ (x y : F.P F.P.W),
      F.map (Quot.mk r) (.mk x) = F.map (Quot.mk r) (.mk y) → r (.mk x) (.mk y)) → r u v

namespace Fix
variable {F}

/-- Construct an element of `F.Fix` by providing an element of `F F.Fix`. -/
def mk (x : F F.Fix) : F.Fix :=
  QPF.Obj.lift (fun x => Quot.mk _ (.mk (F.P.map Quot.out x)))
    (fun x y hxy => Quot.sound fun r hr => by
      rw [← Obj.ker_mk, Setoid.ker_def] at hxy
      apply hr
      rw [← F.map_mk, ← F.map_mk, hxy]) x

/-- Destruct an element of `F.Fix` by providing a type `α` along with a map `f : F α → α`.
`rec f` is then the unique map `F.Fix → α`
satisfying `rec f (mk x) = f (F.map (rec f) x)`. -/
def rec {α : Type u} (f : F α → α) (x : F.Fix) : α :=
  Quot.lift (fun x => PFunctor.W.rec (fun c => (f (.mk c))) x)
    (fun a b hab => by
      apply hab
      intro x y hxy
      rw [PFunctor.W.rec_mk, PFunctor.W.rec_mk, ← F.map_mk, ← F.map_mk]
      exact congr(f (F.map (Setoid.kerLift _) $hxy))) x

theorem rec_mk {α : Type u} (f : F α → α) (x : F F.Fix) : rec f (.mk x) = f (F.map (rec f) x) := by
  cases x with | mk x
  unfold rec mk Fix at *
  dsimp only [Obj.lift_mk]
  rw [PFunctor.W.rec_mk, F.P.map_map, ← F.map_mk, Function.comp_def]
  exact congr(f (F.map (fun c => rec f $(Quot.out_eq c)) (.mk x)))

/-- Induction principle for `F.Fix`: to prove a property holds of all `t : F.Fix`, it suffices to
show it holds for every `mk x` assuming an induction hypothesis that it holds for all
the "elements" of `x`, in the sense that `x` can be
written as `F.map Subtype.val p` for some `p : F { x // motive x }`. -/
@[elab_as_elim]
theorem induction_subtype {motive : F.Fix → Prop}
    (mk : ∀ p : F { x // motive x }, motive (.mk (F.map Subtype.val p))) :
    ∀ t, motive t :=
  Quot.ind (PFunctor.W.induction fun p hp => by
    refine congr(motive $(?_)).mp <| mk (.mk (.mk p.fst fun i => ⟨Quot.mk _ (p.snd i), hp i⟩))
    refine Quot.sound fun r hr => ?_
    apply hr
    simp_rw [F.map_mk, F.P.map_eq]
    refine congr(Obj.mk (.mk p.fst $(?_))).trans congr(.mk (F.P.map _ $(p.eta)))
    funext i
    exact congr(Quot.map id (fun a b hab => hab r hr) $(Quot.out_eq (Quot.mk _ (p.snd i)))))

/-- Induction principle for `F.Fix`: to prove a property holds of all `t : F.Fix`, it suffices to
show it holds for every `mk x` assuming an induction hypothesis that it holds for all
the "elements" of `x`, in the sense that `x` can be written as `.mk (.mk a f)` for some
`a : F.P.A` and `f : F.P.B a → F.Fix` satisfying `∀ i : F.P.B a, motive (f i)`. -/
@[elab_as_elim]
theorem induction_mk {motive : F.Fix → Prop}
    (mk : ∀ a : F.P.A, ∀ f : F.P.B a → F.Fix, (∀ i, motive (f i)) →
      motive (.mk (.mk (.mk a f)))) :
    ∀ t, motive t :=
  induction_subtype (Obj.ind (PFunctor.Obj.rec fun a f =>
    mk a (Subtype.val ∘ f) (fun i => (f i).prop)))

/-- Destruct an element of `F.Fix` into an `F F.Fix`. -/
def dest (x : F.Fix) : F F.Fix := rec (F.map mk) x

@[simp]
theorem mk_dest (x : F.Fix) : .mk x.dest = x := by
  induction x using induction_subtype with | mk p
  unfold dest at p ⊢
  rw [rec_mk, F.map_map, F.map_map]
  exact congr(.mk (F.map (fun c => $(c.prop)) p))

@[simp]
theorem dest_mk (x : F F.Fix) : (mk x).dest = x := by
  unfold dest
  rw [rec_mk, F.map_map]
  exact congr(F.map (fun c => $(mk_dest c)) x).trans (F.map_id_apply x)

/-- If `α` is a type equipped with a map `F α → α`, then `rec f` is the unique
map `F.Fix → α` satisfying `rec f (mk x) = f (F.map (rec f) x)`. -/
theorem mk_uniq {α : Type u} (f : F α → α) (g : F.Fix → α)
    (hg : ∀ x, g (.mk x) = f (F.map g x)) :
    g = rec f := by
  funext x
  induction x using induction_subtype with | mk p
  rw [hg, F.map_map, Function.comp_def, rec_mk, F.map_map, Function.comp_def,
    funext fun c : { x // g x = rec f x } => c.prop]

theorem rec_eq_dest {α : Type u} (f : F α → α) (x : F.Fix) :
    rec f x = f (F.map (rec f) x.dest) := by
  rw [← rec_mk f x.dest, mk_dest]

end Fix

end Fix

section Cofix

/--
The final algebra of `F`. This is a type `F.Cofix` equipped with a map
`dest : F.Cofix → F F.Cofix`, and furthermore is _universal_ for this property,
meaning if `α` is any other type with a map `f : α → F α` then there is a unique map
`corec f : α → F.Cofix` such that the square
```
               f
          α    →    F α
  corec f ↓          ↓ F.map (corec f)
       F.Cofix → F F.Cofix
              dest
```
commutes.
-/
def Cofix : Type (max uA uB) :=
  Quot fun u v => ∃ r : F.P.M → F.P.M → Prop, r u v ∧ ∀ (x y : F.P.M), r x y →
      F.map (Quot.mk r) (.mk x.dest) = F.map (Quot.mk r) (.mk y.dest)

namespace Cofix
variable {F}

/-- Destruct an element of `F.Cofix` into an element of `F F.Cofix`. -/
def dest (x : F.Cofix) : F F.Cofix :=
  x.lift (fun x => F.map (Quot.mk _) (.mk x.dest)) fun a b hab => by
    unfold Cofix
    obtain ⟨r, hab, hr⟩ := hab
    exact congr(F.map (Quot.map id fun a b hab => ⟨r, hab, hr⟩) $(hr a b hab))

/-- Construct an element of `F.Cofix` by providing a type `α` along with a map `f : α → F α`.
`corec f` is then the unique map `α → F.Cofix`
satisfying `dest (corec f x) = F.map (corec f) (f x)`. -/
def corec {α : Type u} (f : α → F α) (x : α) : F.Cofix :=
  Quot.mk _ (.corec (fun a => (f a).out) x)

theorem dest_corec {α : Type u} (f : α → F α) (x : α) :
    (corec f x).dest = F.map (corec f) (f x) := by
  unfold dest corec Cofix
  dsimp only
  rw [F.map_mk, PFunctor.M.dest_corec, F.P.map_map, Function.comp_def, ← F.map_mk]
  unfold Obj.mk
  rw [Quotient.out_eq]

/-- Bisimulation principle for `F.Cofix`: to prove two elements `x` and `y` in `F.Cofix` are equal,
it suffices to provide a binary relation `r : F.Cofix → F.Cofix → Prop` such that
whenever two elements `u` and `v` are related by `r`, `u.dest` and `v.dest` are also related by `r`,
in the sense that applying `Quot.mk r` to `u.dest` and `v.dest` results in the same value. -/
theorem eq_of_bisim_quot (r : F.Cofix → F.Cofix → Prop)
    (hr : ∀ u v, r u v → F.map (Quot.mk r) u.dest = F.map (Quot.mk r) v.dest)
    (x y : F.Cofix) (hxy : r x y) : x = y := by
  refine Quot.induction_on₂ x y (fun a b hab => ?_) hxy
  refine Quot.sound ⟨fun u v =>
    (∃ r : F.P.M → F.P.M → Prop, r u v ∧ ∀ (x y : F.P.M), r x y →
      F.map (Quot.mk r) (.mk x.dest) = F.map (Quot.mk r) (.mk y.dest))
    ∨ r (.mk _ u) (.mk _ v), .inr hab, fun u v huv => ?_⟩
  obtain ⟨r, huv, hr⟩ | huv := huv
  · exact congr(F.map (Quot.map id fun a b hab => .inl ⟨r, hab, hr⟩) $(hr u v huv))
  refine congr(F.map (Quot.lift (Quot.lift (Quot.mk _) ?_) ?_) $(hr _ _ huv))
  · intro u v huv
    exact Quot.sound (.inl huv)
  · intro a b
    exact Quot.induction_on₂ a b (fun a b hab => Quot.sound (.inr hab))

/-- Bisimulation principle for `F.Cofix`: to prove two elements `x` and `y` in `F.Cofix` are equal,
it suffices to provide a binary relation `r : F.Cofix → F.Cofix → Prop` such that
whenever two elements `u` and `v` are related by `r`, `u.dest` and `v.dest` are also related by `r`,
in the sense that there exists a `p : F { p : F.Cofix × F.Cofix // r p.fst p.snd }` such that
`u.dest` is equal to `F.map (·.val.fst) p` and `v.dest` is equal to `F.map (·.val.snd) p`. -/
theorem eq_of_bisim_subtype (r : F.Cofix → F.Cofix → Prop)
    (hr : ∀ u v, r u v → ∃ p : F { p : F.Cofix × F.Cofix // r p.fst p.snd },
      u.dest = F.map (·.val.fst) p ∧ v.dest = F.map (·.val.snd) p)
    (x y : F.Cofix) (hxy : r x y) : x = y := by
  refine eq_of_bisim_quot r (fun u v huv => ?_) x y hxy
  obtain ⟨p, hpu, hpv⟩ := hr u v huv
  rw [hpu, hpv, F.map_map, F.map_map]
  exact congr(F.map (fun c => $(Quot.sound c.prop)) p)

/-- Construct an element of `F.Cofix` from a `F F.Cofix`. -/
def mk (x : F F.Cofix) : F.Cofix := corec (F.map dest) x

@[simp]
theorem mk_dest (x : F.Cofix) : .mk x.dest = x := by
  refine eq_of_bisim_subtype (fun x y => .mk y.dest = x) (fun x y hxy => ?_) (.mk x.dest) x rfl
  refine ⟨F.map (fun x => ⟨(.mk x.dest, x), rfl⟩) y.dest, ?_, ?_⟩
  · rw [← hxy, mk, dest_corec, F.map_map, F.map_map, Function.comp_def, Function.comp_def]
    rfl
  · rw [F.map_map, Function.comp_def, ← funext id_def, F.map_id_apply]

@[simp]
theorem dest_mk (x : F F.Cofix) : dest (.mk x) = x := by
  unfold mk
  rw [dest_corec, F.map_map, Function.comp_def]
  exact congr(F.map (fun x => $(mk_dest x)) x).trans (F.map_id_apply x)

/-- If `α` is a type equipped with a map `α → F α`, then `corec f` is the unique
map `α → F.Cofix` satisfying `dest (corec f x) = F.map (corec f) (f x)`. -/
theorem corec_uniq {α : Type u} (f : α → F α) (g : α → F.Cofix)
    (hg : ∀ x, (g x).dest = F.map g (f x)) :
    g = corec f := by
  funext x
  refine eq_of_bisim_subtype (fun x y => ∃ z, g z = x ∧ corec f z = y) (fun x y hxy => ?_)
    _ _ ⟨_, rfl, rfl⟩
  obtain ⟨z, rfl, rfl⟩ := hxy
  refine ⟨F.map (fun c => ⟨(g c, corec f c), ⟨c, rfl, rfl⟩⟩) (f z), ?_, ?_⟩
  · rw [F.map_map, Function.comp_def, hg]
  · rw [F.map_map, Function.comp_def, dest_corec]

theorem corec_eq_mk {α : Type u} (f : α → F α) (x : α) :
    corec f x = .mk (F.map (corec f) (f x)) := by
  rw [← mk_dest (corec f x), dest_corec]

end Cofix

end Cofix

end QPF
