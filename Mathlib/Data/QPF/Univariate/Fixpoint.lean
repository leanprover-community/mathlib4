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

def Cofix : Type (max uA uB) :=
  Quot fun u v => ∃ r : F.P.M → F.P.M → Prop, r u v ∧ ∀ (x y : F.P.M), r x y →
      F.map (Quot.mk r) (.mk x.dest) = F.map (Quot.mk r) (.mk y.dest)

namespace Cofix
variable {F}

def dest (x : F.Cofix) : F F.Cofix :=
  x.lift (fun x => F.map (Quot.mk _) (.mk x.dest)) fun a b hab => by
    unfold Cofix
    obtain ⟨r, hab, hr⟩ := hab
    exact congr(F.map (Quot.map id fun a b hab => ⟨r, hab, hr⟩) $(hr a b hab))

def corec {α : Type u} (f : α → F α) (x : α) : F.Cofix :=
  Quot.mk _ (.corec (fun a => (f a).out) x)

theorem dest_corec {α : Type u} (f : α → F α) (x : α) :
    (corec f x).dest = F.map (corec f) (f x) := by
  unfold dest corec Cofix
  dsimp only
  rw [F.map_mk, PFunctor.M.dest_corec, F.P.map_map, Function.comp_def, ← F.map_mk]
  unfold Obj.mk
  rw [Quotient.out_eq]

theorem eq_of_bisim (r : F.Cofix → F.Cofix → Prop)
    (hr : ∀ x y, r x y → ∃ p : F { p : F.Cofix × F.Cofix // r p.fst p.snd },
      x.dest = F.map (·.val.fst) p ∧ y.dest = F.map (·.val.snd) p)
    (x y : F.Cofix) (hxy : r x y) : x = y := by
  unfold Cofix at *
  refine Quot.induction_on₂ x y (fun a b hab => ?_) hxy
  refine Quot.sound ⟨fun u v =>
    (∃ r : F.P.M → F.P.M → Prop, r u v ∧ ∀ (x y : F.P.M), r x y →
      F.map (Quot.mk r) (.mk x.dest) = F.map (Quot.mk r) (.mk y.dest))
    ∨ r (.mk _ u) (.mk _ v), .inr hab, fun u v huv => ?_⟩
  obtain ⟨r, huv, hr⟩ | huv := huv
  · exact congr(F.map (Quot.map id fun a b hab => .inl ⟨r, hab, hr⟩) $(hr u v huv))
  obtain ⟨c, hc⟩ := hr _ _ huv
  dsimp only [dest] at hc
  refine (congr(F.map (Quot.map id fun a b hab => .inl hab) $(hc.1)).trans ?_).trans
    congr(F.map (Quot.map id fun a b hab => .inl hab) $(hc.2.symm))
  rw [F.map_map, F.map_map]
  refine congr(F.map $(funext ?_) c)
  intro ⟨⟨u, v⟩, huv⟩
  exact Quot.induction_on₂ u v (fun u v huv => Quot.sound (.inr huv)) huv

def mk (x : F F.Cofix) : F.Cofix := corec (F.map dest) x

theorem mk_dest (x : F.Cofix) : .mk x.dest = x := by
  refine eq_of_bisim (fun x y => .mk y.dest = x) (fun x y hxy => ?_) (.mk x.dest) x rfl
  refine ⟨F.map (fun x => ⟨(.mk x.dest, x), rfl⟩) y.dest, ?_, ?_⟩
  · rw [← hxy, mk, dest_corec, F.map_map, F.map_map, Function.comp_def, Function.comp_def]
    rfl
  · rw [F.map_map, Function.comp_def, ← funext id_def, F.map_id_apply]

theorem dest_mk (x : F F.Cofix) : dest (.mk x) = x := by
  unfold mk
  rw [dest_corec, F.map_map, Function.comp_def]
  exact congr(F.map (fun x => $(mk_dest x)) x).trans (F.map_id_apply x)

theorem corec_uniq {α : Type u} (f : α → F α) (g : α → F.Cofix)
    (hg : ∀ x, (g x).dest = F.map g (f x)) :
    g = corec f := by
  funext x
  refine eq_of_bisim (fun x y => ∃ z, g z = x ∧ corec f z = y) (fun x y hxy => ?_) _ _ ⟨_, rfl, rfl⟩
  obtain ⟨z, rfl, rfl⟩ := hxy
  refine ⟨F.map (fun c => ⟨(g c, corec f c), ⟨c, rfl, rfl⟩⟩) (f z), ?_, ?_⟩
  · rw [F.map_map, Function.comp_def, hg]
  · rw [F.map_map, Function.comp_def, dest_corec]

end Cofix

end QPF
