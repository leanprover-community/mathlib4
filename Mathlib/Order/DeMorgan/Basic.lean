/-
Copyright (c) 2026 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.PropInstances

/-!
# De Morgan algebras

This file defines De Morgan algebras.

A De Morgan algebra is a bounded distributive lattice with an negation operation `∼` such that
`∼∼x = x` and `∼(x ⊔ y) = ∼x ⊓ ∼y` (thus also `∼(x ⊓ y) = ∼x ⊔ ∼y`) for all `x`, `y`. One example in
mathlib is `Fin n` (`n > 0`), with `∼i = i.rev`.

De Morgan algebras model some types of many-valued logic, such as three-valued Kleene logic and
four-valued Belnap-Dunn logic.

## Typeclasses

* `DeMorganAlgebra`: De Morgan algebra.
* `KleeneLattice` : Kleene lattice (De Morgan algebra that satisfies `x ⊓ ∼x ≤ y ⊔ ∼y` for all
`x`, `y`).
* `CenteredKleeneLattice` : Kleene lattice with a fixed point of `∼`.

## References

* [PlanetMath, _De Morgan algebra_](https://planetmath.org/demorganalgebra)
* [nLab, _De Morgan algebra_](https://ncatlab.org/nlab/show/De+Morgan+algebra)
* [Wikipedia, _De Morgan algebra_](https://en.wikipedia.org/wiki/De_Morgan_algebra)
* {cite "BalbesDwinger1975"}[Balbes, Raymond and Dwinger, Philip, "Chapter XI. De Morgan Algebras
and Lukasiewicz Algebras", _Distributive lattices_]
* {cite "BlythVarlet1994"}[Blyth, Thomas Scott and Varlet, J. C., _Ockham Algebras_]
* {cite "gastaminza1968"}[Gastaminza, M. L. and Gastaminza, S., _Characterization of a De Morgan
Lattice in Terms of Implication and Negation_]

## Tags

De Morgan, algebra, negation
-/

@[expose] public section

open Function Order OrderDual

universe u v

variable {ι α β : Type*}

instance Prod.instDMNot [DMNot α] [DMNot β] : DMNot (α × β) :=
  ⟨fun a => (∼a.1, ∼a.2)⟩

@[simp]
theorem fst_dmnot [DMNot α] [DMNot β] (a : α × β) : (∼a).1 = ∼a.1 :=
  rfl

@[simp]
theorem snd_dmnot [DMNot α] [DMNot β] (a : α × β) : (∼a).2 = ∼a.2 :=
  rfl

/-- A De Morgan algebra is a bounded distributive lattice with an negation operation `∼` such that
`∼∼x = x` and `∼(x ⊔ y) = ∼x ⊓ ∼y` (thus also `∼(x ⊓ y) = ∼x ⊔ ∼y`) for all `x`, `y`.

Since `BoundedOrder`, `OrderBot`, and `OrderTop` are mixins that require `LE`
to be present at define-time, the `extends` mechanism does not work with them.
Instead, we extend using the underlying `Bot` and `Top` data typeclasses, and replicate the
order axioms of those classes here. A "forgetful" instance back to `BoundedOrder` is provided.
-/
class DeMorganAlgebra (α : Type*) extends DistribLattice α, DMNot α, Top α, Bot α where
  /-- `⊤` is the greatest element -/
  le_top : ∀ x : α, x ≤ ⊤
  /-- `⊥` is the least element -/
  bot_le : ∀ x : α, ⊥ ≤ x
  /-- For any `x`, `∼∼x = x` (i.e. `~` is an involution) -/
  dmnot_dmnot (x : α) : ∼∼x = x
  /-- For any `x`, `y`, `∼(x ⊔ y) = ∼x ⊓ ∼y` -/
  dmnot_sup (x y : α) : ∼(x ⊔ y) = ∼x ⊓ ∼y

attribute [to_dual existing] DeMorganAlgebra.toTop

-- See note [reducible non-instances]
/-- Prove `∼(x ⊔ y) = ∼x ⊓ ∼y` from `∼∼x = x` and `∼(x ⊓ y) = ∼x ⊔ ∼y`. -/
@[to_dual existing mk]
abbrev DeMorganAlgebra.ofDmnotInf [DistribLattice α] [DMNot α] [Bot α] [Top α]
    (bot_le : ∀ a : α, ⊥ ≤ a) (le_top : ∀ a : α, a ≤ ⊤) (dmnot_dmnot : ∀ x : α, ∼∼x = x)
    (dmnot_inf : ∀ x y : α, ∼(x ⊓ y) = ∼x ⊔ ∼y) : DeMorganAlgebra α where
  le_top := le_top
  bot_le := bot_le
  dmnot_dmnot := dmnot_dmnot
  dmnot_sup x y := by
    rw [← dmnot_dmnot (∼(x ⊔ y)), ← dmnot_dmnot x, ← dmnot_dmnot y]
    simp_rw [← dmnot_inf (∼x) (∼y), dmnot_dmnot]

-- see Note [lower instance priority]
instance (priority := 100) DeMorganAlgebra.toBoundedOrder [h : DeMorganAlgebra α] :
    BoundedOrder α :=
  { h with }

section DeMorganAlgebra

variable [DeMorganAlgebra α] {x y z : α}

@[simp]
theorem dmnot_dmnot (x : α) : ∼∼x = x :=
  DeMorganAlgebra.dmnot_dmnot x

theorem dmnot_comp_dmnot : dmnot ∘ dmnot = @id α :=
  funext dmnot_dmnot

@[simp]
theorem dmnot_involutive : Involutive (dmnot : α → α) :=
  dmnot_dmnot

theorem dmnot_bijective : Bijective (dmnot : α → α) :=
  dmnot_involutive.bijective

theorem dmnot_surjective : Surjective (dmnot : α → α) :=
  dmnot_involutive.surjective

theorem dmnot_injective : Injective (dmnot : α → α) :=
  dmnot_involutive.injective

@[simp]
theorem dmnot_inj_iff : ∼x = ∼y ↔ x = y :=
  dmnot_injective.eq_iff

theorem dmnot_eq_comm : ∼x = y ↔ ∼y = x := by
  rw [eq_comm, ← dmnot_dmnot y, ← dmnot_dmnot (∼x), dmnot_inj_iff]
  simp

theorem eq_dmnot_comm : x = ∼y ↔ y = ∼x := by
  rw [eq_comm, ← dmnot_dmnot y, ← dmnot_dmnot (∼x), dmnot_inj_iff]
  simp

@[simp]
theorem dmnot_sup : ∼(x ⊔ y) = ∼x ⊓ ∼y :=
  DeMorganAlgebra.dmnot_sup x y

@[to_dual existing (attr := simp)]
theorem dmnot_inf : ∼(x ⊓ y) = ∼x ⊔ ∼y := by
  rw [← dmnot_dmnot (∼(x ⊓ y)), ← dmnot_dmnot x, ← dmnot_dmnot y]
  simp_rw [← dmnot_sup, dmnot_dmnot]

@[to_dual]
theorem dmnot_sup_dmnot_self : ∼(x ⊔ ∼x) = x ⊓ ∼x := by simp; ac_rfl

@[to_dual (attr := simp)]
theorem dmnot_top : ∼(⊤ : α) = ⊥ :=
  eq_of_forall_ge_iff fun x => by
    rw [←top_sup_eq (∼x), dmnot_sup, dmnot_dmnot]
    simp

@[mono]
theorem dmnot_anti : Antitone (dmnot : α → α) := fun x y h ↦ by
  rw [← @sup_eq_right _ _ x y] at h
  have h' := congrArg dmnot h
  rw [dmnot_sup] at h'
  exact le_of_inf_eq' h'

@[mono]
theorem dmnot_strictAnti : StrictAnti (dmnot : α → α) :=
  dmnot_anti.strictAnti_of_injective dmnot_injective

@[to_dual self, simp, gcongr]
theorem dmnot_le_dmnot_iff_le : ∼y ≤ ∼x ↔ x ≤ y :=
  ⟨fun h => by have h := dmnot_anti h; simpa using h, fun h ↦ dmnot_anti h⟩

@[to_dual self, simp, gcongr]
theorem dmnot_lt_dmnot_iff_lt : ∼y < ∼x ↔ x < y :=
  ⟨fun h => by have h := dmnot_strictAnti h; simpa using h, fun h ↦ dmnot_strictAnti h⟩

theorem dmnot_le_of_dmnot_le (h : ∼y ≤ x) : ∼x ≤ y := by
  simpa only [dmnot_dmnot] using dmnot_anti h

theorem dmnot_le_iff_dmnot_le : ∼x ≤ y ↔ ∼y ≤ x :=
  ⟨dmnot_le_of_dmnot_le, dmnot_le_of_dmnot_le⟩

theorem isAntichain_isFixedPt_dmnot : IsAntichain (· ≤ ·) {x : α | IsFixedPt dmnot x} :=
  fun x hx y hy hxy ↦ by
    simp_all only [IsFixedPt, Set.mem_ofPred_eq, ne_eq, Pi.compl_apply, compl_iff_not]
    intro hle
    have := dmnot_le_dmnot_iff_le.2 hle
    rw [hx, hy] at this
    exact hxy <| hle.antisymm this

/-- De Morgan implication `x ⇰ y = ∼x ⊔ y` -/
def DeMorganAlgebra.dmimp (x y : α) : α := ∼x ⊔ y

/-- De Morgan implication -/
infixr:60 " ⇰ " => DeMorganAlgebra.dmimp

recommended_spelling "dmimp" for "⇰" in [DeMorganAlgebra.dmimp, «term_⇰_»]

theorem dmimp_eq : x ⇰ y = ∼x ⊔ y := rfl

theorem dmimp_dmnot_comm (x y : α) : x ⇰ ∼y = y ⇰ ∼x := by
  unfold DeMorganAlgebra.dmimp
  ac_rfl

@[simp]
theorem dmnot_dmimp_dmnot : ∼x ⇰ ∼y = y ⇰ x := by
  unfold DeMorganAlgebra.dmimp
  simp
  ac_rfl

@[simp]
theorem dmnot_dmimp (x : α) : ∼x ⇰ x = x := by
  unfold DeMorganAlgebra.dmimp
  simp

@[simp]
theorem dmimp_dmnot (x : α) : x ⇰ ∼x = ∼x := by
  unfold DeMorganAlgebra.dmimp
  simp

@[simp]
theorem dmimp_top : x ⇰ ⊤ = ⊤ := by
  unfold DeMorganAlgebra.dmimp
  simp

@[simp]
theorem top_dmimp : ⊤ ⇰ x = x := by
  unfold DeMorganAlgebra.dmimp
  simp

@[simp]
theorem bot_dmimp : ⊥ ⇰ x = ⊤ := by
  unfold DeMorganAlgebra.dmimp
  simp

@[simp]
theorem dmimp_bot : x ⇰ ⊥ = ∼x := by
  unfold DeMorganAlgebra.dmimp
  simp

theorem dmimp_dmimp (x y z : α) : x ⇰ y ⇰ z = x ⊓ y ⇰ z := by
  unfold DeMorganAlgebra.dmimp
  simp
  ac_rfl

theorem dmimp_left_comm (x y z : α) : x ⇰ y ⇰ z = y ⇰ x ⇰ z := by
  unfold DeMorganAlgebra.dmimp
  ac_rfl

@[simp]
theorem dmimp_idem : y ⇰ y ⇰ x = y ⇰ x := by
  unfold DeMorganAlgebra.dmimp
  simp

theorem dmimp_inf_distrib (x y z : α) : x ⇰ y ⊓ z = (x ⇰ y) ⊓ (x ⇰ z) := by
  unfold DeMorganAlgebra.dmimp
  rw [sup_inf_left]

theorem sup_dmimp_distrib (x y z : α) : x ⊔ y ⇰ z = (x ⇰ z) ⊓ (y ⇰ z) := by
  unfold DeMorganAlgebra.dmimp
  rw [← sup_inf_right, dmnot_sup]

instance OrderDual.instDeMorganAlgebra : DeMorganAlgebra αᵒᵈ where
  __ := instDistribLattice α
  __ := instBoundedOrder α
  dmnot := toDual ∘ dmnot ∘ ofDual
  dmnot_dmnot := by simp
  dmnot_sup := by simp

end DeMorganAlgebra

instance Prod.instDeMorganAlgebra [DeMorganAlgebra α] [DeMorganAlgebra β] :
    DeMorganAlgebra (α × β) where
  __ := instDistribLattice α β
  __ := instBoundedOrder α β
  dmnot_dmnot := by simp [dmnot]
  dmnot_sup := by simp [dmnot]

instance Pi.instDeMorganAlgebra {ι : Type u} {α : ι → Type v} [∀ i, DeMorganAlgebra (α i)] :
    DeMorganAlgebra (∀ i, α i) where
  __ := instDistribLattice
  __ := instBoundedOrder
  dmnot f i := dmnot (f i)
  dmnot_dmnot := by simp
  dmnot_sup _ _ := by funext; simp

/-- A Kleene lattice is a De Morgan algebra that satisfies `x ⊓ ∼x ≤ y ⊔ ∼y` for all `x`, `y`. See
[nLab, _Kleene algebra_](https://ncatlab.org/nlab/show/Kleene+algebra).

Not to be confused with `KleeneAlgebra`.
-/
class KleeneLattice (α : Type*) extends DeMorganAlgebra α where
  inf_dmnot_self_le_sup (x y : α) : x ⊓ ∼x ≤ y ⊔ ∼y

section KleeneLattice

variable [KleeneLattice α] {x y : α}

@[to_dual self]
theorem inf_dmnot_self_le_sup (x y : α) : x ⊓ ∼x ≤ y ⊔ ∼y :=
  KleeneLattice.inf_dmnot_self_le_sup x y

/-- There exists at most one fixed point of `∼` in a Kleene lattice. -/
theorem isFixedPt_dmnot_unique :
    ∀ x : α, IsFixedPt dmnot x → ∀ y : α, IsFixedPt dmnot y → x = y := by
  intro x hx y hy
  simp [IsFixedPt] at hx hy
  have h1 := inf_dmnot_self_le_sup x y
  have h2 := inf_dmnot_self_le_sup y x
  simp_all only [Std.le_refl, inf_of_le_left, sup_of_le_left]
  exact h1.antisymm h2

instance OrderDual.instKleeneLattice : KleeneLattice αᵒᵈ where
  __ := instDeMorganAlgebra
  inf_dmnot_self_le_sup x y := by
    rw [← @dmnot_sup_dmnot_self _ _ x, ← @dmnot_inf_dmnot_self _ _ y]
    apply LE.le.dual
    simp only [comp_apply, ofDual_inf, ofDual_sup, dmnot_le_dmnot_iff_le]
    exact inf_dmnot_self_le_sup _ _

end KleeneLattice

instance Prod.instKleeneLattice [KleeneLattice α] [KleeneLattice β] :
    KleeneLattice (α × β) where
  __ := instDeMorganAlgebra
  inf_dmnot_self_le_sup x y := by simp [Prod.le_def, dmnot, inf_dmnot_self_le_sup]

instance Pi.instKleeneLattice {ι : Type u} {α : ι → Type v} [∀ i, KleeneLattice (α i)] :
    KleeneLattice (∀ i, α i) where
  __ := instDeMorganAlgebra
  inf_dmnot_self_le_sup x y := by simp [Pi.le_def, dmnot, inf_dmnot_self_le_sup]

/-- A centered Kleene lattice is a Kleene lattice with a fixed point of `∼`. -/
class CenteredKleeneLattice (α : Type*) extends KleeneLattice α where
  /-- The fixed point of `∼` in a Kleene lattice. -/
  center : α
  dmnot_center : IsFixedPt dmnot center

open CenteredKleeneLattice(center)

section CenteredKleeneLattice

variable [CenteredKleeneLattice α] {x y : α}

@[simp]
theorem dmnot_center : ∼(center : α) = center :=
  CenteredKleeneLattice.dmnot_center

@[to_dual center_le_sup_dmnot_self]
theorem inf_dmnot_self_le_center (x : α) : x ⊓ ∼x ≤ center := by
  simpa using inf_dmnot_self_le_sup x center

instance OrderDual.instCenteredKleeneLattice : CenteredKleeneLattice αᵒᵈ where
  __ := instKleeneLattice
  center := toDual center
  dmnot_center := by simp [IsFixedPt, dmnot]

end CenteredKleeneLattice

instance Prod.instCenteredKleeneLattice [CenteredKleeneLattice α] [CenteredKleeneLattice β] :
    CenteredKleeneLattice (α × β) where
  __ := instKleeneLattice
  center := ⟨center, center⟩
  dmnot_center := by simp [IsFixedPt, dmnot]

instance Pi.instCenteredKleeneLattice {ι : Type u} {α : ι → Type v}
    [∀ i, CenteredKleeneLattice (α i)] :
    CenteredKleeneLattice (∀ i, α i) where
  __ := instKleeneLattice
  center := fun _ ↦ center
  dmnot_center := by simp [IsFixedPt, dmnot]

section lift

-- See note [reducible non-instances]
/-- Pullback a `DeMorganAlgebra` along an injection. -/
@[to_dual self (reorder := 3 4, 7 8, le (x y), lt (x y), map_sup map_inf, map_top map_bot)]
protected abbrev Function.Injective.deMorganAlgebra [Max α] [Min α] [LE α] [LT α] [Top α] [Bot α]
    [DMNot α] [DeMorganAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥) (map_dmnot : ∀ a, f (∼a) = ∼(f a)) :
    DeMorganAlgebra α where
  __ := hf.distribLattice f le lt map_sup map_inf
  le_top _ := le.1 <| (@le_top β _ _ _).trans map_top.ge
  bot_le _ := le.1 <| map_bot.le.trans bot_le
  dmnot_dmnot _ := hf <| by rw [map_dmnot, map_dmnot, dmnot_dmnot]
  dmnot_sup _ _ := hf <| by simp_rw [map_dmnot, map_sup, dmnot_sup, map_inf, map_dmnot]

-- See note [reducible non-instances]
/-- Pullback a `KleeneLattice` along an injection. -/
@[to_dual self (reorder := 3 4, 7 8, le (x y), lt (x y), map_sup map_inf, map_top map_bot)]
protected abbrev Function.Injective.kleeneLattice [Max α] [Min α] [LE α] [LT α] [Top α] [Bot α]
    [DMNot α] [KleeneLattice β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥) (map_dmnot : ∀ a, f (∼a) = ∼(f a)) :
    KleeneLattice α where
  __ := hf.deMorganAlgebra f le lt map_sup map_inf map_top map_bot map_dmnot
  inf_dmnot_self_le_sup _ _ := le.1 <| by
    simp_rw [map_inf, map_sup, map_dmnot, inf_dmnot_self_le_sup]

namespace Equiv

variable (e : α ≃ β)

/-- Transfer `DeMorganAlgebra` across an `Equiv`. -/
protected abbrev deMorganAlgebra [DeMorganAlgebra β] : DeMorganAlgebra α := by
  let top := e.top
  let bot := e.bot
  let dmnot := e.dmnot
  let distribLattice := e.distribLattice
  apply e.injective.deMorganAlgebra <;> intros <;> first | rfl | exact e.apply_symm_apply _

/-- Transfer `KleeneLattice` across an `Equiv`. -/
protected abbrev kleeneLattice [KleeneLattice β] : KleeneLattice α := by
  let deMorganAlgebra := e.deMorganAlgebra
  apply e.injective.kleeneLattice <;> intros <;> first | rfl | exact e.apply_symm_apply _

end Equiv

end lift
