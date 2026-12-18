/-
Copyright (c) 2022 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Topology.Order.Basic

import Mathlib.Order.SuccPred.LinearLocallyFinite

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Instances related to the discrete topology

We prove that the discrete topology is

* first-countable,
* second-countable for an encodable type,
* equal to the order topology in linear orders which are also `PredOrder` and `SuccOrder`,
* metrizable.

When importing this file and `Order.SuccPred.Nat`, the instances `SecondCountableTopology ℕ`
and `OrderTopology ℕ` become available.
-/

public section

open Set TopologicalSpace Filter

variable {X : Type*} [TopologicalSpace X]

instance (priority := 100) DiscreteTopology.firstCountableTopology [DiscreteTopology X] :
    FirstCountableTopology X where
  nhds_generated_countable := by rw [nhds_discrete]; exact isCountablyGenerated_pure

instance (priority := 100) DiscreteTopology.secondCountableTopology_of_countable
    [hd : DiscreteTopology X] [Countable X] : SecondCountableTopology X :=
  haveI : ∀ i : X, SecondCountableTopology (↥({i} : Set X)) := fun i =>
    { is_open_generated_countable :=
        ⟨{univ}, countable_singleton _, by simp only [eq_iff_true_of_subsingleton]⟩ }
  secondCountableTopology_of_countable_cover (fun _ ↦ isOpen_discrete _)
    (iUnion_of_singleton X)

theorem LinearOrder.bot_topologicalSpace_eq_preorderTopology {X} [LinearOrder X] [PredOrder X]
    [SuccOrder X] : (⊥ : TopologicalSpace X) = Preorder.topology X := by
  let _ := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  exact DiscreteTopology.of_predOrder_succOrder.eq_bot.symm

theorem discreteTopology_iff_orderTopology_of_pred_succ [LinearOrder X] [PredOrder X]
    [SuccOrder X] : DiscreteTopology X ↔ OrderTopology X := by
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ .of_predOrder_succOrder⟩
  rw [h.eq_bot, LinearOrder.bot_topologicalSpace_eq_preorderTopology]

instance OrderTopology.of_discreteTopology [LinearOrder X] [PredOrder X] [SuccOrder X]
    [DiscreteTopology X] : OrderTopology X :=
  discreteTopology_iff_orderTopology_of_pred_succ.mp ‹_›

instance OrderTopology.of_linearLocallyFinite
    [LinearOrder X] [LocallyFiniteOrder X] [DiscreteTopology X] : OrderTopology X :=
  haveI := LinearLocallyFiniteOrder.succOrder X
  haveI := LinearLocallyFiniteOrder.predOrder X
  inferInstance
