/-
Copyright (c) 2026 Ezequiel S. Santos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezequiel S. Santos
-/
module

public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.Topology.Algebra.Constructions.DomMulAct
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Action of `Mᵈᵐᵃ` and `Mᵈᵃᵃ` on `C(α, β)`

If `M` acts continuously on `α`, then `Mᵈᵐᵃ` acts on `C(α, β)` by
`(c • f) a = f (mk.symm c • a)`. The additive analogue (`Mᵈᵃᵃ` acting on `C(α, β)`) is generated
by `to_additive`.

## Tags

group action, continuous map, domain action
-/

public section

open ContinuousMap

namespace DomMulAct

variable {M α β N : Type*}
variable [TopologicalSpace α] [TopologicalSpace β]

section SMul

variable [SMul M α] [ContinuousConstSMul M α]

/-- Scalar action of `Mᵈᵐᵃ` on `C(α, β)` by precomposition on the domain. -/
@[to_additive /-- Scalar action of `Mᵈᵃᵃ` on `C(α, β)` by precomposition on the domain. -/]
instance instSMulContinuousMap : SMul Mᵈᵐᵃ C(α, β) where
  smul c f := ⟨c • (f : α → β), f.continuous.comp (continuous_const_smul (mk.symm c))⟩

@[to_additive (attr := simp, norm_cast)]
theorem coe_smul_continuousMap (c : Mᵈᵐᵃ) (f : C(α, β)) : ⇑(c • f) = c • ⇑f :=
  rfl

@[to_additive]
theorem smul_continuousMap_apply (c : Mᵈᵐᵃ) (f : C(α, β)) (a : α) :
    (c • f) a = f (mk.symm c • a) :=
  rfl

@[to_additive (attr := simp)]
theorem mk_smul_continuousMap_apply (c : M) (f : C(α, β)) (a : α) : (mk c • f) a = f (c • a) :=
  rfl

variable [SMul N β] [ContinuousConstSMul N β]

@[to_additive]
instance : SMulCommClass Mᵈᵐᵃ N C(α, β) where
  smul_comm _ _ _ := ext fun _ => rfl

@[to_additive]
instance : SMulCommClass N Mᵈᵐᵃ C(α, β) where
  smul_comm _ _ _ := ext fun _ => rfl

variable [SMul N α] [SMulCommClass M N α] [ContinuousConstSMul N α]

@[to_additive]
instance instSMulCommClass_dom : SMulCommClass Mᵈᵐᵃ Nᵈᵐᵃ C(α, β) where
  smul_comm _ _ f := ext fun a => congr_arg f (smul_comm _ _ a).symm

end SMul

/-- Action of `Mᵈᵐᵃ` on `C(α, β)` by precomposition on the domain. -/
@[to_additive /-- Additive action of `Mᵈᵃᵃ` on `C(α, β)` by precomposition on the domain. -/]
instance instMulActionContinuousMap [Monoid M] [MulAction M α] [ContinuousConstSMul M α] :
    MulAction Mᵈᵐᵃ C(α, β) where
  one_smul f := by ext; simp [smul_continuousMap_apply]
  mul_smul x y f := by ext; simp [smul_continuousMap_apply, mul_smul]

/-- Continuity of the domain action of `Mᵈᵐᵃ` on `C(α, β)` for fixed scalars. -/
@[to_additive /-- Continuity of the additive domain action of `Mᵈᵃᵃ` on `C(α, β)` for fixed
scalars. -/]
instance instContinuousConstSMulContinuousMap [SMul M α] [ContinuousConstSMul M α] :
    ContinuousConstSMul Mᵈᵐᵃ C(α, β) where
  continuous_const_smul c := continuous_precomp ⟨_, continuous_const_smul (mk.symm c)⟩

/-- Continuity of the domain action of `Mᵈᵐᵃ` on `C(α, β)`. -/
@[to_additive /-- Continuity of the additive domain action of `Mᵈᵃᵃ` on `C(α, β)`. -/]
instance instContinuousSMulContinuousMap [SMul M α] [TopologicalSpace M] [ContinuousSMul M α]
    [LocallyCompactSpace α] : ContinuousSMul Mᵈᵐᵃ C(α, β) where
  continuous_smul := by
    let h : C(Mᵈᵐᵃ, C(α, α)) :=
      (ContinuousMap.mk (fun p : M × α => p.1 • p.2) continuous_smul).curry.comp (.mk mk.symm)
    refine (continuous_comp'.comp <|
      h.continuous.comp continuous_fst |>.prodMk continuous_snd).congr ?_
    rintro ⟨c, f⟩
    ext a
    change f ((h c) a) = (c • f) a
    rw [smul_continuousMap_apply, comp_apply]
    congr 1

end DomMulAct
