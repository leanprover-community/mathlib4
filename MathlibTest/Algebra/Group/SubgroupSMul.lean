module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Embedding

/-!
# Tests for the `SMul` instance of a subgroup

`Mathlib.Algebra.Algebra.Pi` is imported for the `maxHeartbeats` test: it brings `SMul` instances
such as `Algebra.toSMul` into scope, which make the search expensive without `Subgroup.smul`.
-/

variable {G α : Type*} [Group G]

/-- `Subgroup.smul` is the instance found, and it is the `SMul` of the action of `S`. -/
example [MulAction G α] (S : Subgroup G) :
    (inferInstance : SMul S α) = Subgroup.smul S := by
  with_reducible rfl

example [MulAction G α] (S : Subgroup G) :
    Subgroup.smul S = (inferInstance : MulAction S α).toSMul := by
  with_reducible_and_instances rfl

/-- The same for `AddSubgroup.vadd`. -/
example {A β : Type*} [AddGroup A] [AddAction A β] (S : AddSubgroup A) :
    (inferInstance : VAdd S β) = AddSubgroup.vadd S := by
  with_reducible rfl

/-- The two ways to let `S` act on embeddings agree. -/
example [MulAction G α] (S : Subgroup G) {ι : Type*} :
    (inferInstance : SMul S (ι ↪ α)) = Function.Embedding.smul := by
  with_reducible_and_instances rfl

/-- An action of `S` in the local context is still the one used by `•`, also when `G` acts on `α`
(a shortcut taking `[MulAction G α]` or `[SMul G α]` would use the action of `G` here). -/
example [MulAction G α] (S : Subgroup G) [inst : MulAction S α] (s : S) (a : α) :
    s • a = inst.toSMul.smul s a := by
  with_reducible_and_instances rfl

-- About 200 heartbeats; about 4,500 without `Subgroup.smul`.
set_option maxHeartbeats 1000 in
example {ι M N : Type*} [CommGroup M] [Group N] (K : Subgroup N) (H : Subgroup ((ι → K) × M))
    (h : H) (g : (ι → K) × M) : h • g = (h : (ι → K) × M) * g := rfl

section Pointwise
open scoped Pointwise

/-- On sets the pointwise instance is found (through `Subgroup.smulSet`), also on sets of `S`
itself. -/
example (S : Subgroup G) : (inferInstance : SMul S (Set S)) = Subgroup.smulSet := by
  with_reducible rfl

/-- `Subgroup.smulSet` unfolds to `Set.smulSet` in other modules (it is `@[expose]`). -/
example [MulAction G α] (S : Subgroup G) : (inferInstance : SMul S (Set α)) = Set.smulSet := by
  with_reducible_and_instances rfl

example {A : Type*} [AddGroup A] (S : AddSubgroup A) :
    (inferInstance : VAdd S (Set S)) = AddSubgroup.vaddSet := by
  with_reducible rfl

example {A β : Type*} [AddGroup A] [AddAction A β] (S : AddSubgroup A) :
    (inferInstance : VAdd S (Set β)) = Set.vaddSet := by
  with_reducible_and_instances rfl

/-- An action of `S` in the local context is also the one used on sets. -/
example [MulAction G α] (S : Subgroup G) [inst : MulAction S α] :
    (inferInstance : SMul S (Set α)) = @Set.smulSet S α inst.toSMul := by
  with_reducible_and_instances rfl

end Pointwise
