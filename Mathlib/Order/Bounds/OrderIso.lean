/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yury Kudryashov
-/
module

public import Mathlib.Order.Bounds.Image

import Mathlib.Order.Hom.Set

/-!
# Order isomorphisms and bounds
-/

public section

open Set

namespace OrderIso

variable {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β)

@[to_dual]
theorem upperBounds_image {s : Set α} : upperBounds (f '' s) = f '' upperBounds s :=
  Subset.antisymm
    (fun x hx =>
      ⟨f.symm x, fun _ hy => f.le_symm_apply.2 (hx <| mem_image_of_mem _ hy), f.apply_symm_apply x⟩)
    f.monotone.image_upperBounds_subset_upperBounds_image

@[to_dual (attr := simp)]
theorem isLUB_image {s : Set α} {x : β} : IsLUB (f '' s) x ↔ IsLUB s (f.symm x) :=
  ⟨fun h => IsLUB.of_image (by simp) ((f.apply_symm_apply x).symm ▸ h), fun h =>
    (IsLUB.of_image (by simp)) <| (f.symm_image_image s).symm ▸ h⟩

@[to_dual]
theorem isLUB_image' {s : Set α} {x : α} : IsLUB (f '' s) (f x) ↔ IsLUB s x := by
  rw [isLUB_image, f.symm_apply_apply]

@[to_dual (attr := simp)]
theorem isLUB_preimage {s : Set β} {x : α} : IsLUB (f ⁻¹' s) x ↔ IsLUB s (f x) := by
  rw [← f.symm_symm, ← image_eq_preimage_symm, isLUB_image]

@[to_dual]
theorem isLUB_preimage' {s : Set β} {x : β} : IsLUB (f ⁻¹' s) (f.symm x) ↔ IsLUB s x := by
  rw [isLUB_preimage, f.apply_symm_apply]

@[to_dual]
private theorem isCofinal_image_imp {s : Set α} (hs : IsCofinal s) : IsCofinal (f '' s) := by
  intro b
  obtain ⟨a, ha, ha'⟩ := hs (f.symm b)
  exact ⟨f a, mem_image_of_mem _ ha, f.symm_apply_le.1 ha'⟩

@[to_dual (attr := simp)]
theorem isCofinal_image {s : Set α} : IsCofinal (f '' s) ↔ IsCofinal s :=
  ⟨fun hs ↦ by simpa using f.symm.isCofinal_image_imp hs, f.isCofinal_image_imp⟩

@[to_dual (attr := simp)]
theorem isCofinal_preimage {s : Set β} : IsCofinal (f ⁻¹' s) ↔ IsCofinal s := by
  rw [← image_symm_eq_preimage, isCofinal_image]

@[deprecated (since := "2026-12-21")] alias map_isCofinal := isCofinal_image
@[deprecated (since := "2026-12-21")] alias map_isCofinal_iff := isCofinal_image

end OrderIso

variable {F α β : Type*} [LE α] [LE β] [EquivLike F α β] [OrderIsoClass F α β] {a : α}

@[to_dual]
lemma IsBot.map (f : F) (ha : IsBot a) : IsBot (f a) := fun _ ↦ (le_map_inv_iff f).1 (ha _)
