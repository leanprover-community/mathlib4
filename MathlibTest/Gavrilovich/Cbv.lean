import Mathlib.Tactic.Gavrilovich

open Gavrilovich CategoryTheory MonoidalCategory TopCat

universe u

/-! Equality of points, under a classical `if` (so `cbv` must reduce the condition). -/

example : @ite ℕ ((pt(c₁) : ⌜c₁ ← o → c₂⌟) = pt(o)) (Classical.propDecidable _) 1 2 = 2 := by
  cbv

example : @ite ℕ ((pt(o) : ⌜c₁ ← o → c₂⌟) = pt(o)) (Classical.propDecidable _) 1 2 = 1 := by
  cbv

example : (pt(c₁) : ⌜c₁ ← o → c₂⌟) = pt(c₁) := by cbv
example : (pt(c₁) : ⌜c₁ ← o → c₂⌟) ≠ pt(c₂) := by cbv
example : ¬ (pt(c₁) : ⌜c₁ ← o → c₂⌟) = pt(c₂) := by cbv

/-! Pairs of points. -/

example : @ite ℕ (((pt(c₁), pt(T)) : ⌜c₁ ← o → c₂⌟ × ⌜T → F⌟) = (pt(o), pt(T)))
    (Classical.propDecidable _) 1 2 = 2 := by
  cbv

example : @ite ℕ (((pt(o), pt(T)) : ⌜c₁ ← o → c₂⌟ × ⌜T → F⌟) = (pt(o), pt(T)))
    (Classical.propDecidable _) 1 2 = 1 := by
  cbv

example : @ite ℕ (((pt(o), pt(F)) : ⌜c₁ ← o → c₂⌟ × ⌜T → F⌟) = (pt(o), pt(T)))
    (Classical.propDecidable _) 1 2 = 2 := by
  cbv

/-! The motivating example: an indicator map out of a tensor product, at a point. -/

/-- The indicator map of `{pt(o)} ×ˢ {pt(T)}`. -/
noncomputable abbrev χ : (⌜c₁ ← o → c₂⌟ ⊗ ⌜T → F⌟ : TopCat.{u}) ⟶ ⌜T → F⌟ :=
  (show @IsOpen (⌜c₁ ← o → c₂⌟ ⊗ ⌜T → F⌟ : TopCat.{u}) _ _ from
    ((show IsOpen {(pt(o))} by decide).prod Sierpinski.isOpen_singleton_T)).indicatorHom

example : (ConcreteCategory.hom χ.{u}) (pt(c₁), pt(T)) = pt(F) := by cbv
example : (ConcreteCategory.hom χ.{u}) (pt(o), pt(F)) = pt(F) := by cbv
example : (ConcreteCategory.hom χ.{u}) (pt(o), pt(T)) = pt(T) := by cbv

/-! Points computed by maps first (call-by-value). -/

example : @ite ℕ ((⌜o₀ → c₀ ← o₁⌟ ⇢ ⌜o₀ → c₀=o₁⌟) pt(o₁) = pt(c₀)) (Classical.propDecidable _)
    1 2 = 1 := by
  cbv

example : @ite ℕ ((⌜o₀ → c₀ ← o₁⌟ ⇢ ⌜o₀ → c₀=o₁⌟) pt(o₁) = pt(o₀)) (Classical.propDecidable _)
    1 2 = 2 := by
  cbv

/-! Order relations. In `⌜c₁ ← o → c₂⌟`, `o ⤳ c₁`, i.e. `c₁ ≤ o` (the upper-set order). -/

example : (pt(c₁) : ⌜c₁ ← o → c₂⌟) ≤ pt(o) := by decide
example : ¬ (pt(o) : ⌜c₁ ← o → c₂⌟) ≤ pt(c₁) := by decide

example : (pt(c₁) : ⌜c₁ ← o → c₂⌟) ≤ pt(o) := by cbv
example : (pt(c₁) : ⌜c₁ ← o → c₂⌟) ≤ pt(c₁) := by cbv
example : ¬ (pt(o) : ⌜c₁ ← o → c₂⌟) ≤ pt(c₁) := by cbv
example : ¬ (pt(c₁) : ⌜c₁ ← o → c₂⌟) ≤ pt(c₂) := by cbv
example : (pt(c₂) : ⌜c₁ ← o → c₂⌟) < pt(o) := by cbv
example : ¬ (pt(o) : ⌜c₁ ← o → c₂⌟) < pt(o) := by cbv
example : ¬ (pt(o) : ⌜c₁ ← o → c₂⌟) < pt(c₂) := by cbv
example : (pt(o) : ⌜c₁ ← o → c₂⌟) ⤳ pt(c₁) := by cbv
example : ¬ (pt(c₁) : ⌜c₁ ← o → c₂⌟) ⤳ pt(o) := by cbv

-- a longer chain: `a ⤳ b ⤳ c ⤳ d`
example : (pt(d) : ⌜a → b → c → d⌟) ≤ pt(a) := by cbv
example : ¬ (pt(a) : ⌜a → b → c → d⌟) ≤ pt(d) := by cbv

example : @ite ℕ ((pt(c₁) : ⌜c₁ ← o → c₂⌟) ≤ pt(o)) (Classical.propDecidable _) 1 2 = 1 := by
  cbv

example : @ite ℕ ((pt(o) : ⌜c₁ ← o → c₂⌟) ⤳ pt(c₂)) (Classical.propDecidable _) 1 2 = 1 := by
  cbv

/-! `IsClosed.indicatorHom`. -/

/-- The indicator map of the closed point of `⌜o → c⌟`. -/
noncomputable abbrev ψ : (⌜o → c⌟ : TopCat.{u}) ⟶ ⌜T → F⌟ :=
  (show IsClosed {(pt(c) : ⌜o → c⌟)} by decide).indicatorHom

example : (ConcreteCategory.hom ψ.{u}) pt(c) = pt(F) := by cbv
example : (ConcreteCategory.hom ψ.{u}) pt(o) = pt(T) := by cbv

/-! Non-literal arguments are left alone. -/

example (x : ⌜c₁ ← o → c₂⌟) (h : x = pt(o)) : x = pt(o) := by
  cbv
  exact h

example (x : ⌜c₁ ← o → c₂⌟) (h : x ≤ pt(o)) : x ≤ pt(o) := by
  cbv
  exact h
