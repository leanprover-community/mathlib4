/-
Copyright (c) 2026 Jack McKoen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McKoen
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import Mathlib.CategoryTheory.Subfunctor.Retract

/-!
# Inner horn inclusions as retracts of pushout-products

An inner horn inclusion `Λ[n, i].ι` is a retract of `(Λ[2, 1].unionProd Λ[n, i]).ι`.

## References

* [Charles Rezk, *Introduction to Quasicategories*, proof of Lemma 78.4][Rezk2022]

-/

@[expose] public section

universe u

namespace SSet

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Functor

namespace innerHornRetract

/-- Auxiliary definition for `SSet.innerHornRetract.retract`. -/
def s₀ {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) →o Fin 3 where
  toFun j := if j < i then 0 else if j = i then 1 else 2
  monotone' _ _ _ := by grind

lemma stdSimplex_map_s₀_app_apply {n : ℕ} (i : Fin (n + 1)) {d : ℕ}
    (x : Δ[n] _⦋d⦌) (j : Fin (d + 1)) :
    (stdSimplex.{u}.map (SimplexCategory.Hom.mk (s₀ i))).app (Opposite.op ⦋d⦌) x j =
      if x j < i then 0 else if x j = i then 1 else 2 := rfl

/-- Auxiliary definition for `SSet.innerHornRetract.retract`. -/
def r₀ {n : ℕ} (i : Fin (n + 1)) : Fin 3 × Fin (n + 1) →o Fin (n + 1) where
  toFun p := if (p.2 < i ∧ p.1 = 0) ∨ (i < p.2 ∧ p.1 = 2) then p.2 else i
  monotone' := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ ⟨hk, hj⟩
    grind

/-- For any vertex `i` of `Δ[n]`, the following maps make `Δ[n]` a retract of `Δ[2] ⊗ Δ[n]`.

The section sends a vertex `j` to `(0, j)` if `j < i`, `(1, j)` if `j = i`, and `(2, j)` if `i < j`.
The retraction sends `(k, j)` to `j` if `k = 0` and `j < i` or if `k = 2` and `i < j`, and
`(k, j)` to `i` otherwise.

The composition returns the second coordinate `j` if `j < i` or `i < j`, and returns `i` if `j = i`,
so this is the identity on `Δ[n]`. -/
def retract {n : ℕ} (i : Fin (n + 1)) : Retract (Δ[n] : SSet.{u}) (Δ[2] ⊗ Δ[n]) where
  i := lift (stdSimplex.map (SimplexCategory.Hom.mk (s₀ i))) (𝟙 _)
  r := prodStdSimplex.toStdSimplex (r₀ i)
  retract := by
    ext ⟨⟨d⟩⟩ x j : 5
    simp [r₀, stdSimplex_map_s₀_app_apply]
    grind

end innerHornRetract

open innerHornRetract in
/-- If `0 < i < n`, the horn inclusion `Λ[n, i].ι` is a retract of `(Λ[2, 1].unionProd Λ[n, i]).ι`.

The section and retraction in `SSet.innerHornRetract.retract` restrict:
A simplex lies in `Λ[n, i]` iff it omits some vertex `a ≠ i`, and the section sends each
vertex `j` of the simplex to a pair with second coordinate `j`. The second coordinates therefore
omit `a`, so the image lies in `Λ[2, 1].unionProd Λ[n, i]`.

A simplex lies in `Λ[2, 1].unionProd Λ[n, i]` iff at least one of the following holds:
* The second coordinates omit some `a ≠ i`, so `j ≠ a` for every vertex `(k, j)` of the simplex.
  Both possible outputs `j` and `i` differ from `a`, so the image omits `a`.
* The first coordinates omit `0`. Only `(0, 0)` maps to `0`, so the image omits `0`.
* The first coordinates omit `2`. Only `(2, n)` maps to `n`, so the image omits `n`.

In each case the retraction omits a vertex other than `i`, so its image lies in `Λ[n, i]`. -/
noncomputable def innerHornRetract {n : ℕ} (i : Fin (n + 1))
    (h0 : 0 < i) (hn : i < Fin.last n) :
    RetractArrow Λ[n, i].ι (Λ[2, 1].unionProd Λ[n, i]).ι := by
  refine Λ[n, i].retractArrow (Λ[2, 1].unionProd Λ[n, i]) (retract i) ?_ ?_
  · intro d x hx
    rw [Subfunctor.preimage_obj, Set.mem_preimage, Subcomplex.mem_unionProd_iff]
    exact Or.inl hx
  · rintro ⟨⟨d⟩⟩ z hz
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_horn_iff_notMem_range]
    rcases (Subcomplex.mem_unionProd_iff _ _ z).1 hz with hy | hx
    · obtain ⟨a, ha, hy⟩ := (mem_horn_iff_notMem_range z.2 i).1 hy
      refine ⟨a, ha, fun ⟨j, hj⟩ ↦ ?_⟩
      simp [retract, r₀] at hj
      grind
    · obtain ⟨a, ha, hx⟩ := (mem_horn_iff_notMem_range z.1 1).1 hx
      fin_cases a
      · refine ⟨0, ne_of_lt h0, fun ⟨j, hj⟩ ↦ ?_⟩
        simp [retract, r₀] at hj
        grind
      · grind
      · refine ⟨Fin.last n, ne_of_gt hn, fun ⟨j, hj⟩ ↦ ?_⟩
        simp [retract, r₀] at hj
        grind

end SSet
