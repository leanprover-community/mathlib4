/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.ToSSet
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Affine chains and subdivision

If `Y` is a convex space over a field `K` (typically `K := ℝ`), we define a subdivision
endomorphism `Convexity.ConvexSpace.toSSet.sd` of the chain complex of the
simplicial set `toSSet K Y` (i.e. the chain complex of *affine* singular chains).
We define `sd` by modifying the identity by a null homotopic map given by
a sequence of morphisms (from affine `n`-chains to affine `(n + 1)`-chains)
which we define by induction on `n`. Then, by its very definition, we know
that `sd` is a chain map that is homotopic to the identity.
The lemma `ConvexSpace.toSSet.ι_sd_f_eq_sum` computes the image of a `n`-simplex `s`
as an alternating sum (indexed by the symmetric group in `n + 1` letters) of
simplices obtained by subdividing `s`.

## References
* [Allen Hatcher, *Algebraic topology*, §2.1][hatcher02]

-/

universe u w

@[expose] public section

open CategoryTheory Limits Simplicial

namespace Convexity

variable
  (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{max u w} C]
  (Y : Type w) [ConvexSpace K Y] {Z : Type w} [ConvexSpace K Z]
  (φ : ConvexSpace.AffineMap K Y Z) (R : C)

namespace ConvexSpace.toSSet

/-- The data that is part of the homotopy between the identity and
the subdivision endomorphism `sd K Y R` of the complex of affine
chains with coefficients in `R` in the `K`-convex space `Y`.
(We mostly follow the proof in Proposition 2.21 in Hatcher's book.
We use the same induction formula, but we can set `sdHomotopy` to be zero
when `n = 0`, which does not coincide with the definition in the book.) -/
noncomputable def sdHomotopy :
    (n : ℕ) → ((toSSet K Y).chainComplex R).X n ⟶ ((toSSet K Y).chainComplex R).X (n + 1)
  | 0 => 0
  | n + 1 =>
      Sigma.desc (fun s ↦
        (SSet.ιChainComplex _ s - SSet.ιChainComplex _ s ≫
          ((toSSet K Y).chainComplex R).d (n + 1) n ≫ sdHomotopy n) ≫
            toSSet.cone s.barycenter _ (n + 1))

@[simp]
lemma sdHomotopy_zero : sdHomotopy K Y R 0 = 0 := rfl

variable {Y} in
@[reassoc (attr := simp)]
lemma ι_sdHomotopy_succ {n : ℕ}
    (s : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 2))) Y) :
    SSet.ιChainComplex _ s ≫ sdHomotopy K Y R (n + 1) =
      (SSet.ιChainComplex (toSSet K Y) s - SSet.ιChainComplex _ s ≫
        ((toSSet K Y).chainComplex R).d (n + 1) n ≫ sdHomotopy K Y R n) ≫
          toSSet.cone s.barycenter _ (n + 1) :=
  Sigma.ι_comp_desc ..

variable {Y} in
@[reassoc]
lemma sdHomotopy_naturality (n : ℕ) :
    (SSet.chainComplexMap φ.toSSetMap R).f n ≫ sdHomotopy K Z R n =
    sdHomotopy K Y R n ≫ (SSet.chainComplexMap φ.toSSetMap R).f (n + 1) := by
  induction n with
  | zero => simp
  | succ n hn =>
    ext x
    simp only [ι_sdHomotopy_succ_assoc, ← AffineMap.cone_naturality, Preadditive.sub_comp,
      Category.assoc, ← reassoc_of% hn, SSet.ι_chainComplexMap_f_assoc,
      ι_sdHomotopy_succ, AffineMap.toSSetMap_app,
      ← (SSet.chainComplexMap φ.toSSetMap R).comm_assoc]
    dsimp

/-- The subdivision operator on the complex of affine chains with coefficients
in `R` of a convex space `Y`. By definition, it is homotopic to the identity
(see `homotopyIdSd`). -/
noncomputable def sd :
    (toSSet K Y).chainComplex R ⟶ (toSSet K Y).chainComplex R :=
  𝟙 _ - Homotopy.nullHomotopicMap' (fun n m h ↦ sdHomotopy K Y R n ≫ eqToHom (by cat_disch))

/-- The homotopy from the identity to the subdivision endomorphism `sd K Y R`
of the complex of affine chains with coefficients in `R` in the `K`-convex space `Y`. -/
noncomputable def homotopyIdSd : Homotopy (𝟙 _) (sd K Y R) :=
  Homotopy.equivSubZero.symm
    (.trans (.ofEq (by simp [sd]))
      (.nullHomotopy' (fun n m h ↦ sdHomotopy K Y R n ≫ eqToHom (by cat_disch))))

lemma homotopyIdSd_hom_succ (n : ℕ) :
    (homotopyIdSd K Y R).hom n (n + 1) = sdHomotopy K Y R n := by
  simp [homotopyIdSd, Homotopy.equivSubZero]

variable {K Y} in
@[reassoc]
lemma homotopyIdSd_hom_naturality (n m : ℕ) :
    (SSet.chainComplexMap φ.toSSetMap R).f n ≫ (homotopyIdSd K Z R).hom n m =
    (homotopyIdSd K Y R).hom n m ≫ (SSet.chainComplexMap φ.toSSetMap R).f m := by
  by_cases hm : n + 1 = m
  · subst hm
    simp [homotopyIdSd_hom_succ, sdHomotopy_naturality]
  · rw [Homotopy.zero _ _ _ hm, Homotopy.zero _ _ _ hm, comp_zero, zero_comp]

variable {K Y} in
@[reassoc]
lemma ι_toSSetMap_app_homotopyIdSd_hom {n : ℕ} (x : toSSet K Y _⦋n⦌) (m : ℕ) :
    SSet.ιChainComplex _ (φ.toSSetMap.app _ x) ≫ (homotopyIdSd K Z R).hom n m =
    SSet.ιChainComplex _ x ≫ (homotopyIdSd K Y R).hom n m ≫
      (SSet.chainComplexMap φ.toSSetMap R).f m := by
  simpa using SSet.ιChainComplex _ x ≫= homotopyIdSd_hom_naturality φ R n m

@[simp]
lemma sd_f_0 : (sd K Y R).f 0 = 𝟙 _ := by
  simp [sd, Homotopy.nullHomotopicMap'_f_of_not_rel_left (ComplexShape.down_mk 1 0 rfl) (by simp)]

lemma sd_f_succ (n : ℕ) :
    (sd K Y R).f (n + 1) = 𝟙 _
      - ((toSSet K Y).chainComplex R).d (n + 1) n ≫ sdHomotopy K Y R n
      - sdHomotopy K Y R (n + 1) ≫ ((toSSet K Y).chainComplex R).d (n + 2) (n + 1) := by
  simp [sd, Homotopy.nullHomotopicMap'_f (ComplexShape.down_mk (n + 2) (n + 1) rfl)
    (ComplexShape.down_mk (n + 1) n rfl), sub_sub]

variable {Y} in
@[reassoc]
lemma ι_sd_f_succ {n : ℕ} (s : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 2))) Y) :
    SSet.ιChainComplex _ s ≫ (sd K Y R).f (n + 1) =
      SSet.ιChainComplex _ s ≫ ((toSSet K Y).chainComplex R).d (n + 1) n ≫
        (sd K Y R).f n ≫ toSSet.cone s.barycenter R n := by
  obtain _ | n := n
  · simp [sd_f_succ, cone_comp_d_eq_sub]
  · simp [sd_f_succ, ι_sdHomotopy_succ_assoc, cone_comp_d_eq_sub]

variable {n : ℕ}

lemma sd_affineMapMk_decomposeFin'Symm
    (s : Fin (n + 2) → Y) (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1))) :
    (StdSimplex.affineMapMk (R := K) s).sd (Equiv.Perm.decomposeFin'Symm i σ) =
      ((StdSimplex.affineMapMk (s ∘ i.succAbove)).sd σ).cone
        (StdSimplex.affineMapMk (R := K) s).barycenter := by
  ext j
  obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
  · simp
  · simp only [AffineMap.cone_single_succ, StdSimplex.affineMapMk_single,
      AffineMap.sdVertex_def, Equiv.Perm.coe_inv,
      AffineMap.subBarycenter_mk_comp_of_injective _ _ _ _ Fin.succAbove_right_injective]
    congr 1
    ext k
    obtain ⟨k, rfl⟩ := (Equiv.Perm.decomposeFin'Symm i σ).surjective k
    obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_eq_succ <;> simp

variable {Y} in
@[reassoc]
lemma ι_sd_f_eq_sum {n : ℕ} (s : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 1))) Y) :
    SSet.ιChainComplex _ s ≫ (sd K Y R).f n =
      ∑ (σ : Equiv.Perm (Fin (n + 1))), σ.sign • (SSet.ιChainComplex _ (s.sd σ)) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [ι_sd_f_succ]
    obtain ⟨s, rfl⟩ := StdSimplex.affineMapMk_surjective s
    simp [δ_affineMapMk.{w}, Preadditive.sum_comp,
      reassoc_of% hn, ← Equiv.Perm.decomposeFin'.symm.sum_comp,
      Finset.sum_finset_product .univ .univ (fun _ ↦ .univ) (by simp),
      Finset.smul_sum, Units.smul_def, smul_smul, sd_affineMapMk_decomposeFin'Symm]

end ConvexSpace.toSSet

end Convexity
