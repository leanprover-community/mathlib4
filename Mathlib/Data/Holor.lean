/-
Copyright (c) 2018 Alexander Bentkamp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Bentkamp
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Nat.Find

/-!
# Basic properties of holors

Holors are indexed collections of tensor coefficients. Confusingly,
they are often called tensors in physics and in the neural network
community.

A holor is simply a multidimensional array of values. The size of a
holor is specified by a `List ℕ`, whose length is called the dimension
of the holor.

The tensor product of `x₁ : Holor α ds₁` and `x₂ : Holor α ds₂` is the
holor given by `(x₁ ⊗ x₂) (i₁ ++ i₂) = x₁ i₁ * x₂ i₂`. A holor is "of
rank at most 1" if it is a tensor product of one-dimensional holors.
The CP rank of a holor `x` is the smallest N such that `x` is the sum
of N holors of rank at most 1.

Based on the tensor library found in {url}`https://www.isa-afp.org/entries/Deep_Learning.html`

## References

* {url}`https://en.wikipedia.org/wiki/Tensor_rank_decomposition`
-/

@[expose] public section

universe u

open List

/-- `HolorIndex ds` is the type of valid index tuples used to identify an entry of a holor
of dimensions `ds`. -/
def HolorIndex (ds : List ℕ) : Type :=
  { is : List ℕ // Forall₂ (· < ·) is ds }

namespace HolorIndex

variable {ds₁ ds₂ ds₃ : List ℕ}

/-- Take the first elements of a `HolorIndex`. -/
def take : ∀ {ds₁ : List ℕ}, HolorIndex (ds₁ ++ ds₂) → HolorIndex ds₁
  | ds, is => ⟨List.take (length ds) is.val, forall₂_take_append is.val ds ds₂ is.property⟩

/-- Drop the first elements of a `HolorIndex`. -/
def drop : ∀ {ds₁ : List ℕ}, HolorIndex (ds₁ ++ ds₂) → HolorIndex ds₂
  | ds, is => ⟨List.drop (length ds) is.val, forall₂_drop_append is.val ds ds₂ is.property⟩

theorem cast_type (is : List ℕ) (eq : ds₁ = ds₂) (h : Forall₂ (· < ·) is ds₁) :
    (cast congr(HolorIndex $eq) ⟨is, h⟩).val = is := by subst eq; rfl

/-- Right associator for `HolorIndex` -/
def assocRight : HolorIndex (ds₁ ++ ds₂ ++ ds₃) → HolorIndex (ds₁ ++ (ds₂ ++ ds₃)) :=
  cast congr(HolorIndex $(append_assoc ds₁ ds₂ ds₃))

/-- Left associator for `HolorIndex` -/
def assocLeft : HolorIndex (ds₁ ++ (ds₂ ++ ds₃)) → HolorIndex (ds₁ ++ ds₂ ++ ds₃) :=
  cast congr(HolorIndex $((append_assoc ds₁ ds₂ ds₃).symm))

theorem take_take : ∀ t : HolorIndex (ds₁ ++ ds₂ ++ ds₃), t.assocRight.take = t.take.take
  | ⟨is, h⟩ =>
    Subtype.ext <| by
      simp [assocRight, take, cast_type, List.take_take, Nat.le_add_right]

theorem drop_take : ∀ t : HolorIndex (ds₁ ++ ds₂ ++ ds₃), t.assocRight.drop.take = t.take.drop
  | ⟨is, h⟩ => Subtype.ext (by simp [assocRight, take, drop, cast_type, List.drop_take])

theorem drop_drop : ∀ t : HolorIndex (ds₁ ++ ds₂ ++ ds₃), t.assocRight.drop.drop = t.drop
  | ⟨is, h⟩ => Subtype.ext (by simp [assocRight, drop, cast_type, List.drop_drop])

end HolorIndex

/-- Holor (indexed collections of tensor coefficients) -/
def Holor (α : Type u) (ds : List ℕ) :=
  HolorIndex ds → α

namespace Holor

variable {α : Type} {d : ℕ} {ds : List ℕ} {ds₁ : List ℕ} {ds₂ : List ℕ} {ds₃ : List ℕ}

instance [Inhabited α] : Inhabited (Holor α ds) :=
  ⟨fun _ => default⟩

instance [Zero α] : Zero (Holor α ds) :=
  ⟨fun _ => 0⟩

instance [Add α] : Add (Holor α ds) :=
  ⟨fun x y t => x t + y t⟩

instance [Neg α] : Neg (Holor α ds) :=
  ⟨fun a t => -a t⟩

instance [AddSemigroup α] : AddSemigroup (Holor α ds) :=
  inferInstanceAs <| AddSemigroup (HolorIndex ds → α)

instance [AddCommSemigroup α] : AddCommSemigroup (Holor α ds) :=
  inferInstanceAs <| AddCommSemigroup (HolorIndex ds → α)

instance [AddMonoid α] : AddMonoid (Holor α ds) :=
  inferInstanceAs <| AddMonoid (HolorIndex ds → α)

instance [AddCommMonoid α] : AddCommMonoid (Holor α ds) :=
  inferInstanceAs <| AddCommMonoid (HolorIndex ds → α)

instance [AddGroup α] : AddGroup (Holor α ds) :=
  inferInstanceAs <| AddGroup (HolorIndex ds → α)

instance [AddCommGroup α] : AddCommGroup (Holor α ds) :=
  inferInstanceAs <| AddCommGroup (HolorIndex ds → α)

-- scalar product
instance [Mul α] : SMul α (Holor α ds) :=
  ⟨fun a x => fun t => a * x t⟩

instance [Semiring α] : Module α (Holor α ds) :=
  inferInstanceAs <| Module α (HolorIndex ds → α)

/-- The tensor product of two holors. -/
def mul [Mul α] (x : Holor α ds₁) (y : Holor α ds₂) : Holor α (ds₁ ++ ds₂) := fun t =>
  x t.take * y t.drop

local infixl:70 " ⊗ " => mul

theorem cast_type (eq : ds₁ = ds₂) (a : Holor α ds₁) :
    cast congr(Holor α $eq) a = fun t => a (cast congr(HolorIndex $eq.symm) t) := by
  subst eq; rfl

/-- Right associator for `Holor` -/
def assocRight : Holor α (ds₁ ++ ds₂ ++ ds₃) → Holor α (ds₁ ++ (ds₂ ++ ds₃)) :=
  cast congr(Holor α $(append_assoc ds₁ ds₂ ds₃))

/-- Left associator for `Holor` -/
def assocLeft : Holor α (ds₁ ++ (ds₂ ++ ds₃)) → Holor α (ds₁ ++ ds₂ ++ ds₃) :=
  cast congr(Holor α $((append_assoc ds₁ ds₂ ds₃).symm))

set_option backward.isDefEq.respectTransparency false in
theorem mul_assoc0 [Semigroup α] (x : Holor α ds₁) (y : Holor α ds₂) (z : Holor α ds₃) :
    x ⊗ y ⊗ z = (x ⊗ (y ⊗ z)).assocLeft :=
  funext fun t : HolorIndex (ds₁ ++ ds₂ ++ ds₃) => by
    rw [assocLeft]
    unfold mul
    rw [mul_assoc, ← HolorIndex.take_take, ← HolorIndex.drop_take, ← HolorIndex.drop_drop,
      cast_type]
    · rfl
    rw [append_assoc]

theorem mul_assoc [Semigroup α] (x : Holor α ds₁) (y : Holor α ds₂) (z : Holor α ds₃) :
    mul (mul x y) z ≍ mul x (mul y z) := by simp [cast_heq, mul_assoc0, assocLeft]

theorem mul_left_distrib [Distrib α] (x : Holor α ds₁) (y : Holor α ds₂) (z : Holor α ds₂) :
    x ⊗ (y + z) = x ⊗ y + x ⊗ z := funext fun t => left_distrib (x t.take) (y t.drop) (z t.drop)

theorem mul_right_distrib [Distrib α] (x : Holor α ds₁) (y : Holor α ds₁) (z : Holor α ds₂) :
    (x + y) ⊗ z = x ⊗ z + y ⊗ z := funext fun t => add_mul (x t.take) (y t.take) (z t.drop)

@[simp]
nonrec theorem zero_mul {α : Type} [MulZeroClass α] (x : Holor α ds₂) : (0 : Holor α ds₁) ⊗ x = 0 :=
  funext fun t => zero_mul (x (HolorIndex.drop t))

@[simp]
nonrec theorem mul_zero {α : Type} [MulZeroClass α] (x : Holor α ds₁) : x ⊗ (0 : Holor α ds₂) = 0 :=
  funext fun t => mul_zero (x (HolorIndex.take t))

set_option backward.isDefEq.respectTransparency false in
theorem mul_scalar_mul [Mul α] (x : Holor α []) (y : Holor α ds) :
    x ⊗ y = x ⟨[], Forall₂.nil⟩ • y := by
  simp +unfoldPartialApp [mul, SMul.smul, HolorIndex.take, HolorIndex.drop,
    HSMul.hSMul]

-- holor slices
/-- A slice is a subholor consisting of all entries with initial index i. -/
def slice (x : Holor α (d :: ds)) (i : ℕ) (h : i < d) : Holor α ds := fun is : HolorIndex ds =>
  x ⟨i :: is.val, Forall₂.cons h is.property⟩

/-- The 1-dimensional "unit" holor with 1 in the `j`th position. -/
def unitVec [Monoid α] [AddMonoid α] (d : ℕ) (j : ℕ) : Holor α [d] := fun ti =>
  if ti.val = [j] then 1 else 0

theorem holor_index_cons_decomp (p : HolorIndex (d :: ds) → Prop) :
    ∀ t : HolorIndex (d :: ds),
      (∀ i is, ∀ h : t.val = i :: is, p ⟨i :: is, by rw [← h]; exact t.property⟩) → p t
  | ⟨[], hforall₂⟩, _ => absurd (forall₂_nil_left_iff.1 hforall₂) (cons_ne_nil d ds)
  | ⟨i :: is, _⟩, hp => hp i is rfl

/-- Two holors are equal if all their slices are equal. -/
theorem slice_eq (x : Holor α (d :: ds)) (y : Holor α (d :: ds)) (h : slice x = slice y) : x = y :=
  funext fun t : HolorIndex (d :: ds) =>
    holor_index_cons_decomp (fun t => x t = y t) t fun i is hiis =>
      have hiisdds : Forall₂ (· < ·) (i :: is) (d :: ds) := by rw [← hiis]; exact t.property
      have hid : i < d := (forall₂_cons.1 hiisdds).1
      have hisds : Forall₂ (· < ·) is ds := (forall₂_cons.1 hiisdds).2
      calc
        x ⟨i :: is, _⟩ = slice x i hid ⟨is, hisds⟩ := congr(x $(Subtype.ext rfl))
        _ = slice y i hid ⟨is, hisds⟩ := by rw [h]
        _ = y ⟨i :: is, _⟩ := congr(y $(Subtype.ext rfl))

set_option backward.isDefEq.respectTransparency false in
theorem slice_unitVec_mul [Semiring α] {i : ℕ} {j : ℕ} (hid : i < d) (x : Holor α ds) :
    slice (unitVec d j ⊗ x) i hid = if i = j then x else 0 :=
  funext fun t : HolorIndex ds =>
    if h : i = j then by simp [slice, mul, HolorIndex.take, unitVec, HolorIndex.drop, h]
    else by simp [slice, mul, HolorIndex.take, unitVec, HolorIndex.drop, h]; rfl

theorem slice_add [Add α] (i : ℕ) (hid : i < d) (x : Holor α (d :: ds)) (y : Holor α (d :: ds)) :
    slice x i hid + slice y i hid = slice (x + y) i hid :=
  funext fun t => by simp [slice, (· + ·), Add.add]

theorem slice_zero [Zero α] (i : ℕ) (hid : i < d) : slice (0 : Holor α (d :: ds)) i hid = 0 :=
  rfl

theorem slice_sum [AddCommMonoid α] {β : Type} (i : ℕ) (hid : i < d) (s : Finset β)
    (f : β → Holor α (d :: ds)) : (∑ x ∈ s, slice (f x) i hid) = slice (∑ x ∈ s, f x) i hid := by
  let := Classical.decEq β
  refine Finset.induction_on s ?_ ?_
  · simp [slice_zero]
  · intro _ _ h_not_in ih
    rw [Finset.sum_insert h_not_in, ih, slice_add, Finset.sum_insert h_not_in]

/-- The original holor can be recovered from its slices by multiplying with unit vectors and
summing up. -/
@[simp]
theorem sum_unitVec_mul_slice [Semiring α] (x : Holor α (d :: ds)) :
    (∑ i ∈ (Finset.range d).attach,
        unitVec d i ⊗ slice x i (Nat.succ_le_of_lt (Finset.mem_range.1 i.prop))) =
      x := by
  apply slice_eq _ _ _
  ext i hid
  rw [← slice_sum]
  simp only [slice_unitVec_mul hid]
  rw [Finset.sum_eq_single (Subtype.mk i <| Finset.mem_range.2 hid)]
  · simp
  · intro (b : { x // x ∈ Finset.range d }) (_ : b ∈ (Finset.range d).attach) (hbi : b ≠ ⟨i, _⟩)
    have hbi' : i ≠ b := by simpa only [Ne, Subtype.ext_iff, Subtype.coe_mk] using hbi.symm
    simp [hbi']
  · intro (hid' : Subtype.mk i _ ∉ Finset.attach (Finset.range d))
    exfalso
    exact absurd (Finset.mem_attach _ _) hid'

-- CP rank
/-- `CPRankMax1 x` means `x` has CP rank at most 1, that is,
  it is the tensor product of 1-dimensional holors. -/
inductive CPRankMax1 [Mul α] : ∀ {ds}, Holor α ds → Prop
  | nil (x : Holor α []) : CPRankMax1 x
  | cons {d : ℕ} {ds : List ℕ} (x : Holor α [d]) (y : Holor α ds) :
    CPRankMax1 y → CPRankMax1 (x ⊗ y)

/-- `CPRankMax N x` means `x` has CP rank at most `N`, that is,
  it can be written as the sum of N holors of rank at most 1. -/
inductive CPRankMax [Mul α] [AddMonoid α] : ℕ → ∀ {ds}, Holor α ds → Prop
  | zero {ds : List ℕ} : CPRankMax 0 (0 : Holor α ds)
  | succ (n : ℕ) {ds : List ℕ} (x : Holor α ds) (y : Holor α ds) :
    CPRankMax1 x → CPRankMax n y → CPRankMax (n + 1) (x + y)

theorem cprankMax_nil [Mul α] [AddMonoid α] (x : Holor α nil) : CPRankMax 1 x := by
  have h := CPRankMax.succ 0 x 0 (CPRankMax1.nil x) CPRankMax.zero
  rwa [add_zero x, zero_add] at h

theorem cprankMax_1 [Mul α] [AddMonoid α] {x : Holor α ds} (h : CPRankMax1 x) :
    CPRankMax 1 x := by
  have h' := CPRankMax.succ 0 x 0 h CPRankMax.zero
  rwa [zero_add, add_zero] at h'

theorem cprankMax_add [Mul α] [AddMonoid α] :
    ∀ {m : ℕ} {n : ℕ} {x : Holor α ds} {y : Holor α ds},
      CPRankMax m x → CPRankMax n y → CPRankMax (m + n) (x + y)
  | 0, n, x, y, hx, hy => by
    match hx with
    | CPRankMax.zero => simp [hy]
  | m + 1, n, _, y, CPRankMax.succ _ x₁ x₂ hx₁ hx₂, hy => by
    suffices CPRankMax (m + n + 1) (x₁ + (x₂ + y)) by
      simpa only [add_comm, add_assoc, add_left_comm] using this
    apply CPRankMax.succ
    · assumption
    · exact cprankMax_add hx₂ hy

theorem cprankMax_mul [NonUnitalNonAssocSemiring α] :
    ∀ (n : ℕ) (x : Holor α [d]) (y : Holor α ds), CPRankMax n y → CPRankMax n (x ⊗ y)
  | 0, x, _, CPRankMax.zero => by simp [mul_zero x, CPRankMax.zero]
  | n + 1, x, _, CPRankMax.succ _ y₁ y₂ hy₁ hy₂ => by
    rw [mul_left_distrib]
    rw [Nat.add_comm]
    apply cprankMax_add
    · exact cprankMax_1 (CPRankMax1.cons _ _ hy₁)
    · exact cprankMax_mul _ x y₂ hy₂

theorem cprankMax_sum [NonUnitalNonAssocSemiring α] {β} {n : ℕ} (s : Finset β)
    (f : β → Holor α ds) : (∀ x ∈ s, CPRankMax n (f x)) → CPRankMax (s.card * n) (∑ x ∈ s, f x) :=
  letI := Classical.decEq β
  Finset.induction_on s (by simp [CPRankMax.zero])
    (by
      intro x s (h_x_notin_s : x ∉ s) ih h_cprank
      simp only [Finset.sum_insert h_x_notin_s, Finset.card_insert_of_notMem h_x_notin_s]
      rw [Nat.right_distrib]
      simp only [Nat.one_mul, Nat.add_comm]
      have ih' : CPRankMax (Finset.card s * n) (∑ x ∈ s, f x) := by grind
      exact cprankMax_add (h_cprank x (Finset.mem_insert_self x s)) ih')

theorem cprankMax_upper_bound [Semiring α] : ∀ {ds}, ∀ x : Holor α ds, CPRankMax ds.prod x
  | [], x => cprankMax_nil x
  | d :: ds, x => by
    have h_summands :
      ∀ i : { x // x ∈ Finset.range d },
        CPRankMax ds.prod (unitVec d i.val ⊗ slice x i.val (mem_range.1 i.property)) :=
      fun i => cprankMax_mul _ _ _ (cprankMax_upper_bound (slice x i.val (mem_range.1 i.property)))
    have h_dds_prod : (List.cons d ds).prod = Finset.card (Finset.range d) * prod ds := by
      simp [Finset.card_range]
    have :
      CPRankMax (Finset.card (Finset.attach (Finset.range d)) * prod ds)
        (∑ i ∈ Finset.attach (Finset.range d),
          unitVec d i.val ⊗ slice x i.val (mem_range.1 i.property)) :=
      cprankMax_sum (Finset.range d).attach _ fun i _ => h_summands i
    have h_cprankMax_sum :
      CPRankMax (Finset.card (Finset.range d) * prod ds)
        (∑ i ∈ Finset.attach (Finset.range d),
          unitVec d i.val ⊗ slice x i.val (mem_range.1 i.property)) := by
      rwa [Finset.card_attach] at this
    rw [← sum_unitVec_mul_slice x]
    rw [h_dds_prod]
    exact h_cprankMax_sum

/-- The CP rank of a holor `x`: the smallest N such that
  `x` can be written as the sum of N holors of rank at most 1. -/
noncomputable def cprank [Ring α] (x : Holor α ds) : Nat :=
  @Nat.find (fun n => CPRankMax n x) (Classical.decPred _) ⟨ds.prod, cprankMax_upper_bound x⟩

theorem cprank_upper_bound [Ring α] : ∀ {ds}, ∀ x : Holor α ds, cprank x ≤ ds.prod :=
  fun {ds} x =>
  letI := Classical.decPred fun n : ℕ => CPRankMax n x
  Nat.find_min' ⟨ds.prod, show (fun n => CPRankMax n x) ds.prod from cprankMax_upper_bound x⟩
    (cprankMax_upper_bound x)

end Holor

namespace Holor

section ModeMaps

variable {α : Type}

/-- The zero holor has CP rank at most `1`. -/
theorem CPRankMax1.zero [NonUnitalNonAssocSemiring α] : ∀ {ds : List ℕ},
    CPRankMax1 (0 : Holor α ds)
  | [] => CPRankMax1.nil 0
  | d :: ds => by
    have h := CPRankMax1.cons (0 : Holor α [d]) (0 : Holor α ds) CPRankMax1.zero
    have hz : Holor.mul (0 : Holor α [d]) (0 : Holor α ds) = 0 := by
      funext t
      change (0 : α) * (0 : α) = 0
      simp
    rwa [hz] at h

/-- If `x` has CP rank at most `m` and `m ≤ n`, then `x` has CP rank at most `n`. -/
theorem CPRankMax.mono [NonUnitalNonAssocSemiring α] {m n : ℕ} {ds : List ℕ} {x : Holor α ds}
    (hmn : m ≤ n) (hx : CPRankMax m x) : CPRankMax n x := by
  induction hx generalizing n with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    rw [Nat.zero_add]
    induction k with
    | zero => exact CPRankMax.zero
    | succ k ih => simpa using CPRankMax.succ k 0 0 CPRankMax1.zero ih
  | @succ m ds a b ha hb ih =>
    cases n with
    | zero => omega
    | succ n => exact CPRankMax.succ n a b ha (ih (by omega))

/-- Apply a matrix `A : Fin d' → Fin d → α` to the leading mode of a `Holor α (d :: ds)`. -/
def mapHead [CommSemiring α] {d d' : ℕ} {ds : List ℕ} (A : Fin d' → Fin d → α)
    (z : Holor α (d :: ds)) : Holor α (d' :: ds) :=
  fun ⟨idx, hidx⟩ =>
    match idx, hidx with
    | j :: t, hjt =>
      ∑ i : Fin d, A ⟨j, (List.forall₂_cons.mp hjt).1⟩ i *
        z ⟨i.val :: t, List.Forall₂.cons i.isLt (List.forall₂_cons.mp hjt).2⟩

private theorem mapHead_mul [CommSemiring α] {d d' : ℕ} {ds : List ℕ} (A : Fin d' → Fin d → α)
    (x : Holor α [d]) (y : Holor α ds) :
    mapHead A (Holor.mul x y) = Holor.mul (mapHead A x) y := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨j, t⟩
  · cases hidx
  · dsimp only [mapHead, Holor.mul, HolorIndex.take, HolorIndex.drop]
    simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.mul_assoc]

private theorem mapHead_zero [CommSemiring α] {d d' : ℕ} {ds : List ℕ} (A : Fin d' → Fin d → α) :
    mapHead A (0 : Holor α (d :: ds)) = 0 := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨j, t⟩
  · cases hidx
  · dsimp only [mapHead]
    change ∑ i : Fin d, A _ i * (0 : α) = (0 : α)
    simp

private theorem mapHead_add [CommSemiring α] {d d' : ℕ} {ds : List ℕ} (A : Fin d' → Fin d → α)
    (x y : Holor α (d :: ds)) :
    mapHead A (x + y) = mapHead A x + mapHead A y := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨j, t⟩
  · cases hidx
  · dsimp only [mapHead]
    change ∑ i : Fin d, A _ i * (x _ + y _) =
      (∑ i : Fin d, A _ i * x _) + ∑ i : Fin d, A _ i * y _
    simp [mul_add, Finset.sum_add_distrib]

private theorem mapHead_smul [CommSemiring α] {d d' : ℕ} {ds : List ℕ} (A : Fin d' → Fin d → α)
    (c : α) (z : Holor α (d :: ds)) :
    mapHead A (c • z) = c • mapHead A z := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨j, t⟩
  · cases hidx
  · dsimp only [mapHead]
    change ∑ i : Fin d, A _ i * (c * z _) = c * ∑ i : Fin d, A _ i * z _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _

private theorem CPRankMax1.mapHead [CommSemiring α] {d d' : ℕ} {ds : List ℕ}
    (A : Fin d' → Fin d → α) {z : Holor α (d :: ds)} (hz : CPRankMax1 z) :
    CPRankMax1 (Holor.mapHead A z) := by
  cases hz with
  | cons x y hy =>
    rw [mapHead_mul]
    exact CPRankMax1.cons (Holor.mapHead A x) y hy

/-- Apply a matrix `A : Fin d' → Fin d → α` to mode `ds₁.length` of `Holor α (ds₁ ++ d :: ds₂)`. -/
def mapAt [CommSemiring α] : (ds₁ : List ℕ) → {d d' : ℕ} → {ds₂ : List ℕ} →
    (Fin d' → Fin d → α) → Holor α (ds₁ ++ d :: ds₂) → Holor α (ds₁ ++ d' :: ds₂)
  | [], _, _, _, A, z => mapHead A z
  | _ :: ks, _, _, _, A, z => fun ⟨idx, hidx⟩ =>
    match idx, hidx with
    | i :: t, hit =>
      mapAt ks A (fun ⟨s, hs⟩ => z ⟨i :: s, List.Forall₂.cons (List.forall₂_cons.mp hit).1 hs⟩)
        ⟨t, (List.forall₂_cons.mp hit).2⟩

private theorem mapAt_zero [CommSemiring α] : (ds₁ : List ℕ) → {d d' : ℕ} → {ds₂ : List ℕ} →
    (A : Fin d' → Fin d → α) → mapAt ds₁ A (0 : Holor α (ds₁ ++ d :: ds₂)) = 0
  | [], _, _, _, A => mapHead_zero A
  | _ :: ks, _, _, _, A => by
    funext ⟨idx, hidx⟩
    rcases idx with _ | ⟨i, t⟩
    · cases hidx
    · exact congrFun (mapAt_zero ks A) ⟨t, (List.forall₂_cons.mp hidx).2⟩

private theorem mapAt_add [CommSemiring α] : (ds₁ : List ℕ) → {d d' : ℕ} → {ds₂ : List ℕ} →
    (A : Fin d' → Fin d → α) → (x y : Holor α (ds₁ ++ d :: ds₂)) →
    mapAt ds₁ A (x + y) = mapAt ds₁ A x + mapAt ds₁ A y
  | [], _, _, _, A, x, y => mapHead_add A x y
  | _ :: ks, _, _, _, A, x, y => by
    funext ⟨idx, hidx⟩
    rcases idx with _ | ⟨i, t⟩
    · cases hidx
    · exact congrFun (mapAt_add ks A _ _) ⟨t, (List.forall₂_cons.mp hidx).2⟩

private theorem mapAt_smul [CommSemiring α] : (ds₁ : List ℕ) → {d d' : ℕ} → {ds₂ : List ℕ} →
    (A : Fin d' → Fin d → α) → (c : α) → (z : Holor α (ds₁ ++ d :: ds₂)) →
    mapAt ds₁ A (c • z) = c • mapAt ds₁ A z
  | [], _, _, _, A, c, z => mapHead_smul A c z
  | _ :: ks, _, _, _, A, c, z => by
    funext ⟨idx, hidx⟩
    rcases idx with _ | ⟨i, t⟩
    · cases hidx
    · exact congrFun (mapAt_smul ks A c _) ⟨t, (List.forall₂_cons.mp hidx).2⟩

private theorem mapAt_cons_mul [CommSemiring α] (k : ℕ) (ks : List ℕ) {d d' : ℕ} {ds₂ : List ℕ}
    (A : Fin d' → Fin d → α) (x : Holor α [k]) (y : Holor α (ks ++ d :: ds₂)) :
    mapAt (k :: ks) A (@Holor.mul α [k] (ks ++ d :: ds₂) _ x y) =
      @Holor.mul α [k] (ks ++ d' :: ds₂) _ x (mapAt ks A y) := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨i, t⟩
  · cases hidx
  · dsimp only [mapAt, Holor.mul, HolorIndex.take, HolorIndex.drop]
    simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    exact congrFun
      (mapAt_smul ks A
        (x ⟨[i], List.Forall₂.cons (List.forall₂_cons.mp hidx).1 List.Forall₂.nil⟩) y)
      ⟨t, (List.forall₂_cons.mp hidx).2⟩

/-- `CPRankMax1` is preserved under applying a linear map at mode `ds₁.length`. -/
theorem CPRankMax1.mapAt [CommSemiring α] : (ds₁ : List ℕ) → {d d' : ℕ} → {ds₂ : List ℕ} →
    (A : Fin d' → Fin d → α) → {z : Holor α (ds₁ ++ d :: ds₂)} →
    CPRankMax1 z → CPRankMax1 (Holor.mapAt ds₁ A z)
  | [], _, _, _, A, _, hz => CPRankMax1.mapHead A hz
  | k :: ks, _, _, _, A, _, hz => by
    cases hz with
    | cons x y hy =>
      rw [mapAt_cons_mul]
      exact CPRankMax1.cons x (Holor.mapAt ks A y) (CPRankMax1.mapAt ks A hy)

/-- `CPRankMax` is preserved under applying a linear map at mode `ds₁.length`. -/
theorem CPRankMax.mapAt [CommSemiring α] (ds₁ : List ℕ) {d d' : ℕ} {ds₂ : List ℕ}
    (A : Fin d' → Fin d → α) {n : ℕ} {z : Holor α (ds₁ ++ d :: ds₂)} (hz : CPRankMax n z) :
    CPRankMax n (Holor.mapAt ds₁ A z) := by
  suffices ∀ {m : ℕ} {ds' : List ℕ} {z' : Holor α ds'}, CPRankMax m z' →
      ∀ (hds : ds' = ds₁ ++ d :: ds₂), CPRankMax m (Holor.mapAt ds₁ A (hds ▸ z')) from this hz rfl
  intro m ds' z' hz'
  induction hz' with
  | zero => intro hds; subst hds; rw [mapAt_zero]; exact CPRankMax.zero
  | succ n x y hx hy ih =>
    intro hds; subst hds; rw [mapAt_add]
    exact CPRankMax.succ _ _ _ (CPRankMax1.mapAt ds₁ A hx) (ih rfl)

/-- Applying a linear map at mode `ds₁.length` cannot increase `cprank`. -/
theorem cprank_mapAt_le [CommRing α] (ds₁ : List ℕ) {d d' : ℕ} {ds₂ : List ℕ}
    (A : Fin d' → Fin d → α) (z : Holor α (ds₁ ++ d :: ds₂)) :
    (Holor.mapAt ds₁ A z).cprank ≤ z.cprank := by
  classical
  unfold Holor.cprank
  exact Nat.find_min' _
    (CPRankMax.mapAt ds₁ A (Nat.find_spec (p := fun n => CPRankMax n z)
      ⟨(ds₁ ++ d :: ds₂).prod, Holor.cprankMax_upper_bound z⟩))

/-- Inclusion matrix `Fin d' → Fin d → α` for `d ≤ d'`. -/
def embedMat [CommRing α] {d d' : ℕ} : Fin d' → Fin d → α :=
  fun j i => if j.val = i.val then 1 else 0

/-- Projection matrix `Fin d → Fin d' → α` for `d ≤ d'`. -/
def projMat [CommRing α] {d d' : ℕ} : Fin d → Fin d' → α :=
  fun i j => if i.val = j.val then 1 else 0

private theorem mapHead_proj_embed [CommRing α] {d d' : ℕ} {ds : List ℕ} (h : d ≤ d')
    (z : Holor α (d :: ds)) :
    Holor.mapHead (projMat (α := α) (d := d) (d' := d'))
      (Holor.mapHead (embedMat (α := α) (d := d) (d' := d')) z) = z := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨i, t⟩
  · cases hidx
  · have hi : i < d := (List.forall₂_cons.mp hidx).1
    have ht := (List.forall₂_cons.mp hidx).2
    dsimp only [Holor.mapHead, projMat, embedMat]
    have hsum : ∀ j : Fin d',
        (if i = j.val then (1 : α) else 0) *
          (∑ k : Fin d, (if j.val = k.val then (1 : α) else 0) *
            z ⟨k.val :: t, List.Forall₂.cons k.isLt ht⟩) =
        if j.val = i then z ⟨i :: t, hidx⟩ else 0 := by
      intro j
      by_cases hji : j.val = i
      · rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp [hji]
        · intro k _ hk
          have hki : j.val ≠ k.val := fun heq => hk (Fin.ext (heq.symm.trans hji))
          simp [hki]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hij : i ≠ j.val := fun heq => hji heq.symm
        simp [hij, hji]
    simp_rw [hsum]
    rw [Finset.sum_eq_single ⟨i, Nat.lt_of_lt_of_le hi h⟩]
    · simp
    · intro j _ hj
      have hji : j.val ≠ i := fun heq => hj (Fin.ext heq)
      simp [hji]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem mapAt_proj_embed [CommRing α] : (ds₁ : List ℕ) → {d d' : ℕ} → {ds₂ : List ℕ} →
    (h : d ≤ d') → (z : Holor α (ds₁ ++ d :: ds₂)) →
    Holor.mapAt ds₁ (projMat (α := α) (d := d) (d' := d'))
      (Holor.mapAt ds₁ (embedMat (α := α) (d := d) (d' := d')) z) = z
  | [], _, _, _, h, z => mapHead_proj_embed h z
  | _ :: ks, _, _, _, h, z => by
    funext ⟨idx, hidx⟩
    rcases idx with _ | ⟨i, t⟩
    · cases hidx
    · dsimp only [Holor.mapAt]
      exact congrFun (mapAt_proj_embed ks h
        (fun ⟨s, hs⟩ => z ⟨i :: s, List.Forall₂.cons (List.forall₂_cons.mp hidx).1 hs⟩))
        ⟨t, (List.forall₂_cons.mp hidx).2⟩

/-- Zero-padding a single mode from `d` to `d'` (`d ≤ d'`) preserves `cprank`. -/
theorem cprank_embedAt [CommRing α] (ds₁ : List ℕ) {d d' : ℕ} {ds₂ : List ℕ} (h : d ≤ d')
    (z : Holor α (ds₁ ++ d :: ds₂)) :
    (Holor.mapAt ds₁ (embedMat (α := α) (d := d) (d' := d')) z :
      Holor α (ds₁ ++ d' :: ds₂)).cprank = z.cprank := by
  apply le_antisymm
  · exact cprank_mapAt_le ds₁ _ z
  · conv_lhs => rw [← mapAt_proj_embed ds₁ h z]
    exact cprank_mapAt_le ds₁ _ _

/-- Swap the first two modes of `Holor α (m₁ :: m₂ :: ds)`. -/
def swapFirstTwo {m₁ m₂ : ℕ} {ds : List ℕ} (z : Holor α (m₁ :: m₂ :: ds)) :
    Holor α (m₂ :: m₁ :: ds) :=
  fun ⟨idx, hidx⟩ =>
    match idx, hidx with
    | j :: i :: t, hjit =>
      let hj := (List.forall₂_cons.mp hjit).1
      let hit := (List.forall₂_cons.mp hjit).2
      let hi := (List.forall₂_cons.mp hit).1
      let ht := (List.forall₂_cons.mp hit).2
      z ⟨i :: j :: t, List.Forall₂.cons hi (List.Forall₂.cons hj ht)⟩

private theorem swapFirstTwo_zero [CommSemiring α] {m₁ m₂ : ℕ} {ds : List ℕ} :
    swapFirstTwo (0 : Holor α (m₁ :: m₂ :: ds)) = 0 := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨j, _ | ⟨i, t⟩⟩
  · cases hidx
  · cases (List.forall₂_cons.mp hidx).2
  · rfl

private theorem swapFirstTwo_add [CommSemiring α] {m₁ m₂ : ℕ} {ds : List ℕ}
    (x y : Holor α (m₁ :: m₂ :: ds)) :
    swapFirstTwo (x + y) = swapFirstTwo x + swapFirstTwo y := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨j, _ | ⟨i, t⟩⟩
  · cases hidx
  · cases (List.forall₂_cons.mp hidx).2
  · rfl

private theorem swapFirstTwo_mul [CommSemiring α] {m₁ m₂ : ℕ} {ds : List ℕ}
    (x₁ : Holor α [m₁]) (x₂ : Holor α [m₂]) (y₂ : Holor α ds) :
    swapFirstTwo (@Holor.mul α [m₁] (m₂ :: ds) _ x₁ (@Holor.mul α [m₂] ds _ x₂ y₂)) =
      @Holor.mul α [m₂] (m₁ :: ds) _ x₂ (@Holor.mul α [m₁] ds _ x₁ y₂) := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨j, _ | ⟨i, t⟩⟩
  · cases hidx
  · cases (List.forall₂_cons.mp hidx).2
  · dsimp only [swapFirstTwo, Holor.mul, HolorIndex.take, HolorIndex.drop]
    simp only [List.length_singleton, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    exact mul_left_comm _ _ _

/-- `CPRankMax1` is preserved under swapping the first two modes. -/
theorem CPRankMax1.swapFirstTwo [CommSemiring α] {m₁ m₂ : ℕ} {ds : List ℕ}
    {z : Holor α (m₁ :: m₂ :: ds)} (hz : CPRankMax1 z) :
    CPRankMax1 (Holor.swapFirstTwo z) := by
  cases hz with
  | cons x₁ y₁ hy₁ =>
    cases hy₁ with
    | cons x₂ y₂ hy₂ =>
      rw [swapFirstTwo_mul]
      exact CPRankMax1.cons x₂ (@Holor.mul α [m₁] _ _ x₁ y₂) (CPRankMax1.cons x₁ y₂ hy₂)

/-- `CPRankMax` is preserved under swapping the first two modes. -/
theorem CPRankMax.swapFirstTwo [CommSemiring α] {m₁ m₂ : ℕ} {ds : List ℕ} {n : ℕ}
    {z : Holor α (m₁ :: m₂ :: ds)} (hz : CPRankMax n z) :
    CPRankMax n (Holor.swapFirstTwo z) := by
  suffices ∀ {m : ℕ} {ds' : List ℕ} {z' : Holor α ds'}, CPRankMax m z' →
      ∀ (hds : ds' = m₁ :: m₂ :: ds), CPRankMax m (Holor.swapFirstTwo (hds ▸ z')) from this hz rfl
  intro m ds' z' hz'
  induction hz' with
  | zero => intro hds; subst hds; rw [swapFirstTwo_zero]; exact CPRankMax.zero
  | succ n x y hx hy ih =>
    intro hds; subst hds; rw [swapFirstTwo_add]
    exact CPRankMax.succ _ _ _ (CPRankMax1.swapFirstTwo hx) (ih rfl)

/-- Swapping the first two modes preserves `cprank`. -/
theorem cprank_swapFirstTwo [CommRing α] {m₁ m₂ : ℕ} {ds : List ℕ}
    (z : Holor α (m₁ :: m₂ :: ds)) :
    (Holor.swapFirstTwo z).cprank = z.cprank := by
  classical
  apply le_antisymm
  · unfold Holor.cprank
    exact Nat.find_min' _
      (CPRankMax.swapFirstTwo (Nat.find_spec (p := fun n => CPRankMax n z)
        ⟨(m₁ :: m₂ :: ds).prod, Holor.cprankMax_upper_bound z⟩))
  · have hinv : Holor.swapFirstTwo (Holor.swapFirstTwo z) = z := by
      funext ⟨idx, hidx⟩
      rcases idx with _ | ⟨i, _ | ⟨j, t⟩⟩
      · cases hidx
      · cases (List.forall₂_cons.mp hidx).2
      · rfl
    conv_lhs => rw [← hinv]
    unfold Holor.cprank
    exact Nat.find_min' _
      (CPRankMax.swapFirstTwo (Nat.find_spec (p := fun n => CPRankMax n (Holor.swapFirstTwo z))
        ⟨(m₂ :: m₁ :: ds).prod, Holor.cprankMax_upper_bound (Holor.swapFirstTwo z)⟩))

/-- Drop a leading dimension `1` from `Holor α (1 :: ds)`. -/
def dropOne {ds : List ℕ} (z : Holor α (1 :: ds)) : Holor α ds :=
  fun ⟨idx, hidx⟩ => z ⟨0 :: idx, List.Forall₂.cons Nat.zero_lt_one hidx⟩

/-- Prepend a leading dimension `1` to `Holor α ds`. -/
def prependOne {ds : List ℕ} (y : Holor α ds) : Holor α (1 :: ds) :=
  fun ⟨idx, hidx⟩ =>
    match idx, hidx with
    | _ :: t, h => y ⟨t, (List.forall₂_cons.mp h).2⟩

theorem dropOne_prependOne {ds : List ℕ} (y : Holor α ds) :
    dropOne (prependOne y) = y := rfl

theorem prependOne_dropOne {ds : List ℕ} (z : Holor α (1 :: ds)) :
    prependOne (dropOne z) = z := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨i, t⟩
  · cases hidx
  · have hi : i = 0 := Nat.lt_one_iff.mp (List.forall₂_cons.mp hidx).1
    subst hi; rfl

private theorem prependOne_zero [CommRing α] {ds : List ℕ} :
    prependOne (0 : Holor α ds) = 0 := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨i, t⟩
  · cases hidx
  · rfl

private theorem prependOne_add [CommRing α] {ds : List ℕ} (x y : Holor α ds) :
    prependOne (x + y) = prependOne x + prependOne y := by
  funext ⟨idx, hidx⟩
  rcases idx with _ | ⟨i, t⟩
  · cases hidx
  · rfl

private theorem CPRankMax1.smul [CommRing α] {ds : List ℕ} (c : α) {y : Holor α ds}
    (hy : CPRankMax1 y) : CPRankMax1 (c • y) := by
  cases hy with
  | nil y => exact CPRankMax1.nil (c • y)
  | cons x y hy =>
    have h : c • (@Holor.mul α [_] _ _ x y) = @Holor.mul α [_] _ _ (c • x) y := by
      funext ⟨idx, hidx⟩
      rcases idx with _ | ⟨i, t⟩
      · cases hidx
      · exact (_root_.mul_assoc c _ _).symm
    rw [h]
    exact CPRankMax1.cons (c • x) y hy

private theorem CPRankMax1.dropOne [CommRing α] {ds : List ℕ} {z : Holor α (1 :: ds)}
    (hz : CPRankMax1 z) : CPRankMax1 (Holor.dropOne z) := by
  cases hz with
  | cons x y hy =>
    have h : Holor.dropOne (@Holor.mul α [1] _ _ x y) =
        x ⟨[0], List.Forall₂.cons Nat.zero_lt_one List.Forall₂.nil⟩ • y := by
      funext ⟨idx, hidx⟩; rfl
    rw [h]
    exact CPRankMax1.smul _ hy

private theorem CPRankMax1.prependOne [CommRing α] {ds : List ℕ} {y : Holor α ds}
    (hy : CPRankMax1 y) : CPRankMax1 (Holor.prependOne y) := by
  have h : Holor.prependOne y = @Holor.mul α [1] ds _ (fun _ => 1) y := by
    funext ⟨idx, hidx⟩
    rcases idx with _ | ⟨i, t⟩
    · cases hidx
    · dsimp only [Holor.prependOne, Holor.mul, HolorIndex.take, HolorIndex.drop]
      simp only [List.length_singleton, List.drop_succ_cons, List.drop_zero, one_mul]
  rw [h]
  exact CPRankMax1.cons _ y hy

private theorem CPRankMax.dropOne [CommRing α] {ds : List ℕ} {n : ℕ} {z : Holor α (1 :: ds)}
    (hz : CPRankMax n z) : CPRankMax n (Holor.dropOne z) := by
  suffices ∀ {m : ℕ} {ds' : List ℕ} {z' : Holor α ds'}, CPRankMax m z' →
      ∀ (hds : ds' = 1 :: ds), CPRankMax m (Holor.dropOne (hds ▸ z')) from this hz rfl
  intro m ds' z' hz'
  induction hz' with
  | zero => intro hds; subst hds; exact CPRankMax.zero
  | succ n x y hx hy ih =>
    intro hds; subst hds
    exact CPRankMax.succ _ _ _ (CPRankMax1.dropOne hx) (ih rfl)

private theorem CPRankMax.prependOne [CommRing α] {ds : List ℕ} {n : ℕ} {y : Holor α ds}
    (hy : CPRankMax n y) : CPRankMax n (Holor.prependOne y) := by
  induction hy with
  | zero => rw [prependOne_zero]; exact CPRankMax.zero
  | succ n x y hx hy ih =>
    rw [prependOne_add]
    exact CPRankMax.succ _ _ _ (CPRankMax1.prependOne hx) ih

/-- Dropping a leading dimension `1` preserves `cprank`. -/
theorem cprank_dropOne [CommRing α] {ds : List ℕ} (z : Holor α (1 :: ds)) :
    (Holor.dropOne z).cprank = z.cprank := by
  classical
  apply le_antisymm
  · unfold Holor.cprank
    exact Nat.find_min' _
      (CPRankMax.dropOne (Nat.find_spec (p := fun n => CPRankMax n z)
        ⟨(1 :: ds).prod, Holor.cprankMax_upper_bound z⟩))
  · conv_lhs => rw [← prependOne_dropOne z]
    unfold Holor.cprank
    exact Nat.find_min' _
      (CPRankMax.prependOne (Nat.find_spec (p := fun n => CPRankMax n (Holor.dropOne z))
        ⟨ds.prod, Holor.cprankMax_upper_bound (Holor.dropOne z)⟩))

end ModeMaps

end Holor
