import Mathlib -- 4.17.0

theorem ZMod.val_sub' ( a b : ZMod n ) [ NeZero n ] : ((a - b).val:ℤ) = (a.val - b.val : ℤ) % n := by {
  haveI : n ≠ 0 := by exact Ne.symm (NeZero.ne' n)
  match n with | n + 1 => {
  simp only [ZMod] at a b
  simp only [val, Nat.cast_add, Nat.cast_one]
  rw [Fin.sub_def]
  simp only [Int.ofNat_emod, Nat.cast_add, Fin.is_le', Nat.cast_sub, Nat.cast_one]
  rw [@Int.emod_eq_emod_iff_emod_sub_eq_zero]
  ring_nf; simp only [EuclideanDomain.mod_self]
}}

namespace DihedralGroup
def act : DihedralGroup i -> List α -> List α
| r n => λ l => l.rotate n.val
| sr n => λ l => (l.rotate n.val).reverse
@[simp] theorem act_r : act (α := α) (DihedralGroup.r (n := n) i) = λ l => l.rotate i.val := rfl
@[simp] theorem act_sr : act (α := α) (DihedralGroup.sr (n := n) i) = λ l => (l.rotate i.val).reverse := rfl

@[simp] theorem act_nil ( a : DihedralGroup n ) : a.act [] = ([] : List α) := by {
  revert a; rintro (a | a)
  all_goals simp only [act, List.rotate_nil, List.reverse_nil]
}
@[simp] theorem act_singleton ( a : DihedralGroup n ) : a.act [e] = [e] := by {
  revert a; rintro (a | a)
  all_goals simp only [act, List.rotate_singleton, List.reverse_cons, List.reverse_nil,
    List.nil_append]
}
theorem act_mul { a b : DihedralGroup n } { l : List α } (hn : n = l.length) : (a * b).act l = a.act (b.act l) := by {
  by_cases hn₀ : n = 0
  · rw [hn₀] at hn; symm at hn; rw [@List.length_eq_zero] at hn
    subst l; simp only [act_nil]
  haveI : NeZero n := { out := hn₀ }
  revert a b
  rintro (a | a) (b | b)
  all_goals simp only [act, sr_mul_r, r_mul_r, r_mul_sr, sr_mul_sr, List.reverse_inj]
  · rw [@List.rotate_rotate]
    rw [@ZMod.val_add, add_comm]
    generalize b.val + a.val = t
    rw [@List.rotate_eq_iff]
    simp only [List.length_rotate, ← hn, dvd_refl, Nat.mod_mod_of_dvd]
    rw [@List.rotate_rotate]
    have ht : n ∣ t + (n - t % n) := by {
      refine Nat.dvd_of_mod_eq_zero ?_
      zify [show n > t % n by refine Nat.mod_lt t <| Nat.zero_lt_of_ne_zero hn₀]
      rw [Int.add_emod, Int.sub_emod]
      simp only [EuclideanDomain.mod_self, dvd_refl, Int.emod_emod_of_dvd, zero_sub,
        Int.add_emod_emod, add_neg_cancel, EuclideanDomain.zero_mod]
    }
    obtain ⟨r, hr⟩ := ht
    rw [hr, hn, List.rotate_length_mul]
  · rw [@List.reverse_rotate, @List.reverse_rotate, List.rotate_rotate]
    rw [@List.rotate_eq_iff]
    simp only [List.length_rotate, List.length_reverse]
    rw [List.rotate_rotate]
    simp only [← hn]
    obtain ⟨r, hr⟩ : n ∣ n - b.val % n + a.val + (n - (n - (b - a).val % n) % n) := by {
      refine Nat.dvd_of_mod_eq_zero ?_
      zify [show n > b.val % n by refine Nat.mod_lt b.val <| Nat.zero_lt_of_ne_zero hn₀,
      show n > (n - (b - a).val % n) % n by refine Nat.mod_lt (n - (b - a).val % n) <| Nat.zero_lt_of_ne_zero hn₀,
      show n > (b - a).val % n by refine Nat.mod_lt (b - a).val <| Nat.zero_lt_of_ne_zero hn₀]
      refine Int.emod_eq_zero_of_dvd ?_; refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
      simp only [ZMod.natCast_val, Int.sub_emod_emod, Int.cast_add, Int.cast_sub, Int.cast_natCast,
        CharP.cast_eq_zero, ZMod.intCast_mod, ZMod.intCast_cast, ZMod.cast_id', id_eq, zero_sub,
        ZMod.cast_sub', neg_sub, add_add_sub_cancel, neg_add_cancel]
    }
    rw [hr, hn, ← List.length_reverse, List.rotate_length_mul]
  · rw [@List.rotate_rotate]
    rw [@List.rotate_eq_iff]
    simp only [List.length_rotate]
    rw [@List.rotate_rotate, ← hn]
    obtain ⟨r, hr⟩ : n ∣ b.val + a.val + (n - (a + b).val % n) := by {
      zify [show n > (a + b).val % n by refine Nat.mod_lt (a + b).val <| Nat.zero_lt_of_ne_zero hn₀]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
      simp only [ZMod.natCast_val, Int.cast_add, ZMod.intCast_cast, ZMod.cast_id', id_eq,
        Int.cast_sub, Int.cast_natCast, CharP.cast_eq_zero, ZMod.intCast_mod, ZMod.cast_add',
        zero_sub, neg_add_rev]
      ring
    }
    rw [hr, hn, List.rotate_length_mul]
  · refine Eq.symm (List.reverse_eq_iff.mpr ?_)
    rw [@List.reverse_rotate, @List.rotate_rotate]
    rw [@List.rotate_reverse]; simp only [List.reverse_inj]
    rw [@List.rotate_eq_iff]
    simp only [List.length_rotate, ← hn]
    rw [@List.rotate_rotate]
    obtain ⟨r, hr⟩ : n ∣ (b - a).val + (n - (n - (n - b.val % n + a.val) % n) % n) := by {
      zify [show n > (n - (n - b.val % n + a.val) % n) % n by refine Nat.mod_lt (n - (n - b.val % n + a.val) % n) <| Nat.zero_lt_of_ne_zero hn₀,
      show n > (n - b.val % n + a.val) % n by refine Nat.mod_lt (n - b.val % n + a.val) <| Nat.zero_lt_of_ne_zero hn₀,
      show n > b.val % n by refine Nat.mod_lt b.val <| Nat.zero_lt_of_ne_zero hn₀]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
      simp only [ZMod.natCast_val, Int.sub_emod_emod, Int.cast_add, ZMod.intCast_cast,
        ZMod.cast_sub', ZMod.cast_id', id_eq, Int.cast_sub, Int.cast_natCast, CharP.cast_eq_zero,
        ZMod.intCast_mod, zero_sub, neg_add_rev, neg_neg, sub_add_add_cancel, add_neg_cancel]
    }
    rw [hr, hn, List.rotate_length_mul]
}
@[simp] theorem act_one : (1 : DihedralGroup n).act = @id (List α) := by {
  ext l : 1
  simp only [act, id_eq, one_def]
  simp only [ZMod.val_zero, List.rotate_zero]
}
@[simp] theorem act_length ( a : DihedralGroup n ) : (a.act l).length = l.length := by {
  revert a; rintro (a | a)
  all_goals simp only [act, List.length_reverse, List.length_rotate]
}
@[simp] theorem heq_act ( a : DihedralGroup n ) ( h : m = n ) : (h ▸ a).act (α := α) = a.act := by subst h; simp only
@[simp] theorem heq_act' ( a : DihedralGroup n ) ( h : n = m ) : (h ▸ a).act (α := α) = a.act := by subst h; simp only

@[simp] theorem act_r_one (hn : n ≠ 1) : (r 1 : DihedralGroup n).act (α := α) = λ l => l.rotate 1 := by {
  simp only [act]
  ext l : 1; congr 1
  match n with
  | 0 => simp only [ZMod.val_one']
  | n + 2 => simp only [ZMod.val, Fin.val_one]
}
theorem map_act {β : Type*} (f : α → β) (l : List α) (σ : DihedralGroup n) :
  List.map f (σ.act l) = σ.act (List.map f l) := by
  rcases σ with (σ | σ)
  · simp only [act_r]; rw [@List.map_rotate]
  · simp only [act_sr, List.map_reverse, List.reverse_inj]
    rw [@List.map_rotate]

end DihedralGroup

namespace List
def IsNecklace ( l₁ l₂ : List α ) := ∃ (σ : DihedralGroup l₁.length), σ.act l₁ = l₂
infixr:50 " ~rf " => List.IsNecklace

@[refl] theorem IsNecklace.refl (l : List α) : l ~rf l :=
  ⟨1, by simp only [DihedralGroup.act_one, id_eq]⟩
@[symm] theorem IsNecklace.symm (h : l₁ ~rf l₂) : l₂ ~rf l₁ := by
  obtain ⟨σ, hσ⟩ := h
  haveI : l₁.length = l₂.length := by {
    haveI := congrArg List.length hσ
    simp only [DihedralGroup.act_length] at this
    exact this
  }
  use (this ▸ σ⁻¹)
  nth_rw 3 [← hσ]
  simp only [DihedralGroup.heq_act']
  rw [← DihedralGroup.act_mul rfl, inv_mul_cancel]
  simp only [DihedralGroup.act_one, id_eq]
theorem isNecklace_comm : l ~rf l' ↔ l' ~rf l := ⟨IsNecklace.symm, IsNecklace.symm⟩
@[trans] theorem IsNecklace.trans : ∀ {l₁ l₂ l₃ : List α}, l₁ ~rf l₂ → l₂ ~rf l₃ → l₁ ~rf l₃
| l₁, l₂, l₃, ⟨σ, hσ⟩, ⟨τ, hτ⟩ => by {
  haveI h1 : l₁.length = l₂.length := by {
    haveI := congrArg List.length hσ
    simp only [DihedralGroup.act_length] at this
    exact this
  }
  haveI h2 : l₂.length = l₃.length := by {
    haveI := congrArg List.length hτ
    simp only [DihedralGroup.act_length] at this
    exact this
  }
  use (h1 ▸ τ) * σ
  rw [DihedralGroup.act_mul rfl]
  rw [hσ]; simp only [DihedralGroup.heq_act']
  exact hτ
}
theorem IsNecklace.eqv : Equivalence (@IsNecklace α) := ⟨.refl, .symm, .trans⟩
/-- The relation `List.IsNecklace l l'` forms a `Setoid` of necklaces. -/
def IsNecklace.setoid (α : Type*) : Setoid (List α) where
  r := IsNecklace
  iseqv := IsNecklace.eqv

theorem IsNecklace.perm (h : l₁ ~rf l₂) : l₁ ~ l₂ := by {
  obtain ⟨(a | a), hσ⟩ := h
  · simp only [← hσ, DihedralGroup.act]; exact Perm.symm (rotate_perm l₁ a.val)
  · simp only [← hσ, DihedralGroup.act]
    trans l₁.rotate a.val
    exact Perm.symm (rotate_perm l₁ a.val)
    exact Perm.symm (reverse_perm (l₁.rotate a.val))
}
theorem IsNecklace.nodup_iff (h : l₁ ~rf l₂) : Nodup l₁ ↔ Nodup l₂ := h.perm.nodup_iff
theorem IsNecklace.mem_iff {l₁ l₂ : List α} (h : l₁ ~rf l₂) {a : α} : a ∈ l₁ ↔ a ∈ l₂ := h.perm.mem_iff
theorem IsNecklace.length_eq (h : l₁ ~rf l₂) : l₁.length = l₂.length := by {
  obtain ⟨σ, hσ⟩ := h
  rw [← hσ]; simp only [DihedralGroup.act_length]
}
@[simp] theorem isNecklace_nil_iff : l ~rf [] ↔ l = [] :=
  ⟨λ h => length_eq_zero.eq ▸ length_nil ▸ h.length_eq, fun h => h ▸ by rfl⟩
@[simp] theorem isNecklace_nil_iff' : [] ~rf l ↔ [] = l := by
  rw [isNecklace_comm, isNecklace_nil_iff, eq_comm]
theorem IsNecklace.map {β : Type*} {l₁ l₂ : List α} (h : l₁ ~rf l₂) (f : α → β) :
map f l₁ ~rf map f l₂ := by
  obtain ⟨n, rfl⟩ := h
  rw [@DihedralGroup.map_act]
  use (show l₁.length = (l₁.map f).length from Eq.symm (length_map l₁ f)) ▸ n
  simp only [length_map, DihedralGroup.heq_act]

@[simp] theorem isNecklace_rotate : l ~rf l.rotate n := by {
  use .r n
  simp only [DihedralGroup.act_r, ZMod.val_natCast]
  exact rotate_mod l n
}
@[simp] theorem isNecklace_rotate_reverse : l ~rf (l.rotate n).reverse := by {
  use .sr n
  simp only [DihedralGroup.act_sr, ZMod.val_natCast, reverse_inj]
  exact rotate_mod l n
}
theorem isNecklace_iff : l₁ ~rf l₂ ↔ ∃ n ≤ l₁.length,
l₁.rotate n = l₂ ∨ l₁.rotate n = l₂.reverse := by {
  constructor
  · rintro ⟨(σ | σ), hσ⟩
    · simp only [DihedralGroup.act_r] at hσ
      by_cases hl : NeZero l₁.length
      haveI : σ.val ≤ l₁.length := ZMod.val_le σ
      tauto
      · rw [@not_neZero] at hl
        rw [@length_eq_zero] at hl; subst l₁
        simp only [length_nil, rotate_nil, nil_eq] at hσ; subst l₂
        simp only [length_nil, nonpos_iff_eq_zero, rotate_nil, reverse_nil, or_self, and_true,
          exists_eq]
    · simp only [DihedralGroup.act_sr] at hσ
      by_cases hl : NeZero l₁.length
      haveI : σ.val ≤ l₁.length := ZMod.val_le σ
      rw [@reverse_eq_iff] at hσ; use σ.val, this, Or.inr hσ
      · rw [@not_neZero] at hl
        rw [@length_eq_zero] at hl; subst l₁
        simp only [length_nil, rotate_nil, nil_eq] at hσ; subst l₂
        simp only [length_nil, nonpos_iff_eq_zero, rotate_nil, reverse_nil, or_self, and_true,
          exists_eq]
  · intro ⟨n, hn, hl⟩; rcases hl with hl | hl
    · subst l₂; simp only [isNecklace_rotate]
    · rw [← @reverse_eq_iff] at hl; subst l₂; simp only [isNecklace_rotate_reverse]
}
theorem isNecklace_iff' : l₁ ~rf l₂ ↔ ∃ n,
l₁.rotate n = l₂ ∨ l₁.rotate n = l₂.reverse := by {
  rw [@isNecklace_iff]
  apply Iff.intro
  · intro a
    obtain ⟨n, h⟩ := a
    obtain ⟨left, right⟩ := h
    cases right with
    | inl h =>
      subst h
      use n; simp only [true_or]
    | inr h_1 =>
      use n; simp only [h_1, or_true]
  · intro a
    obtain ⟨n, h⟩ := a
    cases h with
    | inl h_1 =>
      subst h_1
      by_cases hlen₀ : l₁.length = 0
      · rw [@length_eq_zero] at hlen₀
        subst l₁; simp only [length_nil, nonpos_iff_eq_zero, rotate_nil, reverse_nil, or_self,
          and_true, exists_eq]
      · use n % l₁.length
        constructor
        · refine Nat.le_of_lt ?_
          refine Nat.mod_lt n ?_
          exact Nat.zero_lt_of_ne_zero hlen₀
        · left
          exact rotate_mod l₁ n
    | inr h_2 =>
      simp only [← h_2]
      by_cases hlen₀ : l₁.length = 0
      · rw [@length_eq_zero] at hlen₀
        subst l₁; simp only [length_nil, nonpos_iff_eq_zero, rotate_nil, nil_eq, or_true,
          and_true, exists_eq]
      · use n % l₁.length
        constructor
        · refine Nat.le_of_lt ?_
          refine Nat.mod_lt n ?_
          exact Nat.zero_lt_of_ne_zero hlen₀
        · right
          exact rotate_mod l₁ n
}
end List
def Necklace ( α : Type* ) : Type _ := Quotient (@List.IsNecklace.setoid α)
namespace Necklace
open List
@[coe] def ofList : List α → Necklace α := Quot.mk _
instance : Coe (List α) (Necklace α) := ⟨ofList⟩
@[simp] theorem coe_eq_coe {l₁ l₂ : List α} : (l₁ : Necklace α) = (l₂ : Necklace α) ↔ l₁ ~rf l₂ := @Quotient.eq _ _ _ _
@[simp] theorem mk_eq_coe (l : List α) : Quot.mk _ l = (l : Necklace α) := rfl
@[simp] theorem mk''_eq_coe (l : List α) : Quotient.mk'' l = (l : Necklace α) := rfl

theorem coe_cons_eq_coe_append (l : List α) (a : α) :
  (↑(a :: l) : Necklace α) = (↑(l ++ [a]) : Necklace α) := Quot.sound <| by {
  match l with
  | [] => simp only [List.nil_append]; rfl
  | b :: l =>
    use .r 1
    simp only [List.length_cons, ne_eq, add_left_eq_self, AddLeftCancelMonoid.add_eq_zero,
      List.length_eq_zero, one_ne_zero, and_false, not_false_eq_true, DihedralGroup.act_r_one,
      List.rotate_cons_succ, List.cons_append, List.rotate_zero]
}

/-- The unique empty cycle. -/
def nil : Necklace α := ([] : List α)

@[simp] theorem coe_nil : ↑([] : List α) = @nil α := rfl

@[simp] theorem coe_eq_nil (l : List α) : (l : Necklace α) = nil ↔ l = [] :=
  coe_eq_coe.trans isNecklace_nil_iff

/-- For consistency with `EmptyCollection (List α)`. -/
instance : EmptyCollection (Necklace α) := ⟨nil⟩

@[simp] theorem empty_eq : ∅ = @nil α := rfl

instance : Inhabited (Necklace α) := ⟨nil⟩

/-- An induction principle for `Necklace`. Use as `induction s`. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {C : Necklace α → Prop} (s : Necklace α) (H0 : C nil)
    (HI : ∀ (a) (l : List α), C ↑l → C ↑(a :: l)) : C s :=
  Quotient.inductionOn' s fun l => by
    refine List.recOn l ?_ ?_ <;> simp only [mk''_eq_coe, coe_nil]
    assumption'

/-- For `x : α`, `s : Necklace α`, `x ∈ s` indicates that `x` occurs at least once in `s`. -/
def Mem (s : Necklace α) (a : α) : Prop :=
  Quot.liftOn s (fun l => a ∈ l) fun _ _ e => propext <| e.mem_iff
instance : Membership α (Necklace α) := ⟨Mem⟩
@[simp] theorem mem_coe_iff {a : α} {l : List α} : a ∈ (↑l : Necklace α) ↔ a ∈ l := Iff.rfl
@[simp] theorem not_mem_nil : ∀ a, a ∉ @nil α := List.not_mem_nil

instance [DecidableEq α] (x : α) (s : Necklace α) : Decidable (x ∈ s) :=
  Quotient.recOnSubsingleton' s fun l => show Decidable (x ∈ l) from inferInstance

/-- The length of the `s : Necklace α`, which is the number of elements, counting duplicates. -/
def length (s : Necklace α) : ℕ := Quot.liftOn s List.length fun _ _ e => e.perm.length_eq
@[simp] theorem length_coe (l : List α) : length (l : Necklace α) = l.length := rfl
@[simp] theorem length_nil : length (@nil α) = 0 := rfl

/-- A `s : Necklace α` that is at most one element. -/
def Subsingleton (s : Necklace α) : Prop := s.length ≤ 1

theorem subsingleton_nil : Subsingleton (@nil α) := Nat.zero_le _
theorem length_subsingleton_iff {s : Necklace α} : Subsingleton s ↔ length s ≤ 1 := Iff.rfl

theorem Subsingleton.congr {s : Necklace α} (h : Subsingleton s) :
  ∀ ⦃x⦄ (_hx : x ∈ s) ⦃y⦄ (_hy : y ∈ s), x = y := by
  induction' s using Quot.inductionOn with l
  simp only [mk_eq_coe] at h
  simp only [length_subsingleton_iff, length_coe, mk_eq_coe, le_iff_lt_or_eq, Nat.lt_add_one_iff,
    length_eq_zero, length_eq_one, Nat.not_lt_zero, false_or] at h
  rcases h with (rfl | ⟨z, rfl⟩) <;> simp

/-- A `s : Necklace α` that is made up of at least two unique elements. -/
def Nontrivial (s : Necklace α) : Prop :=
  ∃ x y : α, x ≠ y ∧ x ∈ s ∧ y ∈ s

@[simp] theorem nontrivial_coe_nodup_iff {l : List α} (hl : l.Nodup) :
Nontrivial (l : Necklace α) ↔ 2 ≤ l.length := by
  rw [Nontrivial]
  rcases l with (_ | ⟨hd, _ | ⟨hd', tl⟩⟩)
  · simp
  · simp
  · simp only [mem_cons, exists_prop, mem_coe_iff, List.length, Ne, Nat.succ_le_succ_iff,
      Nat.zero_le, iff_true]
    refine ⟨hd, hd', ?_, by simp⟩
    simp only [not_or, mem_cons, nodup_cons] at hl
    exact hl.left.left
theorem length_nontrivial {s : Necklace α} (h : Nontrivial s) : 2 ≤ length s := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  induction' s using Quot.inductionOn with l
  rcases l with (_ | ⟨hd, _ | ⟨hd', tl⟩⟩)
  · simp at hx
  · simp only [mem_coe_iff, mk_eq_coe, mem_singleton] at hx hy
    simp [hx, hy] at hxy
  · simp [Nat.succ_le_succ_iff]

/-- The `s : Necklace α` contains no duplicates. -/
nonrec def Nodup (s : Necklace α) : Prop := Quot.liftOn s Nodup fun _l₁ _l₂ e => propext <| e.nodup_iff
@[simp] nonrec theorem nodup_nil : Nodup (@nil α) := nodup_nil
@[simp] theorem nodup_coe_iff {l : List α} : Nodup (l : Necklace α) ↔ l.Nodup := Iff.rfl

theorem Subsingleton.nodup {s : Necklace α} (h : Subsingleton s) : Nodup s := by
  induction' s using Quot.inductionOn with l
  obtain - | ⟨hd, tl⟩ := l
  · simp
  · have : tl = [] := by simpa [Subsingleton, length_eq_zero, Nat.succ_le_succ_iff] using h
    simp [this]

theorem Nodup.nontrivial_iff {s : Necklace α} (h : Nodup s) : Nontrivial s ↔ ¬Subsingleton s := by
  rw [length_subsingleton_iff]
  induction s using Quotient.inductionOn'
  simp only [mk''_eq_coe, nodup_coe_iff] at h
  simp [h, Nat.succ_le_iff]

/-- The `s : Necklace α` as a `Multiset α`.
-/
def toMultiset (s : Necklace α) : Multiset α :=
  Quotient.liftOn' s (↑) fun _ _ h => Multiset.coe_eq_coe.mpr h.perm
@[simp] theorem coe_toMultiset (l : List α) : (l : Necklace α).toMultiset = l :=
  rfl
@[simp] theorem nil_toMultiset : nil.toMultiset = (0 : Multiset α) := rfl
@[simp] theorem card_toMultiset (s : Necklace α) : Multiset.card s.toMultiset = s.length :=
  Quotient.inductionOn' s (by simp)
@[simp] theorem toMultiset_eq_nil {s : Necklace α} : s.toMultiset = 0 ↔ s = Necklace.nil :=
  Quotient.inductionOn' s (by simp)

/-- The lift of `list.map`. -/
def map {β : Type*} (f : α → β) : Necklace α → Necklace β :=
  Quotient.map' (List.map f) fun _ _ h => h.map _
@[simp] theorem map_nil {β : Type*} (f : α → β) : map f nil = nil := rfl
@[simp] theorem map_coe {β : Type*} (f : α → β) (l : List α) : map f ↑l = List.map f l := rfl
@[simp] theorem map_eq_nil {β : Type*} (f : α → β) (s : Necklace α) : map f s = nil ↔ s = nil :=
  Quotient.inductionOn' s (by simp)
@[simp] theorem mem_map {β : Type*} {f : α → β} {b : β} {s : Necklace α} :
    b ∈ s.map f ↔ ∃ a, a ∈ s ∧ f a = b :=
  Quotient.inductionOn' s (by simp)

section Decidable

variable [DecidableEq α]

/-- Auxiliary decidability algorithm for lists that contain at least two unique elements.
-/
def decidableNontrivialCoe : ∀ l : List α, Decidable (Nontrivial (l : Necklace α))
  | [] => isFalse (by simp [Nontrivial])
  | [x] => isFalse (by simp [Nontrivial])
  | x :: y :: l =>
    if h : x = y then
      @decidable_of_iff' _ (Nontrivial (x :: l : Necklace α)) (by simp [h, Nontrivial])
        (decidableNontrivialCoe (x :: l))
    else isTrue ⟨x, y, h, by simp, by simp⟩

instance {s : Necklace α} : Decidable (Nontrivial s) :=
  Quot.recOnSubsingleton s decidableNontrivialCoe

instance {s : Necklace α} : Decidable (Nodup s) :=
  Quot.recOnSubsingleton s List.nodupDecidable

/-- The `s : Necklace α` as a `Finset α`. -/
def toFinset (s : Necklace α) : Finset α :=
  s.toMultiset.toFinset
@[simp] theorem toFinset_toMultiset (s : Necklace α) : s.toMultiset.toFinset = s.toFinset :=
  rfl
@[simp] theorem coe_toFinset (l : List α) : (l : Necklace α).toFinset = l.toFinset := rfl
@[simp] theorem nil_toFinset : (@nil α).toFinset = ∅ := rfl
@[simp] theorem toFinset_eq_nil {s : Necklace α} : s.toFinset = ∅ ↔ s = Necklace.nil :=
  Quotient.inductionOn' s (by simp)
@[simp] theorem mem_toFinset (s : Necklace α) (a : α) : a ∈ s.toFinset ↔ a ∈ s :=
  Quotient.inductionOn' s (by simp)

end Decidable

unsafe instance [Repr α] : Repr (Necklace α) :=
  ⟨fun s _ => "nl[" ++ Std.Format.joinSep (s.map repr).unquot ", " ++ "]"⟩

/-- `chain R s` means that `R` holds between adjacent elements of `s`.

`chain R ([a, b, c] : Necklace α) ↔ (R a b ∧ R b c ∧ R c a) ∨ (R a c ∧ R c b ∧ R b a)` -/
nonrec def Chain (r : α → α → Prop) (c : Necklace α) : Prop :=
  Quotient.liftOn' c
    (fun l =>
      match l with
      | [] => True
      | a :: m => Chain r a (m ++ [a]) ∨ Chain r a (m.reverse ++ [a]))
    fun a b hab =>
    propext <| by
      rcases a with - | ⟨a, l⟩ <;> rcases b with - | ⟨b, m⟩
      · rfl
      · have := isNecklace_nil_iff'.1 hab
        contradiction
      · have := isNecklace_nil_iff.1 hab
        contradiction
      · dsimp only
        obtain ⟨n, hn⟩ := hab
        rcases n with (n | n)
        · simp only [length_cons, DihedralGroup.act_r] at hn
          generalize n.val = n' at *; clear n c
          induction' n' with d hd generalizing a b l m
          · simp only [rotate_zero, cons.injEq] at hn
            simp only [hn]
          · rcases l with - | ⟨c, s⟩
            · simp only [rotate_cons_succ, nil_append, rotate_singleton, cons.injEq, nil_eq] at hn
              simp only [hn, nil_append, chain_cons, Chain.nil, and_true, reverse_nil, or_self]
            · rw [Nat.add_comm, ← rotate_rotate, rotate_cons_succ, rotate_zero, cons_append] at hn
              haveI := hd c _ _ _ hn
              rw [← this]
              simp only [cons_append, chain_cons, reverse_cons, append_assoc, nil_append,
                chain_append_cons_cons, Chain.nil, and_comm, true_and, reverse_append, reverse_nil]
        · simp only [length_cons, DihedralGroup.act_sr, reverse_eq_cons_iff] at hn
          generalize n.val = n' at *; clear n c
          induction' n' with d hd generalizing a b l m
          · simp only [rotate_zero] at hn
            have hn' := congrArg List.reverse hn
            simp only [reverse_cons, reverse_append, reverse_nil, nil_append, reverse_reverse,
              cons_append] at hn'
            rw [← @Cycle.chain_coe_cons, ← @Cycle.chain_coe_cons]
            rw [← @Cycle.chain_coe_cons, ← @Cycle.chain_coe_cons]
            rw [hn, ← hn']
            rw [@Cycle.coe_cons_eq_coe_append, @Cycle.coe_cons_eq_coe_append]
            simp only [← reverse_cons] at *
            rw [or_comm]
          · rcases l with - | ⟨c, s⟩
            · simp only [rotate_cons_succ, nil_append, rotate_singleton] at hn
              apply congrArg List.reverse at hn; simp only [reverse_cons, reverse_nil, nil_append,
                reverse_append, reverse_reverse, cons_append, cons.injEq, nil_eq] at hn
              simp only [hn, nil_append, chain_cons, Chain.nil, and_true, reverse_nil, or_self]
            · rw [Nat.add_comm, ← rotate_rotate, rotate_cons_succ, rotate_zero, cons_append] at hn
              haveI := hd c _ _ _ hn
              rw [← this]
              simp only [cons_append, chain_cons, reverse_cons, append_assoc, nil_append,
                chain_append_cons_cons, Chain.nil, and_comm, true_and, reverse_append, reverse_nil]

@[simp] theorem Chain.nil (r : α → α → Prop) : Necklace.Chain r (@nil α) := by trivial
@[simp] theorem chain_coe_cons (r : α → α → Prop) (a : α) (l : List α) :
  Chain r (a :: l) ↔ (List.Chain r a (l ++ [a]) ∨ List.Chain r a (l.reverse ++ [a])) :=
  Iff.rfl
theorem chain_coe_iff (r : α -> α -> Prop) (l : List α)
: Necklace.Chain r l ↔ Cycle.Chain r l ∨ Cycle.Chain r l.reverse := by {
  match l with
  | [] => simp only [coe_nil, Chain.nil, Cycle.coe_nil, Cycle.Chain.nil, reverse_nil, or_self]
  | a :: l => {
    simp only [chain_coe_cons, Cycle.chain_coe_cons]
    refine or_congr (by rfl) ?_
    rw [← reverse_cons]
    rw [← @Cycle.reverse_coe]
    rw [@Cycle.coe_cons_eq_coe_append]
    rw [@Cycle.reverse_coe]
    rw [@reverse_concat']
    simp only [reverse_cons, Cycle.chain_coe_cons]
  }
}
example : ¬ Chain (· ≤ ·) ⟦[1, 2, 3]⟧ := by {
  simp only [mk''_eq_coe, chain_coe_cons, cons_append, nil_append, chain_cons, List.Chain.nil,
    reverse_cons, reverse_nil, and_true]
  simp
}
theorem chain_singleton (r : α → α → Prop) (a : α) : Chain r [a] ↔ r a a := by
  rw [chain_coe_cons, nil_append, List.chain_singleton]
  simp only [reverse_nil, nil_append, chain_cons, List.Chain.nil, and_true, or_self]
theorem chain_map {β : Type*} {r : α → α → Prop} (f : β → α) {s : Necklace β} :
    Chain r (s.map f) ↔ Chain (fun a b => r (f a) (f b)) s :=
  Quotient.inductionOn s fun l => by
    rcases l with - | ⟨a, l⟩
    · rfl
    · simp only [mk''_eq_coe, map_coe, map_cons, chain_coe_cons, ← List.chain_map, map_append,
      List.map_nil, map_reverse]

variable {r : α → α → Prop} {s : Necklace α}

theorem Chain.imp {r₁ r₂ : α → α → Prop} (H : ∀ a b, r₁ a b → r₂ a b) (p : Chain r₁ s) :
    Chain r₂ s := by
  induction s
  · trivial
  · rw [chain_coe_cons] at p ⊢
    rcases p with p | p
    · exact Or.inl <| p.imp H
    · exact Or.inr <| p.imp H
/-- As a function from a relation to a predicate, `chain` is monotonic. -/
theorem chain_mono : Monotone (Chain : (α → α → Prop) → Necklace α → Prop) := fun _a _b hab _s =>
  Chain.imp hab
theorem chain_of_pairwise : (∀ a ∈ s, ∀ b ∈ s, r a b) → Chain r s := by
  induction' s with a l _
  · exact fun _ => Necklace.Chain.nil r
  intro hs
  have Ha : a ∈ (a :: l : Necklace α) := by simp
  have Hl : ∀ {b} (_hb : b ∈ l), b ∈ (a :: l : Necklace α) := @fun b hb => by simp [hb]
  rw [Necklace.chain_coe_cons]; left
  apply Pairwise.chain
  rw [pairwise_cons]
  refine
    ⟨fun b hb => ?_,
      pairwise_append.2
        ⟨pairwise_of_forall_mem_list fun b hb c hc => hs b (Hl hb) c (Hl hc),
          pairwise_singleton r a, fun b hb c hc => ?_⟩⟩
  · rw [mem_append] at hb
    rcases hb with hb | hb
    · exact hs a Ha b (Hl hb)
    · rw [mem_singleton] at hb
      rw [hb]
      exact hs a Ha a Ha
  · rw [mem_singleton] at hc
    rw [hc]
    exact hs b (Hl hb) a Ha

end Necklace

namespace List
variable {α : Type*} [DecidableEq α]


def isNeighbor (l : List α) {x : α} (hx : x ∈ l) {y : α} (hy : y ∈ l) : Prop
:= l.next x hx = y ∨ l.next y hy = x

def betweenNeighbor (l : List α) {x : α} (hx : x ∈ l) {y : α} (hy : y ∈ l) {z : α} (hz : z ∈ l)
: Prop := l.next x hx = y ∧ l.next y hy = z ∨ l.next z hz = y ∧ l.next y hy = x

def neighbors (l : List α) (x : α) (h : x ∈ l)
: Finset α := {l.next x h, l.prev x h}

@[simp] theorem next_rotate_of_nodup ( l : List α ) ( hl : Nodup l ) { x : α } ( hx : x ∈ l.rotate n )
: (l.rotate n).next x hx = l.next x (by simp only [mem_rotate] at hx; exact hx) := by {
  symm; apply isRotated_next_eq
  exact IsRotated.symm (IsRotated.forall l n)
  exact hl
}
@[simp] theorem prev_rotate_of_nodup ( l : List α ) ( hl : Nodup l ) { x : α } ( hx : x ∈ l.rotate n )
: (l.rotate n).prev x hx = l.prev x (by simp only [mem_rotate] at hx; exact hx) := by {
  symm; apply isRotated_prev_eq
  exact IsRotated.symm (IsRotated.forall l n)
  exact hl
}
@[simp] theorem next_reverse_rotate_of_nodup ( l : List α ) ( hl : Nodup l )
{ x : α } ( hx : x ∈ (l.rotate n).reverse )
: (l.rotate n).reverse.next x hx = l.prev x (by simp only [mem_reverse, mem_rotate] at hx; exact hx) := by {
  rw [next_reverse_eq_prev _ (nodup_rotate.mpr hl) _ (mem_reverse.mp hx)]
  simp only [hl, prev_rotate_of_nodup]
}
@[simp] theorem prev_reverse_rotate_of_nodup ( l : List α ) ( hl : Nodup l )
{ x : α } ( hx : x ∈ (l.rotate n).reverse )
: (l.rotate n).reverse.prev x hx = l.next x (by simp only [mem_reverse, mem_rotate] at hx; exact hx) := by {
  rw [prev_reverse_eq_next _ (nodup_rotate.mpr hl) _ (mem_reverse.mp hx)]
  simp only [hl, next_rotate_of_nodup]
}

theorem exists_erase_rotate_eq_rotate_erase ( l : List α ) ( hl : l.Nodup )
: ∃ m, (l.erase e).rotate m = (l.rotate n).erase e := by {
  by_cases he : e ∉ l
  · rw [List.erase_of_not_mem he, List.erase_of_not_mem (by
      rw [@mem_rotate]; exact he
    )]
    use n
  simp only [Decidable.not_not] at he
  rw [@mem_iff_getElem] at he
  obtain ⟨i, hi, he⟩ := he
  wlog hn : n < l.length generalizing n
  · haveI := this (Nat.mod_lt n <| Nat.zero_lt_of_lt hi)
    obtain ⟨m, hm⟩ := this
    use m
    rw [hm]; congr 1
    rw [@rotate_mod]
  rw [show l.erase e = l.eraseIdx i by {
    refine erase_eq_eraseIdx_of_idxOf l e i ?_
    clear * - hl he
    induction l generalizing i with
    | nil => simp only [length_nil, not_lt_zero'] at hi
    | cons e' l' ih => {
      replace ih := ih (Nodup.of_cons hl)
      by_cases hee' : e = e'
      · subst e'; simp only [idxOf_cons_self]
        by_contra nh; match i with | i + 1 => {
        simp only [getElem_cons_succ] at he
        absurd hl; simp only [nodup_cons, not_and]
        intro nh; absurd nh; exact mem_of_getElem he
      }
      · rw [idxOf_cons_ne _ (Ne.symm hee')]
        have hi' : i ≠ 0 := by {
          intro nh; subst i; simp only [getElem_cons_zero] at he; exact hee' he.symm
        }
        match i with | i + 1 => {
        simp only [getElem_cons_succ, Nat.succ_eq_add_one, add_left_inj] at he ⊢
        apply ih i (by simp only [length_cons, add_lt_add_iff_right] at hi; exact hi) he
      }
    }
  }]
  rw [show (l.rotate n).erase e = (l.rotate n).eraseIdx ((l.length + i - n) % l.length) by {
    refine erase_eq_eraseIdx_of_idxOf (l.rotate n) e ((l.length + i - n) % l.length) ?_
    clear * - hl he hn
    replace he : (l.rotate n)[(l.length + i - n) % l.length]'(by {
      simp only [length_rotate]
      refine Nat.mod_lt (l.length + i - n) <| Nat.zero_lt_of_lt hi
    }) = e := by {
      rw [getElem_rotate]
      rw [← he]
      congr 1
      simp only [Nat.mod_add_mod]
      nth_rw 2 [← Nat.mod_eq_of_lt hi]
      zify [show l.length + i ≥ n by omega]
      simp only [sub_add_cancel, Int.add_emod_self_left]
    }
    set j := (l.length + i - n) % l.length with hj_def
    simp only [← hj_def] at he
    have hj : j < (l.rotate n).length := by {
      simp only [hj_def, length_rotate]
      refine Nat.mod_lt (l.length + i - n) <| Nat.zero_lt_of_lt hi
    }
    clear_value j
    change (l.rotate n)[j]'hj = e at he
    clear hj_def hi i
    set l' := l.rotate n with hl'_def
    simp only [← hl'_def] at he
    change l'[j]'hj = e at he
    replace hl : l'.Nodup := by exact nodup_rotate.mpr hl
    replace hn : n < l'.length := by simp only [hl'_def, length_rotate, hn]
    rename_i hj'; clear hj'
    clear_value l'; clear hl'_def l; rename_i hj'; rename List α => l
    clear hn

    induction l generalizing j with
    | nil => simp only [length_nil, not_lt_zero'] at hj
    | cons e' l' ih => {
      by_cases hee' : e = e'
      · subst e'; simp only [idxOf_cons_self]
        by_contra nh; match j with | j + 1 => {
        simp only [getElem_cons_succ] at he
        absurd hl; simp only [nodup_cons, not_and]
        intro nh; absurd nh; exact mem_of_getElem he
      }
      · rw [idxOf_cons_ne _ (Ne.symm hee')]
        have hi' : j ≠ 0 := by {
          intro nh; subst j; simp only [getElem_cons_zero] at he; exact hee' he.symm
        }
        match j with | i + 1 => {
        simp only [getElem_cons_succ, Nat.succ_eq_add_one, add_left_inj] at he ⊢
        exact ih i (by simp only [length_cons, add_lt_add_iff_right] at hj; exact hj)
          he (Nodup.of_cons hl)
      }
    }
  }]
  have hα : Inhabited α := ⟨e⟩
  have hl1 := length_eraseIdx_of_lt hi
  have hl2 : ((l.rotate n).eraseIdx ((l.length + i - n) % l.length)).length = l.length - 1 := by {
    rw [length_eraseIdx_of_lt, length_rotate]
    simp only [length_rotate]
    refine Nat.mod_lt (l.length + i - n) <| Nat.zero_lt_of_lt hi
  }
  by_cases hn' : n ≤ i
  · use n
    simp only [show (l.length + i - n) % l.length = i - n by {
      rw [Nat.mod_eq]
      rw [show l.length + i - n - l.length = i - n by omega]
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [ite_eq_left_iff, not_and, not_le]
      intro nh
      absurd nh
      simp only [Classical.not_imp, not_lt]
      omega
    }] at *

    refine ext_getElem! ?_ ?_
    · simp only [length_rotate, hl1, hl2]
    intro j
    wlog hj : j < l.length - 1 generalizing j
    · simp only [getElem!_eq_getElem?_getD]
      rw [@getD_getElem?, getD_getElem?]
      simp only [length_rotate, hl1, hl2]
      simp only [hj, ↓reduceDIte]
    simp only [getElem!_eq_getElem?_getD]
    rw [@getD_getElem?, getD_getElem?]
    simp only [length_rotate, hl1, hj, ↓reduceDIte, hl2]

    rw [@getElem_rotate]
    by_cases hjn : (j + n) % (l.eraseIdx i).length < i
    · rw [getElem_eraseIdx_of_lt _ _ _ _ hjn]
      by_cases hjin : j < i - n
      · rw [getElem_eraseIdx_of_lt _ _ _ _ hjin]
        rw [getElem_rotate]
        congr 1
        simp only [hl1] at *
        by_cases hjnlen : j + n < l.length - 1
        · rw [Nat.mod_eq_of_lt hjnlen, Nat.mod_eq_of_lt (by omega)]
        absurd hjnlen; omega
      · rw [Nat.not_lt_eq] at hjin
        rw [getElem_eraseIdx_of_ge _ _ _ _ hjin]
        simp only [hl1] at *
        rw [getElem_rotate]
        congr 1
        have hjn' : j + n ≥ l.length - 1 := by {
          by_contra nh; simp only [ge_iff_le, not_le] at nh
          rw [Nat.mod_eq_of_lt nh] at hjn
          revert hjn; simp only [imp_false, not_lt]
          exact Nat.le_add_of_sub_le hjin
        }
        have hjn'' : j + 1 + n ≥ l.length := by omega
        by_cases hlen : l.length = 1
        · simp only [hlen, Nat.lt_one_iff, tsub_self, length_eq_zero, eraseIdx_eq_nil_iff,
          true_and, rotate_eq_nil_iff, length_rotate, not_lt_zero'] at *
        replace hlen : 0 < l.length - 1 := by {
          simp only [tsub_pos_iff_lt]
          rw [← ne_eq] at hlen; symm at hlen
          refine Nat.lt_of_le_of_ne ?_ hlen
          exact Nat.one_le_of_lt hi
        }
        rw [Nat.mod_eq, Nat.mod_eq (j + 1 + n)]
        simp only [hlen, hjn', and_self, ↓reduceIte, Nat.zero_lt_of_lt hi, hjn'']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · rw [Nat.not_lt_eq] at hjn
      rw [getElem_eraseIdx_of_ge _ _ _ _ hjn]
      by_cases hjin : j < i - n
      · rw [getElem_eraseIdx_of_lt _ _ _ _ hjin]
        rw [getElem_rotate]
        congr 1
        simp only [hl1] at *
        have hjnlen : j + n ≥ l.length - 1 := by {
          by_contra nh; simp only [ge_iff_le, not_le] at nh
          rw [Nat.mod_eq_of_lt nh] at hjn
          omega
        }
        omega
      · rw [Nat.not_lt_eq] at hjin
        rw [getElem_eraseIdx_of_ge _ _ _ _ hjin]
        rw [getElem_rotate]
        simp only [hl1] at hjn ⊢
        congr 1
        have hjnlen : j + n < l.length - 1 := by {
          by_contra nh; simp only [not_lt] at nh
          rw [Nat.mod_eq] at hjn
          simp only [Nat.zero_lt_of_lt hj, nh, and_self, ↓reduceIte] at hjn
          rw [Nat.mod_eq_of_lt (by omega)] at hjn
          omega
        }
        rw [Nat.mod_eq_of_lt hjnlen, Nat.mod_eq_of_lt (by omega)]
        ring
  · simp only [not_le] at hn'
    use n - 1
    rw [show (l.length + i - n) % l.length = l.length + i - n by {
      rw [Nat.mod_eq_of_lt]
      omega
    }] at hl2 ⊢

    refine ext_getElem! ?_ ?_
    · simp only [length_rotate, hl1, hl2]
    intro j
    wlog hj : j < l.length - 1 generalizing j
    · simp only [getElem!_eq_getElem?_getD]
      rw [@getD_getElem?, getD_getElem?]
      simp only [length_rotate, hl1, hl2]
      simp only [hj, ↓reduceDIte]
    simp only [getElem!_eq_getElem?_getD]
    rw [@getD_getElem?, getD_getElem?]
    simp only [length_rotate, hl1, hj, ↓reduceDIte, hl2]

    rw [getElem_rotate]; simp only [hl1]
    by_cases hijnlen : (j + (n - 1)) % (l.length - 1) < i
    · rw [getElem_eraseIdx_of_lt _ _ _ _ hijnlen]
      by_cases hleninj : j < l.length + i - n
      · rw [getElem_eraseIdx_of_lt _ _ _ _ hleninj, getElem_rotate]
        congr 1
        have hjnlen : j + (n - 1) ≥ l.length - 1 := by {
          by_contra nh; simp only [ge_iff_le, not_le] at nh
          rw [Nat.mod_eq_of_lt nh] at hijnlen
          omega
        }
        have hjnlen' : j + n ≥ l.length := by omega
        rw [Nat.mod_eq, Nat.mod_eq (j + n)]
        simp only [tsub_pos_iff_lt, show 1 < l.length by omega, hjnlen, and_self, ↓reduceIte,
          Nat.zero_lt_of_lt hn, hjnlen']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.not_lt_eq] at hleninj
        rw [getElem_eraseIdx_of_ge _ _ _ _ hleninj, getElem_rotate]
        congr 1
        rw [Nat.mod_eq] at hijnlen
        simp only [Nat.zero_lt_of_lt hj, show l.length - 1 ≤ j + (n - 1) by omega, and_self,
          ↓reduceIte] at hijnlen
        rw [Nat.mod_eq_of_lt (by omega)] at hijnlen
        omega
    · rw [not_lt] at hijnlen
      rw [getElem_eraseIdx_of_ge _ _ _ _ hijnlen]
      by_cases hjnlen : j < l.length + i - n
      · rw [getElem_eraseIdx_of_lt _ _ _ _ hjnlen]
        rw [getElem_rotate]
        congr 1
        have hjnlen' : j + (n - 1) < l.length - 1 := by {
          by_contra nh; rw [not_lt] at nh
          rw [Nat.mod_eq] at hijnlen
          simp only [Nat.zero_lt_of_lt hj, nh, and_self, ↓reduceIte] at hijnlen
          rw [Nat.mod_eq_of_lt (by omega)] at hijnlen
          omega
        }
        have hjnlen'' : j + n < l.length := by omega
        rw [Nat.mod_eq_of_lt hjnlen', Nat.mod_eq_of_lt hjnlen'']
        omega
      · rw [not_lt] at hjnlen
        rw [getElem_eraseIdx_of_ge _ _ _ _ hjnlen, getElem_rotate]
        congr 1
        have hjnlen' : l.length - 1 ≤ j + (n - 1) := by {
          by_contra nh; simp only [not_le] at nh
          rw [Nat.mod_eq_of_lt nh] at hijnlen
          omega
        }
        have hjnlen'' : l.length ≤ j + 1 + n := by omega
        rw [Nat.mod_eq, Nat.mod_eq (j + 1 + n)]
        simp only [Nat.zero_lt_of_lt hj, hjnlen', and_self, ↓reduceIte, Nat.zero_lt_of_lt hn,
          hjnlen'']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
}
theorem isNecklace.erase_of_nodup {l₁ l₂ : List α} (h : l₁ ~rf l₂) (h1 : l₁.Nodup) (h2 : l₂.Nodup)
: l₁.erase e ~rf l₂.erase e := by {
  rw [@isNecklace_iff] at h; rw [@isNecklace_iff']
  obtain ⟨n, hn, hl⟩ := h
  rcases hl with hl | hl
  {
    subst l₂
    suffices ∃ m, (l₁.erase e).rotate m = (l₁.rotate n).erase e by tauto
    clear h2; rename List α => l
    exact exists_erase_rotate_eq_rotate_erase l h1
  }
  {
    rw [Nodup.erase_eq_filter h2 e]
    rw [← @filter_reverse]
    rw [← Nodup.erase_eq_filter h2 e, ← Nodup.erase_eq_filter (nodup_reverse.mpr h2) e]
    rw [← hl]
    suffices ∃ m, (l₁.erase e).rotate m = (l₁.rotate n).erase e by
      obtain ⟨m, hm⟩ := this; use m; tauto
    clear hl h2 l₂; rename List α => l
    exact exists_erase_rotate_eq_rotate_erase l h1
  }
}
theorem isNecklace_isNeighbors_iff {l l' : List α} (h : l ~rf l') (hl : Nodup l)
{x : α} (hx : x ∈ l) {y : α} (hy : y ∈ l) :
  l.isNeighbor hx hy = l'.isNeighbor (h.mem_iff.mp hx) (h.mem_iff.mp hy):= by {
  set hx' := h.mem_iff.mp hx
  set hy' := h.mem_iff.mp hy
  simp only [eq_iff_iff]
  rw [@isNecklace_iff] at h
  obtain ⟨n, hn, hl⟩ := h
  rw [← @reverse_eq_iff] at hl
  clear_value hx' hy'; clear h
  unfold List.isNeighbor
  rcases hl with rfl | rfl
  · constructor <;> rintro (rfl | rfl)
    <;> simp only [hl, next_rotate_of_nodup, true_or, or_true]
  · constructor <;> rintro (rfl | rfl)
    <;> simp only [hl, next_reverse_rotate_of_nodup, prev_next, next_prev, or_true, true_or]
}
theorem isNecklace_betweenNeighbor_iff {l l' : List α} (h : l ~rf l') (hl : Nodup l)
{x : α} (hx : x ∈ l) {y : α} (hy : y ∈ l) {z : α} (hz : z ∈ l):
l.betweenNeighbor hx hy hz =
l'.betweenNeighbor (h.mem_iff.mp hx) (h.mem_iff.mp hy) (h.mem_iff.mp hz) := by {
  set hx' := h.mem_iff.mp hx
  set hy' := h.mem_iff.mp hy
  set hz' := h.mem_iff.mp hz
  simp only [eq_iff_iff]
  rw [@isNecklace_iff] at h
  obtain ⟨n, hn, hl⟩ := h
  rw [← @reverse_eq_iff] at hl
  clear_value hx' hy' hz'; clear h
  unfold List.betweenNeighbor
  rcases hl with rfl | rfl
  · constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    <;> simp only [hl, next_rotate_of_nodup, true_or, or_true, true_and]
  · constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    <;> simp only [hl, next_reverse_rotate_of_nodup, prev_next, next_prev, or_true, true_or, true_and]
}
theorem isNecklace_neighbors_eq {l l' : List α} (h : l ~rf l') (hl : Nodup l) {x : α} (hx : x ∈ l) :
  l.neighbors x hx = l'.neighbors x (h.mem_iff.mp hx) := by {
  set hx' := h.mem_iff.mp hx
  rw [@isNecklace_iff] at h
  obtain ⟨n, hn, hl⟩ := h
  rw [← @reverse_eq_iff] at hl
  clear_value hx'; clear h
  unfold List.neighbors
  rcases hl with rfl | rfl
  · simp only [hl, next_rotate_of_nodup, prev_rotate_of_nodup]
  · simp only [hl, next_reverse_rotate_of_nodup, prev_reverse_rotate_of_nodup]
    rw [@Finset.pair_comm]
}

omit [DecidableEq α] in theorem nodup_iff_getElem_ne_getElem ( l : List α )
: l.Nodup ↔ ∀ᵉ (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < l.length), i ≠ j -> l[i] ≠ l[j] := by {
  rw [@nodup_iff_getElem?_ne_getElem?]
  constructor <;> intro h
  · intro i hi j hj h'
    wlog hij : i < j generalizing i j
    · exact this j hj i hi h'.symm (by omega) |>.symm
    haveI := h i j hij hj
    simp only [getElem?_def, hi, ↓reduceDIte, hj, ne_eq, Option.some.injEq] at this
    exact this
  · intro i j h' hj
    simp only [getElem?_def, (h'.trans hj), ↓reduceDIte, hj, ne_eq, Option.some.injEq]
    exact h i (h'.trans hj) j hj h'.ne
}
theorem next_ne_self_of_nodup_of_two_le_length ( l : List α ) ( hl1 : Nodup l ) ( hl2 : 2 ≤ l.length)
{ x : α } ( hx : x ∈ l )
: l.next x hx ≠ x := by {
  rw [@mem_iff_getElem] at hx; obtain ⟨i, hi, hx⟩ := hx; subst x
  rw [next_getElem l hl1 i hi]
  rw [@nodup_iff_getElem_ne_getElem] at hl1; apply hl1
  nth_rw 2 [← Nat.mod_eq_of_lt hi]; rw [ne_eq]
  zify; rw [← ZMod.intCast_eq_intCast_iff']
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_right_eq_self]
  generalize l.length = len at hl2 ⊢
  match len with | len + 2 => {
  refine ZMod.val_pos.mp ?_
  simp only [ZMod.val, Fin.val_one, Nat.lt_one_iff, pos_of_gt]
}}
theorem prev_ne_self_of_nodup_of_two_le_length ( l : List α ) ( hl1 : Nodup l ) ( hl2 : 2 ≤ l.length)
{ x : α } ( hx : x ∈ l )
: l.prev x hx ≠ x := by {
  rw [@mem_iff_getElem] at hx; obtain ⟨i, hi, hx⟩ := hx; subst x
  rw [prev_getElem l hl1 i hi]
  rw [@nodup_iff_getElem_ne_getElem] at hl1; apply hl1
  nth_rw 2 [← Nat.mod_eq_of_lt hi]; rw [ne_eq]
  zify; rw [← ZMod.intCast_eq_intCast_iff']
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_right_eq_self]
  generalize l.length = len at hl2 ⊢
  match len with | len + 2 => {
  refine ZMod.val_pos.mp ?_
  simp only [ZMod.val, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, Fin.val_pos_iff]
  rw [@Fin.lt_iff_val_lt_val, Fin.add_def]
  simp only [Fin.val_zero, Fin.val_one]
  simp only [Nat.cast]
  unfold NatCast.natCast
  simp only [AddMonoidWithOne.toNatCast, AddGroupWithOne.toAddMonoidWithOne, Ring.toAddGroupWithOne,
    Semiring.toNatCast, Nat.succ_eq_add_one, Fin.val_natCast, Nat.mod_add_mod, Nat.mod_succ,
    lt_add_iff_pos_left, add_pos_iff, Nat.lt_one_iff, pos_of_gt, or_true]
}}
theorem next_eq_getElem_idxOf ( l : List α ) ( hl : Nodup l ) { x : α } ( hx : x ∈ l )
: l.next x hx = l[(l.idxOf x + 1) % l.length]'(Nat.mod_lt (idxOf x l + 1) <| length_pos_of_mem hx) := by {
  rw [@mem_iff_getElem] at hx
  obtain ⟨i, hi, hx⟩ := hx
  subst x
  rw [next_getElem l hl i hi]
  congr 3
  exact Eq.symm (idxOf_getElem hl i hi)

}
theorem prev_eq_getElem_idxOf ( l : List α ) ( hl : Nodup l ) { x : α } ( hx : x ∈ l )
: l.prev x hx = l[(l.idxOf x + (l.length - 1)) % l.length]'(Nat.mod_lt _ <| length_pos_of_mem hx) := by {
  rw [@mem_iff_getElem] at hx
  obtain ⟨i, hi, hx⟩ := hx
  subst x
  rw [prev_getElem l hl i hi]
  congr 3
  exact Eq.symm (idxOf_getElem hl i hi)
}
end List
namespace Cycle
theorem chain_iff_forall_rel_next [DecidableEq α] ( s : Cycle α ) ( hs : s.Nodup ) ( r : α -> α -> Prop )
: s.Chain r ↔ ∀ᵉ (x : α) (hx : x ∈ s), r x (s.next hs x hx) := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff] at hs ⊢
  change Chain r l ↔ ∀ᵉ (x : α) (hx : x ∈ l), r x (l.next x hx)
  match l with
  | [] => simp only [coe_nil, Chain.nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | [a] => simp only [chain_coe_cons, List.nil_append, List.chain_cons, List.Chain.nil, and_true,
    List.mem_cons, List.not_mem_nil, or_false, List.next_singleton, forall_eq]
  | a :: b :: l => {
    simp only [chain_coe_cons, List.mem_cons]

    constructor <;> intro h
    · {
        intro x hx
        rw [@List.chain_iff_get] at h
        simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
          zero_add, lt_add_iff_pos_left, add_pos_iff, Nat.ofNat_pos, or_true, Fin.zero_eta,
          List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, forall_const,
          add_tsub_cancel_right, List.getElem_cons_succ] at h
        rcases hx with rfl | rfl | hx
        · simp only [List.next_cons_cons_eq]
          exact h.left
        · match l with
          | [] => {
            simp only [List.length_nil, zero_add, Nat.lt_one_iff, List.nil_append,
              List.getElem_singleton] at h
            replace h := h.right 0 rfl
            simp only [List.getElem_cons_zero] at h
            convert h
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_false_eq_true, List.nodup_nil, and_self, and_true] at hs
            unfold List.next List.nextOr
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
              List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, List.nextOr_singleton,
              ite_eq_right_iff, imp_self]
          }
          | c :: l => {
            replace h := h.right 0 (by omega)
            simp only [List.cons_append, List.getElem_cons_zero] at h
            convert h
            unfold List.next List.nextOr
            simp only [List.length_cons, Fin.zero_eta, List.get_eq_getElem, Fin.val_zero,
              List.getElem_cons_zero, List.nextOr_self_cons_cons, ite_eq_right_iff]
            intro nh
            absurd nh
            simp only [List.nodup_cons, List.mem_cons, not_or] at hs
            exact Ne.symm hs.left.left
          }
        · rw [@List.mem_iff_getElem] at hx
          obtain ⟨i, hi, hx⟩ := hx
          replace h := h.right (i + 1) (by omega)
          simp only [List.getElem_cons_succ] at h
          rw [List.getElem_append_left hi, hx] at h
          convert h
          rw [List.next_eq_getElem_idxOf _ hs]
          simp only [List.length_cons]
          simp only [List.nodup_cons, List.mem_cons, not_or] at hs
          rw [List.idxOf_cons_ne _ (by {
            intro nh; subst x
            absurd hs.left.right
            exact List.mem_of_getElem (id (Eq.symm nh))
          }), List.idxOf_cons_ne _ (by {
            rintro rfl
            absurd hs.right.left
            assumption
          }), show List.idxOf x l = i by {
            simp only [← hx, List.idxOf_getElem hs.right.right]
          }]
          simp only [Nat.succ_eq_add_one]
          by_cases hi : i + 1 + 1 + 1 < l.length + 1 + 1
          · simp only [Nat.mod_eq_of_lt hi, List.getElem_cons_succ]
            rw [List.getElem_append_left]
          · simp only [add_lt_add_iff_right, not_lt] at hi
            replace hi : i + 1 = l.length := by omega
            simp only [hi, Nat.mod_self, List.getElem_cons_zero, List.getElem_concat_length]
      }
    · {
      simp only [List.cons_append, List.chain_cons]
      constructor
      · haveI := h a (by tauto)
        simp only [List.next_cons_cons_eq] at this; exact this
      · rw [@List.chain_append_singleton_iff_forall₂]
        refine List.forall₂_of_length_eq_of_get ?_ ?_
        · simp only [List.length_cons, List.length_append, List.length_nil, zero_add]
        intro i hi1 hi2
        by_cases hi₀ : i = 0
        · subst i; simp only [List.length_cons, Fin.zero_eta, List.get_eq_getElem, Fin.val_zero,
          List.getElem_cons_zero]
          replace h := h b (by tauto)
          convert h
          rw [List.next_eq_getElem_idxOf _ hs, List.idxOf_cons_ne _ (by {
            rintro rfl; simp only [List.nodup_cons, List.mem_cons, true_or, not_true_eq_false,
              false_and] at hs
          })]
          simp only [List.idxOf_cons_self, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd,
            List.length_cons]
          by_cases hlen : 2 < l.length + 1 + 1
          · simp only [Nat.mod_eq_of_lt hlen, List.getElem_cons_succ]
            rw [List.getElem_append_left]
          · have hl : l = [] := by {
              refine List.length_eq_zero.mp ?_; omega
            }
            subst l
            simp only [List.nil_append, List.getElem_cons_zero, List.length_nil, zero_add,
              Nat.reduceAdd, Nat.mod_self]
        · simp only [List.length_cons, List.get_eq_getElem]
          haveI := h (l[i - 1]'(by simp only [List.length_cons] at hi1; omega))
            (by simp only [List.getElem_mem, or_true])
          convert this using 1
          · rw [List.getElem_cons]
            simp only [hi₀, ↓reduceDIte]
          · rw [List.next_eq_getElem_idxOf _ hs, List.idxOf_cons_ne _ (by {
              rintro nh; simp only [nh, List.nodup_cons, List.mem_cons, List.getElem_mem, or_true,
                not_true_eq_false, false_and] at hs
            }), List.idxOf_cons_ne _ (by {
              rintro nh; simp only [nh, List.nodup_cons, List.mem_cons, not_or, List.getElem_mem,
                not_true_eq_false, false_and, and_false] at hs
            }), List.idxOf_getElem (List.Nodup.of_cons <| List.Nodup.of_cons hs)]
            simp only [Nat.succ_eq_add_one, List.length_cons]
            simp only [show i - 1 + 1 = i by omega]
            by_cases hi' : i + 1 + 1 < l.length + 1 + 1
            · simp only [Nat.mod_eq_of_lt hi', List.getElem_cons_succ]
              rw [List.getElem_append_left]
            · replace hi' : i = l.length := by {
                simp only [add_lt_add_iff_right, not_lt] at hi'
                simp only [List.length_cons] at hi1
                omega
              }
              subst i
              simp only [List.getElem_concat_length, Nat.mod_self, List.getElem_cons_zero]
      }
  }
}
theorem chain_iff_forall_rel_prev [DecidableEq α] ( s : Cycle α ) ( hs : s.Nodup ) ( r : α -> α -> Prop )
: s.Chain r ↔ ∀ᵉ (x : α) (hx : x ∈ s), r (s.prev hs x hx) x := by {
  rw [chain_iff_forall_rel_next s hs r]
  constructor <;> intro h x hx
  · replace h := h (s.prev hs x hx) (prev_mem s hs x hx)
    simp only [next_prev] at h; exact h
  · replace h := h (s.next hs x hx) (next_mem s hs x hx)
    simp only [prev_next] at h; exact h
}
end Cycle
namespace Necklace
theorem toMultiset_eq_singleton_iff ( nl : Necklace α )
: nl.toMultiset = {a} ↔ nl = [a] := by {
  constructor <;> intro h
  on_goal 2 => simp only [h, coe_toMultiset, Multiset.coe_singleton]
  induction nl with
  | H0 => simp only [nil_toMultiset, Multiset.zero_ne_singleton] at h
  | HI e l ih => {
    simp only [coe_toMultiset, Multiset.coe_eq_singleton, List.cons.injEq] at h
    simp only [h]
  }
}

variable [ DecidableEq α ]
theorem toFinset_eq_singleton_iff ( nl : Necklace α )
: nl.toFinset = {a} ↔ ∃ n > 0, nl = List.replicate n a := by {
  constructor <;> intro h
  on_goal 2 =>
    obtain ⟨n, hn₀, hn⟩ := h
    simp only [hn, coe_toFinset]
    refine List.toFinset_replicate_of_ne_zero <| Nat.not_eq_zero_of_lt hn₀
  induction nl with
  | H0 =>
    simp only [nil_toFinset] at h; symm at h
    rw [@Finset.eq_empty_iff_forall_not_mem] at h
    simp only [Finset.mem_singleton, forall_eq] at h
  | HI e l ih => {
    simp only [coe_toFinset, List.toFinset_cons] at h
    simp only [coe_toFinset, gt_iff_lt, coe_eq_coe] at ih
    rw [@Finset.eq_singleton_iff_nonempty_unique_mem] at h
    simp only [Finset.insert_nonempty, Finset.mem_insert, List.mem_toFinset, forall_eq_or_imp,
      true_and] at h
    simp only [h.left, true_and, gt_iff_lt, coe_eq_coe] at *
    clear ih
    use l.length + 1
    simp only [lt_add_iff_pos_left, add_pos_iff, Nat.lt_one_iff, pos_of_gt, or_true, true_and]
    convert List.IsNecklace.refl _ using 1
    rw [add_comm]
    rw [@List.replicate_add]
    simp only [List.replicate_one, List.cons_append, List.nil_append, List.cons.injEq, true_and]
    rw [← List.eq_replicate_of_mem h]
  }
}
theorem eq_singleton_of_toFinset_eq_singleton_of_length_eq_one ( nl : Necklace α )
: nl.toFinset = {a} -> nl.length = 1 -> nl = [a] := by {
  intro h hl
  rw [@toFinset_eq_singleton_iff] at h
  obtain ⟨n, hn₀, hn⟩ := h; subst nl
  simp only [length_coe, List.length_replicate] at hl; subst n
  simp only [List.replicate_one]
}

theorem eq_doubleton_of_toFinset_eq_doubleton_of_length_eq_two ( nl : Necklace α )
: nl.toFinset = {a, b} -> nl.length = 2 -> nl = [a, b] := by {
  intro h hl
  induction nl with
  | H0 => simp only [length_nil, OfNat.zero_ne_ofNat] at hl
  | HI e l ih => {
    clear ih
    simp only [length_coe, List.length_cons, Nat.reduceEqDiff] at hl
    simp only [coe_toFinset, List.toFinset_cons] at h
    rw [@Finset.ext_iff] at h
    simp only [Finset.mem_insert, List.mem_toFinset, Finset.mem_singleton] at h
    have h1 := h e
    simp only [true_or, true_iff] at h1
    rw [@List.length_eq_one] at hl
    obtain ⟨e', he'⟩ := hl; subst l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have h2 := h e'
    simp only [or_true, true_iff] at h2
    rcases h1 with h1 | h1 <;> subst e <;> rcases h2 with h2 | h2 <;> subst e'
    · haveI := h b
      simp only [or_self, or_true, iff_true] at this
      subst b; rfl
    · rfl
    · refine coe_eq_coe.mpr ?_; use .r 1
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, DihedralGroup.act_r]
      rfl
    · haveI := h a
      simp only [or_self, true_or, iff_true] at this
      subst b; rfl
  }
}
theorem eq_tripleton_of_toFinset_eq_tripleton_of_length_eq_three_of_ne ( nl : Necklace α )
: (a ≠ b) -> (a ≠ c) -> (b ≠ c) ->
nl.toFinset = {a, b, c} -> nl.length = 3 -> nl = [a, b, c] := by {
  intro hab hac hbc
  intro h hl
  induction nl with
  | H0 => simp only [length_nil, OfNat.zero_ne_ofNat] at hl
  | HI e l ih => {
    clear ih
    simp only [length_coe, List.length_cons, Nat.reduceEqDiff] at hl
    simp only [coe_toFinset, List.toFinset_cons] at h
    rw [@Finset.ext_iff] at h
    simp only [Finset.mem_insert, List.mem_toFinset, Finset.mem_singleton] at h
    have h1 := h e
    simp only [true_or, true_iff] at h1
    rw [@List.length_eq_two] at hl
    obtain ⟨e', e'', he'⟩ := hl; subst l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have h2 := h e'
    simp only [true_or, or_true, true_iff] at h2
    have h3 := h e''
    simp only [or_true, true_iff] at h3
    rcases h1 with h1 | h1 | h1 <;> subst e
    <;> rcases h2 with h2 | h2 | h2 <;> subst e'
    <;> rcases h3 with h3 | h3 | h3 <;> subst e''
    <;> conv at h => ext e
    · haveI := h b
      simp only [hab.symm, or_self, true_or, or_true, iff_true] at this
    · haveI := h c
      simp only [hac.symm, hbc.symm, or_self, or_true, iff_true] at this
    · haveI := h b
      simp only [hab.symm, hbc, or_self, or_false, or_true, iff_true] at this
    · haveI := h c
      simp only [hac.symm, hbc.symm, or_self, or_true, iff_true] at this
    · haveI := h c
      simp only [hac.symm, hbc.symm, or_self, or_true, iff_true] at this
    · rfl
    · haveI := h b
      simp only [hab.symm, hbc, or_self, or_false, or_true, iff_true] at this
    · rw [@coe_eq_coe]
      use .sr 1; rfl
    · haveI := h b
      simp only [hab.symm, hbc, or_self, or_false, or_true, iff_true] at this
    · haveI := h c
      simp only [hbc.symm, hac.symm, or_self, or_true, iff_true] at this
    · haveI := h c
      simp only [hbc.symm, hac.symm, or_self, or_true, iff_true] at this
    · rw [@coe_eq_coe]
      use .sr 2; rfl
    · haveI := h c
      simp only [hbc.symm, hac.symm, or_self, or_true, iff_true] at this
    · haveI := h c
      simp only [hbc.symm, or_self, hac.symm, or_true, iff_true] at this
    · haveI := h a
      simp only [hab, hac, or_self, or_false, iff_true] at this
    · rw [@coe_eq_coe]
      use .r 2; rfl
    · haveI := h a
      simp only [hab, hac, or_self, or_false, iff_true] at this
    · haveI := h a
      simp only [hab, hac, or_self, or_false, iff_true] at this
    · haveI := h b
      simp only [hbc, hab.symm, or_self, or_false, or_true, iff_true] at this
    · rw [@coe_eq_coe]
      use .r 1; rfl
    · haveI := h b
      simp only [hbc, hab.symm, or_self, or_false, or_true, iff_true] at this
    · rw [@coe_eq_coe]
      use .sr 0; rfl
    · haveI := h a
      simp only [hac, hab, or_self, or_false, iff_true] at this
    · haveI := h a
      simp only [hac, hab, or_self, or_false, iff_true] at this
    · haveI := h b
      simp only [hbc, hab.symm, or_self, or_false, or_true, iff_true] at this
    · haveI := h a
      simp only [hac, hab, or_self, or_false, iff_true] at this
    · haveI := h a
      simp only [hac, or_self, hab, or_false, iff_true] at this
  }
}

nonrec def isNeighbor : ∀ (s : Necklace α) (_hs : Nodup s)
{x : α} (_hx : x ∈ s) {y : α} (_hy : y ∈ s), Prop := λ s =>
  Quot.hrecOn (motive := fun (s : Necklace α) => ∀ (_hs : Nodup s)
  (x : α) (_hx : x ∈ s) (y : α) (_hy : y ∈ s), Prop) s
  (fun l _hn x hx y hy => List.isNeighbor l hx hy) <| by {
    intro l₁ l₂ h
    refine Function.hfunext ?_ ?_
    · exact propext h.nodup_iff
    intro h₁ h₂ _he
    refine Function.hfunext rfl ?_
    intro x x' hxx'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hxx']
      exact h.mem_iff
    intro hx hx' hhxhx'
    refine Function.hfunext rfl ?_
    intro y y' hyy'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hyy']
      exact h.mem_iff
    intro hy hy' hhyhy'
    refine heq_of_eq ?_
    beta_reduce
    rw [@Aesop.BuiltinRules.heq_iff_eq] at hxx'; subst x'
    rw [@Aesop.BuiltinRules.heq_iff_eq] at hyy'; subst y'
    exact List.isNecklace_isNeighbors_iff h h₁ hx hy
  }
nonrec def betweenNeighbor : ∀ (s : Necklace α) (_hs : Nodup s)
{x : α} (_hx : x ∈ s) {y : α} (_hy : y ∈ s) {z : α} (_hz : z ∈ s), Prop := λ s =>
  Quot.hrecOn (motive := fun (s : Necklace α) => ∀ (_hs : Nodup s)
  (x : α) (_hx : x ∈ s) (y : α) (_hy : y ∈ s) (z : α) (_hz : z ∈ s), Prop) s
  (fun l _hn x hx y hy z hz => List.betweenNeighbor l hx hy hz) <| by {
    intro l₁ l₂ h
    refine Function.hfunext ?_ ?_
    · exact propext h.nodup_iff
    intro h₁ h₂ _he
    refine Function.hfunext rfl ?_
    intro x x' hxx'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hxx']
      exact h.mem_iff
    intro hx hx' hhxhx'
    refine Function.hfunext rfl ?_
    intro y y' hyy'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hyy']
      exact h.mem_iff
    intro hy hy' hhyhy'
    refine Function.hfunext rfl ?_
    intro z z' hzz'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hzz']
      exact h.mem_iff
    intro hz hz' hhzhz'
    beta_reduce
    refine heq_of_eq ?_
    rw [@Aesop.BuiltinRules.heq_iff_eq] at hxx'; subst x'
    rw [@Aesop.BuiltinRules.heq_iff_eq] at hyy'; subst y'
    rw [@Aesop.BuiltinRules.heq_iff_eq] at hzz'; subst z'
    exact List.isNecklace_betweenNeighbor_iff h h₁ hx hy hz
  }
nonrec def neighbors : ∀ (s : Necklace α) (_hs : Nodup s) {x : α} (_hx : x ∈ s), Finset α := fun s =>
  Quot.hrecOn (motive := fun (s : Necklace α) => ∀ (_hs : Necklace.Nodup s) (x : α) (_hx : x ∈ s), Finset α) s
  (fun l _hn x hx => List.neighbors l x hx) fun l₁ l₂ h =>
    Function.hfunext (propext h.nodup_iff) fun h₁ h₂ _he =>
      Function.hfunext rfl fun x y hxy =>
        Function.hfunext (propext (by rw [eq_of_heq hxy]; simpa [eq_of_heq hxy] using h.mem_iff))
  fun hm hm' he' => heq_of_eq
    (by rw [heq_iff_eq] at hxy; subst x; simpa using List.isNecklace_neighbors_eq h h₁ _)
def remove_between_neighbors : ∀ (s : Necklace α) (hs : Nodup s)
{x : α} (hx : x ∈ s) {y : α} (hy : y ∈ s) {z : α} (hz : z ∈ s)
(_hxyz : betweenNeighbor s hs hx hy hz), Necklace α := λ s =>
Quot.hrecOn (motive := fun (s : Necklace α) => ∀ (hs : Nodup s)
  (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) (z : α) (hz : z ∈ s)
  (_hxy : betweenNeighbor s hs hx hy hz), Necklace α) s
  (fun l _hn x hx y hy z hz hxyz => l.erase y) <| by {
    intro l₁ l₂ h
    refine Function.hfunext ?_ ?_
    · exact propext h.nodup_iff
    intro h₁ h₂ _he
    refine Function.hfunext rfl ?_
    intro x x' hxx'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hxx']
      exact h.mem_iff
    intro hx hx' hhxhx'
    refine Function.hfunext rfl ?_
    intro y y' hyy'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hyy']
      exact h.mem_iff
    intro hy hy' hhyhy'
    refine Function.hfunext rfl ?_
    intro z z' hzz'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hzz']
      exact h.mem_iff
    intro hz hz' hhzhz'
    rw [@Aesop.BuiltinRules.heq_iff_eq] at hxx' hyy' hzz'
    subst x' y' z'
    refine Function.hfunext ?_ ?_
    · congr 1
      simp only [mk_eq_coe, coe_eq_coe]; exact h
    intro hxyz hxyz' hhxyzhxyz'
    apply heq_of_eq
    beta_reduce
    clear hhxyzhxyz' hxyz' hxyz hhzhz' hz' hz hhxhx' hx' hx
    clear x z hhyhy' _he s
    simp only [mk_eq_coe, nodup_coe_iff, mem_coe_iff] at h₁ h₂ hy hy'
    change l₁ ~rf l₂ at h
    refine coe_eq_coe.mpr ?_
    exact List.isNecklace.erase_of_nodup h h₁ h₂
  }
def remove_of_nodup : ∀ (s : Necklace α) (_hs : Nodup s) (x : α) (_hx : x ∈ s),
Necklace α := λ s => Quot.hrecOn (motive := fun (s : Necklace α) => ∀ (hs : Nodup s)
  (x : α) (hx : x ∈ s), Necklace α) s (λ l _hn x _hx => l.erase x) (by {
    intro l₁ l₂ h
    refine Function.hfunext ?_ ?_
    · exact propext h.nodup_iff
    intro h₁ h₂ _he
    refine Function.hfunext rfl ?_
    intro x x' hxx'
    refine Function.hfunext ?_ ?_
    · refine propext ?_
      rw [eq_of_heq hxx']
      exact h.mem_iff
    intro hx hx' hhxhx'
    rw [@Aesop.BuiltinRules.heq_iff_eq] at hxx'
    subst x'
    beta_reduce
    refine heq_of_eq ?_
    clear hhxhx' _he
    simp only [mk_eq_coe, mem_coe_iff, nodup_coe_iff] at hx hx' h₁ h₂
    refine coe_eq_coe.mpr ?_
    change l₁ ~rf l₂ at h
    exact List.isNecklace.erase_of_nodup h h₁ h₂
  })
@[simp] theorem coe_isNeighbor (l : List α) (hl : l.Nodup)
(x : α) (hx : x ∈ l) (y : α) (hy : y ∈ l)
: (↑l : Necklace α).isNeighbor hl hx hy = l.isNeighbor hx hy := by rfl
@[simp] theorem coe_betweenNeighbor (l : List α) (hl : l.Nodup)
{x : α} (hx : x ∈ l) {y : α} (hy : y ∈ l) {z : α} (hz : z ∈ l)
: (↑l : Necklace α).betweenNeighbor hl hx hy hz = l.betweenNeighbor hx hy hz := by rfl
@[simp] theorem coe_neighbors (l : List α) (hl : l.Nodup) (x : α) (hx : x ∈ l)
: (↑l : Necklace α).neighbors hl hx = l.neighbors x hx := by rfl
@[simp] theorem coe_remove_between_neighbors (l : List α) (hl : l.Nodup)
{x : α} (hx : x ∈ l) {y : α} (hy : y ∈ l) {z : α} (hz : z ∈ l)
(hxyz : l.betweenNeighbor hx hy hz)
: (↑l : Necklace α).remove_between_neighbors hl hx hy hz hxyz = l.erase y := by rfl
theorem card_neighbors_eq_two_of_three_le_length
(s : Necklace α) (hs : Nodup s) (x : α) (hx : x ∈ s)
: 3 ≤ s.length -> (s.neighbors hs hx).card = 2 := by {
  intro hsl
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, length_coe, coe_neighbors] at hs hx hsl ⊢
  change (l.neighbors x hx).card = 2
  rename_i hx'; clear hx'
  unfold List.neighbors
  refine Finset.card_pair ?_
  rw [@List.mem_iff_getElem] at hx
  obtain ⟨i, hi, hx⟩ := hx
  subst x
  rw [List.next_getElem l hs i hi, List.prev_getElem l hs i hi]
  rw [@List.nodup_iff_getElem_ne_getElem] at hs
  apply hs
  intro nh
  zify [show l.length ≥ 1 by omega] at nh
  rw [← ZMod.intCast_eq_intCast_iff'] at nh
  revert nh; simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_sub,
    CharP.cast_eq_zero, zero_sub, add_right_inj, imp_false]
  rw [← add_left_inj 1]; simp only [neg_add_cancel]
  rw [@one_add_one_eq_two]
  refine ZMod.val_pos.mp ?_
  generalize l.length = len at hsl ⊢
  match len with | len + 3 => {
  unfold ZMod; simp only [gt_iff_lt]
  simp only [ZMod.val, Fin.val_two, Nat.ofNat_pos]
}}
theorem card_neighbors_eq_two_of_length_le_two
(s : Necklace α) (hs : Nodup s) (x : α) (hx : x ∈ s)
: s.length ≤ 2 -> (s.neighbors hs hx).card = 1 := by {
  intro hsl
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, length_coe, coe_neighbors] at hs hx hsl ⊢
  change (l.neighbors x hx).card = 1
  rename_i hx'; clear hx'
  unfold List.neighbors
  rw [show l.next x hx = l.prev x hx from ?_]
  simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton]
  rw [@List.mem_iff_getElem] at hx
  obtain ⟨i, hi, hx⟩ := hx
  subst x
  rw [List.next_getElem l hs i hi, List.prev_getElem l hs i hi]
  rw [@List.nodup_iff_getElem_ne_getElem] at hs
  congr 1
  have hsl' : l.length > 0 := List.length_pos_of_mem hx
  clear hs hx
  generalize l.length = len at *
  interval_cases len
  · simp only [Nat.add_mod_right, tsub_self, add_zero]
  · simp only [Nat.add_one_sub_one]
}
theorem card_neighbors_eq_one_or_two
(s : Necklace α) (hs : Nodup s) (x : α) (hx : x ∈ s)
: (s.neighbors hs hx).card = 1 ∨ (s.neighbors hs hx).card = 2 := by {
  induction' s using Quotient.inductionOn with l
  simp only [mk''_eq_coe, coe_neighbors]
  unfold List.neighbors; simp only [Finset.card_pair_eq_one_or_two]
}

def neighbors_rel (s : Necklace α) (hs : Nodup s) (x : α) (hx : x ∈ s)
(r : α -> α -> Prop) : Prop := by {
  have hS := card_neighbors_eq_one_or_two s hs x hx
  set S := s.neighbors hs hx
  exact hS.by_cases (λ hS => by {
    rw [@Finset.card_eq_one] at hS
    have hS' := hS.choose_spec
    set e := hS.choose
    exact r e e
  }) (λ hS => by {
    rw [@Finset.card_eq_two] at hS
    have hS' := hS.choose_spec.choose_spec
    set y := hS.choose_spec.choose
    set x := hS.choose
    exact r x y ∨ r y x
  })
}
def neighbors_comm_rel (s : Necklace α) (hs : Nodup s) {x : α} (hx : x ∈ s)
(r : α -> α -> Prop) : Prop := by {
  have hS := card_neighbors_eq_one_or_two s hs x hx
  set S := s.neighbors hs hx
  exact hS.by_cases (λ hS => by {
    rw [@Finset.card_eq_one] at hS
    have hS' := hS.choose_spec
    set e := hS.choose
    exact r e e
  }) (λ hS => by {
    rw [@Finset.card_eq_two] at hS
    have hS' := hS.choose_spec.choose_spec
    set y := hS.choose_spec.choose
    set x := hS.choose
    exact r x y ∧ r y x
  })
}
@[simp] theorem coe_neighbors_comm_rel ( l : List α ) ( hl : l.Nodup ) {x : α} (hx : x ∈ l)
: (↑l : Necklace α).neighbors_comm_rel hl hx r
= (r (l.next x hx) (l.prev x hx) ∧ r (l.prev x hx) (l.next x hx))
:= by {
  classical
  unfold neighbors_comm_rel
  set hS := card_neighbors_eq_one_or_two (↑l : Necklace α) hl x hx
  set S := (↑l : Necklace α).neighbors hl hx with hS_def
  change hS.by_cases (λ hS => by {
    rw [@Finset.card_eq_one] at hS
    have hS' := hS.choose_spec
    set e := hS.choose
    exact r e e
  }) (λ hS => by {
    rw [@Finset.card_eq_two] at hS
    have hS' := hS.choose_spec.choose_spec
    set y := hS.choose_spec.choose
    set x := hS.choose
    exact r x y ∧ r y x
  }) = (r (l.next x hx) (l.prev x hx) ∧ r (l.prev x hx) (l.next x hx))
  unfold Or.by_cases
  split_ifs with hS
  · set hS' := Finset.card_eq_one.eq ▸ hS
    change r (hS'.choose) (hS'.choose)
    = (r (l.next x hx) (l.prev x hx) ∧ r (l.prev x hx) (l.next x hx))
    set e := hS'.choose with he
    replace hS' := hS'.choose_spec
    rw [← he] at hS'
    simp only [coe_neighbors] at hS_def
    unfold List.neighbors at hS_def
    rw [hS'] at hS_def
    rw [@Finset.ext_iff] at hS_def
    have he' := hS_def (l.next x hx)
    have he'' := hS_def (l.prev x hx)
    simp only [Finset.mem_singleton, Finset.mem_insert, true_or, iff_true, or_true] at he' he''
    simp only [he', he'', and_self]
  · rename_i hS1 hS2
    set hS3 : S.card = 2 := Or.resolve_left hS2 hS
    beta_reduce
    set hS4 : ∃ x y, x ≠ y ∧ S = {x, y}
      := Eq.mp (congrArg (fun _a => _a) (propext Finset.card_eq_two)) hS3
    set hS' := hS4.choose_spec.choose_spec
    set y' := hS4.choose_spec.choose with hy'
    set x' := hS4.choose with hx'
    simp only [ne_eq, ← hx', ← hy']
    change (r x' y' ∧ r y' x')
    = (r (l.next x hx) (l.prev x hx) ∧ r (l.prev x hx) (l.next x hx))
    clear_value x' y'; clear hx' hy'
    simp only [coe_neighbors] at hS_def
    unfold List.neighbors at hS_def
    rw [hS'.right] at hS_def
    replace hS' := hS'.left
    rw [@Finset.ext_iff] at hS_def
    have hxy1 := hS_def (l.next x hx)
    have hxy2 := hS_def (l.prev x hx)
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, iff_true, or_true] at hxy1 hxy2
    have h' : l.next x hx ≠ l.prev x hx := by {
      intro nh; simp only [Finset.mem_insert, Finset.mem_singleton, nh,
        Finset.insert_eq_of_mem] at hS_def
      have nh1 := hS_def x'
      have nh2 := hS_def y'
      simp only [true_or, true_iff, or_true] at nh1 nh2
      subst x' y'
      simp only [ne_eq, not_true_eq_false] at hS'
    }
    rcases hxy1 with rfl | rfl <;> rcases hxy2 with hxy2 | hxy2
    · simp only [hxy2, ne_eq, not_true_eq_false] at h'
    · subst y'; rfl
    · subst x'; rw [and_comm]
    · simp only [hxy2, ne_eq, not_true_eq_false] at h'
}

theorem neighbors_subset (s : Necklace α) (hs : Nodup s) {e : α} (he : e ∈ s)
: s.neighbors hs he ⊆ s.toFinset := by {
  induction' s using Quotient.inductionOn with l
  simp only [mk''_eq_coe, coe_neighbors, coe_toFinset]
  unfold List.neighbors
  intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · simp only [List.mem_toFinset]; exact List.next_mem l e (id (Eq.refl ↑l) ▸ Eq.refl e ▸ he)
  · simp only [List.mem_toFinset]; exact List.prev_mem l e (id (Eq.refl ↑l) ▸ Eq.refl e ▸ he)
}
theorem neighbors_eq_of_betweenNeighbor ( s : Necklace α ) ( hs : Nodup s )
{ x : α } ( hx : x ∈ s ) { y : α } ( hy : y ∈ s ) { z : α } ( hz : z ∈ s )
: s.betweenNeighbor hs hx hy hz -> s.neighbors hs hy = {x, z} := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor,
    coe_neighbors] at hs hx hy hz ⊢
  intro h
  unfold List.betweenNeighbor at h
  unfold List.neighbors
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rw [Finset.pair_comm]; congr 1
    exact List.prev_next l hs x hx
  · congr 2
    exact List.prev_next l hs z hz
}
theorem exist_neighbors (s : Necklace α) (hs : Nodup s) (e : α) (he : e ∈ s)
: ∃ᵉ (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s), s.betweenNeighbor hs hx he hy := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor] at hs he ⊢
  set x := l.next e he; set y := l.prev e he
  use x, List.next_mem l e he, y, List.prev_mem l e he
  unfold List.betweenNeighbor
  simp only [and_true, x, y]; right
  exact List.next_prev l hs e he
}
theorem exist_same_neighbors (s1 s2: Necklace α) (hs1 : Nodup s1)
(hs2 : s1 = s2) (e : α) (he : e ∈ s1)
: ∃ᵉ (x : α) (hx : x ∈ s1) (y : α) (hy : y ∈ s1)
, s1.betweenNeighbor hs1 hx he hy ∧
s2.betweenNeighbor (hs2 ▸ hs1) (hs2 ▸ hx) (hs2 ▸ he) (hs2 ▸ hy) := by {
  induction' s1 using Quotient.inductionOn' with l1
  induction' s2 using Quotient.inductionOn' with l2
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_eq_coe,
    coe_betweenNeighbor] at hs1 he hs2 ⊢
  set x := l1.next e he; set y := l1.prev e he
  use x, List.next_mem l1 e he, y, List.prev_mem l1 e he
  unfold List.betweenNeighbor
  constructor
  · simp only [and_true, x, y]; right
    exact List.next_prev l1 hs1 e he
  · rw [@List.isNecklace_iff'] at hs2
    obtain ⟨n, hn⟩ := hs2
    rcases hn with hn | hn
    · right
      simp only [← hn]
      simp only [hs1, List.next_rotate_of_nodup]
      simp only [and_true, y, x]
      exact List.next_prev l1 hs1 e he
    · left; rw [← @List.reverse_eq_iff] at hn
      simp only [← hn]
      rw [List.next_reverse_rotate_of_nodup l1 hs1]
      rw [List.next_reverse_rotate_of_nodup l1 hs1]
      simp only [and_true, x, y]
      exact List.prev_next l1 hs1 e he
}
theorem exist_diff_neighbors (s : Necklace α) (hs : Nodup s)
(e : α) (he : e ∈ s) (hsl : 3 ≤ s.length)
: ∃ᵉ (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s), s.betweenNeighbor hs hx he hy ∧ x ≠ y
:= by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, length_coe, mem_coe_iff, coe_betweenNeighbor, ne_eq] at hs hsl he ⊢
  set x := l.next e he; set y := l.prev e he
  use x, List.next_mem l e he, y, List.prev_mem l e he
  unfold List.betweenNeighbor
  constructor
  · simp only [and_true, x, y]; right
    exact List.next_prev l hs e he
  simp only [x, y]
  rw [@List.mem_iff_getElem] at he
  obtain ⟨i, hi, hx⟩ := he
  subst e
  rw [List.next_getElem l hs i hi, List.prev_getElem l hs i hi]
  rw [@List.nodup_iff_getElem_ne_getElem] at hs
  apply hs
  intro nh
  zify [show l.length ≥ 1 by omega] at nh
  rw [← ZMod.intCast_eq_intCast_iff'] at nh
  revert nh; simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_sub,
    CharP.cast_eq_zero, zero_sub, add_right_inj, imp_false]
  rw [← add_left_inj 1]; simp only [neg_add_cancel]
  rw [@one_add_one_eq_two]
  refine ZMod.val_pos.mp ?_
  generalize l.length = len at hsl ⊢
  match len with | len + 3 => {
  unfold ZMod; simp only [gt_iff_lt]
  simp only [ZMod.val, Fin.val_two, Nat.ofNat_pos]
}}

@[symm] theorem isNeighbor.symm {s : Necklace α} {hs : Nodup s}
{hx : x ∈ s} {hy : y ∈ s}
: s.isNeighbor hs hx hy -> s.isNeighbor hs hy hx := by {
  induction' s using Quotient.inductionOn' with l
  exact Or.symm
}
theorem betweenNeighbor.ne_left_of_two_le_length (s : Necklace α ) ( hs : Nodup s )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s )
( hxyz : s.betweenNeighbor hs hx hy hz ) ( hsl : 2 ≤ s.length ) : y ≠ x := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor,
    length_coe] at hs hx hy hz hxyz hsl
  unfold List.betweenNeighbor at hxyz
  rcases hxyz with hxyz | hxyz
  · simp only [← hxyz.left, ne_eq]
    exact List.next_ne_self_of_nodup_of_two_le_length l hs hsl hx
  · simp only [← hxyz.right, ne_eq]
    apply Ne.symm
    exact List.next_ne_self_of_nodup_of_two_le_length l hs hsl hy
}
theorem betweenNeighbor.ne_right_of_two_le_length (s : Necklace α ) ( hs : Nodup s )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s )
( hxyz : s.betweenNeighbor hs hx hy hz ) ( hsl : 2 ≤ s.length ) : y ≠ z := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor,
    length_coe] at hs hx hy hz hxyz hsl
  unfold List.betweenNeighbor at hxyz
  rcases hxyz with hxyz | hxyz
  · simp only [← hxyz.right, ne_eq]
    apply Ne.symm
    exact List.next_ne_self_of_nodup_of_two_le_length l hs hsl hy
  · simp only [← hxyz.left, ne_eq]
    exact List.next_ne_self_of_nodup_of_two_le_length l hs hsl hz
}
theorem betweenNeighbor.isNeighbor_left (s : Necklace α ) ( hs : Nodup s )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s )
( hxyz : s.betweenNeighbor hs hx hy hz ) : s.isNeighbor hs hx hy := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor,
    coe_isNeighbor] at hs hx hy hz hxyz ⊢
  unfold List.betweenNeighbor at hxyz
  unfold List.isNeighbor
  rcases hxyz with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · simp only [true_or]
  · simp only [or_true]
}
theorem betweenNeighbor.isNeighbor_right (s : Necklace α ) ( hs : Nodup s )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s )
( hxyz : s.betweenNeighbor hs hx hy hz ) : s.isNeighbor hs hy hz := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor,
    coe_isNeighbor] at hs hx hy hz hxyz ⊢
  unfold List.betweenNeighbor at hxyz
  unfold List.isNeighbor
  rcases hxyz with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · simp only [true_or]
  · simp only [or_true]
}
theorem neighbors_comm_rel_of_betweenNeighbor ( s : Necklace α ) ( hs : Nodup s )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s )
( hxyz : s.betweenNeighbor hs hx hy hz )
( r : α -> α -> Prop ) ( hr : r x z ∧ r z x )
: s.neighbors_comm_rel hs hy r := by {
  induction' s using Quotient.inductionOn' with l

  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor] at hs hx hy hz hxyz ⊢
  simp only [coe_neighbors_comm_rel]
  unfold List.betweenNeighbor at hxyz
  rcases hxyz with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · simp only [hs, List.prev_next, hr, and_self]
  · simp only [hs, List.prev_next, hr, and_self]
}
@[simp] theorem length_remove_between_neighbors ( s : Necklace α ) ( hs : Nodup s )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s )
( hxyz : s.betweenNeighbor hs hx hy hz )
: (s.remove_between_neighbors hs hx hy hz hxyz).length = s.length - 1 := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor,
    coe_remove_between_neighbors, length_coe] at hs hx hy hz hxyz ⊢
  exact List.length_erase_of_mem hy
}

@[simp] theorem remove_between_neighbors_toFinset
( s : Necklace α ) ( hs : Nodup s )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s ) ( hxyz : s.betweenNeighbor hs hx hy hz )
: (s.remove_between_neighbors hs hx hy hz hxyz).toFinset = s.toFinset.erase y := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor] at hs hx hy hz hxyz
  simp only [mk''_eq_coe, coe_remove_between_neighbors, coe_toFinset]
  ext a; simp only [List.mem_toFinset, Finset.mem_erase, ne_eq]
  simp_all only [mk''_eq_coe, nodup_coe_iff]
  apply Iff.intro
  · intro a_1
    apply And.intro
    · apply Aesop.BuiltinRules.not_intro
      intro a_2
      subst a_2
      rw [propext (List.Nodup.mem_erase_iff hs)] at a_1
      simp only [ne_eq, not_true_eq_false, false_and] at a_1
    · rw [propext (List.Nodup.mem_erase_iff hs)] at a_1
      exact a_1.right
  · intro a_1
    simp_all only [ne_eq, not_false_eq_true, List.mem_erase_of_ne]
}
theorem Chain.rel_of_isNeighbor ( s : Necklace α ) ( hs : Nodup s )
( r : α -> α -> Prop ) ( hx : x ∈ s ) ( hy : y ∈ s )
( hxy : s.isNeighbor hs hx hy ) ( hsr : s.Chain r )
: r x y ∨ r y x := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_isNeighbor] at hs hx hy hxy hsr
  rw [@chain_coe_iff] at hsr
  unfold List.isNeighbor at hxy
  rcases hsr with hsr | hsr <;> rcases hxy with rfl | rfl
  · rw [Cycle.chain_iff_forall_rel_next (↑l) ‹_› r] at hsr
    exact Or.inl <| hsr x hx
  · rw [Cycle.chain_iff_forall_rel_next (↑l) ‹_› r] at hsr
    exact Or.inr <| hsr y hy
  · rw [Cycle.chain_iff_forall_rel_prev (↑l.reverse) (by simp [hs]) r] at hsr
    simp only [Cycle.mem_coe_iff, List.mem_reverse] at hsr
    right; convert hsr x hx
    simp only [← Cycle.reverse_coe, Cycle.prev_reverse_eq_next']
    rfl
  · rw [Cycle.chain_iff_forall_rel_prev (↑l.reverse) (by simp [hs]) r] at hsr
    simp only [Cycle.mem_coe_iff, List.mem_reverse] at hsr
    left; convert hsr y hy
    simp only [← Cycle.reverse_coe, Cycle.prev_reverse_eq_next']
    rfl
}
theorem neighbors_comm_rel.chain_remove_between_neighbors
( s : Necklace α ) ( hs : Nodup s )
( r : α -> α -> Prop )
( hx : x ∈ s ) ( hy : y ∈ s ) ( hz : z ∈ s )
( hsr : s.Chain r ) ( hr : s.neighbors_comm_rel hs hy r )
( hxyz : s.betweenNeighbor hs hx hy hz )
: (s.remove_between_neighbors hs hx hy hz hxyz).Chain r := by {
  induction' s using Quotient.inductionOn' with l
  simp only [mk''_eq_coe, nodup_coe_iff, mem_coe_iff, coe_betweenNeighbor,
    coe_remove_between_neighbors] at hs hx hy hz hsr hr hxyz ⊢
  rw [@coe_neighbors_comm_rel] at hr
  unfold List.betweenNeighbor at hxyz
  rw [@chain_coe_iff] at hsr ⊢
  rcases hsr with hsr | hsr <;> [left; right]
  · rw [Cycle.chain_iff_forall_rel_next (↑l) ‹_› r] at hsr
    rw [Cycle.chain_iff_forall_rel_next _ (by {
      simp only [Cycle.nodup_coe_iff]; exact List.Nodup.erase y hs
    })]
    change ∀ᵉ (x : α) (hx : x ∈ l.erase y), r x ((l.erase y).next x hx)
    change ∀ᵉ (x : α) (hx : x ∈ l), r x (l.next x hx) at hsr
    intro e he
    rw [List.Nodup.mem_erase_iff hs] at he
    obtain ⟨hxy, he⟩ := he
    rw [@List.mem_iff_getElem] at he
    obtain ⟨i, hi, he⟩ := he
    rw [@List.mem_iff_getElem] at hy
    obtain ⟨j, hj, hy⟩ := hy
    have hij : i ≠ j := by {
      rintro rfl; simp only [← he, ← hy, ne_eq, not_true_eq_false] at hxy
    }
    rw [List.next_eq_getElem_idxOf _ (List.Nodup.erase y hs)]
    have hi' : i < j - 1 ∨ i = j - 1 ∨ i > j := by {
      have hi' : i < j - 1 ∨ i = j - 1 ∨ i > j - 1 := Nat.lt_trichotomy i (j - 1)
      revert hi'
      simp only [← or_assoc]
      intro hi'
      rcases hi' with hi' | hi'
      · simp only [hi', gt_iff_lt, true_or]
      right
      omega
    }
    have hly : l.erase y = l.eraseIdx j := by {
      refine List.erase_eq_eraseIdx_of_idxOf l y j ?_
      simp only [← hy]; exact List.idxOf_getElem hs j hj
    }
    simp only [hly, List.length_eraseIdx_of_lt hj]
    rcases hi' with hi' | hi' | hi'
    · simp only [show List.idxOf e (l.eraseIdx j) = i by {
        rw [show e = (l.eraseIdx j)[i]'(by {
          rw [List.length_eraseIdx_of_lt hj]; omega
        }) by {
          rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by omega)]
          rw [he]
        }, List.idxOf_getElem]
        exact List.Nodup.eraseIdx j hs
      }]
      haveI := hsr e (by exact List.mem_of_getElem he)
      convert this
      rw [List.next_eq_getElem_idxOf _ hs, List.getElem_eraseIdx_of_lt _ _ _ _ (by {
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      })]
      congr 1
      rw [Nat.mod_eq_of_lt (by omega), ← he, List.idxOf_getElem hs,
      Nat.mod_eq_of_lt (by omega)]
    · nth_rw 1 [show e = l.prev y ‹_› by {
        rw [List.prev_eq_getElem_idxOf _ hs]
        simp only [← hy, List.idxOf_getElem hs]
        simp only [show (j + (l.length - 1)) % l.length = j - 1 by {
          rw [← Nat.mod_eq_of_lt (a := j - 1) (b := l.length) (by omega)]
          zify [show l.length ≥ 1 by omega, show j ≥ 1 by omega]
          rw [← ZMod.intCast_eq_intCast_iff']
          simp only [Int.cast_add, Int.cast_natCast, Int.cast_sub, CharP.cast_eq_zero, Int.cast_one,
            zero_sub]
          rw [@Mathlib.Tactic.RingNF.add_neg]
        }]
        subst e i; rfl
      }]
      simp only [show List.idxOf e (l.eraseIdx j) = i by {
        rw [show e = (l.eraseIdx j)[i]'(by {
          rw [List.length_eraseIdx_of_lt hj]; omega
        }) by {
          rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by omega)]
          rw [he]
        }]
        rw [List.idxOf_getElem]
        exact List.Nodup.eraseIdx j hs
      }]

      by_cases hl' : j < l.length - 1
      · simp only [show (i + 1) % (l.length - 1) = i + 1 by {
          rw [Nat.mod_eq_of_lt]
          omega
        }]
        simp only [show i + 1 = j by omega]
        rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by omega)]
        haveI : r (l.prev y ‹_›) (l[(j + 1) % l.length]'(by {
          refine Nat.mod_lt (j + 1) ?_; exact List.length_pos_of_mem hx
        })) := by {
          rw [show j = List.idxOf y l by {
            simp only [← hy]
            rw [List.idxOf_getElem hs]
          }]
          rw [← List.next_eq_getElem_idxOf l hs ‹_›]
          exact hr.right
        }
        convert this using 1
        congr 1
        rw [Nat.mod_eq_of_lt]
        omega
      · replace hl' : j = l.length - 1 := by {
          omega
        }
        simp only [show i + 1 = j by omega]
        simp only [← hl', Nat.mod_self]
        rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by {
          omega
        })]
        convert hr.right
        rw [List.next_eq_getElem_idxOf _ hs]
        congr 1
        rw [← Nat.mod_self l.length]
        congr 1
        simp only [← hy]
        rw [List.idxOf_getElem hs]
        omega
    · simp only [show List.idxOf e (l.eraseIdx j) = i - 1 by {
        rw [show e = (l.eraseIdx j)[i - 1]'(by {
          rw [List.length_eraseIdx_of_lt hj]; omega
        }) by {
          rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by omega)]
          rw [← he]; congr 1; omega
        }]
        rw [List.idxOf_getElem (by exact List.Nodup.eraseIdx j hs)]
      }, show i - 1 + 1 = i by omega]
      by_cases hi' : i < l.length - 1
      · simp only [show i % (l.length - 1) = i by {
          rw [Nat.mod_eq_of_lt hi']
        }]
        rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by omega)]
        haveI := hsr e (by exact List.mem_of_getElem he)
        convert this
        rw [List.next_eq_getElem_idxOf _ hs]
        simp only [← he, List.idxOf_getElem hs]
        congr 1; rw [Nat.mod_eq_of_lt]
        omega
      · replace hi' : i = l.length - 1 := by omega
        simp only [hi', Nat.mod_self]
        by_cases hj : j = 0
        · subst j
          rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by rfl)]
          simp only [zero_add]
          simp only [← he]
          convert hr.right
          · rw [List.prev_eq_getElem_idxOf _ hs]
            congr 1
            simp only [← hy, List.idxOf_getElem hs, ← ‹i = l.length - 1›, zero_add]
            rw [Nat.mod_eq_of_lt hi]
          · simp only [← hy]
            rw [List.next_eq_getElem_idxOf _ hs]
            simp only [List.idxOf_getElem hs, zero_add]
            congr 1
            rw [Nat.mod_eq_of_lt (by omega)]
        · haveI := hsr e (by exact List.mem_of_getElem he)
          convert this
          rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by omega)]
          simp only [← he]
          rw [List.next_eq_getElem_idxOf _ hs]
          simp only [List.idxOf_getElem hs]
          simp only [hi', show l.length - 1 + 1 = l.length by omega]
          simp only [Nat.mod_self]
  · rw [Cycle.chain_iff_forall_rel_next (↑l.reverse) (by simp; assumption) r] at hsr
    rw [Cycle.chain_iff_forall_rel_next _ (by {
      simp only [Cycle.nodup_coe_iff, List.nodup_reverse]; exact List.Nodup.erase y hs
    })]
    change ∀ᵉ (x : α) (hx : x ∈ (l.erase y).reverse), r x ((l.erase y).reverse.next x hx)
    change ∀ᵉ (x : α) (hx : x ∈ l.reverse), r x (l.reverse.next x hx) at hsr
    conv at hsr => ext x; ext hx; rw [List.next_reverse_eq_prev l hs x (List.mem_reverse.mp hx)]
    replace hsr : ∀ᵉ (x : α) (hx : x ∈ l), r x (l.prev x hx) :=
      λ x hx => hsr x (List.mem_reverse.mpr hx)
    intro e he
    rw [List.next_reverse_eq_prev _ (List.Nodup.erase y hs) _ (List.mem_reverse.mp he)]
    rw [@List.mem_reverse] at he
    rw [List.Nodup.mem_erase_iff hs] at he
    obtain ⟨hxy, he⟩ := he
    rw [@List.mem_iff_getElem] at he
    obtain ⟨i, hi, he⟩ := he
    rw [@List.mem_iff_getElem] at hy
    obtain ⟨j, hj, hy⟩ := hy
    have hij : i ≠ j := by {
      rintro rfl; simp only [← he, ← hy, ne_eq, not_true_eq_false] at hxy
    }
    rw [List.prev_eq_getElem_idxOf _ (List.Nodup.erase y hs)]
    have hi' : i = 0 ∨ (i ≠ 0 ∧ (i < j ∨ i = j + 1 ∨ i > j + 1)) := by omega
    have hly : l.erase y = l.eraseIdx j := by {
      refine List.erase_eq_eraseIdx_of_idxOf l y j ?_
      simp only [← hy]; exact List.idxOf_getElem hs j hj
    }
    simp only [hly, List.length_eraseIdx_of_lt hj]
    have hlen2 : 2 ≤ l.length := by omega
    rcases hi' with hi₀ | ⟨hi₀, hi' | hi' | hi'⟩
    · subst i
      simp only [show List.idxOf e (l.eraseIdx j) = 0 by {
        rw [show e = (l.eraseIdx j)[0]'(by {
          rw [List.length_eraseIdx_of_lt hj]; omega
        }) by {
          rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by omega)]
          rw [he]
        }, List.idxOf_getElem]
        exact List.Nodup.eraseIdx j hs
      }]
      simp only [zero_add, Nat.self_sub_mod]
      by_cases hjl : l.length - 1 - 1 < j
      · rw [List.getElem_eraseIdx_of_lt _ _ _ _ hjl]
        have hj' : j = l.length - 1 := by omega
        convert hr.left
        · rw [List.next_eq_getElem_idxOf _ hs]
          simp only [← hy, List.idxOf_getElem hs]
          simp only [hj', show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
          simp only [he]
        · rw [List.prev_eq_getElem_idxOf _ hs]
          congr 1
          simp only [← hy, List.idxOf_getElem hs]
          simp only [hj']
          rw [Nat.mod_eq]
          simp only [hi, show l.length ≤ (l.length - 1) + (l.length - 1) by omega, and_self,
            ↓reduceIte]
          rw [show l.length - 1 + (l.length - 1) - l.length = l.length - 1 - 1 by omega]
          rw [Nat.mod_eq_of_lt (by omega)]
      · rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by omega)]
        simp only [not_lt] at hjl
        haveI := hsr e (List.mem_of_getElem he)
        convert this
        rw [List.prev_eq_getElem_idxOf _ hs]
        congr 1
        simp only [← he, List.idxOf_getElem hs, zero_add, Nat.self_sub_mod]
        omega
    · simp only [show List.idxOf e (l.eraseIdx j) = i by {
        rw [show e = (l.eraseIdx j)[i]'(by {
          rw [List.length_eraseIdx_of_lt hj]; omega
        }) by {
          rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by omega)]
          rw [he]
        }, List.idxOf_getElem]
        exact List.Nodup.eraseIdx j hs
      }]
      haveI := hsr e (by exact List.mem_of_getElem he)
      convert this
      rw [List.prev_eq_getElem_idxOf _ hs]
      simp only [show List.idxOf e l = i by {
        simp only [← he, List.idxOf_getElem hs]
      }, show (i + (l.length - 1 - 1)) % (l.length - 1) = i - 1 by {
        rw [Nat.mod_eq]
        simp only [tsub_pos_iff_lt, tsub_le_iff_right]
        simp only [show 1 < l.length ∧ l.length ≤ i + (l.length - 1 - 1) + 1 by omega, and_self,
          ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      }, show (i + (l.length - 1)) % l.length = i - 1 by {
        rw [Nat.mod_eq]
        simp only [show 0 < l.length ∧ l.length ≤ i + (l.length - 1) by omega, and_self, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      }]
      rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by omega)]
    · nth_rw 1 [show e = l.next y ‹_› by {
        rw [List.next_eq_getElem_idxOf _ hs]
        simp only [← hy, List.idxOf_getElem hs]
        simp only [← hi', Nat.mod_eq_of_lt hi, he]
      }]
      simp only [show List.idxOf e (l.eraseIdx j) = j by {
        rw [show e = (l.eraseIdx j)[j]'(by {
          rw [List.length_eraseIdx_of_lt hj]; omega
        }) by {
          rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by omega)]
          rw [← he]; subst i; rfl
        }]
        rw [List.idxOf_getElem]
        exact List.Nodup.eraseIdx j hs
      }]
      by_cases hl' : j = 0
      · subst j; simp only [List.eraseIdx_zero, zero_add, Nat.self_sub_mod, List.getElem_tail]
        simp only [show l.length - 1 - 1 + 1 = l.length - 1 by omega]
        convert hr.left
        rw [List.prev_eq_getElem_idxOf _ hs]
        simp only [← hy, List.idxOf_getElem hs, zero_add, Nat.self_sub_mod]
      · simp only [show (j + (l.length - 1 - 1)) % (l.length - 1) = j - 1 by {
          rw [Nat.mod_eq]
          simp only [tsub_pos_iff_lt,
            show 1 < l.length ∧ l.length ≤ j + (l.length - 1 - 1) + 1 by omega, tsub_le_iff_right,
            and_self, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        }]
        rw [List.getElem_eraseIdx_of_lt _ _ _ _ (by omega)]
        convert hr.left
        rw [List.prev_eq_getElem_idxOf _ hs]
        congr 1
        simp only [← hy, List.idxOf_getElem hs]
        rw [Nat.mod_eq]
        simp only [show 0 < l.length ∧ l.length ≤ j + (l.length - 1) by omega, and_self, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · simp only [show List.idxOf e (l.eraseIdx j) = i - 1 by {
        rw [show e = (l.eraseIdx j)[i - 1]'(by {
          rw [List.length_eraseIdx_of_lt hj]; omega
        }) by {
          rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by omega)]
          rw [← he]; congr 1; omega
        }]
        rw [List.idxOf_getElem (by exact List.Nodup.eraseIdx j hs)]
      }, show i - 1 + 1 = i by omega]
      simp only [show (i - 1 + (l.length - 1 - 1)) % (l.length - 1) = i - 1 - 1 by {
        rw [Nat.mod_eq]
        simp only [show 0 < l.length - 1 ∧ l.length - 1 ≤ i - 1 + (l.length - 1 - 1) by omega,
          and_self, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      }]
      rw [List.getElem_eraseIdx_of_ge _ _ _ _ (by omega)]
      simp only [show i - 1 - 1 + 1 = i - 1 by omega]
      convert hsr e (by exact List.mem_of_getElem he)
      rw [List.prev_eq_getElem_idxOf _ hs]
      congr 1
      simp only [← he, List.idxOf_getElem hs]
      rw [Nat.mod_eq]
      simp only [show 0 < l.length ∧ l.length ≤ i + (l.length - 1) by omega, and_self, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
}
end Necklace

namespace List
theorem exists_concat_represent_of_ne_nil ( l : List α ) ( hl : l ≠ [] )
: ∃ (l' : List α), ∃ e, l = l'.concat e := by {
  use l.dropLast, l.getLast hl
  match l with
  | a :: l => {
  generalize hn : l.length = n
  induction n generalizing l a with
  | zero => {
    simp only [length_eq_zero] at hn
    subst l; simp only [dropLast_single, getLast_singleton, concat_eq_append, nil_append]
  }
  | succ n ih => {
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_true_left] at ih
    match l with
    | [] => simp only [dropLast_single, getLast_singleton, concat_eq_append, nil_append]
    | b :: l => {
      rw [@dropLast_cons₂, @concat_cons]; congr 1
      rw [@getLast_cons_cons]
      haveI := ih b l (by {
        simp only [length_cons, add_left_inj] at hn
        exact hn
      })
      exact this
    }
  }
}}
theorem dropLast_toFinset_eq_toFinset_erase_getLast_of_nodup [DecidableEq α]
( l : List α ) { hl : l ≠ [] } ( hl' : l.Nodup )
: l.dropLast.toFinset = l.toFinset.erase (l.getLast hl) := by {
  obtain ⟨l', e, rfl⟩ :=  l.exists_concat_represent_of_ne_nil hl
  simp only [concat_eq_append, ne_eq, cons_ne_self, not_false_eq_true, dropLast_append_of_ne_nil,
    dropLast_single, append_nil, toFinset_append, toFinset_cons, toFinset_nil, insert_emptyc_eq,
    getLast_append_of_ne_nil, getLast_singleton]
  rw [Finset.union_comm]
  rw [← @Finset.insert_eq]
  refine Eq.symm (Finset.erase_insert ?_)
  simp only [mem_toFinset]
  rw [@concat_eq_reverse_cons] at hl'
  simp only [nodup_reverse, nodup_cons, mem_reverse] at hl'
  exact hl'.left
}
end List

theorem Finset.exists_represent [ DecidableEq α ] ( S : Finset α )
: ∃ (l : List α), l.Nodup ∧ S = l.toFinset := by {
  rcases S with ⟨S, hS⟩
  induction' S using Quotient.inductionOn with l
  use l; simp only [Multiset.quot_mk_to_coe, Multiset.coe_nodup] at hS
  simp only [hS, Multiset.quot_mk_to_coe, true_and]
  exact List.toFinset_eq ((Eq.refl ↑l) ▸ hS)
}
theorem Finset.exists_monotone_represent [ LinearOrder α ] ( S : Finset α )
: ∃ (l : List α), l.Nodup ∧ l.Sorted (· ≤ ·) ∧ S = l.toFinset := by {
  use S.sort (· ≤ ·)
  simp only [sort_nodup, sort_sorted, sort_toFinset, and_self]
}
theorem Finset.exists_strictmono_represent [ LinearOrder α ] ( S : Finset α )
: ∃ (l : List α), l.Nodup ∧ l.Sorted (· < ·) ∧ S = l.toFinset := by {
  use S.sort (· ≤ ·)
  simp only [sort_nodup, sort_toFinset, and_true, true_and]
  exact sort_sorted_lt S
}

namespace Int.ModEq
theorem add_right_inj (a : ℤ) {b c n : ℤ} : a + b ≡ a + c [ZMOD n] ↔ b ≡ c [ZMOD n] := by {
  constructor <;> intro h
  · exact ModEq.add_left_cancel' a h
  · exact ModEq.add rfl h
}
theorem eq_neg_iff_add_eq_zero ( a b n : ℤ ) : a ≡ -b [ZMOD n] ↔ a + b ≡ 0 [ZMOD n] := by {
  rw [← add_right_inj b]
  simp only [add_comm, add_neg_cancel]
}
@[simp] theorem mul_modu_eq_zero ( a n : ℤ ) : a * n ≡ 0 [ZMOD n] := by
  simp only [ModEq, mul_emod_left, EuclideanDomain.zero_mod]
end Int.ModEq


#eval (((↑) : List ℤ -> Cycle ℤ) ([1, 2, 3]))
#eval (((↑) : List ℤ -> Necklace ℤ) ([1, 2, 3]))
theorem IMO_2022_3_aux
(k pᵢ pⱼ pₙ : ℕ) (hk : 0 < k)
(hppₙ : Nat.Prime pₙ ∧ Odd pₙ)
(hpᵢltpⱼ : pᵢ < pⱼ) (hpᵢltpₙ : pᵢ < pₙ) (hpⱼltpₙ : pⱼ < pₙ)
(hri : ∃ x, x ^ 2 + x + k = pₙ * pᵢ) (hrj : ∃ x, x ^ 2 + x + k = pₙ * pⱼ)
: ∃ x, x ^ 2 + x + k = pᵢ * pⱼ := by {
  obtain ⟨s, hs⟩ := hri
  obtain ⟨t, ht⟩ := hrj
  have hpᵢ' : pₙ ∣ (s ^ 2 + s + k) := Dvd.intro pᵢ (id (Eq.symm hs))
  have hpᵢ : pᵢ = (s ^ 2 + s + k) / pₙ := by {
    refine Nat.eq_div_of_mul_eq_right ?_ (id (Eq.symm hs))
    exact Nat.not_eq_zero_of_lt hpᵢltpₙ
  }
  have hpⱼ' : pₙ ∣ (t ^ 2 + t + k) := Dvd.intro pⱼ (id (Eq.symm ht))
  have hpⱼ : pⱼ = (t ^ 2 + t + k) / pₙ := by {
    refine Nat.eq_div_of_mul_eq_right ?_ (id (Eq.symm ht))
    exact Nat.not_eq_zero_of_lt hpᵢltpₙ
  }

  have h11 : 4 * pₙ * pᵢ = (2 * s + 1) ^ 2 + (4 * k - 1) := by {
    rw [mul_assoc, ← hs]; zify [show 4 * k ≥ 1 by omega]
    ring
  }
  have h12 : 4 * pₙ * pⱼ = (2 * t + 1) ^ 2 + (4 * k - 1) := by {
    rw [mul_assoc, ← ht]; zify [show 4 * k ≥ 1 by omega]
    ring
  }
  have h1 :
       (2 * s + 1) ^ 2 ≡ -(4 * k - 1) [ZMOD 2 * pₙ]
    ∧ (2 * t + 1) ^ 2 ≡ -(4 * k - 1) [ZMOD 2 * pₙ] := by {
    zify [show 4 * k ≥ 1 by omega] at h11 h12
    constructor
    · rw [Int.ModEq.eq_neg_iff_add_eq_zero, ← h11]
      rw [show (4 * ↑pₙ * ↑pᵢ : ℤ) = (2 * ↑pᵢ) * (2 * ↑pₙ) by ring]
      simp only [Int.ModEq.mul_modu_eq_zero]
    · rw [Int.ModEq.eq_neg_iff_add_eq_zero, ← h12]
      rw [show (4 * ↑pₙ * ↑pⱼ : ℤ) = (2 * ↑pⱼ) * (2 * ↑pₙ) by ring]
      simp only [Int.ModEq.mul_modu_eq_zero]
  }
  have h2 : (t - s) * (t + s + 1) ≡ 0 [ZMOD pₙ] := by {
    have h2 := h1.right.sub h1.left
    simp only [neg_sub, sub_self] at h2
    rw [@pow_two_sub_pow_two] at h2
    simp only [add_sub_add_right_eq_sub] at h2
    rw [show 2 * ↑t + 1 + (2 * ↑s + 1) = (2 * (t + s + 1) : ℤ) by ring,
    show 2 * ↑t - 2 * ↑s = (2 * (t - s) : ℤ) by ring] at h2
    clear * - h2 hppₙ
    rcases hppₙ with ⟨h_prime, h_odd⟩
    have h1 : (2 : ℤ) * (↑t + ↑s + 1) * (2 * (↑t - ↑s)) % (2 * ↑pₙ : ℤ) = 0 := by
      exact h2
    have h3 : (2 : ℤ) * (↑t + ↑s + 1) * (2 * (↑t - ↑s)) = 4 * ((↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ)) := by
      ring_nf
    rw [h3] at h1
    have h4 : (↑pₙ : ℤ) ∣ (4 * ((↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ))) := by
      have h5 : (2 * (↑pₙ : ℤ)) ∣ (4 * ((↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ))) := by
        exact Int.dvd_of_emod_eq_zero h1
      have h9 : (↑pₙ : ℤ) ∣ (2 * (↑pₙ : ℤ)) := by
        use 2
        all_goals ring_nf
      exact dvd_trans h9 h5
    have h5 : (↑pₙ : ℤ) ∣ ((↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ)) := by
      have h7 : Nat.Prime pₙ := h_prime
      have h9 : (↑pₙ : ℤ) ∣ (4 * ((↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ))) := h4
      have h13 : (↑pₙ : ℤ) ∣ (4 : ℤ) ∨ (↑pₙ : ℤ) ∣ ((↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ)) := by
        apply (Prime.dvd_mul (show Prime (↑pₙ : ℤ) by
          exact Nat.prime_iff_prime_int.mp h7
        )).mp
        exact h9
      rcases h13 with h14 | h15
      · -- Case where pₙ divides 4
        have h14' : (↑pₙ : ℤ) ∣ (4 : ℤ) := h14
        have h10 : pₙ ≤ 4 := by
          have h11 : (↑pₙ : ℤ) ∣ (4 : ℤ) := h14'
          have h12 : (pₙ : ℤ) ∣ (4 : ℤ) := by exact_mod_cast h11
          have h13 : (pₙ : ℕ) ∣ (4 : ℕ) := by exact_mod_cast h12
          have h14 : pₙ ∣ 4 := h13
          have h15 : pₙ ≤ 4 := by
            exact Nat.le_of_dvd (by norm_num) h14
          linarith
        interval_cases pₙ <;> try {
          norm_num at h14' h7
          all_goals try { contradiction }
        }
      · -- Case where pₙ divides the product
        exact h15
    have h11 : (↑pₙ : ℤ) ∣ ((↑t - ↑s : ℤ) * (↑t + ↑s + 1 : ℤ)) := by
      have h12 : (↑pₙ : ℤ) ∣ ((↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ)) := h5
      have h13 : (↑pₙ : ℤ) ∣ ((↑t - ↑s : ℤ) * (↑t + ↑s + 1 : ℤ)) := by
        have h14 : (↑t - ↑s : ℤ) * (↑t + ↑s + 1 : ℤ) = (↑t + ↑s + 1 : ℤ) * (↑t - ↑s : ℤ) := by
          ring_nf
        rw [h14]
        exact h12
      exact h13
    have h12 : ((↑t - ↑s : ℤ) * (↑t + ↑s + 1 : ℤ)) % (↑pₙ : ℤ) = 0 := by
      exact Int.emod_eq_zero_of_dvd h11
    show (↑t - ↑s) * (↑t + ↑s + 1) ≡ 0 [ZMOD ↑pₙ]
    exact h12
  }; clear h1
  have h3 : (t + s + 1) ≡ 0 [ZMOD pₙ] ∧ t + s + 1 ∈ Finset.Ioo 0 (2 * pₙ) := by {
    -- have hs₀ : 0 < s := by {

    -- }
    have hst : s < t := by {
      by_contra nh; simp only [not_lt] at nh
      revert hpᵢltpⱼ; simp only [imp_false, not_lt]
      simp only [hpⱼ, hpᵢ]; refine Nat.div_le_div_right ?_
      simp only [add_le_add_iff_right];
      clear * - nh
      nlinarith
    }
    have htpₙ : t < pₙ := by {
      by_contra nh; simp only [not_lt] at nh
      revert hpⱼltpₙ; simp only [imp_false, not_lt]
      simp only [hpⱼ]
      refine (Nat.le_div_iff_mul_le hppₙ.left.pos).mpr ?_
      clear * - nh; nlinarith
    }
    constructor
    on_goal 2 =>
      simp only [Finset.mem_Ioo, lt_add_iff_pos_left, add_pos_iff, Nat.lt_one_iff, pos_of_gt,
        or_true, true_and]
      omega
    clear * - h2 hppₙ hst htpₙ
    rcases hppₙ with ⟨hprime, hodd⟩
    have h3 : (pₙ : ℤ) ∣ (t - s : ℤ) * (t + s + 1 : ℤ) := by
      exact Int.dvd_of_emod_eq_zero h2
    have h4 : (pₙ : ℤ) ∣ (t - s : ℤ) ∨ (pₙ : ℤ) ∣ (t + s + 1 : ℤ) := by
      apply Prime.dvd_or_dvd
      exact Nat.prime_iff_prime_int.mp hprime
      all_goals
        exact h3
    rcases h4 with h5 | h6
    · -- Assume pₙ divides (t - s)
      have h7 : (pₙ : ℤ) ∣ (t - s : ℤ) := h5
      have h8 : (t - s : ℤ) ≥ 1 := by
        have h9 : s < t := hst
        have h10 : t - s ≥ 1 := by
          omega
        omega
      have h9 : (t - s : ℤ) < (pₙ : ℤ) := by
        have h10 : t < pₙ := htpₙ
        have h11 : s ≥ 0 := by omega
        have h12 : (t : ℤ) < (pₙ : ℤ) := by exact_mod_cast h10
        have h13 : (t - s : ℤ) ≤ (t : ℤ) := by
          omega
        nlinarith
      have h10 : (pₙ : ℤ) ≤ (t - s : ℤ) := by
        exact Int.le_of_dvd (by omega) h7
      linarith
    · -- Assume pₙ divides (t + s + 1)
      have h11 : (pₙ : ℤ) ∣ (t + s + 1 : ℤ) := h6
      have h12 : (t + s + 1 : ℤ) % (pₙ : ℤ) = 0 := by
        exact Int.emod_eq_zero_of_dvd h11
      show (t + s + 1) ≡ 0 [ZMOD pₙ]
      exact h12
  }; clear h2 hpᵢ hpⱼ hpᵢ' hpⱼ'
  have h4 : t + s + 1 = pₙ := by {
    rcases h3 with ⟨hp, hp02⟩
    simp only [Finset.mem_Ioo, lt_add_iff_pos_left, add_pos_iff, Nat.lt_one_iff, pos_of_gt, or_true,
      true_and] at hp02
    rw [@Int.modEq_zero_iff_dvd] at hp
    obtain ⟨r, hr⟩ := hp
    have hr1 : r = 1 := by {
      have hr₀ : 0 ≤ r := by {
        by_contra nh; simp only [not_le] at nh
        revert hr; apply ne_of_gt
        trans 0
        · refine Int.mul_neg_of_pos_of_neg ?_ nh
          simp only [Nat.cast_pos, hppₙ.left.pos]
        · positivity
      }
      by_contra nh; rw [@Int.le_antisymm_iff] at nh
      rw [Mathlib.Tactic.PushNeg.not_and_or_eq] at nh; simp only [not_le, ne_eq] at nh
      rcases nh with nh | nh
      · revert hp02; simp only [imp_false, not_lt]
        zify; rw [hr, mul_comm]
        refine Int.mul_le_mul_of_nonneg_left nh ?_; simp only [Nat.cast_nonneg]
      · simp only [show r = 0 by omega, mul_zero] at hr
        revert hr; apply ne_of_gt; positivity
    }
    simp only [hr1, mul_one] at hr
    exact_mod_cast hr
  }; clear h3
  have h5 : (4 * pᵢ * pⱼ : ℤ) = (((2 * s + 1) * (2 * t + 1) - (4 * k - 1)) / (2 * pₙ)) ^ 2 + (4 * k - 1) := by {
    rw [show (4 * pᵢ * pⱼ : ℤ) = ((2 * s + 1) ^ 2 + (4 * k - 1)) * ((2 * t + 1) ^ 2 + (4 * k - 1)) / (4 * pₙ ^ 2) by {
      refine Int.eq_ediv_of_mul_eq_right ?_ ?_
      · apply ne_of_gt;
        haveI := hppₙ.left.pos
        positivity
      zify [show 4 * k ≥ 1 by omega] at h11 h12
      rw [← h11, ← h12]; ring
    }]
    rw [show ((2 * ↑s + 1) ^ 2 + (4 * ↑k - 1)) * ((2 * ↑t + 1) ^ 2 + (4 * ↑k - 1))
    = (((2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1)) ^ 2 + 4 * pₙ ^ 2 * (4 * k - 1) : ℤ) by {
      simp only [← h4, Nat.cast_add, Nat.cast_one]
      ring
    }]
    rw [Int.add_ediv_of_dvd_right <| Int.dvd_mul_right (4 * ↑pₙ ^ 2) (4 * ↑k - 1)]
    congr 1
    · rw [show 4 * ↑pₙ ^ 2 = ((2 * pₙ) ^ 2 : ℤ) by ring]
      haveI h2 : (2 * pₙ : ℤ) ^ 2 ∣ ((2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1)) ^ 2 := by {
        have h22 : (2 * pₙ : ℤ) ^ 2 ∣ ((2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1)) ^ 2 + 4 * pₙ ^ 2 * (4 * k - 1) := by {
          rw [← show ((2 * ↑s + 1) ^ 2 + (4 * ↑k - 1)) * ((2 * ↑t + 1) ^ 2 + (4 * ↑k - 1))
          = (((2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1)) ^ 2 + 4 * pₙ ^ 2 * (4 * k - 1) : ℤ) by {
            simp only [← h4, Nat.cast_add, Nat.cast_one]
            ring
          }]
          zify [show 4 * k ≥ 1 by omega] at h11 h12
          rw [← h11, ← h12]
          use 4 * pᵢ * pⱼ; ring
        }
        have h21 : (2 * pₙ : ℤ) ^ 2 ∣ 4 * pₙ ^ 2 * (4 * k - 1) := by {
          trans (2 * pₙ : ℤ) ^ 2 * (4 * k - 1)
          · exact Int.dvd_mul_right ((2 * ↑pₙ) ^ 2) (4 * ↑k - 1)
          · ring_nf; exact Int.dvd_refl (-(↑pₙ ^ 2 * 4) + ↑pₙ ^ 2 * ↑k * 16)
        }
        exact (Int.dvd_iff_dvd_of_dvd_add h22).mpr h21
      }
      haveI h1 : (2 * pₙ : ℤ) ∣ (2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1) := by {
        refine (Int.pow_dvd_pow_iff (show 2 ≠ 0 by decide)).mp h2
      }
      qify [h1, h2]; ring
    refine Int.mul_ediv_cancel_left (4 * ↑k - 1) ?_
    apply ne_of_gt; haveI := hppₙ.left.pos; positivity
  }; clear h11 h12 h4
  have h6 : ∃ l, (2 * l + 1) = (((2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1)) / (2 * ↑pₙ) : ℤ).natAbs := by {
    set q := (((2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1)) / (2 * ↑pₙ) : ℤ).natAbs
    suffices Odd q by {
      rw [@odd_iff_exists_bit1] at this
      obtain ⟨l, hl⟩ := this; use l, hl.symm
    }
    simp only [Int.natAbs_odd, q]
    refine (Int.odd_pow' (show 2 ≠ 0 by omega)).mp ?_
    rw [← sub_eq_iff_eq_add] at h5
    rw [← h5]
    refine Int.odd_sub'.mpr ?_
    refine Iff.symm ((fun {a b} ha => (iff_true_right ha).mpr) ?_ ?_)
    · refine Int.odd_sub'.mpr ?_
      simp only [odd_one, true_iff]
      refine Int.even_mul.mpr <| Or.inl ?_
      decide
    · refine Int.even_mul.mpr <| Or.inl ?_
      refine Int.even_mul.mpr <| Or.inl ?_
      decide
  }
  set q : ℤ := (((2 * ↑s + 1) * (2 * ↑t + 1) - (4 * ↑k - 1)) / (2 * ↑pₙ))
  rw [show q ^ 2 = q.natAbs ^ 2 by {
    simp only [Int.natCast_natAbs, sq_abs]
  }] at h5
  obtain ⟨l, hl⟩ := h6
  clear_value q; rw [← hl] at h5
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h5
  rw [show (2 * ↑l + 1) ^ 2 + (4 * ↑k - 1) = (4 * (l ^ 2 + l + k) : ℤ) by ring] at h5
  use l; symm
  rw [← mul_right_inj' (by decide : 4 ≠ 0), ← mul_assoc]
  exact_mod_cast h5
}

open Cardinal in theorem IMO_2022_3 ( k : ℕ ) (hk : 0 < k) ( S : Finset ℕ )
( hS : ∀ p ∈ S, p.Prime ∧ Odd p )
: #{ c : Necklace ℕ | c.toFinset = S ∧ c.length = S.card
∧ c.Chain (λ m n => ∃ x, x ^ 2 + x + k = m * n ) } ≤ 1 := by {
  sorry
}
