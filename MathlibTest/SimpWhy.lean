import Mathlib.Tactic.SimpWhy

set_option linter.unusedVariables false

def f (n : Nat) : Nat := n + 1
def g (n : Nat) : Nat := n
@[reducible] def h (n : Nat) : Nat := f n

theorem f_g (n : Nat) : f (g n) = n + 1 := rfl
theorem f_two : f 2 = 3 := rfl
theorem f_pos (n : Nat) (hn : 0 < n) : f n = n + 1 := rfl

-- success
#simp_why f_g => f (g 3)

-- root mismatch
#simp_why f_g => g (f 3)

-- inner mismatch
#simp_why f_g => f (f 3)

-- reducible unfolding at root: `h` unfolds to `f`
#simp_why f_g => h (g 3)

-- literal mismatch
#simp_why f_two => f 5

-- side condition fails
#simp_why f_pos => f 0

-- side condition dischargeable
#simp_why f_pos => f 1

-- no-op
theorem g_id (n : Nat) : g n = g n := rfl
#simp_why g_id => g 3

-- reverse
#simp_why ← f_g => (3 : Nat) + 1

-- iff lemma, variables
variable (p q : Prop)
theorem pq_iff (hp : p) : (p ∧ q) ↔ q := ⟨And.right, fun hq => ⟨hp, hq⟩⟩
#simp_why pq_iff => p ∧ q

-- extra args
theorem comp_id' {α : Type} (k : α → α) : k ∘ id = k := rfl
#simp_why comp_id' => (Nat.succ ∘ id) 3

-- tactic forms
example (n : Nat) (hf : ∀ m, f m = 7) : f (g n) + g (f n) = 0 := by
  simp_why f_g
  simp_why hf => f (g n)
  simp_why f_g => g (f n)
  sorry

-- unification failure (nonlinear pattern)
theorem f_twice (n : Nat) : f n + f n = 2 * f n := by omega
#simp_why f_twice => f 1 + f 2

-- unification failure at a universe level: prints identically
theorem id_punit1 : @id.{2} PUnit.{2} PUnit.unit = PUnit.unit := rfl
#simp_why id_punit1 => @id.{3} PUnit.{3} PUnit.unit

-- lemma lhs not in dsimp normal form
structure Box where val : Nat
def mkBox (n : Nat) : Box := ⟨n⟩
@[simp] theorem mkBox_val (n : Nat) : (mkBox n).val = n := rfl
theorem f_box (n : Nat) : f (mkBox n).val = n + 1 := rfl
#simp_why f_box => f 3
