/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.Computability.TuringMachine.OracleTM2

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Baker–Gill–Solovay Collapse (`∃ A, P^A = NP^A`)

This file proves the collapse half of the Baker–Gill–Solovay relativization theorem (1975) on
concrete multi-stack oracle Turing machines (`Turing.OracleTM2`): there exists an oracle
`A : List Bool → Bool` such that `∀ L, OracleTM2.InP A L ↔ OracleTM2.InNP A L`.

## Proof strategy

1. **Well-founded universal bounded-time oracle `A`.** Given a surjection `enumM : ℕ → OracleTM2`,
   we define `A` by strong recursion on query length. On an unambiguously encoded query
   `encUnivQuery e x m t` of length `(e + 1) + (2 * x.length + 1) + (m + 1) + t`, `A` decides
   whether machine `enumM e` accepts `encBitPair (x, w)` for some witness `w` with `w.length ≤ m`
   within `t` steps using only strictly shorter queries to `A`.
2. **Explicit Horner polynomial-time query builder.** For any `e : ℕ` and polynomials
   `p_w, p_t : Polynomial ℕ`, we construct an explicit 7-stack `OracleTM2` that computes
   `p_t.eval x.length` and `p_w.eval x.length` in unary via Horner's method, assembles
   `encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length)`, queries `A`, and returns the answer
   in polynomial time.

## Main theorems

* `Turing.OracleTM2.exists_oracle_P_eq_NP`: there exists an oracle `A : List Bool → Bool`
  satisfying `∀ L, InP A L ↔ InNP A L`.

## References

* T. Baker, J. Gill, and R. Solovay, *Relativizations of the P =? NP question*,
  SIAM J. Comput. 4 (1975), 431–442.

## Tags

Baker-Gill-Solovay, relativization, oracle collapse, universal oracle, Horner scheme
-/

public section

namespace Turing.OracleTM2

section UniversalOracle

/-- Unambiguous encoding of a universal bounded-time verifier query `(e, x, m, t)`,
with length `(e + 1) + (2 * x.length + 1) + (m + 1) + t`. -/
private def encUnivQuery (e : ℕ) (x : List Bool) (m t : ℕ) : List Bool :=
  List.replicate e true ++ [false] ++
    doubleBits x ++ [false] ++
    List.replicate m true ++ [false] ++
    List.replicate t true

private lemma encUnivQuery_length (e : ℕ) (x : List Bool) (m t : ℕ) :
    (encUnivQuery e x m t).length =
      (e + 1) + (2 * x.length + 1) + (m + 1) + t := by
  simp [encUnivQuery]
  omega

private def takeTrueSep : List Bool → Option (ℕ × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest => (takeTrueSep rest).map fun p ↦ (p.1 + 1, p.2)
  | [] => none

private def takeDoubledSep : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (takeDoubledSep rest).map fun p ↦ (b :: p.1, p.2)
  | _ => none

private def takeAllTrue : List Bool → Option ℕ
  | [] => some 0
  | true :: rest => (takeAllTrue rest).map (· + 1)
  | false :: _ => none

private def decUnivQuery (s : List Bool) : Option (ℕ × List Bool × ℕ × ℕ) :=
  (takeTrueSep s).bind fun p1 ↦
  (takeDoubledSep p1.2).bind fun p2 ↦
  (takeTrueSep p2.2).bind fun p3 ↦
  (takeAllTrue p3.2).map fun t ↦ (p1.1, p2.1, p3.1, t)

private lemma takeTrueSep_replicate (n : ℕ) (rest : List Bool) :
    takeTrueSep (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, takeTrueSep, ih]

private lemma takeDoubledSep_doubleBits (x rest : List Bool) :
    takeDoubledSep (doubleBits x ++ false :: rest) = some (x, rest) := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp [doubleBits, takeDoubledSep, ih]

private lemma takeAllTrue_replicate (t : ℕ) :
    takeAllTrue (List.replicate t true) = some t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, takeAllTrue, ih]

private lemma decUnivQuery_encUnivQuery (e : ℕ) (x : List Bool) (m t : ℕ) :
    decUnivQuery (encUnivQuery e x m t) = some (e, x, m, t) := by
  unfold decUnivQuery encUnivQuery
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [takeTrueSep_replicate]
  simp only [Option.bind_some]
  rw [takeDoubledSep_doubleBits]
  simp only [Option.bind_some]
  rw [takeTrueSep_replicate]
  simp only [Option.bind_some]
  rw [takeAllTrue_replicate]
  rfl

private noncomputable def univOracleStep (enumM : ℕ → OracleTM2)
    (n : ℕ) (ih : ∀ k < n, List Bool → Bool) : List Bool → Bool :=
  fun s ↦
    let O_lt : List Bool → Bool := fun q ↦ if h : q.length < n then ih q.length h q else false
    match decUnivQuery s with
    | none => false
    | some (e, x, m, t) =>
        open Classical in
        decide (∃ w : List Bool, w.length ≤ m ∧
          ∃ step ≤ t, ∃ c,
            (flip bind ((enumM e).step O_lt))^[step]
              (some ((enumM e).initCfg (encBitPair (x, w)))) = some c ∧
            c.l = none ∧
            (c.stk (enumM e).k₁).head? = some true)

private noncomputable def univOracleByLen (enumM : ℕ → OracleTM2) : ℕ → List Bool → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf (univOracleStep enumM)

private noncomputable def univOracle (enumM : ℕ → OracleTM2) : List Bool → Bool :=
  fun s ↦ univOracleByLen enumM s.length s

private lemma univOracle_eq (enumM : ℕ → OracleTM2) (s : List Bool) :
    univOracle enumM s =
      univOracleStep enumM s.length (fun k _ ↦ univOracleByLen enumM k) s := by
  unfold univOracle univOracleByLen
  exact congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (univOracleStep enumM) s.length) s

private lemma univOracle_decides_NP_verifier (enumM : ℕ → OracleTM2)
    {L : List Bool → Bool} {p_w p_v : Polynomial ℕ} {e : ℕ} {V : List Bool × List Bool → Bool}
    (hV : ∀ x w : List Bool, ∃ s ≤ p_v.eval (encBitPair (x, w)).length, ∃ c,
      (flip bind ((enumM e).step (univOracle enumM)))^[s]
        (some ((enumM e).initCfg (encBitPair (x, w)))) = some c ∧
      c.l = none ∧
      (c.stk (enumM e).k₁).head? = some (V (x, w)))
    (hL : ∀ x : List Bool,
      L x = true ↔ ∃ w : List Bool, w.length ≤ p_w.eval x.length ∧ V (x, w) = true) :
    let q_in : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + 1 + p_w
    let p_t : Polynomial ℕ := Polynomial.C ((enumM e).maxPush + 1) * p_v.comp q_in
    ∀ x : List Bool,
      univOracle enumM (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length)) = L x := by
  classical
  intro q_in p_t x
  set A := univOracle enumM
  set m := p_w.eval x.length
  set t := p_t.eval x.length
  set s := encUnivQuery e x m t
  set A_lt : List Bool → Bool := fun q ↦ if q.length < s.length then A q else false
  have hA_unfold : A s =
      decide (∃ w : List Bool, w.length ≤ m ∧
        ∃ step ≤ t, ∃ c,
          (flip bind ((enumM e).step A_lt))^[step]
            (some ((enumM e).initCfg (encBitPair (x, w)))) = some c ∧
          c.l = none ∧
          (c.stk (enumM e).k₁).head? = some true) := by
    change univOracle enumM s = _
    rw [univOracle_eq]
    unfold univOracleStep
    dsimp only
    rw [decUnivQuery_encUnivQuery]
    rfl
  have hV_iff : ∀ w : List Bool, w.length ≤ m →
      ((∃ step ≤ t, ∃ c,
        (flip bind ((enumM e).step A_lt))^[step]
          (some ((enumM e).initCfg (encBitPair (x, w)))) = some c ∧
        c.l = none ∧
        (c.stk (enumM e).k₁).head? = some true) ↔ V (x, w) = true) := by
    intro w hw
    rcases hV x w with ⟨sV, hsV, cV, hrunV, hcVl, hheadV⟩
    have hin_le : (encBitPair (x, w)).length ≤ q_in.eval x.length := by
      simp [q_in, encBitPair_length]
      omega
    have hpv_le : p_v.eval (encBitPair (x, w)).length ≤ (p_v.comp q_in).eval x.length := by
      rw [Polynomial.eval_comp]
      exact nat_poly_eval_mono p_v hin_le
    have hsV_le_comp : sV ≤ (p_v.comp q_in).eval x.length := le_trans hsV hpv_le
    have ht_eq : t = ((enumM e).maxPush + 1) * (p_v.comp q_in).eval x.length := by
      simp [t, p_t]
    have hsV_le_t : sV ≤ t := by
      have : (p_v.comp q_in).eval x.length ≤
          ((enumM e).maxPush + 1) * (p_v.comp q_in).eval x.length :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    have hfit : (encBitPair (x, w)).length + sV * (enumM e).maxPush < s.length := by
      have hslen : s.length = (e + 1) + (2 * x.length + 1) + (m + 1) + t :=
        encUnivQuery_length e x m t
      have hmul : sV * (enumM e).maxPush ≤ (p_v.comp q_in).eval x.length * (enumM e).maxPush :=
        Nat.mul_le_mul_right _ hsV_le_comp
      have hmul2 : (p_v.comp q_in).eval x.length * (enumM e).maxPush ≤ t := by
        rw [ht_eq, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hpair : (encBitPair (x, w)).length ≤ 2 * x.length + 1 + m := by
        simp [encBitPair_length]; omega
      omega
    have hagree : ∀ q : List Bool, q.length ≤ s.length - 1 → A q = A_lt q := by
      intro q hq
      have hqlt : q.length < s.length := by
        have hslen := encUnivQuery_length e x m t
        omega
      simp [A_lt, hqlt]
    have htrace :=
      (enumM e).iterate_step_congr_oracle_of_len_le hagree (encBitPair (x, w)) sV (by omega)
    have hrunLt : (flip bind ((enumM e).step A_lt))^[sV]
        (some ((enumM e).initCfg (encBitPair (x, w)))) = some cV := by
      rw [← htrace sV (le_refl _), hrunV]
    have htermV : (enumM e).step A_lt cV = none := by
      cases hc : cV with | mk l v Stk => rw [hc] at hcVl; simp only at hcVl; subst hcVl; rfl
    constructor
    · rintro ⟨step, _, c, hrunC, hcl, hheadC⟩
      have htermC : (enumM e).step A_lt c = none := by
        cases hc : c with | mk l v Stk => rw [hc] at hcl; simp only at hcl; subst hcl; rfl
      have hceq : c = cV :=
        (iterate_flip_bind_terminal_unique ((enumM e).step A_lt) hrunC htermC hrunLt htermV).2
      rw [hceq, hheadV] at hheadC
      exact Option.some.inj hheadC
    · intro hVt
      rw [hVt] at hheadV
      exact ⟨sV, hsV_le_t, cV, hrunLt, hcVl, hheadV⟩
  rw [hA_unfold]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hL x]
  constructor
  · rintro ⟨w, hw, hstep⟩
    exact ⟨w, hw, (hV_iff w hw).mp hstep⟩
  · rintro ⟨w, hw, hVt⟩
    exact ⟨w, hw, (hV_iff w hw).mpr hVt⟩

end UniversalOracle

section HornerQueryBuilder

private def polyCoeffsRev (p : Polynomial ℕ) : List ℕ :=
  (List.range (p.natDegree + 1)).reverse.map p.coeff

private def hornerList : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, n, acc => hornerList cs n (acc * n + c)

private lemma hornerList_range_rev (p : Polynomial ℕ) (k n acc : ℕ) :
    hornerList ((List.range k).reverse.map p.coeff) n acc =
      acc * n ^ k + ∑ i ∈ Finset.range k, p.coeff i * n ^ i := by
  induction k generalizing acc with
  | zero => simp [hornerList]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, hornerList, ih, Finset.sum_range_succ]
    ring

private lemma hornerList_polyCoeffsRev (p : Polynomial ℕ) (n : ℕ) :
    hornerList (polyCoeffsRev p) n 0 = p.eval n := by
  unfold polyCoeffsRev
  rw [hornerList_range_rev, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

private noncomputable def hornerValPoly : List ℕ → Polynomial ℕ → Polynomial ℕ
  | [], accP => accP
  | c :: cs, accP => hornerValPoly cs (accP * Polynomial.X + Polynomial.C c)

private noncomputable def hornerTimePoly : List ℕ → Polynomial ℕ → Polynomial ℕ
  | [], _ => 0
  | c :: cs, accP =>
      (accP * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) + Polynomial.C (c + 2)) +
        hornerTimePoly cs (accP * Polynomial.X + Polynomial.C c)

private lemma hornerValPoly_eval (cs : List ℕ) (accP : Polynomial ℕ) (n : ℕ) :
    (hornerValPoly cs accP).eval n = hornerList cs n (accP.eval n) := by
  induction cs generalizing accP with
  | nil => rfl
  | cons c cs ih => simp [hornerValPoly, hornerList, ih]

private def pushListStmt {nK nΛ nσ : ℕ} (k : Fin nK) :
    List Bool → Stmt nK nΛ nσ → Stmt nK nΛ nσ
  | [], q => q
  | b :: rest, q => pushListStmt k rest (.push k (fun _ ↦ b) q)

private lemma pushListStmt_stepAux {nK nΛ nσ : ℕ} (O : List Bool → Bool) (k : Fin nK)
    (bs : List Bool) (q : Stmt nK nΛ nσ) (v : Fin nσ) (S : Fin nK → List Bool) :
    (pushListStmt k bs q).stepAux O v S =
      q.stepAux O v (Function.update S k (bs ++ S k)) := by
  induction bs generalizing q S with
  | nil => simp [pushListStmt, Function.update_eq_self]
  | cons b rest ih =>
    simp only [pushListStmt, ih, Stmt.stepAux, Function.update_idem, Function.update_self,
      List.cons_append]

private def qStk7 (s0 s1 s2 s3 s4 s5 s6 : List Bool) : Fin 7 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3
  | ⟨4, _⟩ => s4
  | ⟨5, _⟩ => s5
  | ⟨6, _⟩ => s6

private def hornerStepStmt {nΛ : ℕ} (c : ℕ) (base : ℕ) (hbase : base + 4 ≤ nΛ)
    (nextL : Fin nΛ) (offset : Fin 4) : Stmt 7 nΛ 3 :=
  match offset with
  | ⟨0, _⟩ =>
      .pop (3 : Fin 7)
        (fun _ opt ↦ match opt with | none => (0 : Fin 3) | some _ => (1 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (pushListStmt (4 : Fin 7) (List.replicate c true)
            (.goto (fun _ ↦ ⟨base + 3, by omega⟩)))
          (.goto (fun _ ↦ ⟨base + 1, by omega⟩)))
  | ⟨1, _⟩ =>
      .pop (1 : Fin 7)
        (fun _ opt ↦ match opt with
          | none => (0 : Fin 3)
          | some false => (1 : Fin 3)
          | some true => (2 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.goto (fun _ ↦ ⟨base + 2, by omega⟩))
          (.push (2 : Fin 7) (fun v ↦ decide (v.val = 2))
            (.push (4 : Fin 7) (fun _ ↦ true)
              (.goto (fun _ ↦ ⟨base + 1, by omega⟩)))))
  | ⟨2, _⟩ =>
      .pop (2 : Fin 7)
        (fun _ opt ↦ match opt with
          | none => (0 : Fin 3)
          | some false => (1 : Fin 3)
          | some true => (2 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.goto (fun _ ↦ ⟨base, by omega⟩))
          (.push (1 : Fin 7) (fun v ↦ decide (v.val = 2))
            (.goto (fun _ ↦ ⟨base + 2, by omega⟩))))
  | ⟨3, _⟩ =>
      .pop (4 : Fin 7)
        (fun _ opt ↦ match opt with | none => (0 : Fin 3) | some _ => (1 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.goto (fun _ ↦ nextL))
          (.push (3 : Fin 7) (fun _ ↦ true)
            (.goto (fun _ ↦ ⟨base + 3, by omega⟩))))

private abbrev univQueryTM (e : ℕ) (cs_t cs_w : List ℕ) : OracleTM2 where
  nK := 7
  k₀ := (0 : Fin 7)
  k₁ := (6 : Fin 7)
  nΛ := 4 * cs_t.length + 4 * cs_w.length + 5
  main := ⟨0, by omega⟩
  nσ := 3
  initialState := (0 : Fin 3)
  m := fun l ↦
    let flushT := 1 + 4 * cs_t.length
    let baseW := flushT + 1
    let flushW := baseW + 4 * cs_w.length
    let doubleX := flushW + 1
    let headerQ := doubleX + 1
    if h0 : l.val = 0 then
      .pop (0 : Fin 7)
        (fun _ opt ↦ match opt with
          | none => (0 : Fin 3)
          | some false => (1 : Fin 3)
          | some true => (2 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.goto (fun _ ↦ ⟨1, by omega⟩))
          (.push (1 : Fin 7) (fun v ↦ decide (v.val = 2))
            (.goto (fun _ ↦ ⟨0, by omega⟩))))
    else if hT : l.val < flushT then
      let idx := (l.val - 1) / 4
      let off := (l.val - 1) % 4
      let base := 1 + 4 * idx
      hornerStepStmt (cs_t.getD idx 0) base (by omega) ⟨base + 4, by omega⟩ ⟨off, by omega⟩
    else if hFT : l.val = flushT then
      .pop (3 : Fin 7)
        (fun _ opt ↦ match opt with | none => (0 : Fin 3) | some _ => (1 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.push (5 : Fin 7) (fun _ ↦ false)
            (.goto (fun _ ↦ ⟨baseW, by omega⟩)))
          (.push (5 : Fin 7) (fun _ ↦ true)
            (.goto (fun _ ↦ ⟨flushT, by omega⟩))))
    else if hW : l.val < flushW then
      let idx := (l.val - baseW) / 4
      let off := (l.val - baseW) % 4
      let base := baseW + 4 * idx
      hornerStepStmt (cs_w.getD idx 0) base (by omega) ⟨base + 4, by omega⟩ ⟨off, by omega⟩
    else if hFW : l.val = flushW then
      .pop (3 : Fin 7)
        (fun _ opt ↦ match opt with | none => (0 : Fin 3) | some _ => (1 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.push (5 : Fin 7) (fun _ ↦ false)
            (.goto (fun _ ↦ ⟨doubleX, by omega⟩)))
          (.push (5 : Fin 7) (fun _ ↦ true)
            (.goto (fun _ ↦ ⟨flushW, by omega⟩))))
    else if hDX : l.val = doubleX then
      .pop (1 : Fin 7)
        (fun _ opt ↦ match opt with
          | none => (0 : Fin 3)
          | some false => (1 : Fin 3)
          | some true => (2 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.goto (fun _ ↦ ⟨headerQ, by omega⟩))
          (.push (5 : Fin 7) (fun v ↦ decide (v.val = 2))
            (.push (5 : Fin 7) (fun _ ↦ true)
              (.goto (fun _ ↦ ⟨doubleX, by omega⟩)))))
    else
      pushListStmt (5 : Fin 7) (List.replicate e true ++ [false])
        (.query (5 : Fin 7)
          (fun _ ans ↦ if ans then (1 : Fin 3) else (0 : Fin 3))
          (.push (6 : Fin 7) (fun v ↦ decide (v.val = 1)) .halt))

private def progStep7 {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool) :
    Cfg 7 nΛ 3 → Option (Cfg 7 nΛ 3)
  | ⟨none, _, _⟩ => none
  | ⟨some l, v, S⟩ => some ((m l).stepAux O v S)

private lemma hornerCopy_steps {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool)
    (c base : ℕ) (hbase : base + 4 ≤ nΛ) (nextL : Fin nΛ)
    (hm1 : m ⟨base + 1, by omega⟩ = hornerStepStmt c base hbase nextL ⟨1, by omega⟩)
    (s0 s5 s6 : List Bool) (x1 x2 tmp : List Bool) (a' : ℕ) (v1 : Fin 3) :
    (flip bind (progStep7 m O))^[x1.length + 1]
      (some ⟨some ⟨base + 1, by omega⟩, v1,
        qStk7 s0 x1 x2 (List.replicate a' true) tmp s5 s6⟩) =
      some ⟨some ⟨base + 2, by omega⟩, (0 : Fin 3),
        qStk7 s0 [] (x1.reverse ++ x2) (List.replicate a' true)
          (List.replicate x1.length true ++ tmp) s5 s6⟩ := by
  induction x1 generalizing x2 tmp a' v1 with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some ((m ⟨base + 1, by omega⟩).stepAux O v1 _) = some _
    rw [hm1]
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [hornerStepStmt, Stmt.stepAux, qStk7]
    · simp [hornerStepStmt, Stmt.stepAux, qStk7]
    · funext k; fin_cases k <;> simp [hornerStepStmt, Stmt.stepAux, qStk7, Function.update]
  | cons b rest ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    let v' : Fin 3 := if b then (2 : Fin 3) else (1 : Fin 3)
    have hst : progStep7 m O ⟨some ⟨base + 1, by omega⟩, v1,
          qStk7 s0 (b :: rest) x2 (List.replicate a' true) tmp s5 s6⟩ =
        some ⟨some ⟨base + 1, by omega⟩, v',
          qStk7 s0 rest (b :: x2) (List.replicate a' true) (true :: tmp) s5 s6⟩ := by
      change some ((m ⟨base + 1, by omega⟩).stepAux O v1 _) = some _
      rw [hm1]
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · cases b <;> simp [hornerStepStmt, Stmt.stepAux, qStk7]
      · cases b <;> simp [hornerStepStmt, Stmt.stepAux, qStk7, v']
      · funext k; fin_cases k <;> cases b <;>
          simp [hornerStepStmt, Stmt.stepAux, qStk7, Function.update]
    change (flip bind (progStep7 m O))^[rest.length + 1]
      (progStep7 m O ⟨some ⟨base + 1, by omega⟩, v1,
        qStk7 s0 (b :: rest) x2 (List.replicate a' true) tmp s5 s6⟩) = _
    rw [hst]
    have hrep : List.replicate (rest.length + 1) true ++ tmp =
        List.replicate rest.length true ++ (true :: tmp) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: x2) (true :: tmp) a' v'

private lemma hornerRestore_steps {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool)
    (c base : ℕ) (hbase : base + 4 ≤ nΛ) (nextL : Fin nΛ)
    (hm2 : m ⟨base + 2, by omega⟩ = hornerStepStmt c base hbase nextL ⟨2, by omega⟩)
    (s0 s5 s6 : List Bool) (x2 x1 tmp : List Bool) (a' : ℕ) (v2 : Fin 3) :
    (flip bind (progStep7 m O))^[x2.length + 1]
      (some ⟨some ⟨base + 2, by omega⟩, v2,
        qStk7 s0 x1 x2 (List.replicate a' true) tmp s5 s6⟩) =
      some ⟨some ⟨base, by omega⟩, (0 : Fin 3),
        qStk7 s0 (x2.reverse ++ x1) [] (List.replicate a' true) tmp s5 s6⟩ := by
  induction x2 generalizing x1 tmp a' v2 with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some ((m ⟨base + 2, by omega⟩).stepAux O v2 _) = some _
    rw [hm2]
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [hornerStepStmt, Stmt.stepAux, qStk7]
    · simp [hornerStepStmt, Stmt.stepAux, qStk7]
    · funext k; fin_cases k <;> simp [hornerStepStmt, Stmt.stepAux, qStk7, Function.update]
  | cons b rest ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    let v' : Fin 3 := if b then (2 : Fin 3) else (1 : Fin 3)
    have hst : progStep7 m O ⟨some ⟨base + 2, by omega⟩, v2,
          qStk7 s0 x1 (b :: rest) (List.replicate a' true) tmp s5 s6⟩ =
        some ⟨some ⟨base + 2, by omega⟩, v',
          qStk7 s0 (b :: x1) rest (List.replicate a' true) tmp s5 s6⟩ := by
      change some ((m ⟨base + 2, by omega⟩).stepAux O v2 _) = some _
      rw [hm2]
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · cases b <;> simp [hornerStepStmt, Stmt.stepAux, qStk7]
      · cases b <;> simp [hornerStepStmt, Stmt.stepAux, qStk7, v']
      · funext k; fin_cases k <;> cases b <;>
          simp [hornerStepStmt, Stmt.stepAux, qStk7, Function.update]
    change (flip bind (progStep7 m O))^[rest.length + 1]
      (progStep7 m O ⟨some ⟨base + 2, by omega⟩, v2,
        qStk7 s0 x1 (b :: rest) (List.replicate a' true) tmp s5 s6⟩) = _
    rw [hst]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: x1) tmp a' v'

private lemma hornerMul_steps {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool)
    (c base : ℕ) (hbase : base + 4 ≤ nΛ) (nextL : Fin nΛ)
    (hm0 : m ⟨base, by omega⟩ = hornerStepStmt c base hbase nextL ⟨0, by omega⟩)
    (hm1 : m ⟨base + 1, by omega⟩ = hornerStepStmt c base hbase nextL ⟨1, by omega⟩)
    (hm2 : m ⟨base + 2, by omega⟩ = hornerStepStmt c base hbase nextL ⟨2, by omega⟩)
    (s0 xRev s5 s6 : List Bool) (accLen k : ℕ) (v0 : Fin 3) :
    (flip bind (progStep7 m O))^[accLen * (2 * xRev.length + 3) + 1]
      (some ⟨some ⟨base, by omega⟩, v0,
        qStk7 s0 xRev [] (List.replicate accLen true) (List.replicate k true) s5 s6⟩) =
      some ⟨some ⟨base + 3, by omega⟩, (0 : Fin 3),
        qStk7 s0 xRev [] [] (List.replicate (c + accLen * xRev.length + k) true) s5 s6⟩ := by
  induction accLen generalizing k v0 with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, Function.iterate_one]
    change some ((m ⟨base, by omega⟩).stepAux O v0 _) = some _
    rw [hm0]
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [hornerStepStmt, Stmt.stepAux, pushListStmt_stepAux, qStk7]
    · simp [hornerStepStmt, Stmt.stepAux, pushListStmt_stepAux, qStk7]
    · funext idx; fin_cases idx <;>
        simp [hornerStepStmt, Stmt.stepAux, pushListStmt_stepAux, qStk7, Function.update]
  | succ accLen ih =>
    have hsplit : (accLen + 1) * (2 * xRev.length + 3) + 1 =
        (accLen * (2 * xRev.length + 3) + 1) +
          ((xRev.length + 1) + ((xRev.length + 1) + 1)) := by ring
    rw [hsplit,
      Function.iterate_add_apply (f := flip bind (progStep7 m O))
        (accLen * (2 * xRev.length + 3) + 1),
      Function.iterate_add_apply (f := flip bind (progStep7 m O)) (xRev.length + 1),
      Function.iterate_add_apply (f := flip bind (progStep7 m O)) (xRev.length + 1),
      Function.iterate_one]
    have hpop : progStep7 m O ⟨some ⟨base, by omega⟩, v0,
          qStk7 s0 xRev [] (List.replicate (accLen + 1) true) (List.replicate k true) s5 s6⟩ =
        some ⟨some ⟨base + 1, by omega⟩, (1 : Fin 3),
          qStk7 s0 xRev [] (List.replicate accLen true) (List.replicate k true) s5 s6⟩ := by
      change some ((m ⟨base, by omega⟩).stepAux O v0 _) = some _
      rw [hm0]
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · simp [hornerStepStmt, Stmt.stepAux, qStk7, List.replicate_succ]
      · simp [hornerStepStmt, Stmt.stepAux, qStk7, List.replicate_succ]
      · funext idx; fin_cases idx <;>
          simp [hornerStepStmt, Stmt.stepAux, qStk7, List.replicate_succ, Function.update]
    change (flip bind (progStep7 m O))^[accLen * (2 * xRev.length + 3) + 1]
      ((flip bind (progStep7 m O))^[xRev.length + 1]
        ((flip bind (progStep7 m O))^[xRev.length + 1]
          (progStep7 m O ⟨some ⟨base, by omega⟩, v0,
            qStk7 s0 xRev [] (List.replicate (accLen + 1) true)
              (List.replicate k true) s5 s6⟩))) = _
    rw [hpop, hornerCopy_steps m O c base hbase nextL hm1 s0 s5 s6 xRev []
      (List.replicate k true) accLen (1 : Fin 3)]
    simp only [List.append_nil, ← List.replicate_add]
    have hrest := hornerRestore_steps m O c base hbase nextL hm2 s0 s5 s6 xRev.reverse []
      (List.replicate (xRev.length + k) true) accLen (0 : Fin 3)
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrest
    rw [hrest]
    have harith : c + accLen * xRev.length + (xRev.length + k) =
        c + (accLen + 1) * xRev.length + k := by ring
    simpa [harith] using ih (xRev.length + k) (0 : Fin 3)

private lemma hornerMove_steps {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool)
    (c base : ℕ) (hbase : base + 4 ≤ nΛ) (nextL : Fin nΛ)
    (hm3 : m ⟨base + 3, by omega⟩ = hornerStepStmt c base hbase nextL ⟨3, by omega⟩)
    (s0 xRev s5 s6 : List Bool) (mLen accLen : ℕ) (v3 : Fin 3) :
    (flip bind (progStep7 m O))^[mLen + 1]
      (some ⟨some ⟨base + 3, by omega⟩, v3,
        qStk7 s0 xRev [] (List.replicate accLen true) (List.replicate mLen true) s5 s6⟩) =
      some ⟨some nextL, (0 : Fin 3),
        qStk7 s0 xRev [] (List.replicate (mLen + accLen) true) [] s5 s6⟩ := by
  induction mLen generalizing accLen v3 with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    change some ((m ⟨base + 3, by omega⟩).stepAux O v3 _) = some _
    rw [hm3]
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [hornerStepStmt, Stmt.stepAux, qStk7]
    · simp [hornerStepStmt, Stmt.stepAux, qStk7]
    · funext idx; fin_cases idx <;> simp [hornerStepStmt, Stmt.stepAux, qStk7, Function.update]
  | succ mLen ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have hst : progStep7 m O ⟨some ⟨base + 3, by omega⟩, v3,
          qStk7 s0 xRev [] (List.replicate accLen true) (List.replicate (mLen + 1) true) s5 s6⟩ =
        some ⟨some ⟨base + 3, by omega⟩, (1 : Fin 3),
          qStk7 s0 xRev [] (List.replicate (accLen + 1) true)
            (List.replicate mLen true) s5 s6⟩ := by
      change some ((m ⟨base + 3, by omega⟩).stepAux O v3 _) = some _
      rw [hm3]
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · simp [hornerStepStmt, Stmt.stepAux, qStk7, List.replicate_succ]
      · simp [hornerStepStmt, Stmt.stepAux, qStk7, List.replicate_succ]
      · funext idx; fin_cases idx <;>
          simp [hornerStepStmt, Stmt.stepAux, qStk7, List.replicate_succ, Function.update]
    change (flip bind (progStep7 m O))^[mLen + 1]
      (progStep7 m O ⟨some ⟨base + 3, by omega⟩, v3,
        qStk7 s0 xRev [] (List.replicate accLen true)
          (List.replicate (mLen + 1) true) s5 s6⟩) = _
    rw [hst]
    have harith : mLen + (accLen + 1) = (mLen + 1) + accLen := by omega
    simpa [harith] using ih (accLen + 1) (1 : Fin 3)

private lemma hornerProgram_step {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool)
    (c base : ℕ) (hbase : base + 4 ≤ nΛ) (nextL : Fin nΛ)
    (hm0 : m ⟨base, by omega⟩ = hornerStepStmt c base hbase nextL ⟨0, by omega⟩)
    (hm1 : m ⟨base + 1, by omega⟩ = hornerStepStmt c base hbase nextL ⟨1, by omega⟩)
    (hm2 : m ⟨base + 2, by omega⟩ = hornerStepStmt c base hbase nextL ⟨2, by omega⟩)
    (hm3 : m ⟨base + 3, by omega⟩ = hornerStepStmt c base hbase nextL ⟨3, by omega⟩)
    (s0 xRev s5 s6 : List Bool) (a : ℕ) (v : Fin 3) :
    (flip bind (progStep7 m O))^[a * (3 * xRev.length + 3) + c + 2]
      (some ⟨some ⟨base, by omega⟩, v, qStk7 s0 xRev [] (List.replicate a true) [] s5 s6⟩) =
      some ⟨some nextL, (0 : Fin 3),
        qStk7 s0 xRev [] (List.replicate (a * xRev.length + c) true) [] s5 s6⟩ := by
  have htot : a * (3 * xRev.length + 3) + c + 2 =
      ((c + a * xRev.length + 0) + 1) + (a * (2 * xRev.length + 3) + 1) := by ring
  rw [htot, Function.iterate_add_apply]
  have hmul0 := hornerMul_steps m O c base hbase nextL hm0 hm1 hm2 s0 xRev s5 s6 a 0 v
  simp only [List.replicate_zero] at hmul0
  rw [hmul0]
  have hmove0 := hornerMove_steps m O c base hbase nextL hm3 s0 xRev s5 s6
    (c + a * xRev.length + 0) 0 (0 : Fin 3)
  simp only [List.replicate_zero] at hmove0
  have harith2 : c + a * xRev.length + 0 + 0 = a * xRev.length + c := by omega
  simpa [harith2] using hmove0

private lemma hornerProgram_list {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool)
    (cs : List ℕ) (base : ℕ) (hbase : base + 4 * cs.length ≤ nΛ)
    (hnext : base + 4 * cs.length < nΛ)
    (hm : ∀ (j : ℕ) (hj : j < cs.length) (off : Fin 4),
      m ⟨base + 4 * j + off.val, by omega⟩ =
        hornerStepStmt (cs.getD j 0) (base + 4 * j) (by omega)
          ⟨base + 4 * j + 4, by omega⟩ off)
    (s0 xRev s5 s6 : List Bool) (accP : Polynomial ℕ) (v : Fin 3) :
    (flip bind (progStep7 m O))^[(hornerTimePoly cs accP).eval xRev.length]
      (some ⟨some ⟨base, by omega⟩, v,
        qStk7 s0 xRev [] (List.replicate (accP.eval xRev.length) true) [] s5 s6⟩) =
      some ⟨some ⟨base + 4 * cs.length, hnext⟩, (if cs = [] then v else (0 : Fin 3)),
        qStk7 s0 xRev [] (List.replicate ((hornerValPoly cs accP).eval xRev.length) true)
          [] s5 s6⟩ := by
  induction cs generalizing base accP v with
  | nil => simp [hornerTimePoly, hornerValPoly]
  | cons c cs' ih =>
    simp only [List.length_cons] at hbase hnext
    simp only [hornerTimePoly, hornerValPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, List.length_cons, List.cons_ne_nil, ↓reduceIte]
    rw [Nat.add_comm, Function.iterate_add_apply, ← Nat.add_assoc]
    have hstep1 := hornerProgram_step m O c base (by omega) ⟨base + 4, by omega⟩
      (by simpa using hm 0 (by simp) ⟨0, by omega⟩)
      (by simpa using hm 0 (by simp) ⟨1, by omega⟩)
      (by simpa using hm 0 (by simp) ⟨2, by omega⟩)
      (by simpa using hm 0 (by simp) ⟨3, by omega⟩)
      s0 xRev s5 s6 (accP.eval xRev.length) v
    rw [hstep1]
    have hrec := ih (base + 4) (by omega) (by omega)
      (fun j hj off ↦ by
        have h := hm (j + 1) (by simp; omega) off
        have heq1 : base + 4 * (j + 1) + off.val = (base + 4) + 4 * j + off.val := by omega
        have heq2 : base + 4 * (j + 1) = (base + 4) + 4 * j := by omega
        have hget : (c :: cs').getD (j + 1) 0 = cs'.getD j 0 := rfl
        simpa [heq1, heq2, hget] using h)
      (accP * Polynomial.X + Polynomial.C c) (0 : Fin 3)
    have hvaleq : (accP * Polynomial.X + Polynomial.C c).eval xRev.length =
        accP.eval xRev.length * xRev.length + c := by simp
    rw [← hvaleq]
    have hfin : (⟨(base + 4) + 4 * cs'.length, by omega⟩ : Fin nΛ) =
        ⟨base + 4 * (cs'.length + 1), by omega⟩ := Fin.ext (by simp; omega)
    have hite : (if cs' = [] then (0 : Fin 3) else (0 : Fin 3)) = (0 : Fin 3) := by
      split_ifs <;> rfl
    simpa [hfin, hite] using hrec

private lemma flushProgram_steps {nΛ : ℕ} (m : Fin nΛ → Stmt 7 nΛ 3) (O : List Bool → Bool)
    (lFlush nextL : Fin nΛ)
    (hm : m lFlush =
      .pop (3 : Fin 7)
        (fun _ opt ↦ match opt with | none => (0 : Fin 3) | some _ => (1 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.push (5 : Fin 7) (fun _ ↦ false) (.goto (fun _ ↦ nextL)))
          (.push (5 : Fin 7) (fun _ ↦ true) (.goto (fun _ ↦ lFlush)))))
    (s0 s1 s5 s6 : List Bool) (k : ℕ) (v : Fin 3) :
    (flip bind (progStep7 m O))^[k + 1]
      (some ⟨some lFlush, v, qStk7 s0 s1 [] (List.replicate k true) [] s5 s6⟩) =
      some ⟨some nextL, (0 : Fin 3),
        qStk7 s0 s1 [] [] [] (false :: (List.replicate k true ++ s5)) s6⟩ := by
  let stepM := progStep7 m O
  induction k generalizing s5 v with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    change some ((m lFlush).stepAux O v _) = some _
    rw [hm]
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [Stmt.stepAux, qStk7]
    · simp [Stmt.stepAux, qStk7]
    · funext idx; fin_cases idx <;> simp [Stmt.stepAux, qStk7, Function.update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have hst : stepM ⟨some lFlush, v, qStk7 s0 s1 [] (List.replicate (k + 1) true) [] s5 s6⟩ =
        some ⟨some lFlush, (1 : Fin 3),
          qStk7 s0 s1 [] (List.replicate k true) [] (true :: s5) s6⟩ := by
      change some ((m lFlush).stepAux O v _) = some _
      rw [hm]
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · simp [Stmt.stepAux, qStk7, List.replicate_succ]
      · simp [Stmt.stepAux, qStk7, List.replicate_succ]
      · funext idx; fin_cases idx <;>
          simp [Stmt.stepAux, qStk7, List.replicate_succ, Function.update]
    change (flip bind stepM)^[k + 1]
      (stepM ⟨some lFlush, v, qStk7 s0 s1 [] (List.replicate (k + 1) true) [] s5 s6⟩) = _
    rw [hst]
    have hrep : List.replicate (k + 1) true ++ s5 = List.replicate k true ++ (true :: s5) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    exact ih (true :: s5) (1 : Fin 3)

private lemma univCopyX_steps (e : ℕ) (cs_t cs_w : List ℕ) (O : List Bool → Bool)
    (xs acc : List Bool) (v : Fin 3) :
    (flip bind ((univQueryTM e cs_t cs_w).step O))^[xs.length + 1]
      (some ⟨some ⟨0, by dsimp [univQueryTM]; omega⟩, v, qStk7 xs acc [] [] [] [] []⟩) =
      some ⟨some ⟨1, by dsimp [univQueryTM]; omega⟩, (0 : Fin 3),
        qStk7 [] (xs.reverse ++ acc) [] [] [] [] []⟩ := by
  let M := univQueryTM e cs_t cs_w
  have hnΛ : M.nΛ = 4 * cs_t.length + 4 * cs_w.length + 5 := rfl
  induction xs generalizing acc v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some ((M.m ⟨0, by omega⟩).stepAux O v _) = some _
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [M, univQueryTM, Stmt.stepAux, qStk7]
    · simp [M, univQueryTM, Stmt.stepAux, qStk7]
    · funext idx; fin_cases idx <;> simp [M, univQueryTM, Stmt.stepAux, qStk7, Function.update]
  | cons b rest ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    let v' : Fin 3 := if b then (2 : Fin 3) else (1 : Fin 3)
    have hst : M.step O ⟨some ⟨0, by omega⟩, v, qStk7 (b :: rest) acc [] [] [] [] []⟩ =
        some ⟨some ⟨0, by omega⟩, v', qStk7 rest (b :: acc) [] [] [] [] []⟩ := by
      change some ((M.m ⟨0, by omega⟩).stepAux O v _) = some _
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · cases b <;> simp [M, univQueryTM, Stmt.stepAux, qStk7]
      · cases b <;> simp [M, univQueryTM, Stmt.stepAux, qStk7, v']
      · funext idx; fin_cases idx <;> cases b <;>
          simp [M, univQueryTM, Stmt.stepAux, qStk7, Function.update]
    change (flip bind (M.step O))^[rest.length + 1]
      (M.step O ⟨some ⟨0, by omega⟩, v, qStk7 (b :: rest) acc [] [] [] [] []⟩) = _
    rw [hst]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc) v'

private lemma univDoubleX_steps (e : ℕ) (cs_t cs_w : List ℕ) (O : List Bool → Bool)
    (xRev tail : List Bool) (v : Fin 3) :
    let doubleX := 1 + 4 * cs_t.length + 1 + 4 * cs_w.length + 1
    (flip bind ((univQueryTM e cs_t cs_w).step O))^[xRev.length + 1]
      (some ⟨some ⟨doubleX, by dsimp [univQueryTM]; omega⟩, v, qStk7 [] xRev [] [] [] tail []⟩) =
      some ⟨some ⟨doubleX + 1, by dsimp [univQueryTM]; omega⟩, (0 : Fin 3),
        qStk7 [] [] [] [] [] (doubleBits xRev.reverse ++ tail) []⟩ := by
  dsimp only
  let M := univQueryTM e cs_t cs_w
  have hnΛ : M.nΛ = 4 * cs_t.length + 4 * cs_w.length + 5 := rfl
  let flushT := 1 + 4 * cs_t.length
  let baseW := flushT + 1
  let flushW := baseW + 4 * cs_w.length
  let doubleX := flushW + 1
  let headerQ := doubleX + 1
  have hmDX : M.m ⟨doubleX, by omega⟩ =
      .pop (1 : Fin 7)
        (fun _ opt ↦ match opt with
          | none => (0 : Fin 3)
          | some false => (1 : Fin 3)
          | some true => (2 : Fin 3))
        (.branch (fun v ↦ decide (v.val = 0))
          (.goto (fun _ ↦ ⟨headerQ, by omega⟩))
          (.push (5 : Fin 7) (fun v ↦ decide (v.val = 2))
            (.push (5 : Fin 7) (fun _ ↦ true)
              (.goto (fun _ ↦ ⟨doubleX, by omega⟩))))) := by
    have hne0 : doubleX ≠ 0 := by omega
    have hnotT : ¬ doubleX < flushT := by omega
    have hneFT : doubleX ≠ flushT := by omega
    have hnotW : ¬ doubleX < flushW := by omega
    have hneFW : doubleX ≠ flushW := by omega
    simp only [M, univQueryTM, hne0, ↓reduceDIte, hnotT, hneFT, hnotW, hneFW,
      flushT, baseW, flushW, doubleX, headerQ]
  induction xRev generalizing tail v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some ((M.m ⟨doubleX, by omega⟩).stepAux O v _) = some _
    rw [hmDX]
    congr 1
    refine cfg_ext ?_ ?_ ?_
    · simp [Stmt.stepAux, qStk7, headerQ, doubleX, flushW, baseW, flushT]
    · simp [Stmt.stepAux, qStk7]
    · funext idx; fin_cases idx <;> simp [Stmt.stepAux, qStk7, Function.update, doubleBits]
  | cons b rest ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    let v' : Fin 3 := if b then (2 : Fin 3) else (1 : Fin 3)
    have hst : M.step O ⟨some ⟨doubleX, by omega⟩, v, qStk7 [] (b :: rest) [] [] [] tail []⟩ =
        some ⟨some ⟨doubleX, by omega⟩, v', qStk7 [] rest [] [] [] (true :: b :: tail) []⟩ := by
      change some ((M.m ⟨doubleX, by omega⟩).stepAux O v _) = some _
      rw [hmDX]
      congr 1
      refine cfg_ext ?_ ?_ ?_
      · cases b <;> simp [M, univQueryTM, Stmt.stepAux, qStk7]
      · cases b <;> simp [M, univQueryTM, Stmt.stepAux, qStk7, v']
      · funext idx; fin_cases idx <;> cases b <;>
          simp [M, univQueryTM, Stmt.stepAux, qStk7, Function.update]
    change (flip bind (M.step O))^[rest.length + 1]
      (M.step O ⟨some ⟨doubleX, by omega⟩, v, qStk7 [] (b :: rest) [] [] [] tail []⟩) = _
    rw [hst]
    have hdb : doubleBits (b :: rest).reverse ++ tail =
        doubleBits rest.reverse ++ (true :: b :: tail) := by
      rw [List.reverse_cons, doubleBits_append, List.append_assoc]
      rfl
    rw [hdb]
    exact ih (true :: b :: tail) v'

private lemma univHeaderQ_step (e : ℕ) (p_w p_t : Polynomial ℕ) (O : List Bool → Bool)
    (x : List Bool) :
    let cs_t := polyCoeffsRev p_t
    let cs_w := polyCoeffsRev p_w
    let headerQ := 1 + 4 * cs_t.length + 1 + 4 * cs_w.length + 2
    let tailQ := doubleBits x ++ false ::
      (List.replicate (p_w.eval x.length) true ++ false :: List.replicate (p_t.eval x.length) true)
    let ans := O (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length))
    (univQueryTM e cs_t cs_w).step O
      ⟨some ⟨headerQ, by dsimp [univQueryTM]; omega⟩, (0 : Fin 3), qStk7 [] [] [] [] [] tailQ []⟩ =
      some ⟨none, (if ans then (1 : Fin 3) else (0 : Fin 3)),
        qStk7 [] [] [] [] [] (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length))
          [ans]⟩ := by
  intro cs_t cs_w headerQ tailQ ans
  let M := univQueryTM e cs_t cs_w
  have hnΛ : M.nΛ = 4 * cs_t.length + 4 * cs_w.length + 5 := rfl
  let flushT := 1 + 4 * cs_t.length
  let baseW := flushT + 1
  let flushW := baseW + 4 * cs_w.length
  let doubleX := flushW + 1
  have hmH : M.m ⟨headerQ, by omega⟩ =
      pushListStmt (5 : Fin 7) (List.replicate e true ++ [false])
        (.query (5 : Fin 7)
          (fun _ a ↦ if a then (1 : Fin 3) else (0 : Fin 3))
          (.push (6 : Fin 7) (fun v ↦ decide (v.val = 1)) .halt)) := by
    have hne0 : headerQ ≠ 0 := by omega
    have hnotT : ¬ headerQ < flushT := by omega
    have hneFT : headerQ ≠ flushT := by omega
    have hnotW : ¬ headerQ < flushW := by omega
    have hneFW : headerQ ≠ flushW := by omega
    have hneDX : headerQ ≠ doubleX := by omega
    simp only [M, univQueryTM, hne0, ↓reduceDIte, hnotT, hneFT, hnotW, hneFW, hneDX,
      flushT, baseW, flushW, doubleX, headerQ]
  have hfull : (List.replicate e true ++ [false]) ++ tailQ =
      encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length) := by
    simp [encUnivQuery, tailQ, List.append_assoc]
  change some ((M.m ⟨headerQ, by omega⟩).stepAux O (0 : Fin 3) _) = some _
  rw [hmH, pushListStmt_stepAux]
  congr 1
  refine cfg_ext ?_ ?_ ?_
  · simp [Stmt.stepAux, qStk7]
  · simp only [Stmt.stepAux, qStk7, Function.update_self, hfull, ans]
  · funext idx
    simp only [Stmt.stepAux, qStk7, Function.update_self, hfull]
    fin_cases idx
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [ans]
      cases O (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length)) <;> rfl

private theorem univQueryTM_inP (e : ℕ) (p_w p_t : Polynomial ℕ) (O : List Bool → Bool) :
    InP O (fun x ↦ O (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length))) := by
  let cs_t := polyCoeffsRev p_t
  let cs_w := polyCoeffsRev p_w
  let M := univQueryTM e cs_t cs_w
  have hnΛ : M.nΛ = 4 * cs_t.length + 4 * cs_w.length + 5 := rfl
  let P_tot : Polynomial ℕ :=
    (Polynomial.X + 1) + hornerTimePoly cs_t 0 + (p_t + 1) +
      hornerTimePoly cs_w 0 + (p_w + 1) + (Polynomial.X + 1) + 1
  refine ⟨M, P_tot, fun x ↦ ?_⟩
  have hstepM : progStep7 M.m O = M.step O := by
    funext cfg
    cases cfg with | mk l v S => cases l <;> rfl
  let flushT := 1 + 4 * cs_t.length
  let baseW := flushT + 1
  let flushW := baseW + 4 * cs_w.length
  let doubleX := flushW + 1
  let headerQ := doubleX + 1
  have hhornerT :
      (flip bind (M.step O))^[(hornerTimePoly cs_t 0).eval x.length]
        (some ⟨some ⟨1, by omega⟩, (0 : Fin 3), qStk7 [] x.reverse [] [] [] [] []⟩) =
        some ⟨some ⟨flushT, by omega⟩, (0 : Fin 3),
          qStk7 [] x.reverse [] (List.replicate (p_t.eval x.length) true) [] [] []⟩ := by
    have h := hornerProgram_list M.m O cs_t 1 (by omega) (by omega)
      (fun j hj off ↦ by
        have hlt : 1 + 4 * j + off.val < 1 + 4 * cs_t.length := by omega
        have hne0 : 1 + 4 * j + off.val ≠ 0 := by omega
        have hdiv : (1 + 4 * j + off.val - 1) / 4 = j := by omega
        have hmod : (1 + 4 * j + off.val - 1) % 4 = off.val := by omega
        simp only [M, univQueryTM, hne0, ↓reduceDIte, hlt, hdiv, hmod, Fin.eta])
      [] x.reverse [] [] 0 (0 : Fin 3)
    rw [hstepM] at h
    have hval : (hornerValPoly cs_t 0).eval x.reverse.length = p_t.eval x.length := by
      rw [hornerValPoly_eval, Polynomial.eval_zero, List.length_reverse]
      exact hornerList_polyCoeffsRev p_t x.length
    have hite : (if cs_t = [] then (0 : Fin 3) else (0 : Fin 3)) = (0 : Fin 3) := by
      split_ifs <;> rfl
    rw [hval, List.length_reverse, hite] at h
    simpa [flushT] using h
  have hflushT :
      (flip bind (M.step O))^[p_t.eval x.length + 1]
        (some ⟨some ⟨flushT, by omega⟩, (0 : Fin 3),
          qStk7 [] x.reverse [] (List.replicate (p_t.eval x.length) true) [] [] []⟩) =
        some ⟨some ⟨baseW, by omega⟩, (0 : Fin 3),
          qStk7 [] x.reverse [] [] [] (false :: List.replicate (p_t.eval x.length) true) []⟩ := by
    have h := flushProgram_steps M.m O ⟨flushT, by omega⟩ ⟨baseW, by omega⟩
      (by
        have hne0 : flushT ≠ 0 := by omega
        have hnlt : ¬ flushT < flushT := lt_irrefl _
        simp only [M, univQueryTM, hne0, ↓reduceDIte, hnlt, flushT, baseW])
      [] x.reverse [] [] (p_t.eval x.length) (0 : Fin 3)
    rw [hstepM] at h
    simpa using h
  have hhornerW :
      (flip bind (M.step O))^[(hornerTimePoly cs_w 0).eval x.length]
        (some ⟨some ⟨baseW, by omega⟩, (0 : Fin 3),
          qStk7 [] x.reverse [] [] [] (false :: List.replicate (p_t.eval x.length) true) []⟩) =
        some ⟨some ⟨flushW, by omega⟩, (0 : Fin 3),
          qStk7 [] x.reverse [] (List.replicate (p_w.eval x.length) true) []
            (false :: List.replicate (p_t.eval x.length) true) []⟩ := by
    have h := hornerProgram_list M.m O cs_w baseW (by omega) (by omega)
      (fun j hj off ↦ by
        have hne0 : baseW + 4 * j + off.val ≠ 0 := by omega
        have hnotT : ¬ baseW + 4 * j + off.val < flushT := by omega
        have hneFT : baseW + 4 * j + off.val ≠ flushT := by omega
        have hltW : baseW + 4 * j + off.val < flushW := by omega
        have hdiv : (baseW + 4 * j + off.val - baseW) / 4 = j := by omega
        have hmod : (baseW + 4 * j + off.val - baseW) % 4 = off.val := by omega
        simp only [M, univQueryTM, hne0, ↓reduceDIte, hnotT, hneFT, hltW, hdiv, hmod, Fin.eta,
          flushT, baseW, flushW])
      [] x.reverse (false :: List.replicate (p_t.eval x.length) true) [] 0 (0 : Fin 3)
    rw [hstepM] at h
    have hval : (hornerValPoly cs_w 0).eval x.reverse.length = p_w.eval x.length := by
      rw [hornerValPoly_eval, Polynomial.eval_zero, List.length_reverse]
      exact hornerList_polyCoeffsRev p_w x.length
    have hite : (if cs_w = [] then (0 : Fin 3) else (0 : Fin 3)) = (0 : Fin 3) := by
      split_ifs <;> rfl
    rw [hval, List.length_reverse, hite] at h
    simpa [flushW] using h
  have hflushW :
      (flip bind (M.step O))^[p_w.eval x.length + 1]
        (some ⟨some ⟨flushW, by omega⟩, (0 : Fin 3),
          qStk7 [] x.reverse [] (List.replicate (p_w.eval x.length) true) []
            (false :: List.replicate (p_t.eval x.length) true) []⟩) =
        some ⟨some ⟨doubleX, by omega⟩, (0 : Fin 3),
          qStk7 [] x.reverse [] [] []
            (false :: (List.replicate (p_w.eval x.length) true ++
              false :: List.replicate (p_t.eval x.length) true)) []⟩ := by
    have h := flushProgram_steps M.m O ⟨flushW, by omega⟩ ⟨doubleX, by omega⟩
      (by
        have hne0 : flushW ≠ 0 := by omega
        have hnotT : ¬ flushW < flushT := by omega
        have hneFT : flushW ≠ flushT := by omega
        have hnltW : ¬ flushW < flushW := lt_irrefl _
        simp only [M, univQueryTM, hne0, ↓reduceDIte, hnotT, hneFT, hnltW,
          flushT, baseW, flushW, doubleX])
      [] x.reverse (false :: List.replicate (p_t.eval x.length) true) []
      (p_w.eval x.length) (0 : Fin 3)
    rw [hstepM] at h
    exact h
  let ans := O (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length))
  let s1 := x.length + 1
  let s2 := (hornerTimePoly cs_t 0).eval x.length
  let s3 := p_t.eval x.length + 1
  let s4 := (hornerTimePoly cs_w 0).eval x.length
  let s5 := p_w.eval x.length + 1
  let s6 := x.length + 1
  let s_tot := 1 + (s6 + (s5 + (s4 + (s3 + (s2 + s1)))))
  refine ⟨s_tot, ?_, ⟨none, (if ans then (1 : Fin 3) else (0 : Fin 3)),
    qStk7 [] [] [] [] [] (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length)) [ans]⟩,
    ?_, rfl, rfl⟩
  · simp only [s_tot, s1, s2, s3, s4, s5, s6, P_tot, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  · have hinit : M.initCfg x = ⟨some ⟨0, by omega⟩, (0 : Fin 3), qStk7 x [] [] [] [] [] []⟩ := by
      refine cfg_ext rfl rfl ?_
      funext idx; fin_cases idx <;> simp [M, univQueryTM, initCfg, qStk7]
    rw [hinit]
    simp only [s_tot]
    rw [Function.iterate_add_apply (f := flip bind (M.step O)) 1,
      Function.iterate_add_apply (f := flip bind (M.step O)) s6,
      Function.iterate_add_apply (f := flip bind (M.step O)) s5,
      Function.iterate_add_apply (f := flip bind (M.step O)) s4,
      Function.iterate_add_apply (f := flip bind (M.step O)) s3,
      Function.iterate_add_apply (f := flip bind (M.step O)) s2]
    dsimp only [s1, s2, s3, s4, s5, s6]
    rw [univCopyX_steps e cs_t cs_w O x [] (0 : Fin 3), List.append_nil,
      hhornerT, hflushT, hhornerW, hflushW]
    have hxrevlen : x.reverse.length = x.length := List.length_reverse
    rw [← hxrevlen, univDoubleX_steps e cs_t cs_w O x.reverse _ (0 : Fin 3)]
    simp only [List.reverse_reverse, hxrevlen, Function.iterate_one]
    exact univHeaderQ_step e p_w p_t O x

end HornerQueryBuilder

/-- **Baker–Gill–Solovay collapse theorem (`∃ A, P^A = NP^A`)**: there exists a concrete oracle
`A : List Bool → Bool` such that `InP A L ↔ InNP A L` for every binary decision language `L`. -/
theorem exists_oracle_P_eq_NP :
    ∃ A : List Bool → Bool, ∀ L : List Bool → Bool, InP A L ↔ InNP A L := by
  obtain ⟨enumM, henumM⟩ := exists_surjective_nat OracleTM2
  let A := univOracle enumM
  refine ⟨A, fun L ↦ ?_⟩
  constructor
  · exact inP_subset_inNP A
  · rintro ⟨p_w, p_v, M, V, hV, hL⟩
    obtain ⟨e, he⟩ := henumM M
    subst he
    let q_in : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + 1 + p_w
    let p_t : Polynomial ℕ := Polynomial.C ((enumM e).maxPush + 1) * p_v.comp q_in
    have hEq : (fun x ↦ A (encUnivQuery e x (p_w.eval x.length) (p_t.eval x.length))) = L := by
      funext x
      exact univOracle_decides_NP_verifier enumM hV hL x
    rw [← hEq]
    exact univQueryTM_inP e p_w p_t A

end Turing.OracleTM2
