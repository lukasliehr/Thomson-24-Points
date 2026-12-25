import P24.TermBound
import P24.TermTab
import P24.TermGram
import P24.TermEnv
import P24.TermCond

/-! # Reading the packed numbers of the certificate -/

noncomputable section
namespace P24.Term
open Finset Ex CAP

/-- the check that the list of triples is complete -/
def covB (C : Cert) (a b : Label) : Bool :=
  Nat.blt (C.cov a b).1 C.nT &&
  match (C.cov a b).2.2 with
  | 0 => decide ((C.cov a b).2.1 = 0 ∧ a = C.A (C.cov a b).1 ∧ b = C.B (C.cov a b).1)
  | 1 => decide ((C.cov a b).2.1 = 0 ∧ b = C.A (C.cov a b).1 ∧ a = C.B (C.cov a b).1)
  | 2 => decide ((C.cov a b).2.1 = a ∧ mu a (C.A (C.cov a b).1) = 0 ∧ mu a (C.B (C.cov a b).1) = b)
  | 3 => decide ((C.cov a b).2.1 = a ∧ mu a (C.A (C.cov a b).1) = b ∧ mu a (C.B (C.cov a b).1) = 0)
  | 4 => decide ((C.cov a b).2.1 = b ∧ mu b (C.A (C.cov a b).1) = 0 ∧ mu b (C.B (C.cov a b).1) = a)
  | _ => decide ((C.cov a b).2.1 = b ∧ mu b (C.A (C.cov a b).1) = a ∧ mu b (C.B (C.cov a b).1) = 0)
theorem cover_of {C : Cert} (h : ∀ a b : Label, a ≠ 0 → b ≠ 0 → a ≠ b → covB C a b = true) (a b : Label) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) : (C.cov a b).1 < C.nT ∧
      match (C.cov a b).2.2 with
      | 0 => (C.cov a b).2.1 = 0 ∧ a = C.A (C.cov a b).1 ∧ b = C.B (C.cov a b).1
      | 1 => (C.cov a b).2.1 = 0 ∧ b = C.A (C.cov a b).1 ∧ a = C.B (C.cov a b).1
      | 2 => (C.cov a b).2.1 = a ∧ mu a (C.A (C.cov a b).1) = 0 ∧ mu a (C.B (C.cov a b).1) = b
      | 3 => (C.cov a b).2.1 = a ∧ mu a (C.A (C.cov a b).1) = b ∧ mu a (C.B (C.cov a b).1) = 0
      | 4 => (C.cov a b).2.1 = b ∧ mu b (C.A (C.cov a b).1) = 0 ∧ mu b (C.B (C.cov a b).1) = a
      | _ => (C.cov a b).2.1 = b ∧ mu b (C.A (C.cov a b).1) = a ∧ mu b (C.B (C.cov a b).1) = 0 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (h a b ha hb hab)
  refine ⟨Nat.blt_eq.mp h1, ?_⟩
  revert h2
  generalize (C.cov a b).2.2 = k
  rcases k with _ | _ | _ | _ | _ | k <;> intro h <;> have t := of_decide_eq_true h <;> exact t

/-- the last inequality of the certificate over the integers -/
theorem final_of {C : Cert} {N M : ℤ} (h : M ≤ -(6 * C.K) - 24 * (∑ q ∈ range 6, ∑ p ∈ range 6,
    (((C.D.G 0 >>> (C.D.wG * Dat.ix 0 0 p 0 q) &&& mask C.D.wG : ℕ) : ℤ) - 2 ^ (C.D.wG - 1))) - 24 * ∑ l ∈ range C.g.Lz, C.cor l 0)
    (h2 : N * 10 ^ 20 + 1256637061435917295388 * (C.D.lA * C.ua : ℕ) ≤ M * 10 ^ 20) :
    (N : ℝ) ≤ -(6 * C.K : ℝ) - 24 * (∑ q ∈ range 6, ∑ p ∈ range 6, C.D.g 0 0 p 0 q) - 24 * ∑ l ∈ range C.g.Lz, (C.cor l 0 : ℝ) -
      4 * Real.pi * ((C.D.lA : ℝ) * C.ua) := by
  have h1 : (M : ℝ) ≤ -(6 * C.K : ℝ) - 24 * (∑ q ∈ range 6, ∑ p ∈ range 6, C.D.g 0 0 p 0 q) - 24 * ∑ l ∈ range C.g.Lz, (C.cor l 0 : ℝ) := by
    unfold Dat.g digR
    exact_mod_cast h
  have h3 : (N : ℝ) * 10 ^ 20 + 1256637061435917295388 * ((C.D.lA : ℝ) * C.ua) ≤ M * 10 ^ 20 := by exact_mod_cast h2
  have h4 : 4 * Real.pi * ((C.D.lA : ℝ) * C.ua) ≤ 1256637061435917295388 / 10 ^ 20 * ((C.D.lA : ℝ) * C.ua) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  norm_num at h3 h4
  linarith

/-- the packed conditional forces are the combinations of the products of the weights and the approximations of `P24.TermCond` -/
def CqOk (C : Cert) : Prop := ∀ a : Label, ∀ j ∈ range 3, ∀ i ∈ range (9 - j),
  2 ^ 36 * (((C.D.Cq a.val >>> (C.D.wQ * (9 * j + i)) &&& mask C.D.wQ : ℕ) : ℤ) - 2 ^ (C.D.wQ - 1)) =
    if a = 0 ∨ a = 1 then 0 else ∑ m : Fin 3, (C.cl m.val : ℤ) * (hC m j * pC m a i)
instance (C : Cert) : Decidable (CqOk C) := by unfold CqOk; infer_instance

/-- one power of the feature of the label 1 -/
theorem cq_row {C : Cert} (h : CqOk C) (a : Label) (h0 : a ≠ 0) (h1 : a ≠ 1) (j : ℕ) (hj : j < 3) (f : ℝ) :
    2 ^ 36 * ∑ i ∈ range (9 - j), digR C.D.wQ (C.D.Cq a.val) (9 * j + i) * f ^ i =
      ∑ m : Fin 3, (C.cl m.val : ℝ) * ((hC m j : ℝ) * ∑ i ∈ range 9, (pC m a i : ℝ) * f ^ i) := by
  have e : ∀ m : Fin 3, (hC m j : ℝ) * ∑ i ∈ range 9, (pC m a i : ℝ) * f ^ i = ∑ i ∈ range (9 - j), (hC m j : ℝ) * ((pC m a i : ℝ) * f ^ i) := by
    intro m
    rw [mul_sum]
    refine (sum_subset (range_subset_range.mpr (by omega)) fun i hi hn => ?_).symm
    have hi := mem_range.mp hi
    have hn := mem_range.not.mp hn
    by_cases k : m.val < j
    · rw [show hC m j = 0 from hC_zero m ⟨j, hj⟩ k]; simp
    · rw [show pC m a i = 0 from pC_zero m a h0 ⟨i, hi⟩ (by simp only; omega)]; simp
  simp only [e]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have k := h a j (mem_range.mpr hj) i hi
  rw [if_neg (not_or.mpr ⟨h0, h1⟩)] at k
  have k' : (2 : ℝ) ^ 36 * digR C.D.wQ (C.D.Cq a.val) (9 * j + i) = ∑ m : Fin 3, (C.cl m.val : ℝ) * ((hC m j : ℝ) * pC m a i) := by
    unfold digR; exact_mod_cast k
  rw [← mul_assoc, k', sum_mul]
  exact sum_congr rfl fun m _ => by ring

theorem cq_zero {C : Cert} (h : CqOk C) (a : Label) (h0 : a = 0 ∨ a = 1) (j : ℕ) (hj : j < 3) (f : ℝ) :
    ∑ i ∈ range (9 - j), digR C.D.wQ (C.D.Cq a.val) (9 * j + i) * f ^ i = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have k := h a j (mem_range.mpr hj) i hi
  rw [if_pos h0] at k
  have k' : digR C.D.wQ (C.D.Cq a.val) (9 * j + i) = 0 := by
    have : ((2 : ℤ) ^ 36) ≠ 0 := by norm_num
    have := (mul_eq_zero.mp k).resolve_left this
    unfold digR; exact_mod_cast this
  rw [k', zero_mul]

/-- the approximations of the force used by the certificate are those of `P24.TermEnv` and `P24.TermCond` -/
theorem env_of {C : Cert} (h0 : C.cF = 2 ^ 36) (h1 : C.D.m = 12)
    (hf : ∀ a : Label, C.D.cp a.val = eCp a.val ∧ C.D.cn a.val = eCn a.val ∧ C.D.s a.val = eSh a.val)
    (hw : C.D.wF = wE) (hp : ∀ a, C.D.Fp a = pT a)
    (hq : ∀ a : Label, a ≠ 0 → ∀ i ∈ range 11, (((C.D.S (C.qe a) >>> (C.D.wS * i) &&& mask C.D.wS : ℕ) : ℤ) - 2 ^ (C.D.wS - 1)) =
      4 * C.bF * qE a i + 4 * ∑ m : Fin 3, (C.cl m.val : ℤ) * if a = 1 then yC m i else qC m a i) (hc : CqOk C) : ∃ H p e, C.Env H p e := by
  have e' : ∀ (a : Label) u, C.D.f a.val u = phi a u := by
    intro a u
    obtain ⟨f1, f2, f3⟩ := hf a
    unfold Dat.f phi; rw [f1, f2, f3, h1]
  have c0 : (C.cF : ℝ) = 2 ^ 36 := by rw [h0]; norm_num
  refine ⟨fun m v => Hc m (phi 1 v), fun m a u => ∑ i ∈ range 9, (pC m a i : ℝ) * phi a u ^ i,
    fun m a u => ∑ i ∈ range 11, ((if a = 1 then yC m i else qC m a i : ℤ) : ℝ) * phi a u ^ i, ?_, fun m v => cond_abs m v, ?_, ?_, ?_⟩
  · intro a u v
    unfold Dat.cf
    rw [show C.D.f 1 v = phi 1 v from e' 1 v]
    simp only [e' a]
    generalize phi 1 v = z
    by_cases k : a = 0 ∨ a = 1
    · rw [if_pos k]
      have k0 := cq_zero hc a k 0 (by norm_num) (phi a u)
      have k1 := cq_zero hc a k 1 (by norm_num) (phi a u)
      have k2 := cq_zero hc a k 2 (by norm_num) (phi a u)
      norm_num at k0 k1 k2
      rw [k0, k1, k2]; ring
    · rw [if_neg k]
      obtain ⟨a0, a1⟩ := not_or.mp k
      have k0 := cq_row hc a a0 a1 0 (by norm_num) (phi a u)
      have k1 := cq_row hc a a0 a1 1 (by norm_num) (phi a u)
      have k2 := cq_row hc a a0 a1 2 (by norm_num) (phi a u)
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_one, show 9 * 2 = 18 from rfl, show 9 - 1 = 8 from rfl, show 9 - 2 = 7 from rfl] at k0 k1 k2
      unfold Hc
      generalize phi a u = f at *
      simp only [Fin.sum_univ_three] at k0 k1 k2 ⊢
      rw [sum_range_succ (fun i => (hC 0 i : ℝ) * z ^ i), sum_range_succ (fun i => (hC 0 i : ℝ) * z ^ i), sum_range_one,
        sum_range_succ (fun i => (hC 1 i : ℝ) * z ^ i), sum_range_succ (fun i => (hC 1 i : ℝ) * z ^ i), sum_range_one,
        sum_range_succ (fun i => (hC 2 i : ℝ) * z ^ i), sum_range_succ (fun i => (hC 2 i : ℝ) * z ^ i), sum_range_one]
      linear_combination (z ^ 2 * k2 + z * k1 + k0) / 2 ^ 36
  · intro m a a0 a1 s hs l1 l2
    simp only [if_neg a1]
    rw [c0]
    exact cond_env m a a0 a1 s hs l1 l2
  · intro m s hs l1 l2
    simp only [if_true]
    rw [c0]
    exact cond_end m s hs l1 l2
  intro a ha s hs l1 l2
  have h := env_ok a ha s hs l1 l2
  have e := e' a
  have e1 : C.D.pf a.val (1 - s ^ 2 / 2) = ∑ i ∈ range 9, (pE a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i := by
    unfold Dat.pf
    refine sum_congr rfl fun i _ => ?_
    rw [hw, hp, e, pE_digR]
  have e2 : C.D.P (C.qe a) a.val (1 - s ^ 2 / 2) = 4 * C.bF * ∑ i ∈ range 11, (qE a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i +
      4 * ∑ m : Fin 3, (C.cl m.val : ℝ) * ∑ i ∈ range 11, ((if a = 1 then yC m i else qC m a i : ℤ) : ℝ) * phi a (1 - s ^ 2 / 2) ^ i := by
    unfold Dat.P
    rw [mul_sum, sum_congr rfl fun m _ => mul_sum _ _ _, sum_comm, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := hq a ha i hi
    have q : digR C.D.wS (C.D.S (C.qe a)) i =
        4 * C.bF * qE a i + 4 * ∑ m : Fin 3, (C.cl m.val : ℝ) * ((if a = 1 then yC m i else qC m a i : ℤ) : ℝ) := by unfold digR; exact_mod_cast this
    rw [q, e, add_mul, mul_assoc 4 (∑ m : Fin 3, _), sum_mul]
    congr 1
    · ring
    · congr 1; exact sum_congr rfl fun m _ => by ring
  rw [e1, e2, c0]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _

end P24.Term
