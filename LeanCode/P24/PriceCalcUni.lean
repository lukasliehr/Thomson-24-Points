import P24.PriceCalcLane
/-!
# Polynomials in one variable: residues, coefficients, tails
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset MvPolynomial P24.Walk P24.PC
/-- only the first variable occurs -/
def Uq (p : Pol) : Prop := ∀ m ∈ p.support, m 1 = 0 ∧ m 2 = 0
theorem Uq.add {p q : Pol} (h : Uq p) (k : Uq q) : Uq (p + q) := by
  classical
  intro m hm
  rcases mem_union.mp (support_add hm) with a|a <;> [exact h m a; exact k m a]
theorem Uq.neg {p : Pol} (h : Uq p) : Uq (-p) := by unfold Uq; rw [support_neg]; exact h
theorem Uq.sub {p q : Pol} (h : Uq p) (k : Uq q) : Uq (p - q) := by rw [sub_eq_add_neg]; exact h.add k.neg
theorem Uq.mul {p q : Pol} (h : Uq p) (k : Uq q) : Uq (p * q) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (support_mul p q hm)
  have := h a ha; have := k b hb
  simp only [Finsupp.add_apply]; omega
theorem Uq.C (c : ℤ) : Uq (MvPolynomial.C c) := by
  classical
  intro m hm
  rw [mem_singleton.mp (support_monomial_subset hm)]; exact ⟨rfl, rfl⟩
theorem Uq.X : Uq (MvPolynomial.X 0) := by
  classical
  intro m hm
  rw [mem_singleton.mp (support_monomial_subset hm)]; simp
theorem Uq.pow {p : Pol} (h : Uq p) (k : ℕ) : Uq (p ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Uq.C 1
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem Uq.sum {ι : Type*} (s : Finset ι) (f : ι → Pol) (h : ∀ i ∈ s, Uq (f i)) : Uq (∑ i ∈ s, f i) := by
  classical
  intro m hm
  obtain ⟨i, hi, k⟩ := mem_biUnion.mp (support_sum hm)
  exact h i hi m k
theorem Bd.pow {p : Pol} {d M : ℕ} (h : Bd p d M) (k : ℕ) : Bd (p ^ k) (k * d) (M ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul, pow_zero]; exact (Bd.C 1).mono le_rfl le_rfl
  | succ k ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem Uq.wt {p : Pol} (h : Uq p) (D : ℕ) {m : Mon} (hm : m ∈ p.support) : wt D m = m 0 ∧ dg m = m 0 := by
  have := h m hm; unfold PriceCalc.wt dg; rw [this.1, this.2]; simp
/-- the value is a polynomial in the first variable with the coefficients `cf` -/
theorem Uq.at {p : Pol} (h : Uq p) {D n : ℕ} (hn : ∀ m ∈ p.support, dg m < n) (x : Fin 3 → ℝ) : at' x p = ∑ e ∈ range n, (cf D p e : ℝ) * x 0 ^ e := by
  classical
  rw [at_eq, ← sum_fiberwise_of_maps_to (s := p.support) (t := range n) (g := PriceCalc.wt D) (fun m hm => mem_range.mpr (by rw [(h.wt D hm).1, ← (h.wt D hm).2]; exact hn m hm))]
  refine sum_congr rfl fun e _ => ?_
  rw [cf]; push_cast; rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm, w⟩ := mem_filter.mp hm
  have a := h.wt D hm
  rw [mo, (h m hm).1, (h m hm).2, pow_zero, pow_zero, mul_one, mul_one, ← w, a.1]
theorem mod_res {a N : ℕ} {r : ℤ} {R : ℕ} (h : (a : ℤ) ≡ r [ZMOD N]) (hr : r = R) (hR : R < N) : a % N = R := by
  rw [hr] at h
  have := (Int.natCast_modEq_iff.mp h)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hR] at this; exact this
/-- a residue that has the lanes of a polynomial -/
theorem Bal.of_mod {D w M a : ℕ} {p : Pol} (hw : 13 < w) (hu : Uq p) (hp : Bd p (D - 1) M) (hD : 0 < D) (hM : M < 2^(w - 13))
    (h : (a : ℤ) ≡ ev D w p + 2^(w - 13) * ∑ e ∈ range D, 2^(w * e) [ZMOD (2^(w * D) : ℕ)]) : Bal D w D p (a % 2^(w * D)) := by
  have w1 : ∀ m ∈ p.support, PriceCalc.wt D m < D := fun m hm => by have := hp.1 m hm; rw [(hu.wt D hm).2] at this; rw [(hu.wt D hm).1]; omega
  have w2 : ∀ m ∈ p.support, PriceCalc.dg m < D := fun m hm => by have := hp.1 m hm; omega
  have w3 : PriceCalc.nm p < 2^(w - 13) := hp.2.trans_lt hM
  set f : ℕ → ℕ := PriceCalc.lc D w p
  have ab (e : ℕ) : |cf D p e| < 2^(w - 13) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast (cf_le D p e).trans_lt w3
  have fe (e : ℕ) : ((f e : ℕ) : ℤ) = cf D p e + 2^(w - 13) := Int.toNat_of_nonneg (by have := (abs_lt.mp (ab e)).1; linarith)
  have fl (e : ℕ) : f e < 2^(w - 13 + 1) := by
    have := (abs_lt.mp (ab e)).2
    have : (f e : ℤ) < 2^(w - 13 + 1) := by rw [fe, pow_succ]; linarith
    exact_mod_cast this
  have ve : ev D w p + 2^(w - 13) * ∑ e ∈ range D, 2^(w * e) = ((∑ e ∈ range D, f e * 2^(w * e) : ℕ) : ℤ) := by
    rw [ev_cf w w1, mul_sum, ← Fin.sum_univ_eq_sum_range (fun e => (2:ℤ)^(w - 13) * 2^(w * e)) D, ← sum_add_distrib, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun e => ((f e * 2^(w * e) : ℕ) : ℤ)) D]
    exact sum_congr rfl fun e _ => by rw [Nat.cast_mul, fe]; push_cast; ring
  have lt : ∀ n, ∑ e ∈ range n, f e * 2^(w * e) < 2^(w * n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.mul_succ, pow_add]
      have : f n + 1 ≤ 2^w := (fl n).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc _ < 2^(w * n) + f n * 2^(w * n) := Nat.add_lt_add_right ih _
        _ = 2^(w * n) * (f n + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
  exact ⟨w1, w2, w3, by rw [ve, mod_res h ve (lt D)]⟩
theorem Bal.dig {D w n : ℕ} {p : Pol} {B : ℕ} (h : Bal D w n p B) (hw : 13 < w) {e : ℕ} (he : e < n) :
    (P24.PC.dgt w B e : ℤ) = cf D p e + 2^(w - 13) := by
  have k : P24.PC.dgt w B e = PriceCalc.lc D w p e := by
    rw [P24.PC.dgt, r_and, r_shr, r_sub, r_pw, r_mul, r_sub, h.eq_pl]
    have := pl_lane (w := w) (e := (Fin.val : Fin n → ℕ)) Fin.val_injective (f := fun e => PriceCalc.lc D w p e) (fun a => wide hw (h.lc_lt a))
      ⟨e, he⟩ (c := w - 12) (by omega)
    refine this.trans (Nat.mod_eq_of_lt ?_)
    rw [show w - 12 = w - 13 + 1 by omega]; exact h.lc_lt _
  rw [k, h.lc]
theorem Bal.nrs {D w n : ℕ} {p : Pol} {B : ℕ} (h : Bal D w n p B) (hw : 13 < w) (hn : n < 2^12) {S : Finset ℕ} (hS : S ⊆ range n) :
    P24.PC.nrm w (ls w S) B = ∑ e ∈ S, (cf D p e).natAbs := by
  rw [h.nrm hw hn hS, ← sum_cf h.dg h.wt S, Fin.sum_univ_eq_sum_range (fun e => if e ∈ S then (cf D p e).natAbs else 0) n, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hS]
theorem rd_eq (L a : ℕ) : rd L a = a % 2^L := by rw [rd, r_and, r_sub, r_pw, Nat.and_two_pow_sub_one_eq_mod]
/-- a polynomial with a small tail -/
theorem tail_le (c : ℕ → ℝ) (k n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |∑ e ∈ Ico k n, c e * x^e| ≤ (∑ e ∈ Ico k n, |c e|) * |x|^k := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hx (mem_Ico.mp he).1) (abs_nonneg _)
end P24.PriceCalc
