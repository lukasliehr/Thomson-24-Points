import P24.WalkBits
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
/-!
# Integer polynomials in three variables: degree, sum of the absolute values of the coefficients, lanes

`nm p` is the sum of the absolute values of the coefficients.  `ev D w p` is the value at `(2^w, 2^(D w), 2^(D² w))`; if all monomials have a total degree
below `D`, the coefficients are the lanes of this number (Kronecker substitution).
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset MvPolynomial
abbrev Pol := MvPolynomial (Fin 3) ℤ
abbrev Mon := Fin 3 →₀ ℕ

/-- total degree of a monomial -/
def dg (m : Mon) : ℕ := m 0 + m 1 + m 2
theorem dg_add (m k : Mon) : dg (m + k) = dg m + dg k := by simp only [dg, Finsupp.add_apply]; omega

/-- sum of the absolute values of the coefficients -/
noncomputable def nm (p : Pol) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs
theorem nm_of_subset {p : Pol} {S : Finset Mon} (h : p.support ⊆ S) : nm p = ∑ m ∈ S, (p.coeff m).natAbs :=
  sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm]; rfl
theorem nm_add (p q : Pol) : nm (p + q) ≤ nm p + nm q := by
  classical
  rw [nm_of_subset (support_add (p := p) (q := q)), nm_of_subset (subset_union_left (s₁ := p.support) (s₂ := q.support)),
    nm_of_subset (subset_union_right (s₁ := p.support) (s₂ := q.support)), ← sum_add_distrib]
  exact sum_le_sum fun m _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _
theorem nm_zero : nm 0 = 0 := by simp [nm]
theorem nm_neg (p : Pol) : nm (-p) = nm p := by simp [nm, support_neg]
theorem nm_sub (p q : Pol) : nm (p - q) ≤ nm p + nm q := by
  rw [sub_eq_add_neg, ← nm_neg q]; exact nm_add _ _
theorem nm_sum {ι : Type*} (s : Finset ι) (f : ι → Pol) : nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nm_zero]
  | insert a s h ih => rw [sum_insert h, sum_insert h]; exact (nm_add _ _).trans (Nat.add_le_add_left ih _)
theorem nm_monomial (m : Mon) (c : ℤ) : nm (monomial m c) ≤ c.natAbs := by
  classical
  rw [nm_of_subset (support_monomial_subset (s := m) (a := c)), sum_singleton, coeff_monomial, if_pos rfl]
theorem nm_mul (p q : Pol) : nm (p * q) ≤ nm p * nm q := by
  have : p * q = ∑ m ∈ p.support, ∑ k ∈ q.support, monomial (m + k) (p.coeff m * q.coeff k) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [sum_mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by rw [monomial_mul]
  rw [this]
  refine (nm_sum _ _).trans ?_
  unfold nm
  rw [sum_mul_sum]
  refine sum_le_sum fun m _ => (nm_sum _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← Int.natAbs_mul]; exact nm_monomial _ _
theorem nm_C (c : ℤ) : nm (C c) ≤ c.natAbs := nm_monomial 0 c
theorem nm_X (i : Fin 3) : nm (X i) ≤ 1 := nm_monomial _ 1

/-- total degree at most `d`, norm at most `M` -/
structure Bd (p : Pol) (d M : ℕ) : Prop where
  deg : ∀ m ∈ p.support, dg m ≤ d
  nm : nm p ≤ M
theorem Bd.mono {p : Pol} {d M d' M' : ℕ} (h : Bd p d M) (hd : d ≤ d') (hM : M ≤ M') : Bd p d' M' :=
  ⟨fun m hm => (h.1 m hm).trans hd, h.2.trans hM⟩
theorem Bd.add {p q : Pol} {d M e N : ℕ} (h : Bd p d M) (k : Bd q e N) : Bd (p + q) (max d e) (M + N) := by
  classical
  refine ⟨fun m hm => ?_, (nm_add _ _).trans (Nat.add_le_add h.2 k.2)⟩
  rcases mem_union.mp (support_add hm) with a|a
  · exact (h.1 m a).trans (le_max_left _ _)
  · exact (k.1 m a).trans (le_max_right _ _)
theorem Bd.neg {p : Pol} {d M : ℕ} (h : Bd p d M) : Bd (-p) d M := ⟨by rw [support_neg]; exact h.1, by rw [nm_neg]; exact h.2⟩
theorem Bd.sub {p q : Pol} {d M e N : ℕ} (h : Bd p d M) (k : Bd q e N) : Bd (p - q) (max d e) (M + N) := by
  rw [sub_eq_add_neg]; exact h.add k.neg
theorem Bd.mul {p q : Pol} {d M e N : ℕ} (h : Bd p d M) (k : Bd q e N) : Bd (p * q) (d + e) (M * N) := by
  classical
  refine ⟨fun m hm => ?_, (nm_mul _ _).trans (Nat.mul_le_mul h.2 k.2)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (support_mul p q hm)
  rw [dg_add]; exact Nat.add_le_add (h.1 a ha) (k.1 b hb)
theorem Bd.pow2 {p : Pol} {d M : ℕ} (h : Bd p d M) : Bd (p ^ 2) (d + d) (M * M) := by rw [sq]; exact h.mul h
theorem Bd.monomial (m : Mon) (c : ℤ) : Bd (monomial m c) (dg m) c.natAbs := by
  classical
  refine ⟨fun k hk => ?_, nm_monomial _ _⟩
  rw [mem_singleton.mp (support_monomial_subset hk)]
theorem Bd.C (c : ℤ) : Bd (C c) 0 c.natAbs := Bd.monomial 0 c
theorem Bd.X (i : Fin 3) : Bd (X i) 1 1 := by
  refine (Bd.monomial (Finsupp.single i 1) 1).mono ?_ le_rfl
  fin_cases i <;> simp [dg]
theorem Bd.sum {ι : Type*} (s : Finset ι) (f : ι → Pol) (d : ℕ) (M : ι → ℕ) (h : ∀ i ∈ s, Bd (f i) d (M i)) :
    Bd (∑ i ∈ s, f i) d (∑ i ∈ s, M i) := by
  classical
  refine ⟨fun m hm => ?_, (nm_sum _ _).trans (sum_le_sum fun i hi => (h i hi).2)⟩
  obtain ⟨i, hi, k⟩ := mem_biUnion.mp (support_sum hm)
  exact (h i hi).1 m k

/-! ### Values -/
/-- value at a real point -/
noncomputable def at' (x : Fin 3 → ℝ) : Pol →+* ℝ := eval₂Hom (Int.castRingHom ℝ) x
@[simp] theorem at_C (x : Fin 3 → ℝ) (c : ℤ) : at' x (C c) = c := by simp [at']
@[simp] theorem at_X (x : Fin 3 → ℝ) (i : Fin 3) : at' x (X i) = x i := by simp [at']
/-- value of a monomial -/
def mo (x : Fin 3 → ℝ) (m : Mon) : ℝ := x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2
@[simp] theorem at_monomial (x : Fin 3 → ℝ) (m : Mon) (c : ℤ) : at' x (monomial m c) = c * mo x m := by
  simp [at', mo, eval₂_monomial, Finsupp.prod_fintype, Fin.prod_univ_three]
theorem at_eq (x : Fin 3 → ℝ) (p : Pol) : at' x p = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℝ) * mo x m := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; exact sum_congr rfl fun m _ => at_monomial _ _ _
theorem mo_le {x : Fin 3 → ℝ} {n : ℝ} (h : ∀ i, |x i| ≤ n) (m : Mon) : |mo x m| ≤ n ^ dg m := by
  rw [mo, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, dg, pow_add, pow_add]
  have h0 : 0 ≤ n := (abs_nonneg _).trans (h 0)
  gcongr <;> exact h _
/-- absolute sums of the coefficients of degree at most `k`, and above -/
noncomputable def lo (k : ℕ) (p : Pol) : ℕ := ∑ m ∈ p.support with dg m ≤ k, (p.coeff m).natAbs
noncomputable def hi (k : ℕ) (p : Pol) : ℕ := ∑ m ∈ p.support with ¬ dg m ≤ k, (p.coeff m).natAbs
theorem lo_add_hi (k : ℕ) (p : Pol) : lo k p + hi k p = nm p := sum_filter_add_sum_filter_not _ _ _
theorem natAbs_real (c : ℤ) : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
theorem at_le {x : Fin 3 → ℝ} {n : ℝ} (h : ∀ i, |x i| ≤ n) (n1 : n ≤ 1) (p : Pol) : |at' x p| ≤ nm p := by
  have h0 : 0 ≤ n := (abs_nonneg _).trans (h 0)
  rw [at_eq, nm, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul, natAbs_real]
  exact mul_le_of_le_one_right (abs_nonneg _) ((mo_le h m).trans (pow_le_one₀ h0 n1))
/-- a polynomial without monomials of degree below `j` -/
theorem at_le_pow {x : Fin 3 → ℝ} {n : ℝ} (h : ∀ i, |x i| ≤ n) (n1 : n ≤ 1) (p : Pol) (j k : ℕ) (hj : ∀ m ∈ p.support, j ≤ dg m) :
    |at' x p| ≤ lo k p * n ^ j + hi k p * n ^ (k + 1) := by
  have h0 : 0 ≤ n := (abs_nonneg _).trans (h 0)
  rw [at_eq, lo, hi, Nat.cast_sum, Nat.cast_sum, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not _ (fun m => dg m ≤ k)]
  refine add_le_add (sum_le_sum fun m hm => ?_) (sum_le_sum fun m hm => ?_)
  · rw [abs_mul, natAbs_real]
    exact mul_le_mul_of_nonneg_left ((mo_le h m).trans (pow_le_pow_of_le_one h0 n1 (hj m (mem_filter.mp hm).1))) (abs_nonneg _)
  · rw [abs_mul, natAbs_real]
    exact mul_le_mul_of_nonneg_left ((mo_le h m).trans (pow_le_pow_of_le_one h0 n1 (Nat.succ_le_of_lt (not_le.mp (mem_filter.mp hm).2)))) (abs_nonneg _)

/-! ### Kronecker substitution -/
/-- lane of a monomial -/
def wt (D : ℕ) (m : Mon) : ℕ := m 0 + D * m 1 + D * D * m 2
noncomputable def ev (D w : ℕ) : Pol →+* ℤ := eval₂Hom (RingHom.id ℤ) ![2^w, 2^(w*D), 2^(w*(D*D))]
theorem ev_C (D w : ℕ) (c : ℤ) : ev D w (C c) = c := by simp [ev]
theorem ev_X0 (D w : ℕ) : ev D w (X 0) = 2^w := by simp [ev]
theorem ev_X1 (D w : ℕ) : ev D w (X 1) = 2^(w*D) := by simp [ev]
theorem ev_X2 (D w : ℕ) : ev D w (X 2) = 2^(w*(D*D)) := by simp [ev]
theorem ev_monomial (D w : ℕ) (m : Mon) (c : ℤ) : ev D w (monomial m c) = c * 2^(w * wt D m) := by
  simp only [ev, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, RingHom.id_apply, wt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2; ring
theorem ev_eq (D w : ℕ) (p : Pol) : ev D w p = ∑ m ∈ p.support, p.coeff m * 2^(w * wt D m) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; exact sum_congr rfl fun m _ => ev_monomial _ _ _ _
theorem wt_inj {D : ℕ} {m k : Mon} (hm : dg m < D) (hk : dg k < D) (h : wt D m = wt D k) : m = k := by
  unfold wt dg at *
  have e0 : (m 0 + D * m 1 + D * D * m 2) % D = m 0 := by
    rw [show m 0 + D * m 1 + D * D * m 2 = m 0 + D * (m 1 + D * m 2) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have f0 : (k 0 + D * k 1 + D * D * k 2) % D = k 0 := by
    rw [show k 0 + D * k 1 + D * D * k 2 = k 0 + D * (k 1 + D * k 2) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have a0 : m 0 = k 0 := by rw [← e0, ← f0, h]
  have a : m 1 + D * m 2 = k 1 + D * k 2 := by
    have : D * (m 1 + D * m 2) = D * (k 1 + D * k 2) := by
      have : m 0 + D * (m 1 + D * m 2) = k 0 + D * (k 1 + D * k 2) := by linarith
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have a1 : m 1 = k 1 := by
    have := congrArg (· % D) a
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show m 1 < D by omega), Nat.mod_eq_of_lt (show k 1 < D by omega)] using this
  have a2 : m 2 = k 2 := Nat.eq_of_mul_eq_mul_left (show 0 < D by omega) (by omega)
  ext i; fin_cases i <;> assumption
/-- the coefficient in the lane `e` -/
noncomputable def cf (D : ℕ) (p : Pol) (e : ℕ) : ℤ := ∑ m ∈ p.support with wt D m = e, p.coeff m
theorem cf_le (D : ℕ) (p : Pol) (e : ℕ) : (cf D p e).natAbs ≤ nm p :=
  (Int.natAbs_sum_le _ _).trans (sum_le_sum_of_subset (filter_subset _ _))
theorem ev_cf {D n : ℕ} (w : ℕ) {p : Pol} (h : ∀ m ∈ p.support, wt D m < n) : ev D w p = ∑ e : Fin n, cf D p e * 2^(w * (e : ℕ)) := by
  rw [ev_eq, Fin.sum_univ_eq_sum_range (fun e => cf D p e * 2^(w * e)) n,
    ← sum_fiberwise_of_maps_to (s := p.support) (t := range n) (g := wt D) (fun m hm => mem_range.mpr (h m hm))]
  refine sum_congr rfl fun e _ => ?_
  rw [cf, sum_mul]
  exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]
theorem cf_wt {D d : ℕ} {p : Pol} (h : ∀ m ∈ p.support, dg m ≤ d) (hd : d < D) (m : Mon) (hm : dg m ≤ d) : cf D p (wt D m) = p.coeff m := by
  classical
  by_cases k : m ∈ p.support
  · have hs : m ∈ p.support.filter (fun j => wt D j = wt D m) := mem_filter.mpr ⟨k, rfl⟩
    rw [cf, sum_eq_single_of_mem m hs]
    intro b hb hne
    obtain ⟨hb, e⟩ := mem_filter.mp hb
    exact absurd (wt_inj ((h b hb).trans_lt hd) (hm.trans_lt hd) e) hne
  · rw [notMem_support_iff.mp k, cf, sum_eq_zero]
    intro b hb
    obtain ⟨hb, e⟩ := mem_filter.mp hb
    exact absurd (wt_inj ((h b hb).trans_lt hd) (hm.trans_lt hd) e ▸ hb) k
theorem ev_abs {D n : ℕ} (w : ℕ) {p : Pol} (h : ∀ m ∈ p.support, wt D m ≤ n) : |ev D w p| ≤ nm p * 2^(w * n) := by
  rw [ev_eq, nm, Nat.cast_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Int.natCast_natAbs, abs_of_nonneg (show (0:ℤ) ≤ 2^(w * wt D m) by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (h m hm))) (abs_nonneg _)
end P24.PriceCalc
