import P24.PriceCalcTest
import P24.PriceCalcUni
/-!
# The part of degree at most 3 of a polynomial, and its coefficients as residues
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
/-- value of the part of degree at most 3 -/
noncomputable def lw (x : Fin 3 → ℝ) (p : Pol) : ℝ := ∑ t ∈ tri, ((p.coeff (tm t) : ℤ) : ℝ) * mo x (tm t)
theorem lw_add (x : Fin 3 → ℝ) (p q : Pol) : lw x (p + q) = lw x p + lw x q := by
  unfold lw; rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by rw [MvPolynomial.coeff_add]; push_cast; ring
theorem lw_neg (x : Fin 3 → ℝ) (p : Pol) : lw x (-p) = -lw x p := by
  unfold lw; rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => by rw [MvPolynomial.coeff_neg]; push_cast; ring
theorem lw_sub (x : Fin 3 → ℝ) (p q : Pol) : lw x (p - q) = lw x p - lw x q := by rw [sub_eq_add_neg, lw_add, lw_neg]; ring
theorem tm_inj : Function.Injective tm := fun a b h => by
  have h0 := congrArg (fun m : Mon => m 0) h; have h1 := congrArg (fun m : Mon => m 1) h; have h2 := congrArg (fun m : Mon => m 2) h
  simp only [tm0, tm1, tm2] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)
theorem mem_tri {m : Mon} (h : dg m ≤ 3) : (m 0, m 1, m 2) ∈ tri ∧ tm (m 0, m 1, m 2) = m := by
  unfold dg at h
  refine ⟨?_, by ext i; fin_cases i <;> rfl⟩
  simp only [tri, mem_filter, mem_product, mem_range]; omega
theorem lw_eq (x : Fin 3 → ℝ) (p : Pol) : lw x p = ∑ m ∈ p.support with dg m ≤ 3, ((p.coeff m : ℤ) : ℝ) * mo x m := by
  classical
  have e : ∑ m ∈ tri.image tm, ((p.coeff m : ℤ) : ℝ) * mo x m = lw x p := sum_image (tm_inj.injOn)
  rw [← e]
  symm
  refine sum_subset (fun m hm => ?_) (fun m hm hn => ?_)
  · have := mem_tri (mem_filter.mp hm).2
    exact mem_image.mpr ⟨_, this.1, this.2⟩
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    have : tm t ∉ p.support := fun k => hn (mem_filter.mpr ⟨k, by rw [dg_tm]; exact tri_deg ht⟩)
    rw [MvPolynomial.notMem_support_iff.mp this]; simp
/-- the part of degree at least 4 is small -/
theorem at_lw {x : Fin 3 → ℝ} {n : ℝ} (h : ∀ i, |x i| ≤ n) (n1 : n ≤ 1) (p : Pol) : |at' x p - lw x p| ≤ hi 3 p * n^4 := by
  have h0 : 0 ≤ n := (abs_nonneg _).trans (h 0)
  have e : at' x p - lw x p = ∑ m ∈ p.support with ¬ dg m ≤ 3, ((p.coeff m : ℤ) : ℝ) * mo x m := by
    rw [at_eq, lw_eq, ← sum_filter_add_sum_filter_not p.support (fun m => dg m ≤ 3)]; ring
  rw [e, hi, Nat.cast_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, natAbs_real]
  exact mul_le_mul_of_nonneg_left ((mo_le h m).trans (pow_le_pow_of_le_one h0 n1 (Nat.succ_le_of_lt (not_le.mp (mem_filter.mp hm).2)))) (abs_nonneg _)
theorem at_low {p : Pol} {M : ℕ} (h : Bd p 3 M) (x : Fin 3 → ℝ) : at' x p = lw x p := by
  rw [at_eq, lw_eq, filter_true_of_mem fun m hm => h.1 m hm]
/-- the 20 terms -/
theorem lw_terms {p : Pol} {d M : ℕ} (h : Bd p d M) (h3 : 3 ≤ d) (hd : d ≤ 10) (x : Fin 3 → ℝ) :
    lw x p = cf 11 p 0 + cf 11 p 1 * x 0 + cf 11 p 11 * x 1 + cf 11 p 121 * x 2 + cf 11 p 2 * x 0^2 + cf 11 p 22 * x 1^2 + cf 11 p 242 * x 2^2
      + cf 11 p 12 * (x 0 * x 1) + cf 11 p 122 * (x 0 * x 2) + cf 11 p 132 * (x 1 * x 2)
      + cf 11 p 3 * x 0^3 + cf 11 p 13 * (x 0^2 * x 1) + cf 11 p 123 * (x 0^2 * x 2) + cf 11 p 23 * (x 0 * x 1^2) + cf 11 p 133 * (x 0 * x 1 * x 2) + cf 11 p 243 * (x 0 * x 2^2)
      + cf 11 p 33 * x 1^3 + cf 11 p 143 * (x 1^2 * x 2) + cf 11 p 253 * (x 1 * x 2^2) + cf 11 p 363 * x 2^3 := by
  have e : lw x p = ∑ t ∈ tri, (cf 11 p (tw t) : ℝ) * (x 0^t.1 * x 1^t.2.1 * x 2^t.2.2) := by
    refine sum_congr rfl fun t ht => ?_
    have := cf_wt (D := 11) h.1 (by omega) (tm t) (by rw [dg_tm]; have := tri_deg ht; omega)
    rw [wt_tm] at this; rw [this]; simp [mo]
  have T : tri = {(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1),(3,0,0),(2,1,0),(2,0,1),(1,2,0),(1,1,1),(1,0,2),(0,3,0),(0,2,1),(0,1,2),(0,0,3)} := by decide +kernel
  rw [e, T]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [tw]
  norm_num
  ring
/-- a coefficient as residue -/
theorem res_rz {p : Pol} {P : ℕ} (h : Ba 10 p P) : ∀ e ∈ SL, Rz (res P e) (cf 11 p e) (2^243) := by
  intro e he
  have hn : e < 121 * 10 + 1 := mem_range.mp (SL_sub (by norm_num) he)
  have d := Bal.dig h (by norm_num) hn
  refine ⟨?_, ?_⟩
  · rw [res, r_add, r_sub, r_pw, r_pw]
    have l : 2^243 ≤ 2^2048 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    rw [Nat.cast_add, Nat.cast_sub l, d]
    have : cf 11 p e + 2^(256 - 13) + (((2^2048 : ℕ) : ℤ) - ((2^243 : ℕ) : ℤ)) = cf 11 p e + ((2^2048 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact Int.add_modEq_right
  · rw [← Int.natCast_natAbs]; exact_mod_cast (cf_le 11 p e).trans h.nm.le
/-- the constant coefficient of a proposed polynomial -/
theorem Tp_zero (wd z : ℕ) (x : Fin 3 → ℝ) : at' (fun i => 0 * x i) (Tp wd z) = ((z % 2^wd : ℕ) : ℝ) - 2^(wd - 1) := by
  rw [Tp, at_tri, sum_eq_single_of_mem (0,0,0) (by decide)]
  · simp [mo, tw, zd]; norm_cast
  · intro t ht h
    have : mo (fun i => 0 * x i) (tm t) = 0 := by
      simp only [mo, tm0, tm1, tm2, zero_mul]
      by_contra n
      have a : t.1 = 0 := by by_contra k; exact n (by rw [zero_pow k]; ring)
      have b : t.2.1 = 0 := by by_contra k; exact n (by rw [zero_pow k]; ring)
      have c : t.2.2 = 0 := by by_contra k; exact n (by rw [zero_pow k]; ring)
      exact h (Prod.ext a (Prod.ext b c))
    rw [this, mul_zero]
end P24.PriceCalc
