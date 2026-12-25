import P24.PriceCalcHor
import Mathlib.Analysis.Real.Sqrt
/-!
# Lower bound of `f(u)/2 + Σ c_m u^m / yD` on an interval by a polynomial of degree 3

`f(u) = 1/√(2 - 2u)`.  The square root is replaced by a Taylor polynomial at the centre, which is a lower bound on the whole interval.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
/-- the potential as function of the inner product -/
noncomputable def fE (u : ℝ) : ℝ := 1 / √(2 - 2*u)
/-- a polynomial with integer coefficients over a common denominator -/
noncomputable def cpv (c : ℕ → ℤ) (yD : ℕ) (u : ℝ) : ℝ := (∑ m ∈ range 15, (c m : ℝ) * u^m) / yD

theorem taylor_sqrt {z : ℝ} (h1 : -1 < z) (h2 : z < 1) : 1 + z/2 + 3*z^2/8 + 5*z^3/16 ≤ 1 / √(1 - z) := by
  have p : 0 < 1 - z := by linarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  rcases le_total (1 + z/2 + 3*z^2/8 + 5*z^3/16) 0 with n|n
  · exact (mul_nonpos_of_nonpos_of_nonneg n (Real.sqrt_nonneg _)).trans zero_le_one
  · rw [← Real.sqrt_sq n, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_one.mpr ?_
    have e : (1 + z/2 + 3*z^2/8 + 5*z^3/16)^2 * (1 - z) = 1 - z^4 * ((140 + 56*z + 35*z^2 + 25*z^3)/256) := by ring
    rw [e]
    have : 0 ≤ 140 + 56*z + 35*z^2 + 25*z^3 := by nlinarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (show 0 ≤ 1 + z by linarith)]
    have : 0 ≤ z^4 * ((140 + 56*z + 35*z^2 + 25*z^3)/256) := by positivity
    linarith
/-- the Taylor bound of the potential; `s/2^M` is a lower bound at the centre -/
theorem fE_lower {fl M s a r : ℕ} (hf : fl ≤ 1) (har : a + r < 40000) (hs : okS fl M s a = true) {x : ℝ} (hx : |x| ≤ 1) :
    (s : ℝ) * (1 + (r*x/(40000 - a))/2 + 3*(r*x/(40000 - a))^2/8 + 5*(r*x/(40000 - a))^3/16) ≤ 2^M * (fl * fE ((a + r*x)/40000) / 2) := by
  rw [okS, r_bt, r_ble, r_blt] at hs
  rw [QQ_eq] at hs; simp only [r_mul, r_sub, r_shl, sqr] at hs
  have q0 : (0:ℝ) < 40000 - a := by
    have : (a : ℝ) < 40000 := by exact_mod_cast hs.2
    linarith
  have har' : (r : ℝ) < 40000 - a := by
    have : (a : ℝ) + r < 40000 := by exact_mod_cast har
    linarith
  have hs' : (s : ℝ)^2 * (8 * (40000 - a)) ≤ fl * (40000 * 2^(2*M)) := by
    have := hs.1
    have k : ((s * s * (8 * (40000 - a)) : ℕ) : ℝ) ≤ ((fl * (40000 * 2^(2*M)) : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs.2.le] at k
    push_cast at k; nlinarith [k]
  set z : ℝ := r*x/(40000 - a) with hz
  have hrx : |(r:ℝ) * x| < 40000 - a := by
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hx).trans_lt har'
  have z1 := abs_lt.mp hrx
  have zl : -1 < z := by rw [hz, lt_div_iff₀ q0]; linarith
  have zr : z < 1 := by rw [hz, div_lt_iff₀ q0]; linarith
  have T := taylor_sqrt zl zr
  have p : 0 < 1 - z := by linarith
  have e : 2 - 2*((a + r*x)/40000) = (40000 - a)/20000 * (1 - z) := by
    rw [hz]; field_simp; ring
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl|rfl
  · have s0 : (s : ℝ) = 0 := by
      have : (s:ℝ)^2 * (8 * (40000 - a)) ≤ 0 := by simpa using hs'
      have : (s:ℝ)^2 ≤ 0 := by by_contra h; push Not at h; nlinarith [mul_pos h (show (0:ℝ) < 8*(40000 - a) by linarith)]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
    rw [s0]; simp
  · rw [fE, e, Real.sqrt_mul (by positivity)]
    have r0 : 0 < √((40000 - (a:ℝ))/20000) := Real.sqrt_pos.mpr (by positivity)
    have hc : (s : ℝ) ≤ 2^M * (1 / √((40000 - (a:ℝ))/20000) / 2) := by
      rw [div_div, mul_one_div, le_div_iff₀ (by positivity)]
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm M 2]
      push_cast at hs'; nlinarith [hs']
    have pos : 0 ≤ 1 / √(1 - z) := by positivity
    calc (s:ℝ) * (1 + z/2 + 3*z^2/8 + 5*z^3/16) ≤ s * (1 / √(1 - z)) := mul_le_mul_of_nonneg_left T (Nat.cast_nonneg _)
      _ ≤ 2^M * (1 / √((40000 - (a:ℝ))/20000) / 2) * (1 / √(1 - z)) := mul_le_mul_of_nonneg_right hc pos
      _ = _ := by push_cast; field_simp

theorem div_fl (n : ℕ) {d : ℕ} (h : 0 < d) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
  have h' : (0:ℝ) < d := by exact_mod_cast h
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ h']
  have := Nat.lt_div_mul_add (a := n) h
  have k : n < (n / d + 1) * d := by rw [add_mul, one_mul]; exact this
  exact_mod_cast k
theorem J414_eq : J414 = ls 384 (Ico 4 15) := by decide +kernel
/-- the coefficients of the function of one product, in the unit `2^-M` -/
noncomputable def tc (M yD : ℕ) (c : ℕ → ℤ) (a r e : ℕ) : ℝ := (cf 15 (pC c a r) e : ℝ) * 2^M / (yD * 40000^14)
section
variable {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) {a r : ℕ} (har : a + r ≤ 40000) {M yD : ℕ} (hD : 0 < yD)
include h har hD
theorem rV_bd {e : ℕ} (he : e < 15) : ((rV M yD (hor C a r) e : ℕ) : ℝ) - ofV M yD < tc M yD c a r e ∧ tc M yD c a r e < (rV M yD (hor C a r) e : ℕ) - ofV M yD + 2 := by
  have b := (hor_bal h har).dig (by norm_num) he
  have pd : 0 < yD * 40000^14 := by positivity
  have d1 := div_fl (dgt 384 (hor C a r) e * 2^M) pd
  have d2 := div_fl (2^(371 + M)) pd
  have e1 : (((dgt 384 (hor C a r) e * 2^M : ℕ) : ℝ)) / ((yD * 40000^14 : ℕ) : ℝ) = tc M yD c a r e + ((2^(371 + M) : ℕ) : ℝ) / ((yD * 40000^14 : ℕ) : ℝ) := by
    have : ((dgt 384 (hor C a r) e : ℕ) : ℝ) = (cf 15 (pC c a r) e : ℝ) + 2^371 := by exact_mod_cast b
    rw [Nat.cast_mul, this, tc]; push_cast; rw [pow_add]; ring
  rw [e1] at d1
  rw [rV, ofV]; simp only [r_div, r_mul, r_shl, r_add, one_mul, Q14_eq]
  rw [Nat.cast_succ]
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2]
theorem tail_kV : (∑ e ∈ Ico 4 15, |tc M yD c a r e|) ≤ (kV M yD (hor C a r) : ℕ) := by
  have b := (hor_bal h har).nrs (by norm_num) (by norm_num) (S := Ico 4 15) (by intro e he; simp at he ⊢; omega)
  have pd : 0 < yD * 40000^14 := by positivity
  rw [kV, r_div, r_mul, r_shl, J414_eq, b, Q14_eq, Nat.cast_succ]
  refine le_trans (le_of_eq ?_) (div_fl _ pd).2.le
  push_cast; rw [sum_mul, sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [tc, abs_div, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2^M by positivity), abs_of_nonneg (show (0:ℝ) ≤ yD * 40000^14 by positivity), Nat.cast_natAbs, Int.cast_abs]; norm_num
theorem tc_bd (hc : (15 : ℝ) * 2^95 * 2^M / yD ≤ B) (e : ℕ) : |tc M yD c a r e| ≤ B := by
  refine le_trans ?_ hc
  have n := (cf_le 15 (pC c a r) e).trans (pC_bd h.bd har).2
  have n' : |(cf 15 (pC c a r) e : ℝ)| ≤ 15 * (2^95 * 40000^14) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast n
  have pd : (0:ℝ) < yD := by exact_mod_cast hD
  rw [tc, abs_div, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2^M by positivity), abs_of_nonneg (show (0:ℝ) ≤ yD * 40000^14 by positivity), div_le_div_iff₀ (by positivity) pd]
  calc _ ≤ (15:ℝ) * (2^95 * 40000^14) * 2^M * yD := by gcongr
    _ = 15 * 2^95 * 2^M * (yD * 40000^14) := by ring
end
theorem cpv_ray {c : ℕ → ℤ} {yD : ℕ} (hD : 0 < yD) (M a r : ℕ) (x : ℝ) : 2^M * cpv c yD ((a + r*x)/40000) = ∑ e ∈ range 15, tc M yD c a r e * x^e := by
  have h := (pC_uq c a r).at (D := 15) (n := 15) (p := pC c a r) (fun m hm => ?_) (fun _ => x)
  · have e : ∑ e ∈ range 15, tc M yD c a r e * x^e = at' (fun _ => x) (pC c a r) * 2^M / (yD * 40000^14) := by
      rw [h, sum_mul, sum_div]; exact sum_congr rfl fun e _ => by rw [tc]; ring
    rw [e, pC, map_sum, cpv]
    simp only [map_mul, map_pow, map_add, at_C, at_X, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have pd : (yD : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [mul_div_assoc', div_eq_div_iff pd (by positivity), mul_assoc, sum_mul, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have m14 : m ≤ 14 := by have := mem_range.mp hm; omega
    rw [div_pow]
    have : (40000:ℝ)^14 = 40000^(14 - m) * 40000^m := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp
  · obtain ⟨m', hm', k⟩ : ∃ i ∈ range 15, m ∈ (MvPolynomial.C (c i * 40000^(14 - i)) * (MvPolynomial.C (a : ℤ) + MvPolynomial.C (r : ℤ) * MvPolynomial.X 0)^i : Pol).support := by
      classical
      exact mem_biUnion.mp (MvPolynomial.support_sum hm)
    have b := ((Bd.C (c m' * 40000^(14 - m'))).mul (((Bd.C (a:ℤ)).add ((Bd.C (r:ℤ)).mul (Bd.X 0))).pow m')).1 m k
    have := mem_range.mp hm'
    simp only [zero_add, Nat.zero_max] at b; omega

/-- a function of one product is above its polynomial of degree 3 -/
theorem one_lower {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) {fl M s a r yD : ℕ} (hD : 0 < yD) (hf : fl ≤ 1) (har : a + r < 40000) (hs : okS fl M s a = true) {x : ℝ} (hx : |x| ≤ 1) :
    ((V0 M yD (hor C a r) s : ℕ) - ofV M yD : ℝ) + ((V1 M yD (hor C a r) s (40000 - a) r : ℕ) - ofV M yD : ℝ) * x + ((V2 M yD (hor C a r) s (40000 - a) r : ℕ) - ofV M yD : ℝ) * x^2
      + ((V3 M yD (hor C a r) s (40000 - a) r : ℕ) - ofV M yD : ℝ) * x^3 - 6 - (kV M yD (hor C a r) : ℕ) * |x|^4
      ≤ 2^M * (fl * fE ((a + r*x)/40000) / 2 + cpv c yD ((a + r*x)/40000)) := by
  have F := fE_lower hf har hs hx
  have a1 : a < 40000 := by omega
  have q0 : (0:ℝ) < 40000 - a := by
    have : (a : ℝ) < 40000 := by exact_mod_cast a1
    linarith
  have qc : ((40000 - a : ℕ) : ℝ) = 40000 - a := by rw [Nat.cast_sub a1.le]; norm_num
  have qn : 0 < 40000 - a := by omega
  have s1 := div_fl (s * r) (show 0 < 2 * (40000 - a) by omega)
  have s2 := div_fl (3 * (s * (r * r))) (show 0 < 8 * ((40000 - a) * (40000 - a)) by positivity)
  have s3 := div_fl (5 * (s * (r * (r * r)))) (show 0 < 16 * ((40000 - a) * ((40000 - a) * (40000 - a))) by positivity)
  have v0 := rV_bd h har.le (M := M) hD (e := 0) (by norm_num)
  have v1 := rV_bd h har.le (M := M) hD (e := 1) (by norm_num)
  have v2 := rV_bd h har.le (M := M) hD (e := 2) (by norm_num)
  have v3 := rV_bd h har.le (M := M) hD (e := 3) (by norm_num)
  have T := tail_kV h har.le (M := M) hD
  have R := tail_le (fun e => tc M yD c a r e) 4 15 hx
  rw [mul_add, cpv_ray hD M a r x, ← sum_range_add_sum_Ico _ (show 4 ≤ 15 by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  rw [V0, V1, V2, V3]; simp only [r_add, r_mul, r_div, sqr, Nat.cast_add]
  push_cast at s1 s2 s3
  rw [qc] at s1 s2 s3
  have e1 : (s:ℝ) * (1 + (r*x/(40000 - a))/2 + 3*(r*x/(40000 - a))^2/8 + 5*(r*x/(40000 - a))^3/16) =
      s + (s * r / (2 * (40000 - a))) * x + (3 * (s * (r * r)) / (8 * ((40000 - a) * (40000 - a)))) * x^2 + (5 * (s * (r * (r * r))) / (16 * ((40000 - a) * ((40000 - a) * (40000 - a))))) * x^3 := by
    field_simp
  rw [e1] at F
  have R' := (abs_le.mp R).1
  have R2 : (∑ e ∈ Ico 4 15, |tc M yD c a r e|) * |x|^4 ≤ (kV M yD (hor C a r) : ℕ) * |x|^4 := mul_le_mul_of_nonneg_right T (by positivity)
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  have x3 : x^3 ≤ 1 ∧ -1 ≤ x^3 := by
    have := pow_le_one₀ (n := 3) (abs_nonneg x) hx
    rw [← abs_pow] at this; exact ⟨(abs_le.mp this).2, (abs_le.mp this).1⟩
  have xx : 0 ≤ x^2 := sq_nonneg x
  -- linear and cubic terms lose at most 3
  have lin {A B t y : ℝ} (h1 : A ≤ t) (h2 : t < B) (hB : B ≤ A + 3) (hy : y ≤ 1 ∧ -1 ≤ y) : A * y - 3 ≤ t * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1 + y by linarith [hy.2])]
  have l1 := lin (A := ((rV M yD (hor C a r) 1 : ℕ) : ℝ) + ((s * r / (2 * (40000 - a)) : ℕ) : ℝ) - ofV M yD) (t := tc M yD c a r 1 + s * r / (2 * (40000 - a)))
    (B := ((rV M yD (hor C a r) 1 : ℕ) : ℝ) + ((s * r / (2 * (40000 - a)) : ℕ) : ℝ) - ofV M yD + 3) (by linarith [v1.1, s1.1]) (by linarith [v1.2, s1.2]) le_rfl ⟨x2, x1⟩
  have l3 := lin (A := ((rV M yD (hor C a r) 3 : ℕ) : ℝ) + ((5 * (s * (r * (r * r))) / (16 * ((40000 - a) * ((40000 - a) * (40000 - a)))) : ℕ) : ℝ) - ofV M yD) (t := tc M yD c a r 3 + 5 * (s * (r * (r * r))) / (16 * ((40000 - a) * ((40000 - a) * (40000 - a)))))
    (B := ((rV M yD (hor C a r) 3 : ℕ) : ℝ) + ((5 * (s * (r * (r * r))) / (16 * ((40000 - a) * ((40000 - a) * (40000 - a)))) : ℕ) : ℝ) - ofV M yD + 3) (by linarith [v3.1, s3.1]) (by linarith [v3.2, s3.2]) le_rfl x3
  have l2 : ((rV M yD (hor C a r) 2 : ℕ) + ((3 * (s * (r * r)) / (8 * ((40000 - a) * (40000 - a))) : ℕ) : ℝ) - ofV M yD) * x^2 ≤ (tc M yD c a r 2 + 3 * (s * (r * r)) / (8 * ((40000 - a) * (40000 - a)))) * x^2 :=
    mul_le_mul_of_nonneg_right (by linarith [v2.1, s2.1]) xx
  linarith [v0.1]
end P24.PriceCalc
