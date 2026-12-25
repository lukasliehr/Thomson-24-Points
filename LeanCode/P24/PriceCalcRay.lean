import P24.PriceCalcBox
import P24.PriceCalcCos
/-!
# The angle sum and the hinge terms on a box

`1/√Δ` is replaced by a polynomial `T/2^38` with a small residual `T² Δ - 1`; the angle sum is integrated along the ray from the centre.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Real Finset P24.PC P24.Curv P24.CaseGeometry
open MvPolynomial (X C)

/-- the polynomial `H` -/
def ch6 (c0 c1 c2 c3 c4 c5 c6 : ℝ) (t : ℝ) : ℝ :=
  let x := (100 * t - 61) / 21
  (c0 + c1 * x + c2 * (2 * x ^ 2 - 1) + c3 * (4 * x ^ 3 - 3 * x) + c4 * (8 * x ^ 4 - 8 * x ^ 2 + 1) +
    c5 * (16 * x ^ 5 - 20 * x ^ 3 + 5 * x) + c6 * (32 * x ^ 6 - 48 * x ^ 4 + 18 * x ^ 2 - 1)) / 10 ^ 12
def Hr : ℝ → ℝ := ch6 45270345115 (-76277727134) 44203803017 (-15260260865) 937392886 1671296300 (-654444262)
/-- hinge term of an edge -/
def hE (u v w : ℝ) : ℝ := (1 + u - v - w) / √(Dl u v w) * Hr u

/-! ### Values of the polynomials -/
section
variable (x : Fin 3 → ℝ) (u1 u2 u3 : Pol) {u v w : ℝ} (h1 : at' x u1 = 40000 * u) (h2 : at' x u2 = 40000 * v) (h3 : at' x u3 = 40000 * w)
include h1 h2 h3
theorem at_Dp : at' x (Dp u1 u2 u3) = 64000000000000 * Dl u v w := by
  simp only [Dp, map_add, map_sub, map_mul, at_C, h1, h2, h3, Dl]; push_cast; ring
theorem at_Zp (l1 l2 l3 : ℕ) : at' x (Zp u1 u2 u3 l1 l2 l3) = 1600000000 * (l3 * (v - u*w) + l2 * (w - u*v) - l1 * (1 - u^2)) := by
  simp only [Zp, map_add, map_sub, map_mul, at_C, h1, h2, h3]; push_cast; ring
omit h2 h3 in
theorem at_Sp : at' x (Sp u1) = 1600000000 * (1 - u^2) := by
  simp only [Sp, map_sub, map_mul, at_C, h1]; push_cast; ring
omit h2 h3 in
theorem at_H : at' x (HpP u1) - at' x (HnP u1) = (SH : ℕ) * Hr u := by
  simp only [HpP, HnP, map_add, map_mul, at_C, h1, Hr, ch6, h0, P24.PriceCalc.h1, P24.PriceCalc.h2, P24.PriceCalc.h3, h4, h5, h6, SH]; push_cast; ring
theorem at_Gs (l1 l2 l3 : ℕ) : at' x (GsP u1 u2 u3 l1 l2 l3) =
    (SQ : ℕ) * (l1 * ((1 + u - v - w) * Hr u) + l2 * ((1 + v - w - u) * Hr v) + l3 * ((1 + w - u - v) * Hr w)) := by
  have k1 := at_H x u1 h1; have k2 := at_H x u2 h2; have k3 := at_H x u3 h3
  have e : ((SQ : ℕ) : ℝ) = (SH : ℕ) * 40000 := by rw [SQ, r_mul, QQ_eq]; push_cast; rfl
  simp only [GsP, GpP, GnP, map_add, map_sub, map_mul, at_C, h1, h2, h3]
  rw [e]; push_cast
  linear_combination (l1 * 40000 * (1 + u - v - w)) * k1 + (l2 * 40000 * (1 + v - w - u)) * k2 + (l3 * 40000 * (1 + w - u - v)) * k3
end

/-! ### The approximation of `1/√Δ` -/
theorem inv_sqrt {T D d : ℝ} (hT : 0 < T) (h : T^2 * D = 1 + d) (hd : |d| ≤ 1/5) : 0 < D ∧ |1/√D - T| ≤ 5/8 * |d| * T := by
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have pD : 0 < D := by
    by_contra n
    have : T^2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp n)
    linarith
  refine ⟨pD, ?_⟩
  set s := √(1 + d) with hs
  have p1 : 0 < 1 + d := by linarith
  have s0 : 0 < s := sqrt_pos.mpr p1
  have ss : s^2 = 1 + d := sq_sqrt p1.le
  have s8 : 4/5 ≤ s := by nlinarith
  have e : √D = s / T := by
    rw [eq_div_iff hT.ne', hs, ← h, sqrt_mul (sq_nonneg _), sqrt_sq hT.le]; ring
  rw [e, one_div_div]
  have k : T / s - T = -(d / (s * (1 + s))) * T := by
    have : 1 + s ≠ 0 := by positivity
    field_simp; linear_combination -ss
  rw [k, abs_mul, abs_neg, abs_of_pos hT, abs_div, abs_of_pos (show 0 < s * (1 + s) by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ hT.le
  rw [div_le_iff₀ (by positivity)]
  have : 8/5 ≤ s * (1 + s) := by nlinarith
  nlinarith [abs_nonneg d]
/-- a polynomial with a dominating constant coefficient is positive -/
theorem at_ge_const {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) (p : Pol) : 2 * ((p.coeff 0 : ℤ) : ℝ) - nm p ≤ at' x p := by
  classical
  have h : 0 ≤ ∑ m ∈ insert 0 p.support, (((p.coeff m : ℤ) : ℝ) * mo x m + |((p.coeff m : ℤ) : ℝ)|) - (((p.coeff 0 : ℤ) : ℝ) + |((p.coeff 0 : ℤ) : ℝ)|) := by
    have t (m : Mon) : 0 ≤ ((p.coeff m : ℤ) : ℝ) * mo x m + |((p.coeff m : ℤ) : ℝ)| := by
      have a := mo_le hx m; rw [one_pow] at a
      have : |((p.coeff m : ℤ) : ℝ) * mo x m| ≤ |((p.coeff m : ℤ) : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) a
      linarith [(abs_le.mp this).1]
    have := single_le_sum (f := fun m => ((p.coeff m : ℤ) : ℝ) * mo x m + |((p.coeff m : ℤ) : ℝ)|) (fun m _ => t m) (mem_insert_self 0 p.support)
    have m0 : mo x 0 = 1 := by simp [mo]
    simp only [m0, mul_one] at this
    linarith
  have e : ∑ m ∈ insert 0 p.support, (((p.coeff m : ℤ) : ℝ) * mo x m + |((p.coeff m : ℤ) : ℝ)|) = at' x p + nm p := by
    have s1 : ∑ m ∈ p.support, (((p.coeff m : ℤ) : ℝ) * mo x m + |((p.coeff m : ℤ) : ℝ)|) = at' x p + nm p := by
      rw [sum_add_distrib, at_eq, nm, Nat.cast_sum]
      exact congrArg _ (sum_congr rfl fun m _ => (natAbs_real _).symm)
    rw [← s1]
    by_cases k : (0 : Mon) ∈ p.support
    · rw [insert_eq_of_mem k]
    · rw [sum_insert k, MvPolynomial.notMem_support_iff.mp k]; simp
  rw [e] at h
  linarith [le_abs_self ((p.coeff 0 : ℤ) : ℝ)]

/-! ### Integration along the ray -/
/-- if `q' - A' ≤ a + 4 b s³`, then `A(1) - A(0) ≥ q(1) - q(0) - a - b` -/
theorem ray_int {A q : ℝ → ℝ} {A' q' : ℝ → ℝ} {a b : ℝ} (hA : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt A (A' s) s) (hq : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt q (q' s) s)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1, q' s - A' s ≤ a + 4 * b * s^3) : A 0 + (q 1 - q 0) - a - b ≤ A 1 := by
  have d (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (fun s => A s - q s + (a * s + b * s^4)) (A' s - q' s + (a + 4 * b * s^3)) s := by
    refine ((hA s hs).sub (hq s hs)).add ?_
    have : HasDerivAt (fun s : ℝ => s^4) (4 * s^3) s := by simpa using hasDerivAt_pow 4 s
    exact (((hasDerivAt_id s).const_mul a).add (this.const_mul b)).congr_deriv (by ring)
  have m : MonotoneOn (fun s => A s - q s + (a * s + b * s^4)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(d s (interior_subset hs)).deriv]
    rw [interior_Icc] at hs
    linarith [h s hs]
  have := m (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num at this; linarith

/-- products on the box -/
def uu (c r : ℕ) (x : ℝ) : ℝ := (c + r * x) / 40000
theorem uu_abs {c r : ℕ} (h : c + r < 40000) {x : ℝ} (hx : |x| ≤ 1) : |uu c r x| ≤ (c + r) / 40000 ∧ (c + r : ℝ) / 40000 < 1 := by
  have h' : (c + r : ℝ) < 40000 := by exact_mod_cast h
  refine ⟨?_, by rw [div_lt_one (by norm_num)]; exact h'⟩
  rw [uu, abs_div, abs_of_pos (show (0:ℝ) < 40000 by norm_num)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast]
  exact add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hx) _
theorem uu_deriv (c r : ℕ) (x s : ℝ) : HasDerivAt (fun s => uu c r (s * x)) (r * x / 40000) s := by
  unfold uu
  exact ((((hasDerivAt_id s).mul_const x).const_mul (r:ℝ)).const_add (c:ℝ) |>.div_const 40000).congr_deriv (by ring)
end P24.PriceCalc
