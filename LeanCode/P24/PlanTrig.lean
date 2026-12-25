import P24.PlanPoly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Polynomial bounds in one variable: angles, square roots and the potential. -/

namespace P24.Plan
noncomputable section

theorem grow {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x) (h0 : g 0 = 0) (pos : ∀ x, 0 ≤ x → 0 ≤ g' x) :
    ∀ x, 0 ≤ x → 0 ≤ g x := fun x hx => by
  have m : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(h x).deriv]; rw [interior_Ici] at hx; exact pos x hx.le)
  exact h0 ▸ m Set.self_mem_Ici hx hx

def pw (k : ℕ) (x : ℝ) : ℝ := x ^ k / k.factorial
theorem pw_deriv (k : ℕ) (x : ℝ) : HasDerivAt (pw (k + 1)) (pw k x) x := by
  have h := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
  refine h.congr_deriv ?_
  unfold pw
  rw [Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

/-- `sgn` alternating sums: `C n = ∑_{j ≤ n} (-1)^j x^(2j)/(2j)!`, `S n` the same for the sine. -/
def Cs : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => Cs n x + (-1) ^ (n + 1) * pw (2 * (n + 1)) x
def Ss : ℕ → ℝ → ℝ
  | 0, x => pw 1 x
  | n + 1, x => Ss n x + (-1) ^ (n + 1) * pw (2 * (n + 1) + 1) x

theorem Ss_deriv (n : ℕ) (x : ℝ) : HasDerivAt (Ss n) (Cs n x) x := by
  induction n with
  | zero => exact (pw_deriv 0 x).congr_deriv (by simp [pw, Cs])
  | succ n ih => exact ih.add ((pw_deriv (2 * (n + 1)) x).const_mul _)
theorem Cs_deriv (n : ℕ) (x : ℝ) : HasDerivAt (Cs (n + 1)) (-Ss n x) x := by
  induction n with
  | zero =>
    exact ((hasDerivAt_const x (1:ℝ)).add ((pw_deriv 1 x).const_mul _)).congr_deriv (by simp [Ss])
  | succ n ih =>
    refine (ih.add ((pw_deriv (2 * (n + 1) + 1) x).const_mul ((-1) ^ (n + 1 + 1)))).congr_deriv ?_
    simp only [Ss]; ring

theorem pw_zero (k : ℕ) : pw (k + 1) 0 = 0 := by simp [pw]
theorem Cs_zero (n : ℕ) : Cs n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Cs, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pw_zero]; ring
theorem Ss_zero (n : ℕ) : Ss n 0 = 0 := by
  induction n with
  | zero => exact pw_zero 0
  | succ n ih => rw [Ss, ih, pw_zero]; ring

/-- The partial sums alternate around the cosine and the sine. -/
theorem taylor (n : ℕ) : (∀ x, 0 ≤ x → 0 ≤ (-1) ^ n * (Cs n x - Real.cos x)) ∧
    (∀ x, 0 ≤ x → 0 ≤ (-1) ^ n * (Ss n x - Real.sin x)) := by
  have next (n : ℕ) (h : ∀ x, 0 ≤ x → 0 ≤ (-1) ^ n * (Cs n x - Real.cos x)) :
      ∀ x, 0 ≤ x → 0 ≤ (-1) ^ n * (Ss n x - Real.sin x) :=
    grow (fun x => ((Ss_deriv n x).sub (Real.hasDerivAt_sin x)).const_mul _) (by simp [Ss_zero]) h
  induction n with
  | zero =>
    have h : ∀ x, 0 ≤ x → 0 ≤ (-1:ℝ) ^ 0 * (Cs 0 x - Real.cos x) := fun x _ => by
      simp only [pow_zero, Cs, one_mul]; linarith [Real.cos_le_one x]
    exact ⟨h, next 0 h⟩
  | succ n ih =>
    have h : ∀ x, 0 ≤ x → 0 ≤ (-1:ℝ) ^ (n + 1) * (Cs (n + 1) x - Real.cos x) :=
      grow (fun x => ((Cs_deriv n x).sub (Real.hasDerivAt_cos x)).const_mul _) (by simp [Cs_zero]) fun x hx => by
        have := ih.2 x hx
        rw [pow_succ]; linarith
    exact ⟨h, next (n + 1) h⟩

theorem cos_lower (q : ℝ) (h : 0 ≤ q) :
    1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320 - q ^ 10 / 3628800 ≤ Real.cos q := by
  have t := (taylor 5).1 q h
  norm_num [Cs, pw, Nat.factorial] at t
  linarith

theorem sin_upper (q : ℝ) (_h0 : -1 ≤ q) (h1 : q ≤ 1) :
    Real.sin q ≤ q - q ^ 3 / 6 + q ^ 5 / 120 - q ^ 7 / 5040 + 1 / 362880 := by
  rcases le_total 0 q with h | h
  · have t := (taylor 4).2 q h
    norm_num [Ss, pw, Nat.factorial] at t
    have : q ^ 9 ≤ 1 := pow_le_one₀ h h1
    linarith
  · have t := (taylor 3).2 (-q) (by linarith)
    norm_num [Ss, pw, Nat.factorial] at t
    have e3 : (-q) ^ 3 = -q ^ 3 := by ring
    have e5 : (-q) ^ 5 = -q ^ 5 := by ring
    have e7 : (-q) ^ 7 = -q ^ 7 := by ring
    rw [e3, e5, e7] at t
    linarith

end

/-! Polynomials that are positive when the bounds hold. -/
def acosP (Q : Poly) (m : Int) : Poly :=
  sub (hom (mul Q Q) [m * m] [3628800, -1814400, 151200, -5040, 90, -1]).1 (smul (3628800 * (m * m) ^ 6) [0, 1])
def asinP (Q : Poly) (m : Int) : Poly :=
  sub (smul (m * (m * m) ^ 4) [-1, 362880]) (smul 72 (mul Q (hom (mul Q Q) [m * m] [5040, -840, 42, -1]).1))
/-- for `(r / 2^20)² < 1 - t²` and the converse with sign `-1` -/
def rootP (r : Poly) : Poly := sub (smul (2 ^ 40) [1, 0, -1]) (mul r r)
def potP (p : Poly) : Poly := sub [2 ^ 40] (mul [2, -2] (mul p p))

noncomputable section

theorem acos_sound {Q : Poly} {m : ℤ} {c : ℝ} (m0 : 0 < m) (k1 : 0 < ev Q c) (k2 : 0 < ev (sub [3 * m] Q) c)
    (k3 : 0 < ev (acosP Q m) c) : ev Q c / m ≤ Real.arccos c := by
  have m0 : (0:ℝ) < m := Int.cast_pos.mpr m0
  set q := ev Q c / m with hq
  have eq : ev Q c = m * q := by rw [hq]; field_simp
  have q0 : 0 < q := div_pos k1 m0
  have q3 : q < 3 := by
    simp only [ev_sub, ev_cons, ev_nil, eq] at k2; push_cast at k2
    by_contra! b; nlinarith
  rw [acosP, ev_sub, hom_fst _ _ _ _ (y := q ^ 2) (by simp only [ev_mul, ev_cons, ev_nil, eq]; push_cast; ring)] at k3
  simp only [ev_smul, ev_cons, ev_nil, List.length_cons, List.length_nil] at k3
  push_cast at k3
  have cl := cos_lower q q0.le
  have M : (0:ℝ) < 3628800 * (m * m) ^ 6 := by positivity
  have : c < Real.cos q := by
    refine lt_of_lt_of_le ?_ cl
    refine lt_of_mul_lt_mul_left ?_ M.le
    linarith
  have r := Real.arccos_le_arccos this.le
  rwa [Real.arccos_cos q0.le (by linarith [Real.pi_gt_three])] at r

theorem asin_sound {Q : Poly} {m : ℤ} {c : ℝ} (m0 : 0 < m) (k1 : 0 < ev (sub [m] Q) c) (k2 : 0 < ev (add [m] Q) c)
    (k3 : 0 < ev (asinP Q m) c) : Real.arccos c ≤ Real.pi / 2 - ev Q c / m := by
  have m0 : (0:ℝ) < m := Int.cast_pos.mpr m0
  set q := ev Q c / m with hq
  have eq : ev Q c = m * q := by rw [hq]; field_simp
  have q1 : q < 1 := by
    simp only [ev_sub, ev_cons, ev_nil, eq] at k1
    by_contra! b; nlinarith
  have q0 : -1 < q := by
    simp only [ev_add, ev_cons, ev_nil, eq] at k2
    by_contra! b; nlinarith
  rw [asinP, ev_sub, ev_smul, ev_smul, ev_mul, hom_fst _ _ _ _ (y := q ^ 2) (by
    simp only [ev_mul, ev_cons, ev_nil, eq]; push_cast; ring), eq] at k3
  simp only [ev_cons, ev_nil, List.length_cons, List.length_nil] at k3
  push_cast at k3
  have cl := sin_upper q q0.le q1.le
  have M : (0:ℝ) < 362880 * (m * (m * m) ^ 4) := by positivity
  have : Real.sin q < c := by
    refine lt_of_le_of_lt cl ?_
    refine lt_of_mul_lt_mul_left ?_ M.le
    linarith
  have r := Real.monotone_arcsin this.le
  rw [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at r
  rw [Real.arccos]; linarith

theorem near {x p e : ℝ} (lo : p - e ≤ 2 ^ 20 * x) (up : 2 ^ 20 * x ≤ p + e) : |x - p / 2 ^ 20| ≤ e / 2 ^ 20 := by
  rw [abs_le]; constructor <;> linarith

theorem roots_sound {r : Poly} {e : ℤ} {t : ℝ} (k2 : 0 < ev (rootP (sub r [e])) t) (k3 : 0 < ev (add r [e]) t)
    (k4 : 0 < ev (smul (-1) (rootP (add r [e]))) t) : |Real.sqrt (1 - t ^ 2) - ev r t / 2 ^ 20| ≤ (e : ℝ) / 2 ^ 20 := by
  simp only [rootP, ev_sub, ev_add, ev_mul, ev_smul, ev_cons, ev_nil] at k2 k3 k4
  push_cast at k2 k3 k4
  simp only [mul_zero, add_zero] at k2 k3 k4
  have pos : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_self_nonneg (ev r t - e)]
  have s0 := Real.sqrt_nonneg (1 - t ^ 2)
  have s1 := Real.sq_sqrt pos
  refine near ?_ ?_
  · by_contra! b
    have : (2 ^ 20 * Real.sqrt (1 - t ^ 2)) ^ 2 < (ev r t - e) ^ 2 := pow_lt_pow_left₀ b (by positivity) two_ne_zero
    nlinarith
  · by_contra! b
    have : (ev r t + e) ^ 2 < (2 ^ 20 * Real.sqrt (1 - t ^ 2)) ^ 2 := pow_lt_pow_left₀ b k3.le two_ne_zero
    nlinarith

theorem pot_sound {p : Poly} {e : ℤ} {t : ℝ} (t1 : t < 1) (k2 : 0 < ev (potP (sub p [e])) t) (k3 : 0 < ev (add p [e]) t)
    (k4 : 0 < ev (smul (-1) (potP (add p [e]))) t) : |cf t - ev p t / 2 ^ 20| ≤ (e : ℝ) / 2 ^ 20 := by
  simp only [potP, ev_sub, ev_add, ev_mul, ev_smul, ev_cons, ev_nil] at k2 k3 k4
  push_cast at k2 k3 k4
  simp only [mul_zero, add_zero] at k2 k3 k4
  have c0 := cf_pos t1
  have c1 := cf_sq t1
  have g : 0 < 2 - 2 * t := by linarith
  refine near ?_ ?_
  · by_contra! b
    have : (2 ^ 20 * cf t) ^ 2 < (ev p t - e) ^ 2 := pow_lt_pow_left₀ b (by positivity) two_ne_zero
    nlinarith [mul_lt_mul_of_pos_right this g]
  · by_contra! b
    have : (ev p t + e) ^ 2 < (2 ^ 20 * cf t) ^ 2 := pow_lt_pow_left₀ b k3.le two_ne_zero
    nlinarith [mul_lt_mul_of_pos_right this g]

end
end P24.Plan
