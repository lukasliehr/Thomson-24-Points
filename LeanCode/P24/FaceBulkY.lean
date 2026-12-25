import P24.PriceBern
import P24.PriceTree
/-!
# Lower bounds of the functions of one product on the 15 intervals (`yOK`)
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC
/-- lane `e` of width 72 -/
def l72 (y e : ℕ) : ℕ := y / 2^(72 * e) % 2^72
/-- three Bernstein coefficients of a lower bound of a polynomial of degree 3 with a remainder -/
theorem bern3 {p0 p1 p2 p3 k y0 y1 y2 x : ℝ} (hx : |x| ≤ 1) (hk : 0 ≤ k) (h0 : 4 * y0 ≤ 4 * p0 - 4 * p1 + 4 * p2 - 3 * p3 - (|p3| + (4 * k + 24)))
    (h1 : 4 * y1 ≤ 4 * p0 - 4 * p2 - (|p3| + (4 * k + 24))) (h2 : 4 * y2 ≤ 4 * p0 + 4 * p1 + 4 * p2 + 3 * p3 - (|p3| + (4 * k + 24))) :
    bB 0 x * y0 + bB 1 x * y1 + bB 2 x * y2 ≤ p0 + p1 * x + p2 * x^2 + p3 * x^3 - 6 - k * |x|^4 := by
  have a0 := mul_le_mul_of_nonneg_left h0 (bB_nonneg hx 0)
  have a1 := mul_le_mul_of_nonneg_left h1 (bB_nonneg hx 1)
  have a2 := mul_le_mul_of_nonneg_left h2 (bB_nonneg hx 2)
  have c := (le_abs_self _).trans ((abs_mul p3 (3*x - 4*x^3)).le.trans (mul_le_mul_of_nonneg_left (cube_near hx) (abs_nonneg p3)))
  have t := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 4) (abs_nonneg x) hx) hk
  have e : bB 0 x * (4 * p0 - 4 * p1 + 4 * p2 - 3 * p3 - (|p3| + (4 * k + 24))) + bB 1 x * (4 * p0 - 4 * p2 - (|p3| + (4 * k + 24))) +
      bB 2 x * (4 * p0 + 4 * p1 + 4 * p2 + 3 * p3 - (|p3| + (4 * k + 24))) = 4 * (p0 + p1 * x + p2 * x^2) + p3 * (3 * x) - (|p3| + (4 * k + 24)) := by
    simp only [bB]; ring
  linarith
theorem and_m72 (a : ℕ) : a &&& 4722366482869645213695 = a % 2^72 := by rw [← Nat.and_two_pow_sub_one_eq_mod]
/-- the test of one interval -/
theorem yb_sound {V0 V1 V2 V3 k y : ℕ} (h : yb V0 V1 V2 V3 k y = true) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ j ∈ range 3, bB j x * ((l72 y j : ℕ) - 2^66 : ℝ) ≤ ((V0 : ℝ) - OF62) + ((V1 : ℝ) - OF62) * x + ((V2 : ℝ) - OF62) * x^2 + ((V3 : ℝ) - OF62) * x^3 - 6 - k * |x|^4 := by
  rw [yb] at h; beta_reduce at h
  simp only [r_bt, r_ble, r_add, r_mul, r_shl, r_shr, r_and, and_m72, Nat.shiftRight_eq_div_pow] at h
  have D : ((dst V3 OF62 : ℕ) : ℝ) = |(V3 : ℝ) - OF62| := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (dst_eq V3 OF62)
  obtain ⟨h0, h1, h2⟩ := h
  have e0 : l72 y 0 = y % 2^72 := by rw [l72, Nat.mul_zero, pow_zero, Nat.div_one]
  have e1 : l72 y 1 = y / 2^72 % 2^72 := rfl
  have e2 : l72 y 2 = y / 2^144 % 2^72 := rfl
  rw [← e0] at h0; rw [← e1] at h1; rw [← e2] at h2
  generalize OF62 = O at *
  have h0' : (4 * (l72 y 0 : ℝ) + (4 * V1 + (3 * V3 + (O + ((dst V3 O : ℕ) + (4 * k + 24)))))) ≤ 4 * 2^66 + (4 * V0 + 4 * V2) := by exact_mod_cast h0
  have h1' : (4 * (l72 y 1 : ℝ) + (4 * V2 + ((dst V3 O : ℕ) + (4 * k + 24)))) ≤ 4 * 2^66 + 4 * V0 := by exact_mod_cast h1
  have h2' : (4 * (l72 y 2 : ℝ) + (15 * O + ((dst V3 O : ℕ) + (4 * k + 24)))) ≤ 4 * 2^66 + (4 * V0 + (4 * V1 + (4 * V2 + 3 * V3))) := by exact_mod_cast h2
  rw [D] at h0' h1' h2'
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  exact bern3 hx (Nat.cast_nonneg k) (by linarith) (by linarith) (by linarith)
theorem cen_hal : ∀ i < 15, cen i + hal i < 40000 := by decide +kernel
theorem YD_pos : 0 < YD := by decide +kernel
/-- **The functions of one product on an interval.** -/
theorem yOK_sound {C y : ℕ} {c : ℕ → ℤ} (hc : Cw C c) (h : yOK C y = true) {i : ℕ} (hi : i < 15) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ j ∈ range 3, bB j x * ((l72 y (3 * i + j) : ℕ) - 2^66 : ℝ) ≤ 2^62 * (fE (uu (cen i) (hal i) x) / 2 + cpv c YD (uu (cen i) (hal i) x)) := by
  have key : ∀ n, (Nat.rec (motive := fun _ => Bool) true (fun i ih => bt ih (ycl C i y)) n : Bool) = true → ∀ i < n, ycl C i y = true := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro h i hi
      obtain ⟨a, b⟩ := r_bt.mp h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g | rfl
      · exact ih a i g
      · exact b
  have k := key 15 h i hi
  rw [ycl, r_bt] at k
  obtain ⟨o, k⟩ := k
  rw [yc] at k
  have a := yb_sound k hx
  have b := one_lower hc YD_pos le_rfl (cen_hal i hi) o hx
  rw [QQ_eq] at a
  have e (j : ℕ) (hj : j < 3) : l72 (Nat.shiftRight y (Nat.mul 216 i)) j = l72 y (3 * i + j) := by
    rw [l72, l72, r_shr, r_mul, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring
  have e' : ∑ j ∈ range 3, bB j x * ((l72 (Nat.shiftRight y (Nat.mul 216 i)) j : ℕ) - 2^66 : ℝ) = ∑ j ∈ range 3, bB j x * ((l72 y (3 * i + j) : ℕ) - 2^66 : ℝ) :=
    sum_congr rfl fun j hj => by rw [e j (mem_range.mp hj)]
  rw [e'] at a
  refine a.trans (b.trans (le_of_eq ?_))
  rw [uu]; push_cast; ring
/-- the pairs of a table -/
theorem ysOK_sound {T : T24.Price.Tb} {C Y : List ℕ} (h : ysOK T C Y = true) {a b : ℕ} (hab : a ≤ b) (hb : b < T.n) :
    T24.Price.polE T a b = nth C (pix T.n a b) ∧ yOK (nth C (pix T.n a b)) (nth Y (pix T.n a b)) = true := by
  have key (p : ℕ → Bool) : ∀ n, (Nat.rec (motive := fun _ => Bool) true (fun i ih => bt ih (p i)) n : Bool) = true → ∀ i < n, p i = true := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro h i hi
      obtain ⟨a, b⟩ := r_bt.mp h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g | rfl
      · exact ih a i g
      · exact b
  have h1 := key _ T.n h a (by omega)
  have h2 := key _ T.n h1 b hb
  rcases r_orb.mp h2 with g | g
  · have := r_blt.mp g; omega
  · obtain ⟨g1, g2⟩ := r_bt.mp g
    exact ⟨r_beq.mp g1, g2⟩
end P24.PriceCalc
