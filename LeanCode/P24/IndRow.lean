import P24.Interface
import P24.TermLeg
import T24.Rows

/-! # One piece of a table: the Bernstein coefficients bound the energy term of a pair -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ind
open Finset T24.Rows
noncomputable section

theorem sum_rg (n : ℕ) (f : ℕ → ℤ) : T24.Rows.sum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- weights of the Bernstein coefficients -/
def bw (u v : ℝ) (h : ℕ) : ℝ := (bin 6 h : ℝ) * u^h * v^(6-h)
theorem bw_nn {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ℕ) : 0 ≤ bw u v h := by unfold bw; positivity
theorem bw_one {u v : ℝ} (h : u + v = 1) : ∑ k ∈ range 7, bw u v k = 1 := by
  have : ∑ k ∈ range 7, bw u v k = (u+v)^6 := by simp [sum_range_succ, bw, bin, nth]; ring
  rw [this, h, one_pow]

def ev (P : List ℤ) (t : ℝ) : ℝ := ∑ k ∈ range P.length, ((nth 0 P k : ℤ) : ℝ) * t^k
def beta (a b : ℤ) (h k : ℕ) : ℤ := ∑ j ∈ range (k+1), (bin h j * bin (6-h) (k-j) : ℕ) * a^(k-j) * b^j

theorem beta_sum (a b : ℤ) {u v : ℝ} (huv : u + v = 1) {k : ℕ} (hk : k < 7) :
    ((nth 0 hom k : ℤ) : ℝ) * ∑ h ∈ range 7, bw u v h * (beta a b h k : ℝ) = 60*10^24 * ((a*v + b*u)/10^4)^k := by
  have key : ∑ h ∈ range 7, bw u v h * (beta a b h k : ℝ) = (bin 6 k : ℝ) * (u+v)^(6-k) * (a*v+b*u)^k := by
    interval_cases k <;> · simp [sum_range_succ, bw, beta, bin, nth]; ring
  rw [key, huv, one_pow, mul_one]
  interval_cases k <;> · simp [hom, bin, nth]; try ring

theorem bern_sum {P : List ℤ} (hP : P.length ≤ 7) (a b : ℤ) {u v : ℝ} (huv : u + v = 1) :
    ∑ h ∈ range 7, bw u v h * (bern P a b h : ℝ) = 60*10^24 * ev P ((a*v + b*u)/10^4) := by
  have e (h : ℕ) : (bern P a b h : ℝ) = ∑ k ∈ range P.length, ((nth 0 P k : ℤ) : ℝ) * ((nth 0 hom k : ℤ) : ℝ) * (beta a b h k : ℝ) := by
    unfold bern; rw [sum_rg]; push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [sum_rg]; unfold beta; push_cast; rfl
  simp only [e, mul_sum]
  rw [sum_comm]; unfold ev; rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have := beta_sum a b huv (show k < 7 by have := mem_range.mp hk; omega)
  calc _ = ((nth 0 P k : ℤ) : ℝ) * (((nth 0 hom k : ℤ) : ℝ) * ∑ h ∈ range 7, bw u v h * (beta a b h k : ℝ)) := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun h _ => by ring
    _ = _ := by rw [this]; ring

theorem ev_leg (t : ℝ) : ∀ l < 6, ev (nth [] leg (l+1)) t = 16 * Zonal.P (l+1) t := by
  intro l hl
  interval_cases l <;> · simp [ev, leg, nth, Term.P_expand, sum_range_succ, Term.lb, Nat.choose]; try ring
theorem ev_F (t : ℝ) : ev T24.Rows.F t = 10^12 * 21^6 * polyF t := by
  simp [ev, T24.Rows.F, nth, sum_range_succ, polyF, cheb6]; ring
theorem leg_len : ∀ l < 6, (nth [] leg (l+1)).length ≤ 7 := by decide
theorem F_len : T24.Rows.F.length ≤ 7 := by decide

/-- rounding to the nearest integer -/
theorem near (n d : ℤ) (hd : 0 < d) : |(((n + d) / (2*d) : ℤ) : ℝ) - n / (2*d)| ≤ 1/2 := by
  have h1 := Int.emod_add_mul_ediv (n+d) (2*d)
  have h2 := Int.emod_nonneg (n+d) (show 2*d ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (n+d) (show 0 < 2*d by omega)
  set q := (n+d)/(2*d); set r := (n+d) % (2*d)
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have e1 : (r:ℝ) + 2*d*q = n + d := by exact_mod_cast h1
  have e2 : (0:ℝ) ≤ r := by exact_mod_cast h2
  have e3 : (r:ℝ) < 2*d := by exact_mod_cast h3
  have : (q:ℝ) - n/(2*d) = (d - r)/(2*d) := by field_simp; linarith
  rw [this, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem qr_near (l h : ℕ) (a b : ℤ) : |(qr l h a b : ℝ) + 2^25 * (bern (nth [] leg l) a b h : ℝ) / (960*10^24)| ≤ 1/2 := by
  have := near (-4 * 2^24 * bern (nth [] leg l) a b h) (960*10^24) (by norm_num)
  have e : ((-4 * 2^24 * bern (nth [] leg l) a b h : ℤ) : ℝ) / (2 * ((960*10^24 : ℤ) : ℝ)) = -(2^25 * (bern (nth [] leg l) a b h : ℝ) / (960*10^24)) := by
    push_cast; ring
  rw [e, sub_neg_eq_add] at this; exact this
theorem fr_le (h : ℕ) (a b : ℤ) : (fr h a b : ℝ) ≤ 11 * 2^46 * (bern T24.Rows.F a b h : ℝ) / (10 * (60*10^24) * (10^12 * 21^6)) := by
  have hd : (0:ℤ) < 10 * (60*10^24) * (10^12 * 21^6) := by norm_num
  have h1 := Int.ediv_mul_le (11 * 2^46 * bern T24.Rows.F a b h) hd.ne'
  have h2 : (fr h a b : ℝ) * ((10 * (60*10^24) * (10^12 * 21^6) : ℤ) : ℝ) ≤ ((11 * 2^46 * bern T24.Rows.F a b h : ℤ) : ℝ) := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity)]; push_cast at h2; linarith

/-! ### The polynomial below the energy -/
theorem below_real {p : Piece} (hp : below p = true) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (∑ h ∈ range 7, bw u v h * ((nth 0 p.c h : ℕ) : ℝ))^2 * (20000 - 2 * (p.a * v + p.b * u)) ≤ 10000 * 4^46 := by
  obtain ⟨g, a, b, c⟩ := p
  unfold below at hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h1, -⟩, -⟩, h4⟩ := hp
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, rfl⟩ : ∃ c0 c1 c2 c3 c4 c5 c6, c = [c0, c1, c2, c3, c4, c5, c6] := by
    match c, h1 with
    | [c0, c1, c2, c3, c4, c5, c6], _ => exact ⟨c0, c1, c2, c3, c4, c5, c6, rfl⟩
  have k (n : ℕ) (hn : n < 14) := of_decide_eq_true (List.all_eq_true.mp h4 n (List.mem_range.mpr hn))
  have sqe (n : ℕ) : (T24.Rows.sq [c0, c1, c2, c3, c4, c5, c6] n : ℤ) = ∑ i ∈ range (n+1), ((bin 6 i * bin 6 (n-i) * nth 0 [c0, c1, c2, c3, c4, c5, c6] i * nth 0 [c0, c1, c2, c3, c4, c5, c6] (n-i) : ℕ) : ℤ) := by
    unfold T24.Rows.sq; rw [sum_rg, Int.toNat_of_nonneg (sum_nonneg fun _ _ => Int.natCast_nonneg _)]
  have k0 := k 0 (by norm_num); have k1 := k 1 (by norm_num); have k2 := k 2 (by norm_num); have k3 := k 3 (by norm_num)
  have k4 := k 4 (by norm_num); have k5 := k 5 (by norm_num); have k6 := k 6 (by norm_num); have k7 := k 7 (by norm_num)
  have k8 := k 8 (by norm_num); have k9 := k 9 (by norm_num); have k10 := k 10 (by norm_num); have k11 := k 11 (by norm_num)
  have k12 := k 12 (by norm_num); have k13 := k 13 (by norm_num)
  clear k h4 h1
  simp only [Nat.cast_mul, sqe] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13
  simp [sum_range_succ, bin, nth, bin12] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13
  set X : ℤ := 20000 - 2*a with hX
  set Y : ℤ := 20000 - 2*b with hY
  have r0 := (Int.cast_le (R := ℝ)).mpr k0; have r1 := (Int.cast_le (R := ℝ)).mpr k1; have r2 := (Int.cast_le (R := ℝ)).mpr k2
  have r3 := (Int.cast_le (R := ℝ)).mpr k3; have r4 := (Int.cast_le (R := ℝ)).mpr k4; have r5 := (Int.cast_le (R := ℝ)).mpr k5
  have r6 := (Int.cast_le (R := ℝ)).mpr k6; have r7 := (Int.cast_le (R := ℝ)).mpr k7; have r8 := (Int.cast_le (R := ℝ)).mpr k8
  have r9 := (Int.cast_le (R := ℝ)).mpr k9; have r10 := (Int.cast_le (R := ℝ)).mpr k10; have r11 := (Int.cast_le (R := ℝ)).mpr k11
  have r12 := (Int.cast_le (R := ℝ)).mpr k12; have r13 := (Int.cast_le (R := ℝ)).mpr k13
  clear k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 sqe
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  have e1 : (20000 - 2 * ((a:ℝ) * v + b * u)) = X * v + Y * u := by
    rw [hX, hY]; push_cast; linear_combination (-20000) * huv
  have e2 : (10000 * 4^46 : ℝ) = 10000 * 4^46 * (u+v)^13 := by rw [huv]; ring
  simp only []
  rw [e1, e2]
  have m (i j : ℕ) : 0 ≤ u^i * v^j := by positivity
  have t0 := mul_le_mul_of_nonneg_left r0 (m 0 13); have t1 := mul_le_mul_of_nonneg_left r1 (m 1 12); have t2 := mul_le_mul_of_nonneg_left r2 (m 2 11)
  have t3 := mul_le_mul_of_nonneg_left r3 (m 3 10); have t4 := mul_le_mul_of_nonneg_left r4 (m 4 9); have t5 := mul_le_mul_of_nonneg_left r5 (m 5 8)
  have t6 := mul_le_mul_of_nonneg_left r6 (m 6 7); have t7 := mul_le_mul_of_nonneg_left r7 (m 7 6); have t8 := mul_le_mul_of_nonneg_left r8 (m 8 5)
  have t9 := mul_le_mul_of_nonneg_left r9 (m 9 4); have t10 := mul_le_mul_of_nonneg_left r10 (m 10 3); have t11 := mul_le_mul_of_nonneg_left r11 (m 11 2)
  have t12 := mul_le_mul_of_nonneg_left r12 (m 12 1); have t13 := mul_le_mul_of_nonneg_left r13 (m 13 0)
  clear r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 m e1 e2
  simp only [sum_range_succ, sum_range_zero, bw, bin, nth, List.drop_succ_cons, List.drop_zero, List.headD_cons, Nat.sub_zero, Nat.cast_one, Nat.cast_ofNat]
  linear_combination (1/13)*t0 + (1/12)*t1 + (1/132)*t2 + (1/660)*t3 + (1/1980)*t4 + (1/3960)*t5 + (1/5544)*t6 + (1/5544)*t7 + (1/3960)*t8 + (1/1980)*t9 +
    (1/660)*t10 + (1/132)*t11 + (1/12)*t12 + (1/13)*t13

/-- **One piece.**  `w` below all seven rows of the piece implies the inequality for the pair. -/
theorem pair_row {p : Piece} (hp : below p = true) {t r : ℝ} (h1 : (p.a : ℝ) ≤ 10^4 * t) (h2 : 10^4 * t ≤ p.b) (hr : 0 < r) (hrt : r^2 = 2 - 2*t)
    {E : ℝ} (hE : 0 ≤ E) (S : ℕ → ℝ) {w : ℝ}
    (hw : ∀ h < 7, w ≤ ((nth 0 p.c h : ℕ) : ℝ) + E * (fr h p.a p.b : ℝ) + ∑ l ∈ range 6, S l * (qr (l+1) h p.a p.b : ℝ)) :
    w ≤ 2^46 * (r⁻¹ + E * (1.1 * polyF t)) - 2^25 * ∑ l ∈ range 6, S l * Zonal.P (l+1) t + 1/2 * ∑ l ∈ range 6, |S l| := by
  have ab : p.a < p.b := by
    unfold below at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.2
  have d0 : (0:ℝ) < p.b - p.a := by have : (p.a:ℝ) < p.b := by exact_mod_cast ab
                                    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = (10^4 * t - p.a) / ((p.b:ℝ) - p.a) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (p.b - 10^4 * t) / ((p.b:ℝ) - p.a) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ div_nonneg (by linarith) d0.le
  have v0 : 0 ≤ v := hv ▸ div_nonneg (by linarith) d0.le
  have uv : u + v = 1 := by rw [hu, hv]; field_simp; ring
  have T : (p.a:ℝ) * v + p.b * u = 10^4 * t := by rw [hu, hv]; field_simp; ring
  have T' : ((p.a:ℝ) * v + p.b * u) / 10^4 = t := by rw [T]; ring
  have one := bw_one uv
  -- the energy
  set P := ∑ h ∈ range 7, bw u v h * ((nth 0 p.c h : ℕ) : ℝ) with hP
  have P0 : 0 ≤ P := sum_nonneg fun h _ => mul_nonneg (bw_nn u0 v0 h) (Nat.cast_nonneg _)
  have en : P ≤ 2^46 * r⁻¹ := by
    have k := below_real hp u0 v0 uv
    rw [T, ← hP] at k
    have k' : (P * r)^2 ≤ (2^46)^2 := by rw [mul_pow, hrt]; nlinarith [k]
    have := (sq_le_sq₀ (by positivity) (by positivity)).mp k'
    rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact this
  -- the polynomial of the edges
  have fe : ∑ h ∈ range 7, bw u v h * (fr h p.a p.b : ℝ) ≤ 2^46 * (1.1 * polyF t) := by
    have b := bern_sum F_len p.a p.b uv
    rw [T', ev_F] at b
    calc _ ≤ ∑ h ∈ range 7, bw u v h * (11 * 2^46 * (bern T24.Rows.F p.a p.b h : ℝ) / (10 * (60*10^24) * (10^12 * 21^6))) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (fr_le h _ _) (bw_nn u0 v0 h)
      _ = 11 * 2^46 / (10 * (60*10^24) * (10^12 * 21^6)) * ∑ h ∈ range 7, bw u v h * (bern T24.Rows.F p.a p.b h : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
      _ = _ := by rw [b]; ring
  -- the Legendre polynomials
  have qe (l : ℕ) (hl : l < 6) : |∑ h ∈ range 7, bw u v h * (qr (l+1) h p.a p.b : ℝ) + 2^25 * Zonal.P (l+1) t| ≤ 1/2 := by
    have b := bern_sum (leg_len l hl) p.a p.b uv
    rw [T', ev_leg t l hl] at b
    have e : ∑ h ∈ range 7, bw u v h * (qr (l+1) h p.a p.b : ℝ) + 2^25 * Zonal.P (l+1) t =
        ∑ h ∈ range 7, bw u v h * ((qr (l+1) h p.a p.b : ℝ) + 2^25 * (bern (nth [] leg (l+1)) p.a p.b h : ℝ) / (960*10^24)) := by
      have : 2^25 * Zonal.P (l+1) t = 2^25 / (960*10^24) * ∑ h ∈ range 7, bw u v h * (bern (nth [] leg (l+1)) p.a p.b h : ℝ) := by rw [b]; ring
      rw [this, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun h _ => by ring
    rw [e]
    calc _ ≤ ∑ h ∈ range 7, |bw u v h * ((qr (l+1) h p.a p.b : ℝ) + 2^25 * (bern (nth [] leg (l+1)) p.a p.b h : ℝ) / (960*10^24))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ range 7, bw u v h * (1/2) := sum_le_sum fun h _ => by
          rw [abs_mul, abs_of_nonneg (bw_nn u0 v0 h)]; exact mul_le_mul_of_nonneg_left (qr_near _ _ _ _) (bw_nn u0 v0 h)
      _ = 1/2 := by rw [← sum_mul, one, one_mul]
  -- together
  have s1 : w ≤ ∑ h ∈ range 7, bw u v h * (((nth 0 p.c h : ℕ) : ℝ) + E * (fr h p.a p.b : ℝ) + ∑ l ∈ range 6, S l * (qr (l+1) h p.a p.b : ℝ)) := by
    calc w = ∑ h ∈ range 7, bw u v h * w := by rw [← sum_mul, one, one_mul]
      _ ≤ _ := sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hw h (mem_range.mp hh)) (bw_nn u0 v0 h)
  have s2 : ∑ h ∈ range 7, bw u v h * (((nth 0 p.c h : ℕ) : ℝ) + E * (fr h p.a p.b : ℝ) + ∑ l ∈ range 6, S l * (qr (l+1) h p.a p.b : ℝ)) =
      P + E * ∑ h ∈ range 7, bw u v h * (fr h p.a p.b : ℝ) + ∑ l ∈ range 6, S l * ∑ h ∈ range 7, bw u v h * (qr (l+1) h p.a p.b : ℝ) := by
    have : ∑ l ∈ range 6, S l * ∑ h ∈ range 7, bw u v h * (qr (l+1) h p.a p.b : ℝ) = ∑ h ∈ range 7, bw u v h * ∑ l ∈ range 6, S l * (qr (l+1) h p.a p.b : ℝ) := by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun h _ => sum_congr rfl fun l _ => by ring
    rw [this, hP, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun h _ => by ring
  have s3 : ∑ l ∈ range 6, S l * ∑ h ∈ range 7, bw u v h * (qr (l+1) h p.a p.b : ℝ) ≤ ∑ l ∈ range 6, (-(2^25 * (S l * Zonal.P (l+1) t)) + 1/2 * |S l|) := by
    refine sum_le_sum fun l hl => ?_
    have k := qe l (mem_range.mp hl)
    set Q := ∑ h ∈ range 7, bw u v h * (qr (l+1) h p.a p.b : ℝ)
    have : S l * (Q + 2^25 * Zonal.P (l+1) t) ≤ |S l| * (1/2) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left k (abs_nonneg _))
    linarith
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum] at s3
  have s4 := mul_le_mul_of_nonneg_left fe hE
  rw [s2] at s1
  linarith
end
end P24.Ind
