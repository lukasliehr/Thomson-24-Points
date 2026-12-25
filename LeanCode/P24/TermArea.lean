import P24.AreaTri
import P24.PlanTrig
import P24.TermAreaCheck

/-! # Polynomial lower bounds for the area of a triangle

`tri_le`, `rowB_le`, `rowC_le`: the polynomials of `TermAreaDat` are at most the area `Om`, respectively its half.  With
`k = 1 - cos (Om u v w) = D / C` the square of the area is at least `2 k + k ^ 2 / 3 + 4 k ^ 3 / 45 + k ^ 4 / 37`, hence at least
a quadratic polynomial of `k`; after multiplication by `C ^ 2` this leaves one polynomial inequality for each of the three. -/

namespace P24.Area
open P24.Plan
noncomputable section

theorem rem_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1.11) :
    2 * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720) + (s / 2 - s ^ 2 / 24 + s ^ 3 / 720) ^ 2 / 3 +
      4 / 45 * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720) ^ 3 + (s / 2 - s ^ 2 / 24 + s ^ 3 / 720) ^ 4 / 37 ≤ s := by
  have a1 : 0 ≤ 1331 / 4795200 - 1303 / 19180800 * s := by linarith
  have a2 : 0 ≤ 277 / 35964000 - 7309 / 13810176000 * s := by linarith
  have a3 : 0 ≤ 7351 / 310728960000 - 19 / 27620352000 * s := by linarith
  have a4 : 0 ≤ 1 / 82861056000 - 1 / 9943326720000 * s := by linarith
  have p : 0 ≤ s ^ 4 * (1 / 21312 + s * (1331 / 4795200 - 1303 / 19180800 * s) + s ^ 3 * (277 / 35964000 - 7309 / 13810176000 * s) +
      s ^ 5 * (7351 / 310728960000 - 19 / 27620352000 * s) + s ^ 7 * (1 / 82861056000 - 1 / 9943326720000 * s)) := by positivity
  linarith

theorem cos_low6 {x : ℝ} (h : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have t := (taylor 3).1 x h
  norm_num [Cs, pw, Nat.factorial] at t
  linarith

theorem sq_low {x k : ℝ} (h0 : 0 ≤ x) (hp : x ≤ Real.pi) (hk : Real.cos x = 1 - k) (ka : 3 / 250 ≤ k) (kb : k ≤ 1 / 2) :
    (qA : ℝ) + qb * k + qc * k ^ 2 ≤ qM * x ^ 2 := by
  have x1 : x ≤ Real.pi / 3 := by
    by_contra! g
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hp g
    rw [Real.cos_pi_div_three] at this; linarith
  have x2 : x ≤ 1.05 := by linarith [Real.pi_lt_d2]
  have s1 : x ^ 2 ≤ 1.11 := by nlinarith
  have r := rem_nonneg (sq_nonneg x) s1
  have c := cos_low6 h0
  have k1 : k ≤ x ^ 2 / 2 - (x ^ 2) ^ 2 / 24 + (x ^ 2) ^ 3 / 720 := by
    rw [hk] at c; rw [← pow_mul, ← pow_mul]; norm_num; linarith
  have k0 : 0 ≤ k := by linarith
  have m : 2 * k + k ^ 2 / 3 + 4 / 45 * k ^ 3 + k ^ 4 / 37 ≤ x ^ 2 := by
    refine le_trans ?_ r
    gcongr
  have q1 : 0 ≤ (k - 21 / 500) ^ 2 * (k - 3 / 250) := mul_nonneg (sq_nonneg _) (by linarith)
  have q2 : 0 ≤ (k - 21 / 500) ^ 2 * (k ^ 2 + 2 * (21 / 500) * k + 3 * (21 / 500) ^ 2) := by positivity
  have q3 : 0 ≤ k ^ 2 := by positivity
  have e : (qA : ℝ) + qb * k + qc * k ^ 2 ≤ qM * (2 * k + k ^ 2 / 3 + 4 / 45 * k ^ 3 + k ^ 4 / 37) := by
    unfold qA qb qc qM; push_cast; nlinarith
  refine e.trans ?_
  have : (0:ℝ) ≤ qM := by unfold qM; norm_num
  gcongr

theorem cos_Om {u v w : ℝ} (D : 0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) (q : 0 < 1 + u + v + w) (C : 0 < (1 + u) * (1 + v) * (1 + w)) :
    Real.cos (Om u v w) = 1 - (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) / ((1 + u) * (1 + v) * (1 + w)) := by
  unfold Om
  rw [Real.cos_two_mul, Real.cos_sq_arctan, div_pow, Real.sq_sqrt D]
  have h : (1 + u + v + w) ^ 2 + (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) = 2 * ((1 + u) * (1 + v) * (1 + w)) := by ring
  have e : 1 + (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) / (1 + u + v + w) ^ 2 = 2 * ((1 + u) * (1 + v) * (1 + w)) / (1 + u + v + w) ^ 2 := by
    rw [← h]; field_simp
  rw [e, one_div, inv_div]
  have h' : (1 + u + v + w) ^ 2 = 2 * ((1 + u) * (1 + v) * (1 + w)) - (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) := by linarith
  rw [h']
  have C' := C.ne'
  generalize (1 + u) * (1 + v) * (1 + w) = c at *
  generalize 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 = d at *
  field_simp; ring

theorem le_Om {u v w p : ℝ} (q : 0 < 1 + u + v + w) (C : 0 < (1 + u) * (1 + v) * (1 + w))
    (lo : 0 < 500 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) - 6 * ((1 + u) * (1 + v) * (1 + w)))
    (hi : 0 < (1 + u) * (1 + v) * (1 + w) - 2 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2))
    (h : 0 < ((1 + u) * (1 + v) * (1 + w)) * (qA * ((1 + u) * (1 + v) * (1 + w)) + qb * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2)) +
      qc * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) ^ 2 - qM * ((1 + u) * (1 + v) * (1 + w) * p) ^ 2) : p ≤ Om u v w := by
  have co := cos_Om (by linarith) q C
  have x0 : 0 ≤ Om u v w := by
    unfold Om; have := Real.arctan_nonneg.mpr (show 0 ≤ Real.sqrt (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) / (1 + u + v + w) by positivity)
    linarith
  have x1 : Om u v w ≤ Real.pi := by
    unfold Om; linarith [Real.arctan_lt_pi_div_two (Real.sqrt (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) / (1 + u + v + w))]
  generalize Om u v w = x at *
  generalize (1 + u) * (1 + v) * (1 + w) = c at *
  generalize 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 = d at *
  have s := sq_low x0 x1 co (by rw [le_div_iff₀ C]; linarith) (by rw [div_le_iff₀ C]; linarith)
  have s' : (c * (qA * c + qb * d) + qc * d ^ 2) ≤ qM * (c * x) ^ 2 := by
    have := mul_le_mul_of_nonneg_right s (sq_nonneg c)
    have e : ((qA : ℝ) + qb * (d / c) + qc * (d / c) ^ 2) * c ^ 2 = c * (qA * c + qb * d) + qc * d ^ 2 := by field_simp
    rw [e] at this; linarith
  have M : (0:ℝ) < qM := by unfold qM; norm_num
  have t : (c * p) ^ 2 < (c * x) ^ 2 := lt_of_mul_lt_mul_left (by linarith) M.le
  have t2 := abs_lt_of_sq_lt_sq t (by positivity)
  exact (lt_of_mul_lt_mul_left ((abs_lt.mp t2).2) C.le).le

theorem ev_c (u v w : ℝ) : ev3 cP u v w = (1 + u) * (1 + v) * (1 + w) := by simp [cP, ev3, ev2]; ring
theorem ev_d (u v w : ℝ) : ev3 dP u v w = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 := by simp [dP, ev3, ev2]; ring
theorem ev_k (s : ℤ) (l : List (ℤ × ℕ × ℕ × ℕ)) (u v w : ℝ) : ev3 (kP s l) u v w =
    2 ^ 80 * (((1 + u) * (1 + v) * (1 + w)) * (qA * ((1 + u) * (1 + v) * (1 + w)) + qb * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2)) +
      qc * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) ^ 2) - s * qM * ((1 + u) * (1 + v) * (1 + w) * polR l u v w) ^ 2 := by
  simp only [kP, ev3_add, ev3_smul, ev3_mul, ev3_toP3, ev_c, ev_d]; push_cast; ring

theorem simple {u v w : ℝ} (u0 : 0.57 ≤ u) (u1 : u ≤ 0.811) (v0 : 0.57 ≤ v) (v1 : v ≤ 0.811) (w0 : 0.411 ≤ w) (w1 : w ≤ 0.811) :
    0 < 500 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) - 6 * ((1 + u) * (1 + v) * (1 + w)) ∧
    0 < (1 + u) * (1 + v) * (1 + w) - 2 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) := by
  have h1 := box3 (u := u) (v := v) (w := w) cL aL rfl (by norm_num [PL]; linarith) (by norm_num [PL]; linarith) (by norm_num [PL]; linarith)
    (by norm_num [PL]; linarith) (by norm_num [PL]; linarith) (by norm_num [PL]; linarith)
  have h2 := box3 (u := u) (v := v) (w := w) cU aU rfl (by norm_num [PU]; linarith) (by norm_num [PU]; linarith) (by norm_num [PU]; linarith)
    (by norm_num [PU]; linarith) (by norm_num [PU]; linarith) (by norm_num [PU]; linarith)
  rw [ev3_add, ev3_smul, ev3_smul, ev_c, ev_d] at h1 h2
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem tri_le {u v w : ℝ} (u0 : 0.57 ≤ u) (u1 : u ≤ 0.811) (v0 : 0.57 ≤ v) (v1 : v ≤ 0.811) (w0 : 0.57 ≤ w) (w1 : w ≤ 0.811) :
    polR triL u v w ≤ 2 ^ 40 * Om u v w := by
  have h := box3 (u := u) (v := v) (w := w) cT aT rfl (by norm_num [PT]; linarith) (by norm_num [PT]; linarith) (by norm_num [PT]; linarith)
    (by norm_num [PT]; linarith) (by norm_num [PT]; linarith) (by norm_num [PT]; linarith)
  obtain ⟨s1, s2⟩ := simple u0 u1 v0 v1 (by linarith) w1
  rw [ev_k] at h
  have := le_Om (p := polR triL u v w / 2 ^ 40) (by linarith) (by have : 0 < 1 + u := by linarith
                                                                  have : 0 < 1 + v := by linarith
                                                                  have : 0 < 1 + w := by linarith
                                                                  positivity) s1 s2 (by push_cast at h; nlinarith [h])
  rw [div_le_iff₀ (by positivity)] at this; linarith

theorem row_le {l : List (ℤ × ℕ × ℕ × ℕ)} {u v d : ℝ} (u0 : 0.6 ≤ u) (u1 : u ≤ 0.811) (v0 : 0.6 ≤ v) (v1 : v ≤ 0.811) (d0 : 0.411 ≤ d) (d1 : d ≤ 0.811)
    (h : 0 < ev3 (kP 4 l) u v d) : polR l u v d ≤ 2 ^ 40 * (Om u v d / 2) := by
  obtain ⟨s1, s2⟩ := simple (by linarith) u1 (by linarith) v1 d0 d1
  rw [ev_k] at h
  have := le_Om (p := polR l u v d / 2 ^ 39) (by linarith) (by have : 0 < 1 + u := by linarith
                                                               have : 0 < 1 + v := by linarith
                                                               have : 0 < 1 + d := by linarith
                                                               positivity) s1 s2 (by push_cast at h; nlinarith [h])
  rw [div_le_iff₀ (by positivity)] at this; linarith

theorem rowB_le {u v d : ℝ} (u0 : 0.6 ≤ u) (u1 : u ≤ 0.811) (v0 : 0.6 ≤ v) (v1 : v ≤ 0.811) (d0 : 0.54 ≤ d) (d1 : d ≤ 0.811) :
    polR rowB u v d ≤ 2 ^ 40 * (Om u v d / 2) :=
  row_le u0 u1 v0 v1 (by linarith) d1 (box3 cB aB rfl (by norm_num [PB]; linarith) (by norm_num [PB]; linarith) (by norm_num [PB]; linarith)
    (by norm_num [PB]; linarith) (by norm_num [PB]; linarith) (by norm_num [PB]; linarith))

theorem rowC_le {u v d : ℝ} (u0 : 0.6 ≤ u) (u1 : u ≤ 0.811) (v0 : 0.6 ≤ v) (v1 : v ≤ 0.811) (d0 : 0.4112 ≤ d) (d1 : d ≤ 0.542) :
    polR rowC u v d ≤ 2 ^ 40 * (Om u v d / 2) :=
  row_le u0 u1 v0 v1 (by linarith) (by linarith) (box3 cC aC rfl (by norm_num [PC]; linarith) (by norm_num [PC]; linarith)
    (by norm_num [PC]; linarith) (by norm_num [PC]; linarith) (by norm_num [PC]; linarith) (by norm_num [PC]; linarith))

end
end P24.Area

