import P24.PlanTurn

/-! # The area of a spherical triangle, and angles that add up at a point -/
namespace P24.Area
open Finset CaseGeometry TangentCircle P24.Plan
noncomputable section

/-- the area of the spherical triangle with the products `u, v, w` -/
def Om (u v w : ℝ) : ℝ := 2 * Real.arctan (Real.sqrt (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) / (1 + u + v + w))

theorem ang_cs {u v w : ℝ} (D : 0 < 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) (hv : 0 < 1 - v ^ 2) (hw : 0 < 1 - w ^ 2) :
    Real.sqrt (1 - v ^ 2) * Real.sqrt (1 - w ^ 2) * Real.cos (angle u v w) = u - v * w ∧
    Real.sqrt (1 - v ^ 2) * Real.sqrt (1 - w ^ 2) * Real.sin (angle u v w) = Real.sqrt (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) ∧
    0 < angle u v w ∧ angle u v w < Real.pi := by
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sqrt (1 - v ^ 2) * Real.sqrt (1 - w ^ 2) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact mul_pos (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hw)
  have m2 : m ^ 2 = (1 - v ^ 2) * (1 - w ^ 2) := by rw [hm, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hw.le]
  have e : angle u v w = Real.arccos ((u - v * w) / m) := by unfold angle; rw [Real.sqrt_mul hv.le, hm]
  have lt : (u - v * w) ^ 2 < m ^ 2 := by rw [m2]; nlinarith
  have ab := abs_lt.mp (abs_lt_of_sq_lt_sq lt m0.le)
  have x1 : -1 < (u - v * w) / m := by rw [lt_div_iff₀ m0]; linarith
  have x2 : (u - v * w) / m < 1 := by rw [div_lt_one m0]; exact ab.2
  have c : m * Real.cos (angle u v w) = u - v * w := by
    rw [e, Real.cos_arccos x1.le x2.le, mul_div_cancel₀ _ m0.ne']
  have s : m * Real.sin (angle u v w) = Real.sqrt (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) := by
    have n : 0 ≤ m * Real.sin (angle u v w) := mul_nonneg m0.le (by rw [e]; exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
    rw [← Real.sqrt_sq n]; congr 1
    have o := Real.sin_sq_add_cos_sq (angle u v w)
    linear_combination m ^ 2 * o - (m * Real.cos (angle u v w) + (u - v * w)) * c + m2
  rw [← hm]
  refine ⟨c, s, ?_, ?_⟩
  · rw [e]; exact Real.arccos_pos.mpr x2
  · refine lt_of_le_of_ne (e ▸ Real.arccos_le_pi _) fun h => ?_
    rw [h, Real.sin_pi, mul_zero] at s
    exact absurd s.symm (Real.sqrt_pos.mpr D).ne'

theorem sin_window {x : ℝ} (h1 : -Real.pi < x) (h2 : x < 2 * Real.pi) (s : 0 < Real.sin x) : 0 < x ∧ x < Real.pi := by
  constructor
  · by_contra! h
    exact absurd s (Real.sin_nonpos_of_nonpos_of_neg_pi_le h h1.le).not_gt
  · by_contra! h
    have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h) (by linarith)
    rw [Real.sin_sub_pi] at this; linarith

/-- Girard's formula. -/
theorem girard {u v w : ℝ} (D : 0 < 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) (hu : 0 < 1 - u ^ 2) (hv : 0 < 1 - v ^ 2) (hw : 0 < 1 - w ^ 2)
    (q : 0 < 1 + u + v + w) : Om u v w = angle u v w + angle v u w + angle w u v - Real.pi := by
  have D2 : 0 < 1 + 2 * v * u * w - v ^ 2 - u ^ 2 - w ^ 2 := by linarith
  have D3 : 0 < 1 + 2 * w * u * v - w ^ 2 - u ^ 2 - v ^ 2 := by linarith
  obtain ⟨c1, s1, p1, r1⟩ := ang_cs D hv hw
  obtain ⟨c2, s2, p2, r2⟩ := ang_cs D2 hu hw
  obtain ⟨c3, s3, p3, r3⟩ := ang_cs D3 hu hv
  rw [show 1 + 2 * v * u * w - v ^ 2 - u ^ 2 - w ^ 2 = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 by ring] at s2
  rw [show 1 + 2 * w * u * v - w ^ 2 - u ^ 2 - v ^ 2 = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 by ring] at s3
  unfold Om
  have d0 := Real.sqrt_pos.mpr D
  have d2 := Real.sq_sqrt D.le
  generalize Real.sqrt (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) = d at *
  have a2 := Real.sq_sqrt hu.le; have b2 := Real.sq_sqrt hv.le; have e2 := Real.sq_sqrt hw.le
  generalize Real.sqrt (1 - u ^ 2) = su at *
  generalize Real.sqrt (1 - v ^ 2) = sv at *
  generalize Real.sqrt (1 - w ^ 2) = sw at *
  generalize angle u v w = α at *
  generalize angle v u w = β at *
  generalize angle w u v = γ at *
  have P : (su * sv * sw) ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) * (1 - w ^ 2) := by rw [mul_pow, mul_pow, a2, b2, e2]
  have P0 : 0 < (1 - u ^ 2) * (1 - v ^ 2) * (1 - w ^ 2) := by positivity
  have N : (1 + u + v + w) ^ 2 + d ^ 2 = 2 * (1 + u) * (1 + v) * (1 + w) := by rw [d2]; ring
  have N0 : 0 < (1 + u + v + w) ^ 2 + d ^ 2 := by positivity
  have cs : Real.cos (α + β + γ) * (su * sv * sw) ^ 2 = (u - v * w) * (v - u * w) * (w - u * v) - d ^ 2 * ((u - v * w) + (v - u * w) + (w - u * v)) := by
    have e1 : (u - v * w) * (v - u * w) * (w - u * v) = (sv * sw * Real.cos α) * (su * sw * Real.cos β) * (su * sv * Real.cos γ) := by rw [c1, c2, c3]
    have e2 : d ^ 2 * (u - v * w) = (su * sw * Real.sin β) * (su * sv * Real.sin γ) * (sv * sw * Real.cos α) := by rw [c1, s2, s3]; ring
    have e3 : d ^ 2 * (v - u * w) = (sv * sw * Real.sin α) * (su * sv * Real.sin γ) * (su * sw * Real.cos β) := by rw [c2, s1, s3]; ring
    have e4 : d ^ 2 * (w - u * v) = (sv * sw * Real.sin α) * (su * sw * Real.sin β) * (su * sv * Real.cos γ) := by rw [c3, s1, s2]; ring
    rw [mul_add, mul_add, e1, e2, e3, e4, Real.cos_add, Real.cos_add, Real.sin_add]; ring
  have sn : Real.sin (α + β + γ) * (su * sv * sw) ^ 2 = d * ((u - v * w) * (v - u * w) + (v - u * w) * (w - u * v) + (u - v * w) * (w - u * v)) - d ^ 3 := by
    have e1 : d * ((u - v * w) * (v - u * w)) = (su * sv * Real.sin γ) * ((sv * sw * Real.cos α) * (su * sw * Real.cos β)) := by rw [c1, c2, s3]
    have e2 : d * ((v - u * w) * (w - u * v)) = (sv * sw * Real.sin α) * ((su * sw * Real.cos β) * (su * sv * Real.cos γ)) := by rw [c2, c3, s1]
    have e3 : d * ((u - v * w) * (w - u * v)) = (su * sw * Real.sin β) * ((sv * sw * Real.cos α) * (su * sv * Real.cos γ)) := by rw [c1, c3, s2]
    have e4 : d ^ 3 = (sv * sw * Real.sin α) * (su * sw * Real.sin β) * (su * sv * Real.sin γ) := by rw [s1, s2, s3]; ring
    rw [mul_add, mul_add, e1, e2, e3, e4, Real.sin_add, Real.cos_add, Real.sin_add]; ring
  rw [P] at cs sn
  have cs' : Real.cos (α + β + γ - Real.pi) * ((1 + u + v + w) ^ 2 + d ^ 2) = (1 + u + v + w) ^ 2 - d ^ 2 := by
    rw [Real.cos_sub_pi]
    refine mul_right_cancel₀ P0.ne' ?_
    rw [show -Real.cos (α + β + γ) * ((1 + u + v + w) ^ 2 + d ^ 2) * ((1 - u ^ 2) * (1 - v ^ 2) * (1 - w ^ 2)) =
      -(Real.cos (α + β + γ) * ((1 - u ^ 2) * (1 - v ^ 2) * (1 - w ^ 2))) * ((1 + u + v + w) ^ 2 + d ^ 2) by ring, cs, d2]; ring
  have sn' : Real.sin (α + β + γ - Real.pi) * ((1 + u + v + w) ^ 2 + d ^ 2) = 2 * (1 + u + v + w) * d := by
    rw [Real.sin_sub_pi]
    refine mul_right_cancel₀ P0.ne' ?_
    rw [show -Real.sin (α + β + γ) * ((1 + u + v + w) ^ 2 + d ^ 2) * ((1 - u ^ 2) * (1 - v ^ 2) * (1 - w ^ 2)) =
      -(Real.sin (α + β + γ) * ((1 - u ^ 2) * (1 - v ^ 2) * (1 - w ^ 2))) * ((1 + u + v + w) ^ 2 + d ^ 2) by ring, sn,
      show d ^ 3 = d * d ^ 2 by ring, d2]; ring
  have pos : 0 < Real.sin (α + β + γ - Real.pi) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h N0.le
    rw [sn'] at this
    have := mul_pos (mul_pos two_pos q) d0; linarith
  obtain ⟨w1, w2⟩ := sin_window (by linarith) (by linarith) pos
  have t0 : 0 < d / (1 + u + v + w) := div_pos d0 q
  have g1 : 0 < Real.arctan (d / (1 + u + v + w)) := Real.arctan_pos.mpr t0
  have g2 := Real.arctan_lt_pi_div_two (d / (1 + u + v + w))
  refine Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨w1.le, w2.le⟩ ?_
  refine mul_right_cancel₀ N0.ne' ?_
  rw [cs', Real.cos_two_mul, Real.cos_sq_arctan]
  have : 1 + (d / (1 + u + v + w)) ^ 2 = ((1 + u + v + w) ^ 2 + d ^ 2) / (1 + u + v + w) ^ 2 := by field_simp
  rw [this]; field_simp; ring

theorem angle_comm (u v w : ℝ) : angle u v w = angle u w v := by
  unfold angle; rw [mul_comm v w, mul_comm (1 - v ^ 2)]

/-! ## Angles at a point -/
section
variable {Y : Config} (hy : admissible Y)
include hy

/-- the angle at `i` as a difference of two azimuths -/
theorem at_point {i a b : Label} (ha : 0 < 1 - prod Y i a ^ 2) (hb : 0 < 1 - prod Y i b ^ 2) (s : 0 < sideMap (Y i) (Y a) (Y b)) :
    Real.cos (angle (prod Y a b) (prod Y i a) (prod Y i b)) = Real.cos (az (frame hy i) b - az (frame hy i) a) ∧
    Real.sin (angle (prod Y a b) (prod Y i a) (prod Y i b)) = Real.sin (az (frame hy i) b - az (frame hy i) a) ∧
    0 ≤ angle (prod Y a b) (prod Y i a) (prod Y i b) ∧ angle (prod Y a b) (prod Y i a) (prod Y i b) ≤ Real.pi := by
  have f0 : 0 < fac Y i a b := Real.sqrt_pos.mpr (mul_pos ha hb)
  have c := tu_cos hy i a b
  have t := tu_sin hy i a b
  rw [tu, turn, gap_cos, ← neg_sub, Real.cos_neg] at c
  rw [tu, turn, P24.Plan.gap_sin] at t
  have p : 0 < Real.sin (az (frame hy i) b - az (frame hy i) a) := by
    rw [t] at s; exact (mul_pos_iff_of_pos_left f0).mp s
  have e : angle (prod Y a b) (prod Y i a) (prod Y i b) = Real.arccos (Real.cos (az (frame hy i) b - az (frame hy i) a)) := by
    unfold angle; congr 1
    rw [div_eq_iff (show Real.sqrt ((1 - prod Y i a ^ 2) * (1 - prod Y i b ^ 2)) ≠ 0 from f0.ne')]
    change _ = _ * fac Y i a b
    linarith
  have ce := Real.cos_arccos (Real.neg_one_le_cos (az (frame hy i) b - az (frame hy i) a)) (Real.cos_le_one _)
  refine ⟨e ▸ ce, ?_, e ▸ Real.arccos_nonneg _, e ▸ Real.arccos_le_pi _⟩
  rw [e, Real.sin_arccos, ← Real.sin_sq, Real.sqrt_sq p.le]

theorem add_angle {i a b c : Label} (ha : 0 < 1 - prod Y i a ^ 2) (hb : 0 < 1 - prod Y i b ^ 2) (hc : 0 < 1 - prod Y i c ^ 2)
    (s1 : 0 < sideMap (Y i) (Y a) (Y b)) (s2 : 0 < sideMap (Y i) (Y b) (Y c)) (s3 : 0 < sideMap (Y i) (Y a) (Y c)) :
    angle (prod Y a c) (prod Y i a) (prod Y i c) = angle (prod Y a b) (prod Y i a) (prod Y i b) + angle (prod Y b c) (prod Y i b) (prod Y i c) := by
  obtain ⟨c1, t1, l1, r1⟩ := at_point hy ha hb s1
  obtain ⟨c2, t2, l2, r2⟩ := at_point hy hb hc s2
  obtain ⟨c3, t3, l3, r3⟩ := at_point hy ha hc s3
  have sp : 0 < Real.sin (angle (prod Y a c) (prod Y i a) (prod Y i c)) := by
    have t := tu_sin hy i a c
    rw [tu, turn, P24.Plan.gap_sin, ← t3] at t
    rw [t] at s3; exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (mul_pos ha hc))).mp s3
  have cs : Real.cos (angle (prod Y a b) (prod Y i a) (prod Y i b) + angle (prod Y b c) (prod Y i b) (prod Y i c)) =
      Real.cos (angle (prod Y a c) (prod Y i a) (prod Y i c)) := by
    rw [Real.cos_add, c1, c2, t1, t2, c3, ← Real.cos_add]; congr 1; ring
  have sn : Real.sin (angle (prod Y a b) (prod Y i a) (prod Y i b) + angle (prod Y b c) (prod Y i b) (prod Y i c)) =
      Real.sin (angle (prod Y a c) (prod Y i a) (prod Y i c)) := by
    rw [Real.sin_add, c1, c2, t1, t2, t3, ← Real.sin_add]; congr 1; ring
  have pp := Real.pi_pos
  have up : angle (prod Y a b) (prod Y i a) (prod Y i b) + angle (prod Y b c) (prod Y i b) (prod Y i c) < 2 * Real.pi := by
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    rw [h, Real.sin_two_pi] at sn; linarith
  obtain ⟨w1, w2⟩ := sin_window (by linarith) up (sn ▸ sp)
  exact (Real.injOn_cos ⟨w1.le, w2.le⟩ ⟨l3, r3⟩ cs).symm

/-- the outer corner is positive if the two angles are together less than `π` -/
theorem wide {i a b c : Label} (ha : 0 < 1 - prod Y i a ^ 2) (hb : 0 < 1 - prod Y i b ^ 2) (hc : 0 < 1 - prod Y i c ^ 2)
    (s1 : 0 < sideMap (Y i) (Y a) (Y b)) (s2 : 0 < sideMap (Y i) (Y b) (Y c))
    (lt : angle (prod Y a b) (prod Y i a) (prod Y i b) + angle (prod Y b c) (prod Y i b) (prod Y i c) < Real.pi) :
    0 < sideMap (Y i) (Y a) (Y c) := by
  obtain ⟨c1, t1, l1, r1⟩ := at_point hy ha hb s1
  obtain ⟨c2, t2, l2, r2⟩ := at_point hy hb hc s2
  have p1 : 0 < angle (prod Y a b) (prod Y i a) (prod Y i b) := by
    refine lt_of_le_of_ne l1 fun h => ?_
    rw [← h, Real.sin_zero] at t1
    have t := tu_sin hy i a b
    rw [tu, turn, P24.Plan.gap_sin, ← t1, mul_zero] at t
    exact s1.ne' t
  have t := tu_sin hy i a c
  have sn : Real.sin (az (frame hy i) c - az (frame hy i) a) = Real.sin (angle (prod Y a b) (prod Y i a) (prod Y i b) + angle (prod Y b c) (prod Y i b) (prod Y i c)) := by
    rw [Real.sin_add, c1, c2, t1, t2, ← Real.sin_add]; congr 1; ring
  rw [tu, turn, P24.Plan.gap_sin, sn] at t
  rw [t]
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos ha hc)) (Real.sin_pos_of_pos_of_lt_pi (by linarith) lt)
end
end
end P24.Area
