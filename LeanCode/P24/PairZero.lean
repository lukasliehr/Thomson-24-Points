import P24.PairPlane
import P24.PairCone
import P24.PairHalf
import P24.HullTangentFrame

/-! A24: a pair without common neighbours has product at most .251. The face whose cone contains the sum of the two points is
seen from its normal `n`: the angles between the two points and the three corners would add up to more than `2π`. -/

namespace P24.Pair
open Finset CaseGeometry TangentCircle Hull24 Plan
open scoped RealInnerProductSpace
noncomputable section

section
variable {s h r r' C X : ℝ} (h0 : 0.84 < h) (h1 : h < 1) (s0 : 0.8519 ≤ s) (s1 : s ≤ 1)
  (r0 : 0 < r) (rq : r ^ 2 = 1 - h ^ 2) (r0' : 0 < r') (rq' : r' ^ 2 = 1 - (s * h) ^ 2)
  (e : X = s * h * h + r' * r * C)
include h0 h1 s0 s1 r0 rq r0' rq' e

theorem capA (hX : X ≤ 0.811) : C ≤ Real.cos (La s) := by
  refine le_trans ?_ (La_cos s0 s1)
  by_contra! bad
  have L0 : 0 < 1.69 - 1.322 * s := by linarith
  have R : 0 < r' * r := mul_pos r0' r0
  have k := mul_lt_mul_of_pos_left bad R
  have H0 : 0.7056 ≤ h ^ 2 := by nlinarith
  have pos := mul_pos R L0
  have u : s * h ^ 2 ≤ 0.811 := by nlinarith
  have p := polyA s0 s1 H0 u
  have q : (r' * r * (1.69 - 1.322 * s)) ^ 2 = (1.69 - 1.322 * s) ^ 2 * ((1 - s ^ 2 * h ^ 2) * (1 - h ^ 2)) := by
    rw [mul_pow, mul_pow, rq, rq']; ring
  rw [← q] at p
  have := abs_le_of_sq_le_sq' p pos.le |>.2
  nlinarith

theorem capB (hX : X ≤ 0.54) : C ≤ Real.cos (Real.pi / 2 + Lb s) := by
  refine le_trans ?_ (Lb_cos s0)
  by_contra! bad
  have L0 : 0 < Lb s := by unfold Lb; linarith
  have R : 0 < r' * r := mul_pos r0' r0
  have k := mul_lt_mul_of_pos_left bad R
  have H0 : 0.7056 ≤ h ^ 2 := by nlinarith
  have H1 : h ^ 2 ≤ 1 := by nlinarith
  have p := polyB s0 s1 H0 H1
  have q : (r' * r * Lb s) ^ 2 = Lb s ^ 2 * ((1 - s ^ 2 * h ^ 2) * (1 - h ^ 2)) := by
    rw [mul_pow, mul_pow, rq, rq']; ring
  rw [← q] at p
  have := abs_le_of_sq_le_sq p (by nlinarith) |> le_trans (le_abs_self _)
  nlinarith
end

theorem c0_cos : (0.3581:ℝ) ≤ Real.cos 1.2045 := cos_low 2 (by norm_num) (by norm_num [Plan.Cs, Plan.pw, Nat.factorial])

/-- Cosine of the angle between two directions at `n`. -/
theorem frame_cos {n a b : V} (F : TangentFrame n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ⟪a, b⟫ = ⟪n, a⟫ * ⟪n, b⟫ + ‖F.project a‖ * ‖F.project b‖ * Real.cos ((F.project a).arg - (F.project b).arg) := by
  have x := F.dot a b
  rw [Real.cos_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at x
  have h (z : ℂ) : ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im := ⟨Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩
  have ha := h (F.project a)
  have hb := h (F.project b)
  rw [← ha.1, ← ha.2, ← hb.1, ← hb.2] at x
  linear_combination -x

theorem gap_rng (a b : ℂ) : 0 ≤ gap a.arg b.arg ∧ gap a.arg b.arg ≤ 2 * Real.pi := by
  have ha := Complex.arg_mem_Ioc a
  have hb := Complex.arg_mem_Ioc b
  unfold gap; split_ifs <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem gap_diff (a b c : ℝ) : Real.cos (gap a b - gap a c) = Real.cos (b - c) := by
  unfold gap
  split_ifs
  · congr 1; ring
  · rw [show b - a - (c - a + 2 * Real.pi) = b - c - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  · rw [show b - a + 2 * Real.pi - (c - a) = b - c + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · congr 1; ring

theorem diff_ge {x y A : ℝ} (hx : 0 ≤ x ∧ x ≤ 2 * Real.pi) (hy : 0 ≤ y ∧ y ≤ 2 * Real.pi) (a0 : 0 ≤ A) (a1 : A ≤ Real.pi)
    (c : Real.cos (x - y) ≤ Real.cos A) : A ≤ |x - y| := by
  rw [← Real.cos_abs] at c
  exact (ge_of_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) a0 a1 c).1

theorem lt_one {n a b : V} {h : ℝ} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (na : ⟪n, a⟫ = h) (nb : ⟪n, b⟫ = h)
    (ab : ⟪a, b⟫ ≤ 0.811) : h < 1 := by
  by_contra! x
  have k := norm_sub_sq_real n a
  have l := norm_sub_sq_real n b
  rw [hn, ha, na] at k
  rw [hn, hb, nb] at l
  have k0 : n - a = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have l0 : n - b = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))
  rw [← sub_eq_zero.mp k0, ← sub_eq_zero.mp l0, real_inner_self_eq_norm_sq, hn] at ab
  norm_num at ab

/-- The two points are seen under an angle of at least `2π / 3`. -/
theorem wide {s t h r r' C X : ℝ} (h0 : 0.84 < h) (s0 : 0.8519 ≤ s) (t0 : 0.8519 ≤ t) (s1 : s ≤ 1) (t1 : t ≤ 1) (st0 : 1.8519 < s + t)
    (r0 : 0 < r) (rq : r ^ 2 = 1 - (s * h) ^ 2) (r0' : 0 < r') (rq' : r' ^ 2 = 1 - (t * h) ^ 2)
    (e : X = s * h * (t * h) + r * r' * C) (top : X ≤ 0.351) : C ≤ -(1 / 2) := by
  by_contra! bad
  have R := mul_pos r0 r0'
  have k := mul_lt_mul_of_pos_left bad R
  have m : r * r' ≤ 1 - s * h * (t * h) := by
    have := sq_nonneg (r - r')
    nlinarith [sq_nonneg (s * h - t * h)]
  have st2 : 0.8519 ≤ s * t := by nlinarith
  have H0 : 0.7056 ≤ h * h := by nlinarith
  have : 0.601 ≤ s * h * (t * h) := by
    have := mul_le_mul st2 H0 (by norm_num) (by linarith)
    linarith
  linarith

theorem La_rng {s : ℝ} (s0 : 0.8519 ≤ s) (s1 : s ≤ 1) : 0 < La s ∧ La s ≤ Real.pi := by
  have pi1 := Real.pi_gt_d4
  unfold La; constructor <;> linarith
theorem Lb_rng {s : ℝ} (s0 : 0.8519 ≤ s) (s1 : s ≤ 1) : 0 < Real.pi / 2 + Lb s ∧ Real.pi / 2 + Lb s ≤ Real.pi := by
  have pi1 := Real.pi_gt_d4
  unfold Lb; constructor <;> linarith

/-- the angle from `P` to `x` seen from `n` -/
def dir {n : V} (F : TangentFrame n) (P x : V) : ℝ := gap (F.project P).arg (F.project x).arg
theorem dir_rng {n : V} (F : TangentFrame n) (P x : V) : 0 ≤ dir F P x ∧ dir F P x ≤ 2 * Real.pi := gap_rng _ _

theorem len {n x : V} (F : TangentFrame n) (hx : ‖x‖ = 1) {k : ℝ} (e : ⟪n, x⟫ = k) (k0 : 0 < k) (k1 : k < 1) :
    0 < ‖F.project x‖ ∧ ‖F.project x‖ ^ 2 = 1 - k ^ 2 := by
  have := F.norm_sq x
  rw [hx, e, one_pow] at this
  refine ⟨?_, this⟩
  by_contra! z
  rw [le_antisymm z (norm_nonneg _)] at this
  nlinarith

theorem corner_of {n P Q x : V} {s t h : ℝ} (F : TangentFrame n) (h0 : 0.84 < h) (h1 : h < 1) (s0 : 0.8519 ≤ s) (s1 : s ≤ 1)
    (t0 : 0.8519 ≤ t) (t1 : t ≤ 1) (P0 : 0 < ‖F.project P‖ ∧ ‖F.project P‖ ^ 2 = 1 - (s * h) ^ 2)
    (Q0 : 0 < ‖F.project Q‖ ∧ ‖F.project Q‖ ^ 2 = 1 - (t * h) ^ 2) (x0 : 0 < ‖F.project x‖ ∧ ‖F.project x‖ ^ 2 = 1 - h ^ 2)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hx : ‖x‖ = 1) (es : ⟪n, P⟫ = s * h) (et : ⟪n, Q⟫ = t * h) (nx : ⟪n, x⟫ = h)
    (k : ⟪P, x⟫ ≤ 0.811 ∧ ⟪Q, x⟫ ≤ 0.811 ∧ (⟪P, x⟫ ≤ 0.54 ∨ ⟪Q, x⟫ ≤ 0.54)) :
    Corner (dir F P Q) (La s) (La t) (Real.pi / 2 + Lb s) (Real.pi / 2 + Lb t) (dir F P x) := by
  have eP := frame_cos F hP hx
  have eQ := frame_cos F hQ hx
  rw [es, nx, ← gap_cos] at eP
  rw [et, nx, ← gap_diff (F.project P).arg, ← Real.cos_neg, neg_sub] at eQ
  have a := La_rng s0 s1
  have a' := La_rng t0 t1
  have b := Lb_rng s0 s1
  have b' := Lb_rng t0 t1
  have r := dir_rng F P x
  have r' := dir_rng F P Q
  refine ⟨ge_of_cos r.1 r.2 a.1.le a.2 (capA h0 h1 s0 s1 x0.1 x0.2 P0.1 P0.2 eP k.1),
    diff_ge r r' a'.1.le a'.2 (capA h0 h1 t0 t1 x0.1 x0.2 Q0.1 Q0.2 eQ k.2.1), ?_⟩
  rcases k.2.2 with k | k
  · exact Or.inl (ge_of_cos r.1 r.2 b.1.le b.2 (capB h0 h1 s0 s1 x0.1 x0.2 P0.1 P0.2 eP k))
  · exact Or.inr (diff_ge r r' b'.1.le b'.2 (capB h0 h1 t0 t1 x0.1 x0.2 Q0.1 Q0.2 eQ k))

theorem two_of {n P x y : V} {h : ℝ} (F : TangentFrame n) (h0 : 0.84 < h) (h1 : h < 1)
    (x0 : 0 < ‖F.project x‖ ∧ ‖F.project x‖ ^ 2 = 1 - h ^ 2) (y0 : 0 < ‖F.project y‖ ∧ ‖F.project y‖ ^ 2 = 1 - h ^ 2)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (nx : ⟪n, x⟫ = h) (ny : ⟪n, y⟫ = h) (k : ⟪x, y⟫ ≤ 0.811) :
    1.2045 ≤ |dir F P x - dir F P y| := by
  have pi1 := Real.pi_gt_d4
  have e := frame_cos F hx hy
  rw [nx, ny, ← gap_diff (F.project P).arg] at e
  refine diff_ge (dir_rng F P x) (dir_rng F P y) (by norm_num) (by linarith) (le_trans ?_ c0_cos)
  have eq : ‖F.project x‖ * ‖F.project y‖ = 1 - h ^ 2 := by
    have : ‖F.project x‖ = ‖F.project y‖ := by
      rw [← abs_of_pos x0.1, ← abs_of_pos y0.1]; exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (x0.2.trans y0.2.symm)
    rw [this, ← sq, y0.2]
  rw [eq] at e
  change _ = _ + _ * Real.cos (dir F P x - dir F P y) at e
  generalize Real.cos (dir F P x - dir F P y) = C at *
  by_contra! bad
  have pos : 0 < 1 - h ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left bad pos]

/-- The contradiction from the directions. -/
theorem no_dir {n P Q a b c : V} {s t h : ℝ} (hn : ‖n‖ = 1) (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (h0 : 0.84 < h) (h1 : h < 1) (s0 : 0.8519 ≤ s) (s1 : s ≤ 1) (t0 : 0.8519 ≤ t) (t1 : t ≤ 1) (st0 : 1.8519 < s + t)
    (es : ⟪n, P⟫ = s * h) (et : ⟪n, Q⟫ = t * h) (na : ⟪n, a⟫ = h) (nb : ⟪n, b⟫ = h) (nc : ⟪n, c⟫ = h)
    (top : ⟪P, Q⟫ ≤ 0.351) (ab : ⟪a, b⟫ ≤ 0.811) (ac : ⟪a, c⟫ ≤ 0.811) (bc : ⟪b, c⟫ ≤ 0.811)
    (ka : ⟪P, a⟫ ≤ 0.811 ∧ ⟪Q, a⟫ ≤ 0.811 ∧ (⟪P, a⟫ ≤ 0.54 ∨ ⟪Q, a⟫ ≤ 0.54))
    (kb : ⟪P, b⟫ ≤ 0.811 ∧ ⟪Q, b⟫ ≤ 0.811 ∧ (⟪P, b⟫ ≤ 0.54 ∨ ⟪Q, b⟫ ≤ 0.54))
    (kc : ⟪P, c⟫ ≤ 0.811 ∧ ⟪Q, c⟫ ≤ 0.811 ∧ (⟪P, c⟫ ≤ 0.54 ∨ ⟪Q, c⟫ ≤ 0.54)) : False := by
  obtain ⟨F⟩ := tangent_frame n hn
  have hp : 0 < h := by linarith
  have P0 := len F hP es (by positivity) (by nlinarith)
  have Q0 := len F hQ et (by positivity) (by nlinarith)
  have a0 := len F ha na hp h1
  have b0 := len F hb nb hp h1
  have c0 := len F hc nc hp h1
  have pi1 := Real.pi_gt_d4
  have pi2 := Real.pi_lt_d4
  have w : 2 * Real.pi / 3 ≤ dir F P Q ∧ dir F P Q ≤ 2 * Real.pi - 2 * Real.pi / 3 := by
    refine ge_of_cos (dir_rng F P Q).1 (dir_rng F P Q).2 (by positivity) (by linarith) ?_
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have e := frame_cos F hP hQ
    rw [es, et, ← gap_cos] at e
    exact wide h0 s0 t0 s1 t1 st0 P0.1 P0.2 Q0.1 Q0.2 e top
  have ca := corner_of F h0 h1 s0 s1 t0 t1 P0 Q0 a0 hP hQ ha es et na ka
  have cb := corner_of F h0 h1 s0 s1 t0 t1 P0 Q0 b0 hP hQ hb es et nb kb
  have cc := corner_of F h0 h1 s0 s1 t0 t1 P0 Q0 c0 hP hQ hc es et nc kc
  have dab := two_of (P := P) F h0 h1 a0 b0 ha hb na nb ab
  have dac := two_of (P := P) F h0 h1 a0 c0 ha hc na nc ac
  have dbc := two_of (P := P) F h0 h1 b0 c0 hb hc nb nc bc
  generalize dir F P Q = q at *
  generalize dir F P a = x at *
  generalize dir F P b = y at *
  generalize dir F P c = z at *
  refine planar w.1 w.2 (by norm_num : (0:ℝ) ≤ 1.2045) (La_rng t0 t1).1 (Lb_rng t0 t1).1 ca cb cc dab dac dbc
    (m := 1.129 + Real.pi / 2 + 1.495 * 0.1481) ?_ ?_ ?_ ?_
  · unfold La Lb; linarith
  · unfold La Lb; linarith
  · unfold La; linarith
  · unfold La; linarith

/-- The contradiction for a face with three corners different from `P`, `Q`. -/
theorem no_face {n P Q a b c : V} {h α β γ : ℝ} (hn : ‖n‖ = 1) (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (h0 : 0.84 < h) (na : ⟪n, a⟫ = h) (nb : ⟪n, b⟫ = h) (nc : ⟪n, c⟫ = h) (nP : ⟪n, P⟫ ≤ h) (nQ : ⟪n, Q⟫ ≤ h)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (e : P + Q = α • a + β • b + γ • c)
    (ab : ⟪a, b⟫ ≤ 0.811) (ac : ⟪a, c⟫ ≤ 0.811) (bc : ⟪b, c⟫ ≤ 0.811)
    (ka : ⟪P, a⟫ ≤ 0.811 ∧ ⟪Q, a⟫ ≤ 0.811 ∧ (⟪P, a⟫ ≤ 0.54 ∨ ⟪Q, a⟫ ≤ 0.54))
    (kb : ⟪P, b⟫ ≤ 0.811 ∧ ⟪Q, b⟫ ≤ 0.811 ∧ (⟪P, b⟫ ≤ 0.54 ∨ ⟪Q, b⟫ ≤ 0.54))
    (kc : ⟪P, c⟫ ≤ 0.811 ∧ ⟪Q, c⟫ ≤ 0.811 ∧ (⟪P, c⟫ ≤ 0.54 ∨ ⟪Q, c⟫ ≤ 0.54)) : ⟪P, Q⟫ ≤ 0.251 := by
  by_contra! t0
  have h1 : h < 1 := lt_one hn ha hb na nb ab
  have hp : 0 < h := by linarith
  -- the two heights
  have eh : ⟪n, P⟫ + ⟪n, Q⟫ = h * (α + β + γ) := by
    have := congrArg (fun v => ⟪n, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, na, nb, nc] at this
    linarith
  have et : 2 + 2 * ⟪P, Q⟫ = α * (⟪P, a⟫ + ⟪Q, a⟫) + β * (⟪P, b⟫ + ⟪Q, b⟫) + γ * (⟪P, c⟫ + ⟪Q, c⟫) := by
    have := congrArg (fun v => ⟪P + Q, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_add_left, self_one hP, self_one hQ, real_inner_comm P Q] at this
    linarith
  have sum {x : V} (k : ⟪P, x⟫ ≤ 0.811 ∧ ⟪Q, x⟫ ≤ 0.811 ∧ (⟪P, x⟫ ≤ 0.54 ∨ ⟪Q, x⟫ ≤ 0.54)) : ⟪P, x⟫ + ⟪Q, x⟫ ≤ 1.351 := by
    obtain ⟨k1, k2, k3 | k3⟩ := k <;> linarith
  have et' : 2 + 2 * ⟪P, Q⟫ ≤ 1.351 * (α + β + γ) := by
    rw [et]
    linarith [mul_le_mul_of_nonneg_left (sum ka) α0, mul_le_mul_of_nonneg_left (sum kb) β0, mul_le_mul_of_nonneg_left (sum kc) γ0]
  obtain ⟨s, hs⟩ : ∃ s, s = ⟪n, P⟫ / h := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪n, Q⟫ / h := ⟨_, rfl⟩
  have es : ⟪n, P⟫ = s * h := by rw [hs]; field_simp
  have et2 : ⟪n, Q⟫ = t * h := by rw [ht]; field_simp
  have s1 : s ≤ 1 := by rw [hs, div_le_one hp]; exact nP
  have t1 : t ≤ 1 := by rw [ht, div_le_one hp]; exact nQ
  have st : s + t = α + β + γ := by
    have : h * (s + t) = h * (α + β + γ) := by rw [← eh, es, et2]; ring
    exact mul_left_cancel₀ hp.ne' this
  have st0 : 1.8519 < s + t := by rw [st]; linarith
  have s0 : 0.8519 ≤ s := by linarith
  have t00 : 0.8519 ≤ t := by linarith
  have top : ⟪P, Q⟫ ≤ 0.351 := by rw [← st] at et'; linarith
  exact no_dir hn hP hQ ha hb hc h0 h1 s0 s1 t00 t1 st0 es et2 na nb nc top ab ac bc ka kb kc

/-- The case that `P` is a corner. -/
theorem no_corner {n P Q b c : V} {h α β γ : ℝ} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (h0 : 0 < h) (nP : ⟪n, P⟫ = h) (nb : ⟪n, b⟫ = h)
    (nc : ⟪n, c⟫ = h) (nQ : ⟪n, Q⟫ ≤ h) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (e : P + Q = α • P + β • b + γ • c)
    (kb : ⟪Q, b⟫ ≤ 0.54) (kc : ⟪Q, c⟫ ≤ 0.54) (t1 : ⟪P, Q⟫ ≤ 0.54) : ⟪P, Q⟫ ≤ 0.251 := by
  by_contra! t0
  have eh : h + ⟪n, Q⟫ = h * (α + β + γ) := by
    have := congrArg (fun v => ⟪n, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, nP, nb, nc] at this
    linarith
  have s2 : α + β + γ ≤ 2 := by
    by_contra! x
    nlinarith [mul_lt_mul_of_pos_left x h0]
  have et : ⟪P, Q⟫ + 1 = α * ⟪P, Q⟫ + β * ⟪Q, b⟫ + γ * ⟪Q, c⟫ := by
    have := congrArg (fun v => ⟪Q, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, self_one hQ, real_inner_comm P Q] at this
    linarith
  have k1 := mul_le_mul_of_nonneg_left kb β0
  have k2 := mul_le_mul_of_nonneg_left kc γ0
  nlinarith

theorem zero_high {Y : Config} {A : Faceted Y} (K : Known A) {i j : Label} (ij : i ≠ j) (no : A.tab i j = false)
    (h : (com A.tab i j).card = 0) : prod Y i j ≤ 0.251 := by
  by_contra! t0
  have hh : (0:ℝ) ≤ 0.84 := by norm_num
  have none (x : Label) (hi : A.tab i x = true) (hj : A.tab j x = true) : False := by
    have : x ∈ com A.tab i j := mem_com.mpr ⟨hi, hj⟩
    rw [card_eq_zero.mp h] at this; simp at this
  have weak {x y : Label} (xy : x ≠ y) (n : A.tab x y ≠ true) : prod Y x y ≤ 0.54 := by
    by_contra! z; exact n (K.strong _ _ xy z.le)
  have t1 : prod Y i j ≤ 0.54 := weak ij (by simp [no])
  have nz : Y i + Y j ≠ 0 := by
    intro z
    have := congrArg (fun v => ⟪Y i, v⟫) z
    simp only [inner_add_right, self_one (K.hy.2 i), inner_zero_right] at this
    unfold prod at t0; linarith
  obtain ⟨a, b, c, ab, ac, bc, T, α, β, γ, α0, β0, γ0, e⟩ := cone_tile A K.hy hh K.cap nz
  obtain ⟨n, s, hn, hs, on, up⟩ := A.tile_plane K.cap T
  obtain ⟨-, -, -, eab, ebc, eca⟩ := A.tile_triangle ab ac bc T
  have eab : A.tab a b = true := eab
  have ebc : A.tab b c = true := ebc
  have eca : A.tab c a = true := eca
  have na := on a (by simp)
  have nb := on b (by simp)
  have nc := on c (by simp)
  have s0 : 0 < s := by linarith
  -- a corner equal to one of the points
  have cor {p q x y : Label} {α β γ : ℝ} (pq : p ≠ q) (npq : A.tab p q ≠ true) (nn : ∀ x, A.tab p x = true → A.tab q x = true → False)
      (px : A.tab p x = true) (py : A.tab p y = true) (np : ⟪n, Y p⟫ = s) (nx : ⟪n, Y x⟫ = s) (ny : ⟪n, Y y⟫ = s)
      (α0 : 0 ≤ α) (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (e : Y p + Y q = α • Y p + β • Y x + γ • Y y) : prod Y p q ≤ 0.251 := by
    have far {x : Label} (px : A.tab p x = true) : ⟪Y q, Y x⟫ ≤ 0.54 :=
      weak (fun z => npq (z ▸ px)) (nn x px)
    exact no_corner (K.hy.2 p) (K.hy.2 q) s0 np nx ny (up q) α0 β0 γ0 e (far px) (far py) (weak pq npq)
  have nij : A.tab i j ≠ true := by simp [no]
  have nji : A.tab j i ≠ true := fun z => nij (K.sym z)
  have none' (x : Label) (hj : A.tab j x = true) (hi : A.tab i x = true) : False := none x hi hj
  have cor2 {x y z : Label} {α β γ : ℝ} (xy : A.tab x y = true) (xz : A.tab x z = true) (nx : ⟪n, Y x⟫ = s) (ny : ⟪n, Y y⟫ = s)
      (nw : ⟪n, Y z⟫ = s) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (e : Y i + Y j = α • Y x + β • Y y + γ • Y z) : x ≠ i ∧ x ≠ j := by
    constructor
    · rintro rfl
      exact not_le.mpr t0 (cor ij nij none xy xz nx ny nw α0 β0 γ0 e)
    · rintro rfl
      have := cor ij.symm nji none' xy xz nx ny nw α0 β0 γ0 ((add_comm _ _).trans e)
      rw [Plan.prod_comm] at this
      exact not_le.mpr t0 this
  have fa := cor2 eab (K.sym eca) na nb nc α0 β0 γ0 e
  have fb := cor2 (K.sym eab) ebc nb na nc β0 α0 γ0 (e.trans (by abel))
  have fc := cor2 eca (K.sym ebc) nc na nb γ0 α0 β0 (e.trans (by abel))
  have pr {x : Label} (f : x ≠ i ∧ x ≠ j) : ⟪Y i, Y x⟫ ≤ 0.811 ∧ ⟪Y j, Y x⟫ ≤ 0.811 ∧ (⟪Y i, Y x⟫ ≤ 0.54 ∨ ⟪Y j, Y x⟫ ≤ 0.54) := by
    refine ⟨(K.sep _ _ f.1.symm).le, (K.sep _ _ f.2.symm).le, ?_⟩
    by_cases q : A.tab i x = true
    · exact Or.inr (weak f.2.symm fun q' => none x q q')
    · exact Or.inl (weak f.1.symm q)
  have := no_face hn (K.hy.2 i) (K.hy.2 j) (K.hy.2 a) (K.hy.2 b) (K.hy.2 c) hs na nb nc (up i) (up j) α0 β0 γ0 e
    (K.sep _ _ ab).le (K.sep _ _ ac).le (K.sep _ _ bc).le (pr fa) (pr fb) (pr fc)
  exact not_le.mpr t0 this

end
end P24.Pair
