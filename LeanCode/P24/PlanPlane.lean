import P24.HullLowerDegree
import P24.HullEulerPhysical
import P24.HullPhysicalAngles

/-! Components orthogonal to a point `l` and their directions (adapted from the 27-point project). -/

namespace P24.Plan
open scoped RealInnerProductSpace
noncomputable section

/-- Component orthogonal to `l`. -/
def perp (l v : V) : V := v - ⟪l, v⟫ • l
/-- Direction of `v` seen from `l`. -/
def hat (l v : V) : V := ‖perp l v‖⁻¹ • perp l v

theorem self_one {a : V} (ha : ‖a‖ = 1) : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num

variable {l : V} (hl : ‖l‖ = 1)
include hl

theorem perp_inner (v w : V) : ⟪perp l v, perp l w⟫ = ⟪v, w⟫ - ⟪l, v⟫ * ⟪l, w⟫ := by
  have ll : ⟪l, l⟫ = 1 := self_one hl
  simp only [perp, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ll,
    real_inner_comm l v]
  ring

theorem perp_self : perp l l = 0 := by rw [perp, self_one hl, one_smul, sub_self]

theorem perp_sq {v : V} (hv : ‖v‖ = 1) : ‖perp l v‖ ^ 2 = 1 - ⟪l, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, perp_inner hl, self_one hv]; ring

theorem perp_norm {v : V} (hv : ‖v‖ = 1) : ‖perp l v‖ = Real.sqrt (1 - ⟪l, v⟫ ^ 2) := by
  rw [← perp_sq hl hv, Real.sqrt_sq (norm_nonneg _)]

theorem perp_pos {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) : 0 < ‖perp l v‖ := by
  rw [perp_norm hl hv]; exact Real.sqrt_pos.mpr (by linarith)

theorem hat_norm {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) : ‖hat l v‖ = 1 := by
  have p := perp_pos hl hv h
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']

theorem perp_hat {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) : perp l v = ‖perp l v‖ • hat l v := by
  rw [hat, smul_smul, mul_inv_cancel₀ (perp_pos hl hv h).ne', one_smul]

theorem hat_inner {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) (k : ⟪l, w⟫ ^ 2 < 1) :
    ⟪hat l v, hat l w⟫ * (Real.sqrt (1 - ⟪l, v⟫ ^ 2) * Real.sqrt (1 - ⟪l, w⟫ ^ 2)) =
      ⟪v, w⟫ - ⟪l, v⟫ * ⟪l, w⟫ := by
  rw [← perp_norm hl hv, ← perp_norm hl hw, ← perp_inner hl]
  simp only [hat, real_inner_smul_left, real_inner_smul_right]
  field_simp [(perp_pos hl hv h).ne', (perp_pos hl hw k).ne']

/-- A normal at height `s > .84` is seen from `l` within `π / 3` of each corner of its face. -/
theorem normal_near {n a : V} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1) {s : ℝ} (hs : 0.84 < s) (s1 : s < 1) (nl : ⟪n, l⟫ = s)
    (na : ⟪n, a⟫ = s) (u : ⟪l, a⟫ < 0.811) (u1 : -1 < ⟪l, a⟫) : 1 / 2 < ⟪hat l n, hat l a⟫ := by
  have ln : ⟪l, n⟫ = s := by rw [real_inner_comm]; exact nl
  have p : (⟪l, n⟫ : ℝ) ^ 2 < 1 := by rw [ln]; nlinarith
  have q : (⟪l, a⟫ : ℝ) ^ 2 < 1 := by nlinarith
  have key := hat_inner hl hn ha p q
  rw [na, ln] at key
  rw [ln] at p
  generalize (⟪l, a⟫ : ℝ) = x at *
  have r0 : 0 < Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - x ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have small : 1 / 2 * (Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - x ^ 2)) < s - s * x := by
    refine abs_lt_of_sq_lt_sq' ?_ (by nlinarith) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have s2 : 0.7056 < s ^ 2 := by nlinarith
    have g : (1 - s ^ 2) * (1 + x) < 4 * (s ^ 2 * (1 - x)) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right g (show 0 < 1 - x by linarith)]
  rw [← key] at small
  exact lt_of_mul_lt_mul_right small r0.le

/-- The angle of a face at a corner is less than `2π / 3`. -/
theorem sector_wide {n a b : V} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {s : ℝ} (hs : 0.84 < s) (s1 : s < 1)
    (nl : ⟪n, l⟫ = s) (na : ⟪n, a⟫ = s) (nb : ⟪n, b⟫ = s) (u : ⟪l, a⟫ < 0.811) (u1 : -1 < ⟪l, a⟫)
    (v : ⟪l, b⟫ < 0.811) (v1 : -1 < ⟪l, b⟫) : -(1 / 2) < ⟪hat l a, hat l b⟫ := by
  have x := normal_near hl hn ha hs s1 nl na u u1
  have y := normal_near hl hn hb hs s1 nl nb v v1
  have p : (⟪l, n⟫ : ℝ) ^ 2 < 1 := by rw [real_inner_comm, nl]; nlinarith
  have hh := hat_norm hl hn p
  have aa := hat_norm hl ha (show (⟪l, a⟫ : ℝ) ^ 2 < 1 by nlinarith)
  have bb := hat_norm hl hb (show (⟪l, b⟫ : ℝ) ^ 2 < 1 by nlinarith)
  have c := real_inner_le_norm (hat l n) (hat l a + hat l b)
  rw [inner_add_right, hh, one_mul] at c
  have e := norm_add_sq_real (hat l a) (hat l b)
  rw [aa, bb] at e
  nlinarith [norm_nonneg (hat l a + hat l b)]

omit hl
/-- Three unit vectors with positive dependence do not all have angles below `2π / 3`. -/
theorem no_triple {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y)
    (z0 : 0 < z) (e : x • a + y • b + z • c = 0) (ab : -(1 / 2) < ⟪a, b⟫) (ac : -(1 / 2) < ⟪a, c⟫)
    (bc : -(1 / 2) < ⟪b, c⟫) : False := by
  have h := congrArg (fun v => ⟪v, v⟫) e
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_zero_left,
    self_one ha, self_one hb, self_one hc, real_inner_comm a b, real_inner_comm a c, real_inner_comm b c] at h
  nlinarith [mul_lt_mul_of_pos_left ab (mul_pos x0 y0), mul_lt_mul_of_pos_left ac (mul_pos x0 z0),
    mul_lt_mul_of_pos_left bc (mul_pos y0 z0), sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

end
end P24.Plan
