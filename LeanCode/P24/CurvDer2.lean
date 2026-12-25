import P24.CurvDer

/-! # Second derivatives of the angles, of their sum and of `H(x) n / √Δ`, and their bounds -/
namespace P24.Curv
open Real P24.CaseGeometry

theorem dSz {x y z : ℝ} (h : 0 < Dl x y z) : HasDerivAt (fun t => √(Dl x y t)) ((x*y - z) / √(Dl x y z)) z := by
  have := dSy (x := x) (y := z) (z := y) (by rwa [Dl_c])
  simpa only [Dl_c x _ y] using this
theorem dSx' {x y z : ℝ} (h : 0 < Dl x y z) : HasDerivAt (fun t => √(Dl t y z)) ((y*z - x) / √(Dl x y z)) x := dS h

/-- own second derivative of an angle -/
theorem ddA {x y z : ℝ} (h : 0 < Dl x y z) : HasDerivAt (fun t => -1 / √(Dl t y z)) ((y*z - x) / √(Dl x y z)^3) x :=
  (quo1 (hasDerivAt_const x (-1)) (dS h) (sqrt_pos.mpr h).ne').congr_deriv (by ring)
/-- second derivative of an angle in another variable -/
theorem ddAy {x y z : ℝ} (hy : 0 < 1 - y^2) (h : 0 < Dl x y z) :
    HasDerivAt (fun t => (z - x*t) / ((1 - t^2) * √(Dl x t z)))
      (((x*y - z)*(x*z - y)*(1 - y^2) - (2*y*(x*y - z) + x*(1 - y^2)) * Dl x y z) / ((1 - y^2)^2 * √(Dl x y z)^3)) y := by
  have s0 := (sqrt_pos.mpr h).ne'
  have sq2 : HasDerivAt (fun s : ℝ => s^2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have q := quo (((hasDerivAt_id y).const_mul x).const_sub z) (sq2.const_sub 1) (dSy h) hy.ne' s0
  refine q.congr_deriv ?_
  have e := sq_sqrt h.le
  have y0 := hy.ne'
  simp only [id]
  generalize √(Dl x y z) = S at *
  rw [← e]
  field_simp
  ring

/-- the function `E`: value and two derivatives in the own variable -/
theorem dE {H H' : ℝ → ℝ} {x y z : ℝ} (h : 0 < Dl x y z) (h1 : HasDerivAt H (H' x) x) :
    HasDerivAt (fun t => H t * nn t y z / √(Dl t y z)) ((H' x * nn x y z + H x) / √(Dl x y z) - H x * nn x y z * (y*z - x) / √(Dl x y z)^3) x := by
  have n1 : HasDerivAt (fun t => nn t y z) 1 x := (((hasDerivAt_id x).const_add 1).sub_const y).sub_const z
  exact (quo1 (h1.mul n1) (dS h) (sqrt_pos.mpr h).ne').congr_deriv (by simp only [Pi.mul_apply]; ring)
theorem ddE {H H' : ℝ → ℝ} {H2 x y z : ℝ} (h : 0 < Dl x y z) (h1 : HasDerivAt H (H' x) x) (h2 : HasDerivAt H' H2 x) :
    HasDerivAt (fun x => (H' x * nn x y z + H x) / √(Dl x y z) - H x * nn x y z * (y*z - x) / √(Dl x y z)^3)
      ((H2 * (nn x y z * Dl x y z^2) + H' x * (2 * Dl x y z * (Dl x y z - nn x y z * (y*z - x))) +
        H x * ((nn x y z - 2*(y*z - x)) * Dl x y z + 3 * (nn x y z * (y*z - x)^2))) / √(Dl x y z)^5) x := by
  have s0 := (sqrt_pos.mpr h).ne'
  have n1 : HasDerivAt (fun t => nn t y z) 1 x := (((hasDerivAt_id x).const_add 1).sub_const y).sub_const z
  have a1 : HasDerivAt (fun t => y*z - t) (-1) x := (hasDerivAt_id x).const_sub (y*z)
  have q := (quo1 ((h2.mul n1).add h1) (dS h) s0).sub (quo3 ((h1.mul n1).mul a1) (dS h) s0)
  refine q.congr_deriv ?_
  have e := sq_sqrt h.le
  simp only [Pi.mul_apply, Pi.add_apply]
  generalize √(Dl x y z) = S at *
  rw [← e]
  field_simp
  ring
theorem dEy {c x y z : ℝ} (h : 0 < Dl x y z) :
    HasDerivAt (fun t => c * nn x t z / √(Dl x t z)) (-c / √(Dl x y z) - c * nn x y z * (x*z - y) / √(Dl x y z)^3) y := by
  have n1 : HasDerivAt (fun t => nn x t z) (-1) y := ((hasDerivAt_id y).const_sub (1+x)).sub_const z
  exact (quo1 (n1.const_mul c) (dSy h) (sqrt_pos.mpr h).ne').congr_deriv (by ring)
theorem ddEy {c x y z : ℝ} (h : 0 < Dl x y z) :
    HasDerivAt (fun y => -c / √(Dl x y z) - c * nn x y z * (x*z - y) / √(Dl x y z)^3)
      (c * ((2*(x*z - y) + nn x y z) * Dl x y z + 3 * (nn x y z * (x*z - y)^2)) / √(Dl x y z)^5) y := by
  have s0 := (sqrt_pos.mpr h).ne'
  have n1 : HasDerivAt (fun t => nn x t z) (-1) y := ((hasDerivAt_id y).const_sub (1+x)).sub_const z
  have a1 : HasDerivAt (fun t => x*z - t) (-1) y := (hasDerivAt_id y).const_sub (x*z)
  have q := (quo1 (hasDerivAt_const y (-c)) (dSy h) s0).sub (quo3 ((n1.const_mul c).mul a1) (dSy h) s0)
  refine q.congr_deriv ?_
  have e := sq_sqrt h.le
  simp only [Pi.mul_apply]
  generalize √(Dl x y z) = S at *
  rw [← e]
  field_simp
  ring

/-- the angle sum -/
theorem dSum {x y z : ℝ} (hx : 0 < 1 - x^2) (hy : 0 < 1 - y^2) (hz : 0 < 1 - z^2) (h : 0 < Dl x y z) :
    HasDerivAt (fun t => angle t y z + angle y z t + angle z t y) (-nn x y z / ((1 + x) * √(Dl x y z))) x := by
  have d1 : Dl y x z = Dl x y z := (Dl_r _ _ _)
  have d2 : Dl z x y = Dl x y z := by rw [Dl_c z x y, Dl_r z y x, Dl_c]; unfold Dl; ring
  have a2 : HasDerivAt (fun t => angle y z t) ((z - y*x) / ((1 - x^2) * √(Dl x y z))) x := by
    have := dAy (x := y) (y := x) (z := z) hx hz (by rwa [d1])
    rw [d1] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [angle]; rw [mul_comm z t, mul_comm (1 - z^2)]
  have a3 : HasDerivAt (fun t => angle z t y) ((y - z*x) / ((1 - x^2) * √(Dl x y z))) x := by
    have := dAy (x := z) (y := x) (z := y) hx hy (by rwa [d2])
    rwa [d2] at this
  refine (((dA hy hz h).add a2).add a3).congr_deriv ?_
  have s0 := (sqrt_pos.mpr h).ne'
  have x0 := hx.ne'
  have x1 : 1 + x ≠ 0 := fun e => x0 (by have : x = -1 := by linarith
                                         rw [this]; norm_num)
  unfold nn
  generalize √(Dl x y z) = S at *
  field_simp
  ring
theorem ddSum {x y z : ℝ} (x1 : 1 + x ≠ 0) (h : 0 < Dl x y z) :
    HasDerivAt (fun x => -nn x y z / ((1 + x) * √(Dl x y z))) (-((y + z) * Dl x y z - nn x y z * (y*z - x) * (1 + x)) / ((1 + x)^2 * √(Dl x y z)^3)) x := by
  have s0 := (sqrt_pos.mpr h).ne'
  have n1 : HasDerivAt (fun t => nn t y z) 1 x := (((hasDerivAt_id x).const_add 1).sub_const y).sub_const z
  refine (quo n1.neg ((hasDerivAt_id x).const_add 1) (dS h) x1 s0).congr_deriv ?_
  have e := sq_sqrt h.le
  simp only [Pi.neg_apply, id]
  unfold nn
  generalize √(Dl x y z) = S at *
  rw [← e]
  field_simp
  ring

/-! ### Powers of a square root against polynomials in a rational number -/
theorem cube_ge {S r : ℝ} (hS : 0 ≤ S) (hr : 0 ≤ r) : r * (3 * S^2 - r^2) / 2 ≤ S^3 := by
  nlinarith [mul_nonneg (sq_nonneg (S - r)) (by linarith : 0 ≤ 2*S + r)]
theorem fifth_ge {S r : ℝ} (hS : 0 ≤ S) (hr : 0 ≤ r) : r^3 * (5 * S^2 - 3 * r^2) / 2 ≤ S^5 := by
  have := mul_nonneg (sq_nonneg (S - r)) (by positivity : 0 ≤ 2*S^3 + 4*S^2*r + 6*S*r^2 + 3*r^3)
  nlinarith
theorem cube_le {S r : ℝ} (hS : 0 ≤ S) : 2 * r * S^3 ≤ S^2 * (S^2 + r^2) := by nlinarith [mul_nonneg (sq_nonneg S) (sq_nonneg (S - r))]
end P24.Curv
