import P24.Lib
import P24.Mask

/-! # Derivatives of the angles, of their sum and of `H(x) n / √Δ` -/
namespace P24.Curv
open Real P24.CaseGeometry

def Dl (x y z : ℝ) : ℝ := 1 + 2*x*y*z - x^2 - y^2 - z^2
def nn (x y z : ℝ) : ℝ := 1 + x - y - z
theorem Dl_c (x y z : ℝ) : Dl x y z = Dl x z y := by unfold Dl; ring
theorem Dl_r (x y z : ℝ) : Dl x y z = Dl y x z := by unfold Dl; ring

/-- quotient by `W S` where `S' = a / S` -/
theorem quo {N W S : ℝ → ℝ} {N' W' a t : ℝ} (hN : HasDerivAt N N' t) (hW : HasDerivAt W W' t) (hS : HasDerivAt S (a / S t) t) (w0 : W t ≠ 0) (s0 : S t ≠ 0) :
    HasDerivAt (fun s => N s / (W s * S s)) (N' / (W t * S t) - N t * W' / (W t^2 * S t) - N t * a / (W t * S t^3)) t := by
  refine (hN.div (hW.mul hS) (mul_ne_zero w0 s0)).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring
theorem quo1 {N S : ℝ → ℝ} {N' a t : ℝ} (hN : HasDerivAt N N' t) (hS : HasDerivAt S (a / S t) t) (s0 : S t ≠ 0) :
    HasDerivAt (fun s => N s / S s) (N' / S t - N t * a / S t^3) t := by
  refine (hN.div hS s0).congr_deriv ?_
  field_simp
theorem quo3 {N S : ℝ → ℝ} {N' a t : ℝ} (hN : HasDerivAt N N' t) (hS : HasDerivAt S (a / S t) t) (s0 : S t ≠ 0) :
    HasDerivAt (fun s => N s / S s^3) (N' / S t^3 - 3 * N t * a / S t^5) t := by
  refine (hN.div (hS.pow 3) (pow_ne_zero 3 s0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

theorem dD (x y z : ℝ) : HasDerivAt (fun t => Dl t y z) (2 * (y*z - x)) x := by
  have q : HasDerivAt (fun s : ℝ => s^2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have l : HasDerivAt (fun s : ℝ => 2*s*y*z) (2*y*z) x := by
    have := ((hasDerivAt_id x).const_mul (2*y*z))
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [id]; ring
  exact (((l.const_add 1).sub q).sub_const (y^2) |>.sub_const (z^2)).congr_deriv (by ring)
theorem dS {x y z : ℝ} (h : 0 < Dl x y z) : HasDerivAt (fun t => √(Dl t y z)) ((y*z - x) / √(Dl x y z)) x := by
  refine ((dD x y z).sqrt h.ne').congr_deriv ?_
  have := (sqrt_pos.mpr h).ne'
  field_simp
theorem dSy {x y z : ℝ} (h : 0 < Dl x y z) : HasDerivAt (fun t => √(Dl x t z)) ((x*z - y) / √(Dl x y z)) y := by
  have := dS (x := y) (y := x) (z := z) (by rwa [Dl_r])
  simpa only [Dl_r _ x z] using this

theorem root {x y z : ℝ} (hy : 0 < 1 - y^2) (hz : 0 < 1 - z^2) :
    √(1 - ((x - y*z) / √((1 - y^2) * (1 - z^2)))^2) = √(Dl x y z) / √((1 - y^2) * (1 - z^2)) := by
  have p := mul_pos hy hz
  rw [← sqrt_div' _ p.le, div_pow, sq_sqrt p.le]
  congr 1
  rw [eq_div_iff p.ne', sub_mul, div_mul_cancel₀ _ p.ne']; unfold Dl; ring
theorem ne1 {x y z : ℝ} (hy : 0 < 1 - y^2) (hz : 0 < 1 - z^2) (h : 0 < Dl x y z) :
    (x - y*z) / √((1 - y^2) * (1 - z^2)) ≠ -1 ∧ (x - y*z) / √((1 - y^2) * (1 - z^2)) ≠ 1 := by
  have r := root (x := x) hy hz
  have q : 0 < √(Dl x y z) / √((1 - y^2) * (1 - z^2)) := div_pos (sqrt_pos.mpr h) (sqrt_pos.mpr (mul_pos hy hz))
  rw [← r] at q
  constructor <;> intro e <;> rw [e] at q <;> norm_num at q

/-- the angle, own variable -/
theorem dA {x y z : ℝ} (hy : 0 < 1 - y^2) (hz : 0 < 1 - z^2) (h : 0 < Dl x y z) : HasDerivAt (fun t => angle t y z) (-1 / √(Dl x y z)) x := by
  obtain ⟨m, p⟩ := ne1 hy hz h
  have q := ((hasDerivAt_id x).sub_const (y*z)).div_const √((1 - y^2) * (1 - z^2))
  have := (hasDerivAt_arccos m p).comp x q
  refine this.congr_deriv ?_
  rw [root hy hz]
  have := (sqrt_pos.mpr h).ne'
  have := (sqrt_pos.mpr (mul_pos hy hz)).ne'
  field_simp
/-- the angle, another variable -/
theorem dAy {x y z : ℝ} (hy : 0 < 1 - y^2) (hz : 0 < 1 - z^2) (h : 0 < Dl x y z) :
    HasDerivAt (fun t => angle x t z) ((z - x*y) / ((1 - y^2) * √(Dl x y z))) y := by
  obtain ⟨m, p⟩ := ne1 hy hz h
  have pp := mul_pos hy hz
  have sq2 : HasDerivAt (fun s : ℝ => s^2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have dP : HasDerivAt (fun t => √((1 - t^2) * (1 - z^2))) (-(y * (1 - z^2)) / √((1 - y^2) * (1 - z^2))) y := by
    refine (((sq2.const_sub 1).mul_const (1 - z^2)).sqrt pp.ne').congr_deriv ?_
    have := (sqrt_pos.mpr pp).ne'
    field_simp
  have dN : HasDerivAt (fun t => x - t * z) (-z) y := (((hasDerivAt_id y).mul_const z).const_sub x).congr_deriv (by ring)
  have q := quo1 dN dP (sqrt_pos.mpr pp).ne'
  have := (hasDerivAt_arccos m p).comp y q
  refine this.congr_deriv ?_
  rw [root hy hz]
  have s0 := (sqrt_pos.mpr h).ne'
  have p0 := (sqrt_pos.mpr pp).ne'
  have e := sq_sqrt pp.le
  generalize √((1 - y^2) * (1 - z^2)) = P at *
  generalize √(Dl x y z) = S at *
  have y0 := hy.ne'
  have hh : -z / P - (x - y*z) * -(y * (1 - z^2)) / P^3 = (x*y - z) / ((1 - y^2) * P) := by
    have e1 : -z / P - (x - y*z) * -(y * (1 - z^2)) / P^3 = (-z * P^2 + (x - y*z) * (y * (1 - z^2))) / P^3 := by field_simp; ring
    rw [e1, e, div_eq_div_iff (pow_ne_zero 3 p0) (mul_ne_zero y0 p0)]
    linear_combination (-((x*y - z) * P)) * e
  rw [hh]
  field_simp
  ring
end P24.Curv
