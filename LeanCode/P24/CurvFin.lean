import P24.CurvCell

/-! # Passing the corner test bounds the second derivatives of an angle, of `-E` and of the angle sum on the cell -/
namespace P24.Curv
open Set P24.CaseGeometry
open T24.Curv (Iv)

/-- the function `E` -/
noncomputable def Ef (H : ℝ → ℝ) (x y z : ℝ) : ℝ := H x * nn x y z / √(Dl x y z)

/-- what is needed of the factor `H` on the own interval -/
structure HOK {I : Iv} (o : IvOK I) (H H' H'' : ℝ → ℝ) (a b : ℝ) : Prop where
  d1 : ∀ x ∈ Icc a b, HasDerivAt H (H' x) x
  d2 : ∀ x ∈ Icc a b, HasDerivAt H' (H'' x) x
  rg : ∀ x ∈ Icc a b, Rg o (H x) (H' x) (H'' x)
  kh : ∀ x ∈ Icc a b, 2 * |H'' x| + 28/5 * |H' x| + 5 * |H x| ≤ (Iv.kh I : ℝ) / 2^24
  pos : ∀ x ∈ Icc a b, 0 ≤ H x

theorem vec3 {C : Fin 3 → ℝ} {p q r : ℝ} (h0 : C 0 ≤ p) (h1 : C 1 ≤ q) (h2 : C 2 ≤ r) : ∀ j, C j ≤ ![p, q, r] j := by
  intro j; fin_cases j
  · exact h0
  · exact h1
  · exact h2

section
variable {I : Iv} {o : IvOK I} {c0 c1 c2 c3 c4 c5 r wx wy wz : ℝ} {a b : Fin 3 → ℝ} (d : InD a b)
  (ex : wx = (b 0 - a 0)^2) (ey : wy = (b 1 - a 1)^2) (ez : wz = (b 2 - a 2)^2)
  (hc : Cor a b (OwnR I o c0 c1 c2 c3 c4 c5 r wx wy wz))
  (p0 : 0 ≤ c0) (p1 : 0 ≤ c1) (p2 : 0 ≤ c2) (p3 : 0 ≤ c3) (p4 : 0 ≤ c4) (p5 : 0 ≤ c5) (r0 : 0 ≤ r) (r1 : r ≤ 3/4)
  {x y z : ℝ} (hx : x ∈ Icc (a 0) (b 0)) (hy : y ∈ Icc (a 1) (b 1)) (hz : z ∈ Icc (a 2) (b 2))
include d ex ey ez hc r0 r1 hx hy hz

omit ex ey ez r1 in
include p0 in
theorem in_tx : 0 ≤ c0 * (r * (3 * Dl x y z - r^2) / 2) - (y*z - x) := by
  have k : 0 ≤ 3/2 * (c0 * r) := by positivity
  have B : Bd (fun x y z => c0 * (r * (3 * Dl x y z - r^2) / 2) - (y*z - x)) a b ![0,0,0] :=
    ((((bDL d).smul k).add (Bd.const (-(c0 * r^3 / 2)) a b)).add (bAX d)).congr (fun x y z => by ring) |>.mono (vec3 (by simp) (by simp) (by simp))
  refine cell_nonneg B (by intro j; fin_cases j <;> simp) (hc.imp fun x y z h => ?_) hx hy hz
  simpa using h.tx
include p1 in
theorem in_ty : 0 ≤ c1 * (r/2) * (3 * (Dl x y z * (1 - y^2)^2) - r^2 * (1 - y^2)^2) - pN2 x y z := by
  have k : 0 ≤ 3/2 * (c1 * r) := by positivity
  have k' : 0 ≤ c1 * r * r^2 / 2 := by positivity
  have k2 : c1 * r * r^2 ≤ c1 * r * (9/16) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have q : 0 ≤ c1 * r := by positivity
  have B : Bd (fun x y z => c1 * (r/2) * (3 * (Dl x y z * (1 - y^2)^2) - r^2 * (1 - y^2)^2) - pN2 x y z) a b ![5, 6 * (c1 * r) + 5, 5] :=
    ((((bDS d).smul k).add ((bSS d).smul k')).add (bN2 d)).congr (fun x y z => by ring) |>.mono (vec3 (by simp) (by simp; linarith) (by simp))
  refine cell_nonneg B (by intro j; fin_cases j <;> simp <;> positivity) (hc.imp fun x y z h => ?_) hx hy hz
  have := h.ty
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← ex, ← ey, ← ez]; linarith
include p4 in
theorem in_ey {p : ℝ} (hp : 0 ≤ p) (h1 : (o.L0:ℝ) ≤ 2^24*p) (h2 : 2^24*p ≤ (Iv.h0 I : ℝ)) :
    0 ≤ c4 * (r^3 * (5 * Dl x y z - 3 * r^2) / 2) + p * pQ3 x y z := by
  have k : 0 ≤ 5/2 * (c4 * r^3) := by positivity
  have B : Bd (fun x y z => c4 * (r^3 * (5 * Dl x y z - 3 * r^2) / 2) + p * pQ3 x y z) a b ![9*p, 9*p, 9*p] :=
    ((((bDL d).smul k).add (Bd.const (-(3/2 * c4 * r^5)) a b)).add ((bQ3 d).smul hp)).congr (fun x y z => by ring) |>.mono (vec3 (by simp; linarith) (by simp; linarith) (by simp; linarith))
  refine cell_nonneg B (by intro j; fin_cases j <;> simp <;> positivity) (hc.imp fun x y z h => ?_) hx hy hz
  have t := h.ey p h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have s : 0 ≤ wx + wy + wz := by rw [ex, ey, ez]; positivity
  have m : p * (wx + wy + wz) ≤ (Iv.h0 I : ℝ)/2^24 * (wx + wy + wz) := mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; linarith) s
  rw [← ex, ← ey, ← ez]; linarith
include p3 in
theorem in_ex {q0 q1 q2 : ℝ} (g : Rg o q0 q1 q2) (hk : 2 * |q2| + 28/5 * |q1| + 5 * |q0| ≤ (Iv.kh I : ℝ) / 2^24) :
    0 ≤ c3 * (r^3 * (5 * Dl x y z - 3 * r^2) / 2) + (q2 * pF4 x y z + 2 * q1 * pG4 x y z + q0 * pH4 x y z) := by
  have k : 0 ≤ 5/2 * (c3 * r^3) := by positivity
  let K := 2 * |q2| + 28/5 * |q1| + 5 * |q0|
  have K0 : 0 ≤ K := by positivity
  have B : Bd (fun x y z => c3 * (r^3 * (5 * Dl x y z - 3 * r^2) / 2) + (q2 * pF4 x y z + 2 * q1 * pG4 x y z + q0 * pH4 x y z)) a b ![K, K, K] := by
    have e : |2 * q1| = 2 * |q1| := by rw [abs_mul]; norm_num
    refine (((((bDL d).smul k).add (Bd.const (-(3/2 * c3 * r^5)) a b)).add (((bF4 d).1.abs (bF4 d).2 q2).add ((bG4 d).1.abs (bG4 d).2 (2*q1)))).add ((bH4 d).1.abs (bH4 d).2 q0)).congr (fun x y z => by ring) |>.mono (vec3 ?_ ?_ ?_) <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e, K]; linarith
  refine cell_nonneg B (by intro j; fin_cases j <;> exact K0) (hc.imp fun x y z h => ?_) hx hy hz
  have t := h.ex q0 q1 q2 g
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have s : 0 ≤ wx + wy + wz := by rw [ex, ey, ez]; positivity
  have m : K * (wx + wy + wz) ≤ (Iv.kh I : ℝ)/2^24 * (wx + wy + wz) := mul_le_mul_of_nonneg_right hk s
  rw [← ex, ← ey, ← ez]; linarith
theorem in_ax : 0 ≤ r * pN5 x y z - (Iv.v I : ℝ)/2^9 * ((1 + x)^2 * Dl x y z^2 + r^2 * ((1 + x)^2 * Dl x y z)) := by
  have v0 : 0 ≤ (Iv.v I : ℝ)/2^9 := by positivity
  have k : 0 ≤ (Iv.v I : ℝ)/2^9 * r^2 := by positivity
  have k2 : (Iv.v I : ℝ)/2^9 * r^2 ≤ (Iv.v I : ℝ)/2^9 * (9/16) := mul_le_mul_of_nonneg_left (by nlinarith) v0
  have B : Bd (fun x y z => r * pN5 x y z - (Iv.v I : ℝ)/2^9 * ((1 + x)^2 * Dl x y z^2 + r^2 * ((1 + x)^2 * Dl x y z))) a b
      ![5*r + 15 * ((Iv.v I : ℝ)/2^9), 5*r + 15 * ((Iv.v I : ℝ)/2^9), 5*r + 15 * ((Iv.v I : ℝ)/2^9)] := by
    refine ((((bN5 d).smul r0).add ((bU5 d).smul v0)).add ((bV5 d).smul k)).congr (fun x y z => by ring) |>.mono (vec3 ?_ ?_ ?_) <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  refine cell_nonneg B (by intro j; fin_cases j <;> simp <;> positivity) (hc.imp fun x y z h => ?_) hx hy hz
  have t := h.ax
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← ex, ← ey, ← ez]; linarith
end
end P24.Curv
