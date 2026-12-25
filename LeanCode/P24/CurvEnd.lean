import P24.CurvFin

/-! # The bounds for the functions themselves -/
namespace P24.Curv
open Set P24.CaseGeometry
open T24.Curv (Iv)

theorem D4.swap {x y z : ℝ} (d : D4 x y z) : D4 x z y := by
  rcases d with ⟨h1, h2, h3⟩|⟨h1, h2, h3⟩|⟨h1, h2, h3⟩|⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h3, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h3, h2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, h2⟩))
theorem OwnR.swap {I : Iv} {o : IvOK I} {c0 c1 c2 c3 c4 c5 r wx wy wz x y z : ℝ} (h : OwnR I o c0 c1 c2 c3 c4 c5 r wx wy wz x y z) : OwnR I o c0 c2 c1 c3 c5 c4 r wx wz wy x z y := by
  have e : Dl x z y = Dl x y z := Dl_c x z y
  constructor
  · rw [e, mul_comm z y]; exact h.tx
  · rw [show wx + wz + wy = wx + wy + wz by ring, e]; exact h.tz
  · rw [show wx + wz + wy = wx + wy + wz by ring, e]; exact h.ty
  · intro p0 p1 p2 g
    have := h.ex p0 p1 p2 g
    have f1 : pF4 x z y = pF4 x y z := by unfold pF4 nn Dl; ring
    have f2 : pG4 x z y = pG4 x y z := by unfold pG4 nn Dl; ring
    have f3 : pH4 x z y = pH4 x y z := by unfold pH4 nn Dl; ring
    rw [show wx + wz + wy = wx + wy + wz by ring, e, f1, f2, f3]; exact this
  · rw [show wx + wz + wy = wx + wy + wz by ring, e]; exact h.ez
  · rw [show wx + wz + wy = wx + wy + wz by ring, e]; exact h.ey
  · have f1 : pN5 x z y = pN5 x y z := by unfold pN5 nn Dl; ring
    rw [show wx + wz + wy = wx + wy + wz by ring, e, f1]; exact h.ax
theorem Cor.swap {a b : Fin 3 → ℝ} {P Q : ℝ → ℝ → ℝ → Prop} (h : Cor a b P) (f : ∀ x y z, P x y z → Q x z y) : Cor ![a 0, a 2, a 1] ![b 0, b 2, b 1] Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨f _ _ _ h1, f _ _ _ h2, f _ _ _ h5, f _ _ _ h6, f _ _ _ h3, f _ _ _ h4, f _ _ _ h7, f _ _ _ h8⟩

variable {I : Iv} {o : IvOK I} {c0 c1 c2 c3 c4 c5 r : ℝ} {a b : Fin 3 → ℝ}

theorem yang (d : InD a b) (hc : Cor a b (OwnR I o c0 c1 c2 c3 c4 c5 r ((b 0 - a 0)^2) ((b 1 - a 1)^2) ((b 2 - a 2)^2))) (p1 : 0 ≤ c1) (r0 : 0 ≤ r) (r1 : r ≤ 3/4)
    {x y z : ℝ} (hx : x ∈ Icc (a 0) (b 0)) (hy : y ∈ Icc (a 1) (b 1)) (hz : z ∈ Icc (a 2) (b 2)) :
    ((x*y - z)*(x*z - y)*(1 - y^2) - (2*y*(x*y - z) + x*(1 - y^2)) * Dl x y z) / ((1 - y^2)^2 * √(Dl x y z)^3) ≤ c1 := by
  have q := d x hx y hy z hz
  have p := Dl_pos q
  have s := Real.sqrt_pos.mpr p
  have e := Real.sq_sqrt p.le
  have yp : 0 < 1 - y^2 := by have := q.abs.2.1; nlinarith
  have t := in_ty d rfl rfl rfl hc p1 r0 r1 hx hy hz
  rw [div_le_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_left (cube_ge (S := √(Dl x y z)) (r := r) s.le r0) (mul_nonneg p1 (sq_nonneg (1 - y^2)))
  rw [e] at k
  unfold pN2 at t
  linarith
theorem yE {H H' H'' : ℝ → ℝ} (hH : HOK o H H' H'' (a 0) (b 0)) (d : InD a b) (hc : Cor a b (OwnR I o c0 c1 c2 c3 c4 c5 r ((b 0 - a 0)^2) ((b 1 - a 1)^2) ((b 2 - a 2)^2))) (p4 : 0 ≤ c4) (r0 : 0 ≤ r) (r1 : r ≤ 3/4)
    {x y z : ℝ} (hx : x ∈ Icc (a 0) (b 0)) (hy : y ∈ Icc (a 1) (b 1)) (hz : z ∈ Icc (a 2) (b 2)) :
    -(H x * ((2*(x*z - y) + nn x y z) * Dl x y z + 3 * (nn x y z * (x*z - y)^2)) / √(Dl x y z)^5) ≤ c4 := by
  have p := Dl_pos (d x hx y hy z hz)
  have s := Real.sqrt_pos.mpr p
  have e := Real.sq_sqrt p.le
  have g := (hH.rg x hx).1
  have t := in_ey d rfl rfl rfl hc p4 r0 r1 hx hy hz (hH.pos x hx) g.1 (g.2.trans (by rw [o.he]; push_cast; exact le_rfl))
  rw [← neg_div, div_le_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_left (fifth_ge (S := √(Dl x y z)) (r := r) s.le r0) p4
  rw [e] at k
  unfold pQ3 at t
  linarith

/-- second derivatives: angle and `E`, off direction; `E`, own direction -/
noncomputable def T2 (x y z : ℝ) : ℝ := ((x*y - z)*(x*z - y)*(1 - y^2) - (2*y*(x*y - z) + x*(1 - y^2)) * Dl x y z) / ((1 - y^2)^2 * √(Dl x y z)^3)
noncomputable def E2 (H : ℝ → ℝ) (x y z : ℝ) : ℝ := H x * ((2*(x*z - y) + nn x y z) * Dl x y z + 3 * (nn x y z * (x*z - y)^2)) / √(Dl x y z)^5
noncomputable def E0 (H H' H'' : ℝ → ℝ) (x y z : ℝ) : ℝ := (H'' x * (nn x y z * Dl x y z^2) + H' x * (2 * Dl x y z * (Dl x y z - nn x y z * (y*z - x))) +
        H x * ((nn x y z - 2*(y*z - x)) * Dl x y z + 3 * (nn x y z * (y*z - x)^2))) / √(Dl x y z)^5

/-- the result of the corner test for one function -/
structure CellOK (H : ℝ → ℝ) (a b : Fin 3 → ℝ) (c0 c1 c2 c3 c4 c5 ν : ℝ) : Prop where
  ang : Bd angle a b ![c0, c1, c2]
  en : Bd (fun x y z => -Ef H x y z) a b ![c3, c4, c5]
  conc : ∀ x ∈ Icc (a 0) (b 0), ∀ y ∈ Icc (a 1) (b 1), ∀ z ∈ Icc (a 2) (b 2),
    -((y + z) * Dl x y z - nn x y z * (y*z - x) * (1 + x)) / ((1 + x)^2 * √(Dl x y z)^3) ≤ -ν

theorem cellOK {H H' H'' : ℝ → ℝ} (hH : HOK o H H' H'' (a 0) (b 0)) (d : InD a b) (hc : Cor a b (OwnR I o c0 c1 c2 c3 c4 c5 r ((b 0 - a 0)^2) ((b 1 - a 1)^2) ((b 2 - a 2)^2)))
    (p0 : 0 ≤ c0) (p1 : 0 ≤ c1) (p2 : 0 ≤ c2) (p3 : 0 ≤ c3) (p4 : 0 ≤ c4) (p5 : 0 ≤ c5) (r0 : 0 < r) (r1 : r ≤ 3/4) :
    CellOK H a b c0 c1 c2 c3 c4 c5 ((Iv.v I : ℝ)/2^8) := by
  have d' : InD ![a 0, a 2, a 1] ![b 0, b 2, b 1] := fun x hx z hz y hy => (d x hx y hy z hz).swap
  have hc' : Cor ![a 0, a 2, a 1] ![b 0, b 2, b 1] (OwnR I o c0 c2 c1 c3 c5 c4 r ((b 0 - a 0)^2) ((b 2 - a 2)^2) ((b 1 - a 1)^2)) := hc.swap fun x y z h => h.swap
  constructor
  · refine ⟨⟨fun x y z => -1 / √(Dl x y z), fun x y z => (y*z - x) / √(Dl x y z)^3, fun x hx y hy z hz => ?_⟩, ⟨fun x y z => (z - x*y) / ((1 - y^2) * √(Dl x y z)), T2, fun x hx y hy z hz => ?_⟩, ⟨fun x y z => (y - x*z) / ((1 - z^2) * √(Dl x z y)), fun x y z => T2 x z y, fun x hx y hy z hz => ?_⟩⟩
    · have q := d x hx y hy z hz
      have p := Dl_pos q
      have yp : 0 < 1 - y^2 := by have := q.abs.2.1; nlinarith
      have zp : 0 < 1 - z^2 := by have := q.abs.2.2; nlinarith
      refine ⟨dA yp zp p, ddA p, ?_⟩
      have s := Real.sqrt_pos.mpr p
      have e := Real.sq_sqrt p.le
      have t := in_tx d hc p0 r0.le hx hy hz
      show _ ≤ c0
      rw [div_le_iff₀ (by positivity)]
      have k := mul_le_mul_of_nonneg_left (cube_ge (S := √(Dl x y z)) (r := r) s.le r0.le) p0
      rw [e] at k; linarith
    · have q := d x hx y hy z hz
      have p := Dl_pos q
      have yp : 0 < 1 - y^2 := by have := q.abs.2.1; nlinarith
      have zp : 0 < 1 - z^2 := by have := q.abs.2.2; nlinarith
      exact ⟨dAy yp zp p, ddAy yp p, yang d hc p1 r0.le r1 hx hy hz⟩
    · have q := (d x hx y hy z hz).swap
      have p := Dl_pos q
      have yp : 0 < 1 - y^2 := by have := q.abs.2.2; nlinarith
      have zp : 0 < 1 - z^2 := by have := q.abs.2.1; nlinarith
      have f : (fun t => angle x y t) = fun t => angle x t y := by funext t; unfold angle; rw [mul_comm y t, mul_comm (1 - y^2)]
      refine ⟨?_, ddAy zp p, yang d' hc' p2 r0.le r1 hx hz hy⟩
      rw [f]; exact dAy zp yp p
  · refine ⟨⟨fun x y z => -((H' x * nn x y z + H x) / √(Dl x y z) - H x * nn x y z * (y*z - x) / √(Dl x y z)^3), fun x y z => -E0 H H' H'' x y z, fun x hx y hy z hz => ?_⟩,
      ⟨fun x y z => -(-(H x) / √(Dl x y z) - H x * nn x y z * (x*z - y) / √(Dl x y z)^3), fun x y z => -E2 H x y z, fun x hx y hy z hz => ?_⟩,
      ⟨fun x y z => -(-(H x) / √(Dl x z y) - H x * nn x z y * (x*y - z) / √(Dl x z y)^3), fun x y z => -E2 H x z y, fun x hx y hy z hz => ?_⟩⟩
    · have p := Dl_pos (d x hx y hy z hz)
      refine ⟨(dE p (hH.d1 x hx)).neg, (ddE p (hH.d1 x hx) (hH.d2 x hx)).neg, ?_⟩
      have s := Real.sqrt_pos.mpr p
      have e := Real.sq_sqrt p.le
      have t := in_ex d rfl rfl rfl hc p3 r0.le r1 hx hy hz (hH.rg x hx) (hH.kh x hx)
      show -E0 H H' H'' x y z ≤ c3
      unfold E0
      rw [← neg_div, div_le_iff₀ (by positivity)]
      have k := mul_le_mul_of_nonneg_left (fifth_ge (S := √(Dl x y z)) (r := r) s.le r0.le) p3
      rw [e] at k
      unfold pF4 pG4 pH4 at t
      linarith
    · have p := Dl_pos (d x hx y hy z hz)
      exact ⟨(dEy p).neg, (ddEy p).neg, yE hH d hc p4 r0.le r1 hx hy hz⟩
    · have p := Dl_pos (d x hx y hy z hz).swap
      have f : (fun t => -Ef H x y t) = fun t => -(H x * nn x t y / √(Dl x t y)) := by
        funext t; unfold Ef; rw [Dl_c x y t, show nn x y t = nn x t y by unfold nn; ring]
      refine ⟨?_, (ddEy p).neg, yE (a := ![a 0, a 2, a 1]) (b := ![b 0, b 2, b 1]) hH d' hc' p5 r0.le r1 hx hz hy⟩
      rw [f]; exact (dEy p).neg
  · intro x hx y hy z hz
    have q := d x hx y hy z hz
    have p := Dl_pos q
    have s := Real.sqrt_pos.mpr p
    have e := Real.sq_sqrt p.le
    have x1 : 0 < 1 + x := by have := q.abs.1.1; linarith
    have t := in_ax d rfl rfl rfl hc r0.le r1 hx hy hz
    have k := mul_le_mul_of_nonneg_left (cube_le (S := √(Dl x y z)) (r := r) s.le) (mul_nonneg (by positivity : 0 ≤ (Iv.v I : ℝ)/2^9) (sq_nonneg (1 + x)))
    rw [e] at k
    unfold pN5 at t
    rw [div_le_iff₀ (by positivity)]
    have : r * ((Iv.v I : ℝ)/2^8 * ((1 + x)^2 * √(Dl x y z)^3)) ≤ r * ((y + z) * Dl x y z - nn x y z * (y*z - x) * (1 + x)) := by nlinarith
    have := le_of_mul_le_mul_left this r0
    linarith
end P24.Curv
