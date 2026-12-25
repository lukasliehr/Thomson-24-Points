import P24.Lib

/-! # A function with bounded second derivative stays above its chord minus a parabola; one and three variables -/
namespace P24.Curv
open Set

/-- one variable -/
theorem chord1 {f f' f'' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (h1 : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hC : ∀ t ∈ Icc a b, f'' t ≤ C) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    (1 - w) * f a + w * f b - C / 2 * ((b - a)^2 * (w * (1 - w))) ≤ f ((1 - w) * a + w * b) := by
  let g : ℝ → ℝ := fun t => f t - C / 2 * t^2
  have d1 (t) (ht : t ∈ Icc a b) : HasDerivAt g (f' t - C * t) t := by
    have q : HasDerivAt (fun s : ℝ => s^2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact ((h1 t ht).sub (q.const_mul (C / 2))).congr_deriv (by ring)
  have d2 (t) (ht : t ∈ Icc a b) : HasDerivAt (fun t => f' t - C * t) (f'' t - C) t := by
    exact ((h2 t ht).sub ((hasDerivAt_id t).const_mul C)).congr_deriv (by ring)
  have conc : ConcaveOn ℝ (Icc a b) g := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc a b) (fun t ht => (d1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have e : deriv g =ᶠ[nhds t] fun t => f' t - C * t := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (d1 s (Ioo_subset_Icc_self hs)).deriv
      exact ((d2 t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq e).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have e : deriv g =ᶠ[nhds t] fun t => f' t - C * t := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (d1 s (Ioo_subset_Icc_self hs)).deriv
      show deriv (deriv g) t ≤ 0
      rw [((d2 t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq e).deriv]
      linarith [hC t (Ioo_subset_Icc_self ht)]
  have := conc.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (sub_nonneg.mpr w1) w0 (by ring)
  simp only [smul_eq_mul, g] at this
  nlinarith [this]

/-- the eight corners of a cell with their weights -/
def corners (a b w : Fin 3 → ℝ) (F : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (1 - w 0) * ((1 - w 1) * ((1 - w 2) * F (a 0) (a 1) (a 2) + w 2 * F (a 0) (a 1) (b 2)) + w 1 * ((1 - w 2) * F (a 0) (b 1) (a 2) + w 2 * F (a 0) (b 1) (b 2))) +
  w 0 * ((1 - w 1) * ((1 - w 2) * F (b 0) (a 1) (a 2) + w 2 * F (b 0) (a 1) (b 2)) + w 1 * ((1 - w 2) * F (b 0) (b 1) (a 2) + w 2 * F (b 0) (b 1) (b 2)))

/-- twice differentiable in each variable on a box, with the second derivatives at most `C j` -/
structure Bd (F : ℝ → ℝ → ℝ → ℝ) (a b C : Fin 3 → ℝ) : Prop where
  x : ∃ F' F'' : ℝ → ℝ → ℝ → ℝ, ∀ x ∈ Icc (a 0) (b 0), ∀ y ∈ Icc (a 1) (b 1), ∀ z ∈ Icc (a 2) (b 2),
    HasDerivAt (fun t => F t y z) (F' x y z) x ∧ HasDerivAt (fun t => F' t y z) (F'' x y z) x ∧ F'' x y z ≤ C 0
  y : ∃ F' F'' : ℝ → ℝ → ℝ → ℝ, ∀ x ∈ Icc (a 0) (b 0), ∀ y ∈ Icc (a 1) (b 1), ∀ z ∈ Icc (a 2) (b 2),
    HasDerivAt (fun t => F x t z) (F' x y z) y ∧ HasDerivAt (fun t => F' x t z) (F'' x y z) y ∧ F'' x y z ≤ C 1
  z : ∃ F' F'' : ℝ → ℝ → ℝ → ℝ, ∀ x ∈ Icc (a 0) (b 0), ∀ y ∈ Icc (a 1) (b 1), ∀ z ∈ Icc (a 2) (b 2),
    HasDerivAt (fun t => F x y t) (F' x y z) z ∧ HasDerivAt (fun t => F' x y t) (F'' x y z) z ∧ F'' x y z ≤ C 2

/-- three variables: interpolation at the eight corners -/
theorem chord3 {F : ℝ → ℝ → ℝ → ℝ} {a b C w : Fin 3 → ℝ} (h : Bd F a b C) (hab : ∀ j, a j ≤ b j) (w0 : ∀ j, 0 ≤ w j) (w1 : ∀ j, w j ≤ 1) :
    corners a b w F - (C 0 / 2 * ((b 0 - a 0)^2 * (w 0 * (1 - w 0))) + C 1 / 2 * ((b 1 - a 1)^2 * (w 1 * (1 - w 1))) + C 2 / 2 * ((b 2 - a 2)^2 * (w 2 * (1 - w 2))))
      ≤ F ((1 - w 0) * a 0 + w 0 * b 0) ((1 - w 1) * a 1 + w 1 * b 1) ((1 - w 2) * a 2 + w 2 * b 2) := by
  obtain ⟨X', X'', hX⟩ := h.x
  obtain ⟨Y', Y'', hY⟩ := h.y
  obtain ⟨Z', Z'', hZ⟩ := h.z
  have mem (j) : (1 - w j) * a j + w j * b j ∈ Icc (a j) (b j) := by
    have := hab j; have := w0 j; have := w1 j
    constructor <;> nlinarith
  have l (j) : a j ∈ Icc (a j) (b j) := left_mem_Icc.mpr (hab j)
  have r (j) : b j ∈ Icc (a j) (b j) := right_mem_Icc.mpr (hab j)
  have cz (x) (hx : x ∈ Icc (a 0) (b 0)) (y) (hy : y ∈ Icc (a 1) (b 1)) := chord1 (f := fun t => F x y t) (C := C 2) (hab 2)
    (fun t ht => (hZ x hx y hy t ht).1) (fun t ht => (hZ x hx y hy t ht).2.1) (fun t ht => (hZ x hx y hy t ht).2.2) (w0 2) (w1 2)
  have cy (x) (hx : x ∈ Icc (a 0) (b 0)) := chord1 (f := fun t => F x t ((1 - w 2) * a 2 + w 2 * b 2)) (C := C 1) (hab 1)
    (fun t ht => (hY x hx t ht _ (mem 2)).1) (fun t ht => (hY x hx t ht _ (mem 2)).2.1) (fun t ht => (hY x hx t ht _ (mem 2)).2.2) (w0 1) (w1 1)
  have cx := chord1 (f := fun t => F t ((1 - w 1) * a 1 + w 1 * b 1) ((1 - w 2) * a 2 + w 2 * b 2)) (C := C 0) (hab 0)
    (fun t ht => (hX t ht _ (mem 1) _ (mem 2)).1) (fun t ht => (hX t ht _ (mem 1) _ (mem 2)).2.1) (fun t ht => (hX t ht _ (mem 1) _ (mem 2)).2.2) (w0 0) (w1 0)
  have z1 := cz _ (l 0) _ (l 1); have z2 := cz _ (l 0) _ (r 1); have z3 := cz _ (r 0) _ (l 1); have z4 := cz _ (r 0) _ (r 1)
  have y1 := cy _ (l 0); have y2 := cy _ (r 0)
  beta_reduce at z1 z2 z3 z4 y1 y2 cx
  generalize C 2 / 2 * ((b 2 - a 2)^2 * (w 2 * (1 - w 2))) = e2 at *
  generalize C 1 / 2 * ((b 1 - a 1)^2 * (w 1 * (1 - w 1))) = e1 at *
  generalize C 0 / 2 * ((b 0 - a 0)^2 * (w 0 * (1 - w 0))) = e0 at *
  have p1 : 0 ≤ 1 - w 1 := sub_nonneg.mpr (w1 1)
  have p0 : 0 ≤ 1 - w 0 := sub_nonneg.mpr (w1 0)
  have m1 := add_le_add (mul_le_mul_of_nonneg_left z1 p1) (mul_le_mul_of_nonneg_left z2 (w0 1))
  have m2 := add_le_add (mul_le_mul_of_nonneg_left z3 p1) (mul_le_mul_of_nonneg_left z4 (w0 1))
  have n1 := add_le_add (mul_le_mul_of_nonneg_left (m1.trans (sub_le_iff_le_add.mp y1)) p0) (mul_le_mul_of_nonneg_left (m2.trans (sub_le_iff_le_add.mp y2)) (w0 0))
  unfold corners
  linarith [n1, cx]
end P24.Curv
