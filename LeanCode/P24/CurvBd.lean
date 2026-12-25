import P24.CurvOne
import P24.CurvSup

/-! # From the corners of a cell to all of its points -/
namespace P24.Curv
open Set
open T24.Curv.Sup (dx dy dz N2 DS SS Q3 F4 G4 H4 N5 U5 V5)

/-- the cell lies in the domain -/
def InD (a b : Fin 3 → ℝ) : Prop := ∀ x ∈ Icc (a 0) (b 0), ∀ y ∈ Icc (a 1) (b 1), ∀ z ∈ Icc (a 2) (b 2), D4 x y z

theorem Bd.add {F G : ℝ → ℝ → ℝ → ℝ} {a b C D : Fin 3 → ℝ} (h : Bd F a b C) (g : Bd G a b D) :
    Bd (fun x y z => F x y z + G x y z) a b (fun j => C j + D j) := by
  obtain ⟨x1, x2, hx⟩ := h.x; obtain ⟨y1, y2, hy⟩ := h.y; obtain ⟨z1, z2, hz⟩ := h.z
  obtain ⟨u1, u2, hu⟩ := g.x; obtain ⟨v1, v2, hv⟩ := g.y; obtain ⟨w1, w2, hw⟩ := g.z
  refine ⟨⟨fun x y z => x1 x y z + u1 x y z, fun x y z => x2 x y z + u2 x y z, fun x hx' y hy' z hz' => ?_⟩, ⟨fun x y z => y1 x y z + v1 x y z, fun x y z => y2 x y z + v2 x y z, fun x hx' y hy' z hz' => ?_⟩,
    ⟨fun x y z => z1 x y z + w1 x y z, fun x y z => z2 x y z + w2 x y z, fun x hx' y hy' z hz' => ?_⟩⟩
  · have p := hx x hx' y hy' z hz'; have q := hu x hx' y hy' z hz'
    exact ⟨p.1.add q.1, p.2.1.add q.2.1, add_le_add p.2.2 q.2.2⟩
  · have p := hy x hx' y hy' z hz'; have q := hv x hx' y hy' z hz'
    exact ⟨p.1.add q.1, p.2.1.add q.2.1, add_le_add p.2.2 q.2.2⟩
  · have p := hz x hx' y hy' z hz'; have q := hw x hx' y hy' z hz'
    exact ⟨p.1.add q.1, p.2.1.add q.2.1, add_le_add p.2.2 q.2.2⟩
theorem Bd.smul {F : ℝ → ℝ → ℝ → ℝ} {a b C : Fin 3 → ℝ} (h : Bd F a b C) {k : ℝ} (hk : 0 ≤ k) : Bd (fun x y z => k * F x y z) a b (fun j => k * C j) := by
  obtain ⟨x1, x2, hx⟩ := h.x; obtain ⟨y1, y2, hy⟩ := h.y; obtain ⟨z1, z2, hz⟩ := h.z
  refine ⟨⟨fun x y z => k * x1 x y z, fun x y z => k * x2 x y z, fun x hx' y hy' z hz' => ?_⟩, ⟨fun x y z => k * y1 x y z, fun x y z => k * y2 x y z, fun x hx' y hy' z hz' => ?_⟩,
    ⟨fun x y z => k * z1 x y z, fun x y z => k * z2 x y z, fun x hx' y hy' z hz' => ?_⟩⟩
  · have p := hx x hx' y hy' z hz'; exact ⟨p.1.const_mul k, p.2.1.const_mul k, mul_le_mul_of_nonneg_left p.2.2 hk⟩
  · have p := hy x hx' y hy' z hz'; exact ⟨p.1.const_mul k, p.2.1.const_mul k, mul_le_mul_of_nonneg_left p.2.2 hk⟩
  · have p := hz x hx' y hy' z hz'; exact ⟨p.1.const_mul k, p.2.1.const_mul k, mul_le_mul_of_nonneg_left p.2.2 hk⟩
theorem Bd.mono {F : ℝ → ℝ → ℝ → ℝ} {a b C D : Fin 3 → ℝ} (h : Bd F a b C) (l : ∀ j, C j ≤ D j) : Bd F a b D := by
  obtain ⟨x1, x2, hx⟩ := h.x; obtain ⟨y1, y2, hy⟩ := h.y; obtain ⟨z1, z2, hz⟩ := h.z
  exact ⟨⟨x1, x2, fun x hx' y hy' z hz' => have p := hx x hx' y hy' z hz'; ⟨p.1, p.2.1, p.2.2.trans (l 0)⟩⟩,
    ⟨y1, y2, fun x hx' y hy' z hz' => have p := hy x hx' y hy' z hz'; ⟨p.1, p.2.1, p.2.2.trans (l 1)⟩⟩,
    ⟨z1, z2, fun x hx' y hy' z hz' => have p := hz x hx' y hy' z hz'; ⟨p.1, p.2.1, p.2.2.trans (l 2)⟩⟩⟩
theorem Bd.const (k : ℝ) (a b : Fin 3 → ℝ) : Bd (fun _ _ _ => k) a b (fun _ => 0) := by
  refine ⟨⟨fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩, ⟨fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩, ⟨fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩⟩ <;>
  · intro x _ y _ z _; exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, le_rfl⟩

/-- a polynomial of the list -/
theorem Bd.poly {p : List (List (List ℤ))} {a b : Fin 3 → ℝ} (d : InD a b) {c0 c1 c2 : ℝ} (h0 : ∀ x y z, D4 x y z → e3 (dx p) x y z ≤ c0)
    (h1 : ∀ x y z, D4 x y z → e3 (dy p) x y z ≤ c1) (h2 : ∀ x y z, D4 x y z → e3 (dz p) x y z ≤ c2) : Bd (e3 p) a b ![c0, c1, c2] := by
  choose fx hx using fun y z => e3_x p y z
  choose fy hy using fun x z => e3_y p x z
  choose fz hz using fun x y => e3_z p x y
  exact ⟨⟨fun x y z => fx y z x, _, fun x hx' y hy' z hz' => ⟨(hx y z x).1, (hx y z x).2, h0 _ _ _ (d x hx' y hy' z hz')⟩⟩,
    ⟨fun x y z => fy x z y, _, fun x hx' y hy' z hz' => ⟨(hy x z y).1, (hy x z y).2, h1 _ _ _ (d x hx' y hy' z hz')⟩⟩,
    ⟨fun x y z => fz x y z, _, fun x hx' y hy' z hz' => ⟨(hz x y z).1, (hz x y z).2, h2 _ _ _ (d x hx' y hy' z hz')⟩⟩⟩
theorem Bd.poly_neg {p : List (List (List ℤ))} {a b : Fin 3 → ℝ} (d : InD a b) {c0 c1 c2 : ℝ} (h0 : ∀ x y z, D4 x y z → e3 (neg3 (dx p)) x y z ≤ c0)
    (h1 : ∀ x y z, D4 x y z → e3 (neg3 (dy p)) x y z ≤ c1) (h2 : ∀ x y z, D4 x y z → e3 (neg3 (dz p)) x y z ≤ c2) : Bd (fun x y z => - e3 p x y z) a b ![c0, c1, c2] := by
  choose fx hx using fun y z => e3_x p y z
  choose fy hy using fun x z => e3_y p x z
  choose fz hz using fun x y => e3_z p x y
  exact ⟨⟨fun x y z => - fx y z x, fun x y z => - e3 (dx p) x y z, fun x hx' y hy' z hz' => ⟨(hx y z x).1.neg, (hx y z x).2.neg, (e3_neg _ _ _ _).symm.trans_le (h0 _ _ _ (d x hx' y hy' z hz'))⟩⟩,
    ⟨fun x y z => - fy x z y, fun x y z => - e3 (dy p) x y z, fun x hx' y hy' z hz' => ⟨(hy x z y).1.neg, (hy x z y).2.neg, (e3_neg _ _ _ _).symm.trans_le (h1 _ _ _ (d x hx' y hy' z hz'))⟩⟩,
    ⟨fun x y z => - fz x y z, fun x y z => - e3 (dz p) x y z, fun x hx' y hy' z hz' => ⟨(hz x y z).1.neg, (hz x y z).2.neg, (e3_neg _ _ _ _).symm.trans_le (h2 _ _ _ (d x hx' y hy' z hz'))⟩⟩⟩

/-- eight corners -/
def Cor (a b : Fin 3 → ℝ) (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  P (a 0) (a 1) (a 2) ∧ P (b 0) (a 1) (a 2) ∧ P (a 0) (b 1) (a 2) ∧ P (b 0) (b 1) (a 2) ∧ P (a 0) (a 1) (b 2) ∧ P (b 0) (a 1) (b 2) ∧ P (a 0) (b 1) (b 2) ∧ P (b 0) (b 1) (b 2)
theorem Cor.imp {a b : Fin 3 → ℝ} {P Q : ℝ → ℝ → ℝ → Prop} (h : Cor a b P) (f : ∀ x y z, P x y z → Q x y z) : Cor a b Q :=
  ⟨f _ _ _ h.1, f _ _ _ h.2.1, f _ _ _ h.2.2.1, f _ _ _ h.2.2.2.1, f _ _ _ h.2.2.2.2.1, f _ _ _ h.2.2.2.2.2.1, f _ _ _ h.2.2.2.2.2.2.1, f _ _ _ h.2.2.2.2.2.2.2⟩

theorem quarter (w : ℝ) : w * (1 - w) ≤ 1/4 := by nlinarith [sq_nonneg (w - 1/2)]
/-- a function whose values at the corners are at least the loss of the interpolation is nonnegative on the cell -/
theorem cell_nonneg {F : ℝ → ℝ → ℝ → ℝ} {a b C : Fin 3 → ℝ} (h : Bd F a b C) (hC : ∀ j, 0 ≤ C j)
    (hc : Cor a b fun x y z => C 0 / 8 * (b 0 - a 0)^2 + C 1 / 8 * (b 1 - a 1)^2 + C 2 / 8 * (b 2 - a 2)^2 ≤ F x y z)
    {x y z : ℝ} (hx : x ∈ Icc (a 0) (b 0)) (hy : y ∈ Icc (a 1) (b 1)) (hz : z ∈ Icc (a 2) (b 2)) : 0 ≤ F x y z := by
  have par {a b x : ℝ} (h : x ∈ Icc a b) : ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ x = (1 - w) * a + w * b := by
    have hs := h; rw [← segment_eq_Icc (h.1.trans h.2)] at hs
    obtain ⟨u, v, hu, hv, e, r⟩ := hs
    exact ⟨v, hv, by linarith, by rw [← r]; simp only [smul_eq_mul]; rw [show u = 1 - v by linarith]⟩
  obtain ⟨w0, p0, q0, rfl⟩ := par hx
  obtain ⟨w1, p1, q1, rfl⟩ := par hy
  obtain ⟨w2, p2, q2, rfl⟩ := par hz
  have ab : ∀ j, a j ≤ b j := by
    intro j; fin_cases j
    · exact hx.1.trans hx.2
    · exact hy.1.trans hy.2
    · exact hz.1.trans hz.2
  have t := chord3 (w := ![w0, w1, w2]) h ab (by intro j; fin_cases j <;> assumption) (by intro j; fin_cases j <;> assumption)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at t
  have l (c d w : ℝ) (hc : 0 ≤ c) : c / 2 * (d^2 * (w * (1 - w))) ≤ c / 8 * d^2 := by
    have := mul_le_mul_of_nonneg_left (quarter w) (mul_nonneg hc (sq_nonneg d)); nlinarith
  have l0 := l (C 0) (b 0 - a 0) w0 (hC 0)
  have l1 := l (C 1) (b 1 - a 1) w1 (hC 1)
  have l2 := l (C 2) (b 2 - a 2) w2 (hC 2)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  beta_reduce at c1 c2 c3 c4 c5 c6 c7 c8
  generalize hM : C 0 / 8 * (b 0 - a 0)^2 + C 1 / 8 * (b 1 - a 1)^2 + C 2 / 8 * (b 2 - a 2)^2 = M at c1 c2 c3 c4 c5 c6 c7 c8
  have m0 : 0 ≤ 1 - w0 := by linarith
  have m1 : 0 ≤ 1 - w1 := by linarith
  have m2 : 0 ≤ 1 - w2 := by linarith
  have av {u v w A B : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ 1 - w) (h1 : u ≤ A) (h2 : u ≤ B) : u ≤ (1 - w) * A + w * B := by nlinarith
  have k := av (v := 0) p0 m0 (av (v := 0) p1 m1 (av (v := 0) p2 m2 c1 c5) (av (v := 0) p2 m2 c3 c7)) (av (v := 0) p1 m1 (av (v := 0) p2 m2 c2 c6) (av (v := 0) p2 m2 c4 c8))
  unfold corners at t
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at t
  linarith
end P24.Curv
