import P24.AngCell

/-! # Interpolation on a cell: one angle, one edge function, the angle sum -/
set_option linter.style.longLine false
namespace P24.Ang
open P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv)
noncomputable section

/-- average over the eight corners, by the numbers of the nodes -/
def cr (u v w : ℝ) (F : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : ℝ :=
  (1 - u) * ((1 - v) * ((1 - w) * F i j l + w * F i j (l+1)) + v * ((1 - w) * F i (j+1) l + w * F i (j+1) (l+1))) +
  u * ((1 - v) * ((1 - w) * F (i+1) j l + w * F (i+1) j (l+1)) + v * ((1 - w) * F (i+1) (j+1) l + w * F (i+1) (j+1) (l+1)))
theorem cr_rot (u v w : ℝ) (F : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : cr u v w F i j l = cr v w u (fun b c a => F a b c) j l i := by unfold cr; ring
theorem cr_swap (u v w : ℝ) (F : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : cr u v w F i j l = cr u w v (fun a c b => F a b c) i l j := by unfold cr; ring
theorem cr_add (u v w : ℝ) (F G : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : cr u v w (fun a b c => F a b c + G a b c) i j l = cr u v w F i j l + cr u v w G i j l := by unfold cr; ring
theorem cr_mul (u v w k : ℝ) (F : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : cr u v w (fun a b c => k * F a b c) i j l = k * cr u v w F i j l := by unfold cr; ring
theorem cr_const (u v w k : ℝ) (i j l : ℕ) : cr u v w (fun _ _ _ => k) i j l = k := by unfold cr; ring
theorem cr_x (u v w : ℝ) (f : ℕ → ℝ) (i j l : ℕ) : cr u v w (fun a _ _ => f a) i j l = (1 - u) * f i + u * f (i+1) := by unfold cr; ring
theorem cr_y (u v w : ℝ) (f : ℕ → ℝ) (i j l : ℕ) : cr u v w (fun _ b _ => f b) i j l = (1 - v) * f j + v * f (j+1) := by unfold cr; ring
theorem cr_z (u v w : ℝ) (f : ℕ → ℝ) (i j l : ℕ) : cr u v w (fun _ _ c => f c) i j l = (1 - w) * f l + w * f (l+1) := by unfold cr; ring

/-- weights -/
structure Wt (u : ℝ) : Prop where
  lo : 0 ≤ u
  hi : u ≤ 1
theorem Wt.co {u : ℝ} (h : Wt u) : 0 ≤ 1 - u := sub_nonneg.mpr h.hi

theorem mix {u a b c d : ℝ} (h : Wt u) (h0 : 1 - u ≠ 0 → a ≤ c) (h1 : u ≠ 0 → b ≤ d) : (1 - u) * a + u * b ≤ (1 - u) * c + u * d := by
  have k {t p q : ℝ} (ht : 0 ≤ t) (h : t ≠ 0 → p ≤ q) : t * p ≤ t * q := by
    by_cases e : t = 0
    · rw [e]; simp
    · exact mul_le_mul_of_nonneg_left (h e) ht
  exact add_le_add (k h.co h0) (k h.lo h1)
/-- corners with weight zero do not count -/
theorem cr_mono' {u v w : ℝ} (hu : Wt u) (hv : Wt v) (hw : Wt w) {F G : ℕ → ℕ → ℕ → ℝ} {i j l : ℕ}
    (h : ∀ a b c, (a = i ∧ 1 - u ≠ 0 ∨ a = i+1 ∧ u ≠ 0) → (b = j ∧ 1 - v ≠ 0 ∨ b = j+1 ∧ v ≠ 0) → (c = l ∧ 1 - w ≠ 0 ∨ c = l+1 ∧ w ≠ 0) → F a b c ≤ G a b c) :
    cr u v w F i j l ≤ cr u v w G i j l := by
  unfold cr
  refine mix hu (fun a => mix hv (fun b => mix hw (fun c => ?_) (fun c => ?_)) (fun b => mix hw (fun c => ?_) (fun c => ?_)))
    (fun a => mix hv (fun b => mix hw (fun c => ?_) (fun c => ?_)) (fun b => mix hw (fun c => ?_) (fun c => ?_))) <;>
  · refine h _ _ _ ?_ ?_ ?_ <;> first | exact .inl ⟨rfl, by assumption⟩ | exact .inr ⟨rfl, by assumption⟩
theorem cr_mono {u v w : ℝ} (hu : Wt u) (hv : Wt v) (hw : Wt w) {F G : ℕ → ℕ → ℕ → ℝ} {i j l : ℕ}
    (h : ∀ a b c, (a = i ∨ a = i+1) → (b = j ∨ b = j+1) → (c = l ∨ c = l+1) → F a b c ≤ G a b c) : cr u v w F i j l ≤ cr u v w G i j l :=
  cr_mono' hu hv hw fun a b c ha hb hc => h a b c (ha.imp And.left And.left) (hb.imp And.left And.left) (hc.imp And.left And.left)

/-- point of an interval -/
def pt (i : ℕ) (u : ℝ) : ℝ := (1 - u) * xn i + u * xn (i+1)
theorem corners_cr (u v w : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (i j l : ℕ) :
    corners (lo3 i j l) (hi3 i j l) ![u, v, w] F = cr u v w (fun a b c => F (xn a) (xn b) (xn c)) i j l := by
  simp [corners, cr, lo3, hi3]

/-- `Σ C_k Δ_k² u_k (1 - u_k) / 2` -/
theorem chord_cr {F : ℝ → ℝ → ℝ → ℝ} {i j l : ℕ} {c0 c1 c2 u v w : ℝ} (h : Bd F (lo3 i j l) (hi3 i j l) ![c0, c1, c2])
    (hi : xn i ≤ xn (i+1)) (hj : xn j ≤ xn (j+1)) (hl : xn l ≤ xn (l+1)) (hu : Wt u) (hv : Wt v) (hw : Wt w) :
    cr u v w (fun a b c => F (xn a) (xn b) (xn c)) i j l - (c0 / 2 * ((xn (i+1) - xn i)^2 * (u * (1 - u))) + c1 / 2 * ((xn (j+1) - xn j)^2 * (v * (1 - v)))
      + c2 / 2 * ((xn (l+1) - xn l)^2 * (w * (1 - w)))) ≤ F (pt i u) (pt j v) (pt l w) := by
  have t := chord3 (w := ![u, v, w]) h (by intro k; fin_cases k <;> assumption) (by intro k; fin_cases k <;> [exact hu.lo; exact hv.lo; exact hw.lo])
    (by intro k; fin_cases k <;> [exact hu.hi; exact hv.hi; exact hw.hi])
  rw [corners_cr] at t
  simpa [lo3, hi3, pt] using t

/-- the angle sum of a face -/
def Sa (x y z : ℝ) : ℝ := angle x y z + angle y z x + angle z x y
theorem angle_c (x y z : ℝ) : angle x y z = angle x z y := by unfold angle; rw [mul_comm z y, mul_comm (1 - z^2)]
theorem Sa_rot (x y z : ℝ) : Sa x y z = Sa y z x := by unfold Sa; ring
theorem Dl_rot (x y z : ℝ) : Dl y z x = Dl x y z := by unfold Dl; ring

theorem InD.rot {i j l : ℕ} (d : InD (lo3 i j l) (hi3 i j l)) : InD (lo3 j l i) (hi3 j l i) := fun y hy z hz x hx => D4_rot (d x hx y hy z hz)

/-- second derivative of the angle sum in its first variable -/
def Sc (x y z : ℝ) : ℝ := -((y + z) * Dl x y z - nn x y z * (y*z - x) * (1 + x)) / ((1 + x)^2 * √(Dl x y z)^3)
theorem Bd_sum {i j l : ℕ} (d : InD (lo3 i j l) (hi3 i j l)) {n0 n1 n2 : ℝ}
    (h0 : ∀ x ∈ Icc (xn i) (xn (i+1)), ∀ y ∈ Icc (xn j) (xn (j+1)), ∀ z ∈ Icc (xn l) (xn (l+1)), Sc x y z ≤ -n0)
    (h1 : ∀ x ∈ Icc (xn i) (xn (i+1)), ∀ y ∈ Icc (xn j) (xn (j+1)), ∀ z ∈ Icc (xn l) (xn (l+1)), Sc y z x ≤ -n1)
    (h2 : ∀ x ∈ Icc (xn i) (xn (i+1)), ∀ y ∈ Icc (xn j) (xn (j+1)), ∀ z ∈ Icc (xn l) (xn (l+1)), Sc z x y ≤ -n2) :
    Bd Sa (lo3 i j l) (hi3 i j l) ![-n0, -n1, -n2] := by
  have key {x y z : ℝ} (q : D4 x y z) : HasDerivAt (fun t => Sa t y z) (-nn x y z / ((1 + x) * √(Dl x y z))) x ∧
      HasDerivAt (fun t => -nn t y z / ((1 + t) * √(Dl t y z))) (Sc x y z) x := by
    have p := Dl_pos q
    have a := q.abs
    have xp : 0 < 1 - x^2 := by have := a.1; nlinarith
    have yp : 0 < 1 - y^2 := by have := a.2.1; nlinarith
    have zp : 0 < 1 - z^2 := by have := a.2.2; nlinarith
    exact ⟨dSum xp yp zp p, ddSum (by have := a.1; have := neg_abs_le x; intro e; nlinarith) p⟩
  refine ⟨⟨fun x y z => -nn x y z / ((1 + x) * √(Dl x y z)), Sc, fun x hx y hy z hz => ?_⟩,
    ⟨fun x y z => -nn y z x / ((1 + y) * √(Dl y z x)), fun x y z => Sc y z x, fun x hx y hy z hz => ?_⟩,
    ⟨fun x y z => -nn z x y / ((1 + z) * √(Dl z x y)), fun x y z => Sc z x y, fun x hx y hy z hz => ?_⟩⟩
  · have k := key (d x hx y hy z hz); exact ⟨k.1, k.2, h0 x hx y hy z hz⟩
  · have k := key (D4_rot (d x hx y hy z hz))
    refine ⟨?_, k.2, h1 x hx y hy z hz⟩
    have e : (fun t => Sa x t z) = fun t => Sa t z x := by funext t; exact Sa_rot x t z
    rw [e]; exact k.1
  · have k := key (D4_rot (D4_rot (d x hx y hy z hz)))
    refine ⟨?_, k.2, h2 x hx y hy z hz⟩
    have e : (fun t => Sa x y t) = fun t => Sa t x y := by funext t; exact (Sa_rot t x y).symm
    rw [e]; exact k.1
end
end P24.Ang
