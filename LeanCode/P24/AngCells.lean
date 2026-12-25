import P24.AngVals

/-! # The two functions of an own variable and the angle sum on a cell -/
set_option linter.style.longLine false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv f13)
noncomputable section

/-- lower bounds for an angle and for `1/4 - E` at every point of a cell, own variable first -/
structure CellV (i j l : ℕ) : Prop where
  th : ∀ u v w, Wt u → Wt v → Wt w → cr u v w tl i j l ≤ 2^39 * angle (pt i u) (pt j v) (pt l w)
  en : ∀ u v w, Wt u → Wt v → Wt w → cr u v w el i j l ≤ 2^39 * (1/4 - Ef hu (pt i u) (pt j v) (pt l w)) + qd u * ((at' DE i : ℝ) / 64)
/-- lower bound for the angle sum -/
def CellS (i j l : ℕ) : Prop := ∀ u v w, Wt u → Wt v → Wt w →
  cr u v w (fun a b c => tv a b c + tv b c a + tv c a b) i j l + (qd u * ((at' DN i : ℝ) / 64) + qd v * ((at' DN j : ℝ) / 64) + qd w * ((at' DN l : ℝ) / 64)) ≤
    2^39 * Sa (pt i u) (pt j v) (pt l w)

theorem CellV.swap {i j l : ℕ} (h : CellV i j l) : CellV i l j := by
  refine ⟨fun u v w pu pv pw => ?_, fun u v w pu pv pw => ?_⟩
  · have := h.th u w v pu pw pv
    rw [cr_swap, angle_c]
    convert this using 1
    exact congrArg (fun F => cr u w v F i j l) (by funext a b c; exact tl_symm a c b)
  · have := h.en u w v pu pw pv
    have e : Ef hu (pt i u) (pt l v) (pt j w) = Ef hu (pt i u) (pt j w) (pt l v) := by unfold Ef nn; rw [Dl_c]; ring_nf
    rw [cr_swap, e]
    convert this using 1
    exact congrArg (fun F => cr u w v F i j l) (by funext a b c; exact el_symm a c b)
theorem CellS.rot {i j l : ℕ} (h : CellS i j l) : CellS j l i := by
  intro v w u hv hw hu
  have := h u v w hu hv hw
  rw [← Sa_rot]
  rw [cr_rot] at this
  have e : (fun b c a => tv a b c + tv b c a + tv c a b) = fun b c a => tv b c a + tv c a b + tv a b c := by funext b c a; ring
  rw [e] at this
  linarith
theorem CellS.swap {i j l : ℕ} (h : CellS i j l) : CellS i l j := by
  intro u w v hu hw hv
  have := h u v w hu hv hw
  have e1 : Sa (pt i u) (pt l w) (pt j v) = Sa (pt i u) (pt j v) (pt l w) := by
    unfold Sa; rw [angle_c (pt i u), angle_c (pt l w), angle_c (pt j v)]; ring
  have e2 : (fun a c b => tv a b c + tv b c a + tv c a b) = fun a b c => tv a b c + tv b c a + tv c a b := by
    funext a c b; rw [tv_symm a b c, tv_symm b c a, tv_symm c a b]; ring
  rw [e1]
  rw [cr_swap, e2] at this
  linarith

theorem own_cell {I J L : Nd} (hI : I ∈ ndL) (hJ : J ∈ ndL) (hL : L ∈ ndL) {h : ℕ} (c : CellR I.m J.m L.m I.iv h) (g : buds I J L h = true)
    (s : 8 ≤ J.m ∨ 8 ≤ L.m) (nd : AllN NodeOK I.m J.m L.m) : CellV I.m J.m L.m := by
  obtain ⟨g1, g2⟩ := buds_real hI hJ hL g
  have bd {N : Nd} (hN : N ∈ ndL) : N.m < 25 := (ivs_mem.mp (m_mem hN)).1
  have b1 := bd hI; have b2 := bd hJ; have b3 := bd hL
  have mi := (ivr hI).2.2.2.2.2.2.le; have mj := (ivr hJ).2.2.2.2.2.2.le; have ml := (ivr hL).2.2.2.2.2.2.le
  have q {C D u : ℝ} (hC : 0 ≤ C) : C / 2 * (D^2 * (u * (1 - u))) ≤ C / 8 * D^2 := by
    have := mul_le_mul_of_nonneg_left (quarter u) (mul_nonneg hC (sq_nonneg D)); nlinarith
  have lowr {a b c : ℕ} (ha : a = I.m ∨ a = I.m+1) (hb : b = J.m ∨ b = J.m+1) (hc : c = L.m ∨ c = L.m+1) :=
    low_real (n := a) (q := b) (r := c) (by omega) (by omega) (by omega) (by omega)
  have e := (quad_real hI).2.1
  have r0 := hc_nn h 0; have r1 := hc_nn h 13; have r2 := hc_nn h 26; have r3 := hc_nn h 39; have r4 := hc_nn h 52; have r5 := hc_nn h 65
  have ca := c.ang; have ce := c.en
  have eta0 : 0 ≤ (I.eta : ℝ)/64 := by positivity
  clear c g hI hJ hL
  generalize hc' h 0 = c0 at *; generalize hc' h 13 = c1 at *; generalize hc' h 26 = c2 at *
  generalize hc' h 39 = c3 at *; generalize hc' h 52 = c4 at *; generalize hc' h 65 = c5 at *
  generalize (I.eta : ℝ)/64 = η at *
  generalize I.m = i at *; generalize J.m = j at *; generalize L.m = l at *
  constructor
  · intro u v w pu pv pw
    have t := chord_cr ca mi mj ml pu pv pw
    have m := cr_mono (i := i) (j := j) (l := l) pu pv pw (F := tl) (G := fun a b c => 2^39 * angle (xn a) (xn b) (xn c) +
      -(2^36 * ((xn (i+1) - xn i)^2 * c0 + (xn (j+1) - xn j)^2 * c1 + (xn (l+1) - xn l)^2 * c2))) fun a b c ha hb hc => by
        have k1 := (nd a b c ha hb hc).1
        have k2 : _ ≤ (corr (nva a).t (pos b c) : ℝ) := g1 a b c ha hb hc
        have k3 := (lowr ha hb hc).1
        show tl a b c ≤ _ + _
        linarith
    rw [cr_add, cr_const, cr_mul] at m
    have q0 := q (D := xn (i+1) - xn i) (u := u) ‹0 ≤ c0›
    have q1 := q (D := xn (j+1) - xn j) (u := v) ‹0 ≤ c1›
    have q2 := q (D := xn (l+1) - xn l) (u := w) ‹0 ≤ c2›
    linarith
  · intro u v w pu pv pw
    have t := chord_cr ce mi mj ml pu pv pw
    have m := cr_mono (i := i) (j := j) (l := l) pu pv pw (F := el) (G := fun a b c => 2^39 * (-Ef hu (xn a) (xn b) (xn c)) + (2^39 * (1/4) +
      -(2^36 * ((xn (i+1) - xn i)^2 * max (c3 - η) 0 + (xn (j+1) - xn j)^2 * c4 + (xn (l+1) - xn l)^2 * c5)))) fun a b c ha hb hc => by
        have k1 := (nd a b c ha hb hc).2
        have k2 : _ ≤ (corr (nva a).e (pos b c) : ℝ) := g2 a b c ha hb hc
        have k3 := (lowr ha hb hc).2
        show el a b c ≤ _ + (_ + _)
        linarith
    rw [cr_add, cr_const, cr_mul] at m
    have q1 := q (D := xn (j+1) - xn j) (u := v) ‹0 ≤ c4›
    have q2 := q (D := xn (l+1) - xn l) (u := w) ‹0 ≤ c5›
    have e' := mul_le_mul_of_nonneg_left e pu.q0
    have z : c3 * qd u - max (c3 - η) 0 ≤ η * qd u := by
      have a0 := pu.q0; have a1 := pu.q1
      rcases max_cases (c3 - η) 0 with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r] <;> nlinarith
    have z' := mul_le_mul_of_nonneg_left z (sq_nonneg (xn (i+1) - xn i))
    have r : c3 / 2 * ((xn (i+1) - xn i)^2 * (u * (1 - u))) = (xn (i+1) - xn i)^2 * (c3 * qd u) / 8 := by unfold qd; ring
    rw [r] at t
    linarith
end
end P24.Ang
