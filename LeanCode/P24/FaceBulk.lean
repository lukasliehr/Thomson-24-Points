import P24.FaceBulkT
import P24.PriceCells
import P24.PriceFaceAll
/-!
# The prices of the faces: `FaceP` for the 33 tables
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.CaseGeometry P24.Price
/-! ### The cell of a point -/
theorem ed_cen : ∀ i < 15, ed i + hal i = cen i ∧ cen i + hal i = ed (i + 1) ∧ 0 < hal i := by decide +kernel
theorem ed_mono : ∀ j < 16, ∀ i ≤ j, ed i ≤ ed j := by decide +kernel
theorem ed_ends : ed 0 = 16448 ∧ ed 5 = 21600 ∧ ed 15 = 32440 := by decide +kernel
theorem step_ex {U : ℝ} {k : ℕ} (h1 : (ed k : ℝ) ≤ U) : ∀ n, k < n → U ≤ ed n → ∃ i, k ≤ i ∧ i < n ∧ (ed i : ℝ) ≤ U ∧ U ≤ ed (i + 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hk h
    rcases le_total (ed n : ℝ) U with g | g
    · exact ⟨n, by omega, by omega, g, h⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with q | q
      · obtain ⟨i, a, b, c⟩ := ih q g; exact ⟨i, a, by omega, c⟩
      · subst q; exact ⟨k, le_rfl, by omega, h1, h⟩
theorem cell_ex {u : ℝ} (h1 : 0.4112 ≤ u) (h2 : u ≤ 0.811) : ∃ i < 15, (∃ x : ℝ, |x| ≤ 1 ∧ un i x = u) ∧ (0.54 ≤ u → 5 ≤ i) ∧ (ed i : ℝ) ≤ 40000 * u ∧ 40000 * u ≤ ed (i + 1) := by
  obtain ⟨e0, e5, e15⟩ := ed_ends
  have key : ∃ i < 15, (0.54 ≤ u → 5 ≤ i) ∧ (ed i : ℝ) ≤ 40000 * u ∧ 40000 * u ≤ ed (i + 1) := by
    have t : 40000 * u ≤ ed 15 := by rw [e15]; norm_num at h2 ⊢; linarith
    rcases le_or_gt 0.54 u with g | g
    · obtain ⟨i, a, b, c⟩ := step_ex (U := 40000 * u) (k := 5) (by rw [e5]; norm_num at g ⊢; linarith) 15 (by norm_num) t
      exact ⟨i, b, fun _ => a, c⟩
    · obtain ⟨i, a, b, c⟩ := step_ex (U := 40000 * u) (k := 0) (by rw [e0]; norm_num at h1 ⊢; linarith) 15 (by norm_num) t
      exact ⟨i, b, fun k => absurd k (not_le.mpr g), c⟩
  obtain ⟨i, hi, a, b, c⟩ := key
  obtain ⟨p, q, r⟩ := ed_cen i hi
  have r' : (0:ℝ) < hal i := by exact_mod_cast r
  have p' : (ed i : ℝ) + hal i = cen i := by exact_mod_cast p
  have q' : (cen i : ℝ) + hal i = ed (i + 1) := by exact_mod_cast q
  refine ⟨i, hi, ⟨(40000 * u - cen i) / hal i, ?_, ?_⟩, a, b, c⟩
  · rw [abs_le, le_div_iff₀ r', div_le_iff₀ r']; constructor <;> linarith
  · rw [un]; field_simp; ring

/-! ### The lanes of a face -/
/-- content of a lane -/
def sL (T : T24.Price.Tb) (la lb lc h1 h2 h3 y1 y2 y3 : ℕ) (b i1 i2 i3 : ℕ) : ℕ :=
  ((la * e24 (P24.PC.ent tX i1 i2 i3) b 0 + (lb * e24 (P24.PC.ent tX i1 i2 i3) b 1 + lc * e24 (P24.PC.ent tX i1 i2 i3) b 2)) +
    (h1 * e24 (P24.PC.ent tY i1 i2 i3) b 0 + (h2 * e24 (P24.PC.ent tY i1 i2 i3) b 1 + h3 * e24 (P24.PC.ent tY i1 i2 i3) b 2))) +
   (l72 y1 (3 * i1 + b % 3) + (l72 y2 (3 * i2 + b / 3 % 3) + l72 y3 (3 * i3 + b / 9)))
theorem lanes_eq (T : T24.Price.Tb) (Y : List ℕ) (a b c : ℕ) : lanes T Y a b c =
    L4 (sL T (P24.PC.nth T.lam a) (P24.PC.nth T.lam b) (P24.PC.nth T.lam c) (T24.Price.hw T b c) (T24.Price.hw T c a) (T24.Price.hw T a b)
      (ord b c fun p q => P24.PC.nth Y (pix T.n p q)) (ord c a fun p q => P24.PC.nth Y (pix T.n p q)) (ord a b fun p q => P24.PC.nth Y (pix T.n p q))) := by
  unfold lanes TH1 TH2 TH3 TE1 TE2 TE3 BX BY
  rw [cut_eq shp_tX (by norm_num : 0 < 3), cut_eq shp_tX (by norm_num : 1 < 3), cut_eq shp_tX (by norm_num : 2 < 3),
    cut_eq shp_tY (by norm_num : 0 < 3), cut_eq shp_tY (by norm_num : 1 < 3), cut_eq shp_tY (by norm_num : 2 < 3), ax1_eq, ax2_eq, ax3_eq]
  simp only [r_add, r_mul, mul_L4, L4_add]
  rfl
/-- mean value of a function of one index -/
theorem wB_one (x : Fin 3 → ℝ) (l : ℕ → ℝ) : ∑ b ∈ range 27, wB x (jt 0 b) * l (b % 3) = ∑ j ∈ range 3, bB j (x 0) * l j ∧
    ∑ b ∈ range 27, wB x (jt 0 b) * l (b / 3 % 3) = ∑ j ∈ range 3, bB j (x 1) * l j ∧ ∑ b ∈ range 27, wB x (jt 0 b) * l (b / 9) = ∑ j ∈ range 3, bB j (x 2) * l j := by
  refine ⟨?_, ?_, ?_⟩
  · refine (sum_jt (by norm_num : 0 < 3) fun p => wB x p * l p.1).trans ?_
    have := sum_J3 (fun j => bB j (x 0) * l j) (fun j => bB j (x 1)) (fun j => bB j (x 2))
    rw [bB_sum, bB_sum, mul_one, mul_one] at this
    rw [← this]; exact sum_congr rfl fun p _ => by rw [wB]; ring
  · refine (sum_jt (by norm_num : 0 < 3) fun p => wB x p * l p.2.1).trans ?_
    have := sum_J3 (fun j => bB j (x 0)) (fun j => bB j (x 1) * l j) (fun j => bB j (x 2))
    rw [bB_sum, bB_sum, mul_one, one_mul] at this
    rw [← this]; exact sum_congr rfl fun p _ => by rw [wB]; ring
  · refine (sum_jt (by norm_num : 0 < 3) fun p => wB x p * l p.2.2).trans ?_
    have := sum_J3 (fun j => bB j (x 0)) (fun j => bB j (x 1)) (fun j => bB j (x 2) * l j)
    rw [bB_sum, bB_sum, one_mul, one_mul] at this
    rw [← this]; exact sum_congr rfl fun p _ => by rw [wB]; ring
/-- the sum over the 27 coefficients -/
theorem sL_sum (T : T24.Price.Tb) (la lb lc h1 h2 h3 y1 y2 y3 : ℕ) (i : Fin 3 → ℕ) (x : Fin 3 → ℝ) :
    ∑ b ∈ range 27, wB x (jt 0 b) * (sL T la lb lc h1 h2 h3 y1 y2 y3 b (i 0) (i 1) (i 2) : ℕ) =
      (la * bern (P24.PC.ent tX (i 0) (i 1) (i 2)) 0 x + (lb * bern (P24.PC.ent tX (i 0) (i 1) (i 2)) 1 x + lc * bern (P24.PC.ent tX (i 0) (i 1) (i 2)) 2 x)) +
      (h1 * bern (P24.PC.ent tY (i 0) (i 1) (i 2)) 0 x + (h2 * bern (P24.PC.ent tY (i 0) (i 1) (i 2)) 1 x + h3 * bern (P24.PC.ent tY (i 0) (i 1) (i 2)) 2 x)) +
      (∑ j ∈ range 3, bB j (x 0) * (l72 y1 (3 * i 0 + j) : ℕ) + (∑ j ∈ range 3, bB j (x 1) * (l72 y2 (3 * i 1 + j) : ℕ) + ∑ j ∈ range 3, bB j (x 2) * (l72 y3 (3 * i 2 + j) : ℕ))) := by
  rw [← (wB_one x fun j => ((l72 y1 (3 * i 0 + j) : ℕ) : ℝ)).1, ← (wB_one x fun j => ((l72 y2 (3 * i 1 + j) : ℕ) : ℝ)).2.1, ← (wB_one x fun j => ((l72 y3 (3 * i 2 + j) : ℕ) : ℝ)).2.2]
  simp only [bern, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [sL]; push_cast; ring
/-- one side -/
theorem side_low {T : T24.Price.Tb} (hT : T ∈ T24.Price.tbs) {C Y : List ℕ} (hy : ysOK T C Y = true) {a b : ℕ} (ha : a < T.n) (hb : b < T.n) {i : ℕ} (hi : i < 15) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ j ∈ range 3, bB j x * (l72 (ord a b fun p q => P24.PC.nth Y (pix T.n p q)) (3 * i + j) : ℕ) ≤ 2^66 + 2^62 * side T a b (un i x) := by
  obtain ⟨c, h1, h2, h3⟩ := side_poly hT hy ha hb
  have h := yOK_sound h1 h2 hi hx
  have e : uu (cen i) (hal i) x = un i x := rfl
  rw [e, ← h3] at h
  have s : ∑ j ∈ range 3, bB j x * ((l72 (ord a b fun p q => P24.PC.nth Y (pix T.n p q)) (3 * i + j) : ℕ) - 2^66 : ℝ) =
      ∑ j ∈ range 3, bB j x * (l72 (ord a b fun p q => P24.PC.nth Y (pix T.n p q)) (3 * i + j) : ℕ) - 2^66 := by
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, bB_sum, one_mul]
  rw [s] at h; linarith
theorem sL_lt (T : T24.Price.Tb) {A1 A2 A3 H1 H2 H3 y1 y2 y3 : ℕ} (la : A1 ≤ 2^40) (lb : A2 ≤ 2^40) (lc : A3 ≤ 2^40) (ha : H1 ≤ 2^45) (hb : H2 ≤ 2^45) (hc : H3 ≤ 2^45)
    (ys1 : ∀ e < 45, l72 y1 e < 2^67) (ys2 : ∀ e < 45, l72 y2 e < 2^67) (ys3 : ∀ e < 45, l72 y3 e < 2^67) :
    ∀ b < 27, ∀ i1 < 15, ∀ i2 < 15, ∀ i3 < 15, sL T A1 A2 A3 H1 H2 H3 y1 y2 y3 b i1 i2 i3 + 2^66 < 2^71 := by
  intro b hb27 i1 h1 i2 h2 i3 h3
  have p {A L e : ℕ} (hA : A ≤ L) (he : e < 2^24) : A * e ≤ L * 2^24 := Nat.mul_le_mul hA he.le
  have t1 := p la (e24_lt (P24.PC.ent tX i1 i2 i3) b 0); have t2 := p lb (e24_lt (P24.PC.ent tX i1 i2 i3) b 1); have t3 := p lc (e24_lt (P24.PC.ent tX i1 i2 i3) b 2)
  have t4 := p ha (e24_lt (P24.PC.ent tY i1 i2 i3) b 0); have t5 := p hb (e24_lt (P24.PC.ent tY i1 i2 i3) b 1); have t6 := p hc (e24_lt (P24.PC.ent tY i1 i2 i3) b 2)
  have t7 := ys1 _ (show 3 * i1 + b % 3 < 45 by omega); have t8 := ys2 _ (show 3 * i2 + b / 3 % 3 < 45 by omega); have t9 := ys3 _ (show 3 * i3 + b / 9 < 45 by omega)
  rw [sL]; clear la lb lc ha hb hc ys1 ys2 ys3 h1 h2 h3 hb27; norm_num at t1 t2 t3 t4 t5 t6 t7 t8 t9 ⊢; omega
theorem ord_y {Y : List ℕ} (h : y67 Y = true) (a b n : ℕ) {e : ℕ} (he : e < 45) : l72 (ord a b fun p q => P24.PC.nth Y (pix n p q)) e < 2^67 := by
  rw [ord, r_cnd]; split_ifs <;> exact y67_spec h _ he
theorem cstB_ge (T : T24.Price.Tb) (a b c w : ℕ) :
    3 * 2^66 + 2^23 * ((T24.Price.hw T b c : ℝ) + T24.Price.hw T c a + T24.Price.hw T a b) + (w : ℝ) * 2^62 / 10^9 ≤ (cstB T a b c w : ℕ) := by
  have U := upd_spec w (pw 62)
  rw [pw_c] at U
  rw [cstB]; simp only [r_add, r_mul]
  rw [Nat.cast_add, Nat.cast_add, sh_c, Nat.cast_mul]
  push_cast; linarith
/-- the lanes of one cell, in numbers -/
theorem face_low (T : T24.Price.Tb) {A1 A2 A3 H1 H2 H3 y1 y2 y3 B cov : ℕ} {i : Fin 3 → ℕ} {x : Fin 3 → ℝ} (hi : ∀ a, i a < 15) (hx : ∀ a, |x a| ≤ 1)
    (hs : ∀ b < 27, ∀ i1 < 15, ∀ i2 < 15, ∀ i3 < 15, sL T A1 A2 A3 H1 H2 H3 y1 y2 y3 b i1 i2 i3 + 2^66 < 2^71)
    (hL : lanesOK (L4 (sL T A1 A2 A3 H1 H2 H3 y1 y2 y3)) B cov = true) (bits : ∀ b < 27, cov.testBit (72 * ix b (i 0) (i 1) (i 2)) = false) {u v w W s1 s2 s3 : ℝ}
    (hC : CellsAt i x u v w)
    (S1 : ∑ j ∈ range 3, bB j (x 0) * (l72 y1 (3 * i 0 + j) : ℕ) ≤ 2^66 + 2^62 * s1) (S2 : ∑ j ∈ range 3, bB j (x 1) * (l72 y2 (3 * i 1 + j) : ℕ) ≤ 2^66 + 2^62 * s2)
    (S3 : ∑ j ∈ range 3, bB j (x 2) * (l72 y3 (3 * i 2 + j) : ℕ) ≤ 2^66 + 2^62 * s3)
    (K : 3 * 2^66 + 2^23 * ((H1 : ℝ) + H2 + H3) + W * 2^62 / 10^9 ≤ (B : ℕ)) :
    (W - 16 * 10^9) / 10^9 ≤ s1 + s2 + s3 + ((A1:ℝ) / 2^40 * angle u v w + (A2:ℝ) / 2^40 * angle v w u + (A3:ℝ) / 2^40 * angle w u v) -
      ((H1:ℝ) / 2^40 * (polyH u * hinge u v w) + (H2:ℝ) / 2^40 * (polyH v * hinge v w u) + (H3:ℝ) / 2^40 * (polyH w * hinge w u v)) := by
  have low : ∀ b ∈ range 27, wB x (jt 0 b) * ((B : ℝ) - 2^66) ≤ wB x (jt 0 b) * (sL T A1 A2 A3 H1 H2 H3 y1 y2 y3 b (i 0) (i 1) (i 2) : ℕ) := fun b hb => by
    refine mul_le_mul_of_nonneg_left ?_ (wB_nonneg hx _)
    have h1 := lanesOK_sound hs hL (mem_range.mp hb) (hi 0) (hi 1) (hi 2) (bits b (mem_range.mp hb))
    have h2 : (B : ℝ) ≤ ((sL T A1 A2 A3 H1 H2 H3 y1 y2 y3 b (i 0) (i 1) (i 2) + 2^66 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h2
    exact sub_le_iff_le_add.mpr h2
  have key := sum_le_sum low
  rw [← sum_mul, sum_jt (by norm_num : 0 < 3) (fun p => wB x p), wB_sum, one_mul, sL_sum] at key
  obtain ⟨gr, g1, g2, g3, g4, g5, g6⟩ := hC
  have n (k : ℕ) : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have k1 := mul_le_mul_of_nonneg_left g1 (n A1); have k2 := mul_le_mul_of_nonneg_left g2 (n A2); have k3 := mul_le_mul_of_nonneg_left g3 (n A3)
  have k4 := mul_le_mul_of_nonneg_left g4 (n H1); have k5 := mul_le_mul_of_nonneg_left g5 (n H2); have k6 := mul_le_mul_of_nonneg_left g6 (n H3)
  clear g1 g2 g3 g4 g5 g6 low hs hL bits gr
  refine le_of_mul_le_mul_right (a := (2:ℝ)^62) ?_ (by norm_num)
  have e1 : (W - 16 * 10^9) / 10^9 * 2^62 = W * 2^62 / 10^9 - 2^66 := by ring
  rw [e1]
  generalize W * 2^62 / 10^9 = Wt at *
  generalize (B : ℝ) = Br at *
  linarith
/-- **one face** -/
theorem face_ok {T : T24.Price.Tb} (hT : T ∈ T24.Price.tbs) {C Y : List ℕ} (hy : ysOK T C Y = true) (h67 : y67 Y = true) {f : T24.Price.Fc} (hf : f ∈ T.fcs) {l : List Rg}
    (h : faceOK T C Y f l = true) {u v w : ℝ} (hd : FaceDom u v w) : 0 < gram3 u v w ∧ ((f.w : ℝ) - 16 * 10^9) / 10^9 ≤ faceF T f.a f.b f.c u v w := by
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨w1, w2⟩, d1, d2, d3⟩ := hd
  obtain ⟨hL, hTr⟩ := r_bt.mp (show bt (lanesOK (lanes T Y f.a f.b f.c) (cstB T f.a f.b f.c f.w) (cover l)) (treesOK (mkF T C f.a f.b f.c f.w) l) = true from h)
  obtain ⟨i1, hi1, ⟨x1, hx1, rfl⟩, m1, a1, b1⟩ := cell_ex u1 u2
  obtain ⟨i2, hi2, ⟨x2, hx2, rfl⟩, m2, a2, b2⟩ := cell_ex v1 v2
  obtain ⟨i3, hi3, ⟨x3, hx3, rfl⟩, m3, a3, b3⟩ := cell_ex w1 w2
  have he : exm i1 i2 i3 = false := by
    refine Bool.eq_false_iff.mpr fun q => ?_
    unfold exm at q
    simp only [r_orb, r_bt, r_ble] at q
    rcases q with q | q | q
    · rcases d1 with d | d
      · have := m1 d; omega
      · have := m2 d; omega
    · rcases d2 with d | d
      · have := m1 d; omega
      · have := m3 d; omega
    · rcases d3 with d | d
      · have := m2 d; omega
      · have := m3 d; omega
  by_cases hg : ∃ g ∈ l, InR g i1 i2 i3
  · -- a tree of boxes
    obtain ⟨g, gl, ⟨p1, q1⟩, ⟨p2, q2⟩, p3, q3⟩ := hg
    have t := treesOK_mem hTr g gl
    obtain ⟨z1, z2, z3⟩ := tree_lt g.t t
    have lo {j i : ℕ} (hi : i < 15) (h : j ≤ i) : (ed j : ℝ) ≤ ed i := by exact_mod_cast ed_mono i (by omega) j h
    have up {j i : ℕ} (hj : j ≤ 15) (h : i < j) : (ed (i + 1) : ℝ) ≤ ed j := by exact_mod_cast ed_mono j (by omega) (i + 1) h
    exact box_face hT hy hf t ((lo hi1 p1).trans a1) (b1.trans (up (ed_le15 z1) q1)) ((lo hi2 p2).trans a2) (b2.trans (up (ed_le15 z2) q2))
      ((lo hi3 p3).trans a3) (b3.trans (up (ed_le15 z3) q3))
  · -- the lanes
    obtain ⟨na, nb, nc, -⟩ := fcs_sz hT hf
    have bits : ∀ b < 27, (cover l).testBit (72 * ix b i1 i2 i3) = false := fun b hb => Bool.eq_false_iff.mpr fun q => hg (cover_sound hb hi1 hi2 hi3 he hTr q)
    rw [lanes_eq] at hL
    have la := lam_le hT na; have lb := lam_le hT nb; have lc := lam_le hT nc
    have ha := hw_le hT nb nc; have hb := hw_le hT nc na; have hc := hw_le hT na nb
    have hs := sL_lt T la lb lc ha hb hc (fun e he => ord_y h67 f.b f.c T.n he) (fun e he => ord_y h67 f.c f.a T.n he) (fun e he => ord_y h67 f.a f.b T.n he)
    have C1 := cells ![i1, i2, i3] (by intro k; fin_cases k <;> assumption) he ![x1, x2, x3] (by intro k; fin_cases k <;> assumption)
    have S1 := side_low hT hy nb nc hi1 hx1
    have S2 := side_low hT hy nc na hi2 hx2
    have S3 := side_low hT hy na nb hi3 hx3
    have K := cstB_ge T f.a f.b f.c f.w
    exact ⟨C1.gram, face_low T (i := ![i1, i2, i3]) (x := ![x1, x2, x3]) (by intro k; fin_cases k <;> assumption) (by intro k; fin_cases k <;> assumption) hs hL bits C1 S1 S2 S3 K⟩
/-- **`FaceP` for the 33 tables** -/
theorem faceP : ∀ T ∈ T24.Price.tbs, FaceP T := by
  intro T hT f hf u v w hd
  obtain ⟨C, Y, hy, h67, hl⟩ := crt_all T hT
  obtain ⟨l, h⟩ := hl f hf
  exact face_ok hT hy h67 hf h hd
end P24.PriceCalc
