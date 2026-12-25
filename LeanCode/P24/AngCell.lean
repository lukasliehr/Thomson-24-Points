import P24.AngIv
import P24.AngVal
import P24.CurvEnd
import P24.CurvCorner

/-! # One cell of the tables: the corner test with the interval data -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv MM K4 f13)

theorem D4_rot {x y z : ℝ} (d : D4 x y z) : D4 y z x := by
  rcases d with ⟨h1, h2, h3⟩|⟨h1, h2, h3⟩|⟨h1, h2, h3⟩|⟨h1, h2, h3⟩
  · exact Or.inl ⟨h2, h3, h1⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h3, h1⟩))
  · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, h1⟩))

/-- hints as real numbers -/
noncomputable def hc' (h i : ℕ) : ℝ := (f13 h i : ℝ) / 64
theorem hc_nn (h i : ℕ) : 0 ≤ hc' h i := by unfold hc'; positivity

theorem ivr {N : Nd} (hN : N ∈ ndL) : (N.iv.x0 : ℝ)/10000 = xn N.m ∧ (N.iv.x1 : ℝ)/10000 = xn (N.m+1) ∧ (N.iv.w : ℝ)/10000^2 = (xn (N.m+1) - xn N.m)^2 ∧
    N.iv.x0 ≤ 10000 ∧ N.iv.x1 ≤ 10000 ∧ N.iv.w ≤ 2^28 ∧ xn N.m < xn (N.m+1) := by
  obtain ⟨e0, e1, e2⟩ := iv_x hN
  have X := X_mono N.m (m_mem hN)
  have r0 : (N.iv.x0 : ℝ) = at' T24.One.X N.m := by exact_mod_cast e0
  have r1 : (N.iv.x1 : ℝ) = at' T24.One.X (N.m+1) := by exact_mod_cast e1
  have r2 : (N.iv.w : ℝ) = (at' T24.One.X (N.m+1) - at' T24.One.X N.m)^2 := by exact_mod_cast e2
  have lt : (at' T24.One.X N.m : ℝ) < at' T24.One.X (N.m+1) := by exact_mod_cast X.2.1
  refine ⟨by rw [r0]; rfl, by rw [r1]; rfl, by rw [r2]; unfold xn; ring, by omega, by omega, ?_, by unfold xn; linarith⟩
  have : (N.iv.w : ℤ) ≤ 4000^2 := by rw [e2]; exact pow_le_pow_left₀ (by omega) (by omega) 2
  have : N.iv.w ≤ 4000^2 := by exact_mod_cast this
  exact this.trans (by norm_num)

/-- the box of three intervals -/
noncomputable def lo3 (i j l : ℕ) : Fin 3 → ℝ := ![xn i, xn j, xn l]
noncomputable def hi3 (i j l : ℕ) : Fin 3 → ℝ := ![xn (i+1), xn (j+1), xn (l+1)]
/-- the result for one function, with the hints that start at bit `s` -/
def CellR (i j l : ℕ) (I : Iv) (h : ℕ) : Prop :=
  CellOK hu (lo3 i j l) (hi3 i j l) (hc' h 0) (hc' h 13) (hc' h 26) (hc' h 39) (hc' h 52) (hc' h 65) ((Iv.v I : ℝ)/2^8)

theorem cell_real {I J L : Nd} (hI : I ∈ ndL) (hJ : J ∈ ndL) (hL : L ∈ ndL) {h : ℕ} (g : T24.Curv.cell K4 I.iv J.iv L.iv h = true)
    (d : InD (lo3 I.m J.m L.m) (hi3 I.m J.m L.m)) :
    CellR I.m J.m L.m I.iv (Nat.shiftRight h 12) ∧ CellR J.m L.m I.m J.iv (Nat.shiftRight h 90) ∧ CellR L.m I.m J.m L.iv (Nat.shiftRight h 168) := by
  unfold T24.Curv.cell at g
  beta_reduce at g
  obtain ⟨hR, g⟩ := both_iff.mp g
  obtain ⟨ga, gb⟩ := both_iff.mp g
  obtain ⟨g1, g2⟩ := both_iff.mp ga
  obtain ⟨g3, g4⟩ := both_iff.mp gb
  obtain ⟨c0, c1⟩ := both_iff.mp g1
  obtain ⟨c2, c3⟩ := both_iff.mp g2
  obtain ⟨c4, c5⟩ := both_iff.mp g3
  obtain ⟨c6, c7⟩ := both_iff.mp g4
  clear g ga gb g1 g2 g3 g4
  generalize Nat.land h 4095 = R at *
  have R1 : R ≤ 3072 := Nat.le_of_ble_eq_true hR
  have R2 : R ≤ 2^12 := R1.trans (by norm_num)
  obtain ⟨xi, xi', wi, li, li', ui, mi⟩ := ivr hI
  obtain ⟨xj, xj', wj, lj, lj', uj, mj⟩ := ivr hJ
  obtain ⟨xl, xl', wl, ll, ll', ul, ml⟩ := ivr hL
  have k0 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li lj ll ui uj ul rfl c0
  have k1 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li' lj ll ui uj ul rfl c1
  have k2 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li lj' ll ui uj ul rfl c2
  have k3 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li' lj' ll ui uj ul rfl c3
  have k4 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li lj ll' ui uj ul rfl c4
  have k5 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li' lj ll' ui uj ul rfl c5
  have k6 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li lj' ll' ui uj ul rfl c6
  have k7 := corner_real (ivOK hI) (ivOK hJ) (ivOK hL) R2 li' lj' ll' ui uj ul rfl c7
  clear c0 c1 c2 c3 c4 c5 c6 c7 hR
  unfold Own at k0 k1 k2 k3 k4 k5 k6 k7
  rw [wi, wj, wl] at k0 k1 k2 k3 k4 k5 k6 k7
  rw [xi, xj, xl] at k0; rw [xi', xj, xl] at k1; rw [xi, xj', xl] at k2; rw [xi', xj', xl] at k3
  rw [xi, xj, xl'] at k4; rw [xi', xj, xl'] at k5; rw [xi, xj', xl'] at k6; rw [xi', xj', xl'] at k7
  have r1 : (R:ℝ)/2^12 ≤ 3/4 := by have : (R:ℝ) ≤ 3072 := by exact_mod_cast R1
                                   rw [div_le_iff₀ (by positivity)]; linarith
  have d0 : D4 (xn I.m) (xn J.m) (xn L.m) := d _ ⟨le_rfl, mi.le⟩ _ ⟨le_rfl, mj.le⟩ _ ⟨le_rfl, ml.le⟩
  have r0 : (0:ℝ) < (R:ℝ)/2^12 := by
    rcases Nat.eq_zero_or_pos R with z | z
    · exfalso
      have a := k0.1.ax
      rw [z] at a
      have p := Dl_pos d0
      have x1 : 0 < 1 + xn I.m := by have := d0.abs.1.1; linarith
      have v : (0:ℝ) < (I.iv.v : ℝ)/2^9 := by have : (0:ℝ) < I.iv.v := by exact_mod_cast (sz hI).2.2.2.2
                                              positivity
      have q : 0 < (I.iv.v : ℝ)/2^9 * ((1 + xn I.m)^2 * Dl (xn I.m) (xn J.m) (xn L.m)^2) := by positivity
      have s : 0 ≤ (xn (I.m+1) - xn I.m)^2 + (xn (J.m+1) - xn J.m)^2 + (xn (L.m+1) - xn L.m)^2 := by positivity
      have s' := mul_nonneg v.le s
      norm_num at a
      linarith
    · have : (0:ℝ) < R := by exact_mod_cast z
      positivity
  refine ⟨?_, ?_, ?_⟩
  · exact cellOK (o := ivOK hI) (r := (R:ℝ)/2^12) (h_ok hI) d ⟨k0.1, k1.1, k2.1, k3.1, k4.1, k5.1, k6.1, k7.1⟩
      (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) r0 r1
  · exact cellOK (o := ivOK hJ) (r := (R:ℝ)/2^12) (a := lo3 J.m L.m I.m) (b := hi3 J.m L.m I.m) (h_ok hJ) (fun x hx y hy z hz => D4_rot (d z hz x hx y hy))
      ⟨k0.2.1, k2.2.1, k4.2.1, k6.2.1, k1.2.1, k3.2.1, k5.2.1, k7.2.1⟩ (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) r0 r1
  · exact cellOK (o := ivOK hL) (r := (R:ℝ)/2^12) (a := lo3 L.m I.m J.m) (b := hi3 L.m I.m J.m) (h_ok hL) (fun x hx y hy z hz => D4_rot (D4_rot (d y hy z hz x hx)))
      ⟨k0.2.2, k4.2.2, k1.2.2, k5.2.2, k2.2.2, k6.2.2, k3.2.2, k7.2.2⟩ (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) (hc_nn _ _) r0 r1
end P24.Ang
