import P24.PriceBern
import P24.PriceLeafS
/-!
# Soundness of the check of one cell
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.Curv P24.CaseGeometry
open MvPolynomial (X C)

/-- `SH Q H(u_1)(1 + u_1 - u_2 - u_3)` alone -/
theorem G1_rp {u1 u2 u3 : Pol} {a1 a2 a3 : ℕ} (k1 : Uv u1 a1) (k2 : Uv u2 a2) (k3 : Uv u3 a3) :
    Rp 7 (GsP u1 u2 u3 1 0 0) (Nat.sub (Nat.add (Gp a1 a2 a3) (of 7)) (Gn a1 a2 a3)) ∧ Bd (GsP u1 u2 u3 1 0 0) 7 (6 * (2^45*(1344*10^41))) := by
  obtain ⟨a, _, c⟩ := Gs_rp k1 k2 k3 (l1 := 1) (l2 := 0) (l3 := 0) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, c⟩
  simp only [r_add, r_mul, r_sub, one_mul, zero_mul, add_zero] at a
  exact a
theorem rsE_ba {t G : Pol} {T N z : ℕ} (ht : Rp 3 t T) (hG : Rp 7 G N) (bt : Bd t 3 (2^48)) (bG : Bd G 7 (6 * (2^45*(1344*10^41)))) (hz : Gd 26 z) :
    Ba 10 (C ((SQ : ℕ) : ℤ) * Tp 26 z + t * G) (rsE T N z) := by
  have b2 : Bd (Tp 26 z) 3 (20 * 2^25) := Tp_bd (by norm_num) z
  have h := hz.unp (by norm_num) (by norm_num)
  have k := ht.mul hG bt bG (by norm_num)
  rw [rsE]; simp only [r_add, r_sub, r_shl, r_mul, of_eq]
  refine Ba.of_sub (by norm_num) ((((Bd.c SQ).mul b2).add (bt.mul bG)).mono (by norm_num) le_rfl) (by unfold SQ SH; rw [r_mul, QQ_eq]; norm_num) ?_
  rw [Rp] at h k; push_cast; rw [h, k]
  simp only [map_add, map_mul, ev_C]
  ring
theorem kE_spec {uR m e nG R L : ℕ} (hu : 0 < uR) (hL : na 10 R = L) : (L + 5 * m * nG * e / (8 * uR) : ℝ) ≤ (kE uR m e nG R : ℕ) * SQ := by
  have := div_err (a := L) (b := 5 * m * nG * e) (u := 8 * uR) (d := SQ) (by omega) SQ_pos
  rw [kE]; simp only [r_mul, r_add, r_div, hL]
  push_cast at this ⊢; exact this
theorem hE_alg {S H Dx G T q R L m nG e U k : ℝ} (S0 : 0 < S) (hG : 2^22 * H * S = Dx * G) (hD : |Dx - T| ≤ 5 * e / (8 * U) * T) (T0 : 0 < T) (Tm : T ≤ m) (Gb : |G| ≤ nG) (U0 : 0 < U) (e0 : 0 ≤ e)
    (hR : R = S * q + T * G) (Rb : |R| ≤ L) (hk : L + 5 * m * nG * e / (8 * U) ≤ k * S) : 2^22 * H + q ≤ k := by
  have b1 : |(Dx - T) * G| ≤ 5 * m * nG * e / (8 * U) := by
    rw [abs_mul]
    refine (mul_le_mul (hD.trans (mul_le_mul_of_nonneg_left Tm (by positivity))) Gb (abs_nonneg _) (mul_nonneg (by positivity) (T0.le.trans Tm))).trans (le_of_eq (by ring))
  have : (2^22 * H + q) * S ≤ k * S := by
    have e1 : (2^22 * H + q) * S = R + (Dx - T) * G := by rw [hR]; linear_combination hG
    rw [e1]; linarith [le_abs_self R, le_abs_self ((Dx - T) * G)]
  exact le_of_mul_le_mul_right this S0
theorem castadd (a b : ℕ) : ((Nat.add a b : ℕ) : ℝ) = a + b := Nat.cast_add a b
theorem and_m26 (q : ℕ) : q &&& 67108863 = q % 2^26 := Nat.and_two_pow_sub_one_eq_mod q 26
theorem q0_alg {a r θ : ℝ} (h : a ≤ r + 33554432) (ac : r * 2^22 / 2^44 ≤ θ) : a - 2^(26 - 1) ≤ 2^22 * θ := by
  rw [div_le_iff₀ (by norm_num)] at ac
  norm_num at ac ⊢
  linarith
theorem tsub_c (a b : ℕ) : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by
  rw [← Nat.cast_add]; exact Nat.cast_le.mpr le_tsub_add
theorem an0_eq (q b s : ℕ) (hb : b = 33554432) (hs : s = 22) : an0 q = (q % 2^26 - b) * 2^s := by
  have h : Nat.land q 67108863 = q % 2^26 := and_m26 q
  subst hb hs
  unfold an0
  rw [h]
  exact r_shl _ _
theorem q0_le {q : ℕ} {θ : ℝ} (ac : ((an0 q : ℕ) : ℝ) / 2^44 ≤ θ) : ((q % 2^26 : ℕ) : ℝ) - 2^(26 - 1) ≤ 2^22 * θ := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 33554432 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 22 := ⟨_, rfl⟩
  rw [an0_eq q b s hb hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hs] at ac
  have := tsub_c (q % 2^26) b
  refine q0_alg (r := ((q % 2^26 - b : ℕ) : ℝ)) ?_ ac
  refine this.trans (le_of_eq ?_)
  rw [hb, Nat.cast_ofNat]
/-- the angle at the vertex 1 and the hinge term of the edge 1 on a cell -/
theorem cell1_sound {c1 c2 c3 r1 r2 r3 : ℕ} (hc1 : c1 + r1 < 40000) (hc2 : c2 + r2 < 40000) (hc3 : c3 + r3 < 40000) {hT q g : ℕ} {ℓ μ : ℕ → ℕ} (hq : Gd 26 q) (hg : Gd 26 g)
    (hℓ : ∀ β < 81, ℓ β < 2^24) (hμ : ∀ β < 81, μ β < 2^24) (h : cell1 c1 c2 c3 r1 r2 r3 hT q g (ln 72 81 ℓ) (ln 72 81 μ) = true) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    0 < Db c1 c2 c3 r1 r2 r3 x ∧ ∀ j < 3,
      ∑ b ∈ range 27, wB x (jt j b) * ℓ (27 * j + b) ≤ 2^22 * angle (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) ∧
      ∑ b ∈ range 27, wB x (jt j b) * μ (27 * j + b) ≤ 2^22 * (2 - hE (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2))) := by
  have v1 := uv1 hc1 hc2 hc3; have v2 := uv2 hc1 hc2 hc3; have v3 := uv3 hc1 hc2 hc3
  rw [cell1, r_bt] at h
  obtain ⟨ha, h⟩ := h
  obtain ⟨t, V, p1, p2, p3, T, bt, ht, hV, h1, h2, h3, h0, h5, -, h⟩ := box_sound hc1 hc2 hc3 (by norm_num) (by norm_num) (by norm_num) h
  beta_reduce at h
  rw [r_bt] at h
  obtain ⟨hA, hE'⟩ := h
  have bt' : Bd t 3 (2^48) := bt.mono le_rfl (by norm_num)
  obtain ⟨hN, bN⟩ := nuA_rp hc1 hc2 hc3 (l1 := 1) (l2 := 0) (l3 := 0) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
  have bV := Vv_bd hc1 hc2 hc3
  have BN := Ba.of_rp (by norm_num) hN bN (by norm_num)
  have BR := rsA_ba (wd := 26) (kp := 0) (by norm_num) (by norm_num) (by norm_num) ht hN hV bt' bN bV hq
  obtain ⟨G1, G3⟩ := G1_rp v1 v2 v3
  have BG := Ba.of_rp (by norm_num) G1 G3 (by norm_num)
  have BE := rsE_ba ht G1 bt' G3 hg
  have uR : 0 < uR0 22 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  obtain ⟨vm0, -⟩ := Vv_le hc1 hc2 hc3 (y := fun _ => 0) (fun _ => by simp)
  obtain ⟨T0, D0, Tb⟩ := delta_pt (tau := 22) h0 h5 hx le_rfl
  refine ⟨D0, ?_⟩
  -- the angle
  rw [cellA] at hA; beta_reduce at hA
  rw [BN.na (by norm_num)] at hA
  have es := eA_spec (kp := 0) (m := nm t) (eR := lo 3 (Rr 22 c1 c2 c3 r1 r2 r3 t)) (nN := nm (Nn c1 c2 c3 r1 r2 r3 1 0 0)) uR vm0 (BR.nl (by norm_num) (by norm_num))
  have ks := kA_spec (kp := 0) (m := nm t) (kR := hi 3 (Rr 22 c1 c2 c3 r1 r2 r3 t)) (nN := nm (Nn c1 c2 c3 r1 r2 r3 1 0 0)) uR vm0 (BR.nh (by norm_num) (by norm_num))
  have A := As_lower hc1 hc2 hc3 (κ := 2^22) (kp := 0) (tau := 22) (by norm_num) 1 0 0 q h0 h5 hx le_rfl es ks
  have ac := ang_sound (by omega) (by omega) (by omega) ha
  have a0 : at' (fun i => 0 * x i) (Tp 26 q) ≤ 2^22 * angle (c1/40000) (c2/40000) (c3/40000) := by
    rw [Tp_zero]; exact q0_le ac
  rw [As_eq, As_eq] at A
  simp only [uu_zero] at A
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, one_pow, mul_one] at A
  simp only [zero_mul] at a0
  -- the hinge term
  rw [cellE, BG.na (by norm_num)] at hE'
  have kE1 := kE_spec (m := nm t) (e := lo 3 (Rr 22 c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr 22 c1 c2 c3 r1 r2 r3 t)) (nG := nm (GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) 1 0 0)) uR (BE.na (by norm_num))
  have Tm := at_le hx le_rfl t
  have Gb := at_le hx le_rfl (GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) 1 0 0)
  have Rb := at_le hx le_rfl (C ((SQ : ℕ) : ℤ) * Tp 26 g + t * GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) 1 0 0)
  have hG := at_Gs x _ _ _ (at_up x c1 r1 0) (at_up x c2 r2 1) (at_up x c3 r3 2) 1 0 0
  have uR' : (0:ℝ) < uR0 22 := by exact_mod_cast uR
  have SQ0 : (0:ℝ) < SQ := by exact_mod_cast SQ_pos
  have H := hE_alg (H := hE (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2))) (Dx := 2^22 / √(Db c1 c2 c3 r1 r2 r3 x)) (q := at' x (Tp 26 g)) SQ0 (by
      rw [hG]
      have D' : 0 < √(Db c1 c2 c3 r1 r2 r3 x) := Real.sqrt_pos.mpr D0
      rw [hE, show Dl (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) = Db c1 c2 c3 r1 r2 r3 x from rfl]
      generalize ((SQ : ℕ) : ℝ) = S
      push_cast
      field_simp
      ring) (e := (lo 3 (Rr 22 c1 c2 c3 r1 r2 r3 t) : ℝ) + hi 3 (Rr 22 c1 c2 c3 r1 r2 r3 t))
    (by rw [one_pow, mul_one] at Tb; exact Tb) T0 ((le_abs_self _).trans Tm) Gb uR' (by positivity) (by rw [map_add, map_mul, map_mul, at_C]; push_cast; rfl) Rb (by push_cast at kE1 ⊢; exact kE1)
  intro j hj
  constructor
  · have q1 := low_pt hℓ (by norm_num) hA hx hj
    rw [castadd] at q1
    simp only [Nat.cast_zero] at q1
    linarith
  · have q1 := low_pt hμ (by norm_num) hE' hx hj
    replace q1 : _ ≤ 8388608 - ((kE (uR0 22) (nm t) (lo 3 (Rr 22 c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr 22 c1 c2 c3 r1 r2 r3 t)) _ _ : ℕ) : ℝ) + at' x (Tp 26 g) := q1
    linarith
end P24.PriceCalc
