import P24.PriceBox
import P24.PriceCalcLow
/-!
# From the kernel program of a box to its polynomials
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC
open MvPolynomial (X C)

theorem uR_eq (tau : ℕ) : Nat.shiftLeft 64000000000000 (Nat.mul 2 tau) = uR0 tau := by rw [r_shl, r_mul, uR0]
section
variable {c1 c2 c3 r1 r2 r3 : ℕ} (hc1 : c1 + r1 < 40000) (hc2 : c2 + r2 < 40000) (hc3 : c3 + r3 < 40000)
include hc1 hc2 hc3
theorem uv1 : Uv (up c1 r1 0) (Nat.add c1 (xv r1 1)) := Uv.mk0 hc1.le
theorem uv2 : Uv (up c2 r2 1) (Nat.add c2 (xv r2 11)) := Uv.mk1 hc2.le
theorem uv3 : Uv (up c3 r3 2) (Nat.add c3 (xv r3 121)) := Uv.mk2 hc3.le
/-- what the first part of the check gives; the rest `k` of the check gets numbers for these polynomials -/
theorem box_sound {tau wd hT : ℕ} (w0 : 0 < wd) (hw : wd ≤ 44) (ht : tau ≤ 40) {k : (x1 x2 x3 u1 u2 u3 V p1 p2 p3 T m eR kR uR : ℕ) → Bool} (h : box tau wd c1 c2 c3 r1 r2 r3 hT k = true) :
    ∃ t : Pol, ∃ V p1 p2 p3 T : ℕ, Bd t 3 (20 * 2^43) ∧ Rp 3 t T ∧ Rp 6 (Vv c1 c2 c3 r1 r2 r3) V ∧
      Rp 4 (Sp (up c2 r2 1) * Sp (up c3 r3 2)) p1 ∧ Rp 4 (Sp (up c3 r3 2) * Sp (up c1 r1 0)) p2 ∧ Rp 4 (Sp (up c1 r1 0) * Sp (up c2 r2 1)) p3 ∧
      (nm t : ℤ) < 2 * t.coeff 0 ∧ 5 * (lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t)) ≤ uR0 tau ∧
      lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t) < 2^243 ∧
      k (xv r1 1) (xv r2 11) (xv r3 121) (Nat.add c1 (xv r1 1)) (Nat.add c2 (xv r2 11)) (Nat.add c3 (xv r3 121)) V p1 p2 p3 T (nm t) (lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t)) (hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t)) (uR0 tau) = true := by
  have v1 := uv1 hc1 hc2 hc3; have v2 := uv2 hc1 hc2 hc3; have v3 := uv3 hc1 hc2 hc3
  have gd := gat_gd wd hT
  have T1 := gd.unp w0 (by omega)
  have T2 : Bd (Tp wd (gat wd hT)) 3 (20 * 2^43) := (Tp_bd w0 _).mono le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have T3 : Bd (Tp wd (gat wd hT)) 3 (2^48) := T2.mono le_rfl (by norm_num)
  have u5 : uR0 tau ≤ 2^150 := by
    unfold uR0
    calc 64000000000000 * 2^(2*tau) ≤ 64000000000000 * 2^80 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ 2^150 := by norm_num
  have R := rsT_ba T1 (Dp_rp v1 v2 v3) T3 (Dp_bd v1 v2 v3) u5
  have B := Ba.of_rp (by norm_num) T1 T2 (by norm_num)
  rw [box, box1, box2, box3, uR_eq] at h
  rw [r_bt, okT, r_bt, r_blt, r_ble, B.na (by norm_num), R.nl (by norm_num) (by norm_num), R.nh (by norm_num) (by norm_num)] at h
  obtain ⟨⟨h0, h5⟩, hk⟩ := h
  have s1 := Sp_rp v1; have s2 := Sp_rp v2; have s3 := Sp_rp v3
  have q1 := Sp_bd v1; have q2 := Sp_bd v2; have q3 := Sp_bd v3
  have m23 : Rp 4 (Sp (up c2 r2 1) * Sp (up c3 r3 2)) (mD 2 2 (sq1 (Nat.add c2 (xv r2 11))) (sq1 (Nat.add c3 (xv r3 121)))) := s2.mul s3 q2 q3 (by norm_num)
  have m31 : Rp 4 (Sp (up c3 r3 2) * Sp (up c1 r1 0)) (mD 2 2 (sq1 (Nat.add c3 (xv r3 121))) (sq1 (Nat.add c1 (xv r1 1)))) := s3.mul s1 q3 q1 (by norm_num)
  have m12 : Rp 4 (Sp (up c1 r1 0) * Sp (up c2 r2 1)) (mD 2 2 (sq1 (Nat.add c1 (xv r1 1))) (sq1 (Nat.add c2 (xv r2 11)))) := s1.mul s2 q1 q2 (by norm_num)
  have mV : Rp 6 (Vv c1 c2 c3 r1 r2 r3) (mD 4 2 (mD 2 2 (sq1 (Nat.add c2 (xv r2 11))) (sq1 (Nat.add c3 (xv r3 121)))) (sq1 (Nat.add c1 (xv r1 1)))) :=
    Rp.mul m23 s1 ((q2.mul q3).mono (by norm_num) le_rfl) q1 (by norm_num)
  refine ⟨Tp wd (gat wd hT), _, _, _, _, _, T2, T1, mV, m23, m31, m12, ?_, h5, ?_, hk⟩
  · have d := Ba.dgt B (by norm_num) (m := 0) (by simp [dg])
    have w : wt 11 (0 : Mon) = 0 := by simp [wt]
    rw [w] at d
    rw [r_add, r_mul, r_shl] at h0
    zify at h0; rw [d] at h0; linarith
  · rw [lo_add_hi]; exact R.nm
/-- the numerator of the radial derivative -/
theorem nuA_rp {l1 l2 l3 p1 p2 p3 : ℕ} (j1 : l1 ≤ 2^45) (j2 : l2 ≤ 2^45) (j3 : l3 ≤ 2^45)
    (h1 : Rp 4 (Sp (up c2 r2 1) * Sp (up c3 r3 2)) p1) (h2 : Rp 4 (Sp (up c3 r3 2) * Sp (up c1 r1 0)) p2) (h3 : Rp 4 (Sp (up c1 r1 0) * Sp (up c2 r2 1)) p3) :
    Rp 7 (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) (nuA (xv r1 1) (xv r2 11) (xv r3 121) (Nat.add c1 (xv r1 1)) (Nat.add c2 (xv r2 11)) (Nat.add c3 (xv r3 121)) l1 l2 l3 p1 p2 p3) ∧
      Bd (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) 7 (2^162) := by
  have v1 := uv1 hc1 hc2 hc3; have v2 := uv2 hc1 hc2 hc3; have v3 := uv3 hc1 hc2 hc3
  have q1 := Sp_bd v1; have q2 := Sp_bd v2; have q3 := Sp_bd v3
  have b {r : ℕ} {i : Fin 3} (h : r ≤ 40000) : Bd (C (r : ℤ) * X i) 1 40000 := ((Bd.c r).mul (Bd.X i)).mono (by norm_num) (by omega)
  exact nu3_rp (Pl.xv0 r1) (Pl.xv1 r2) (Pl.xv2 r3) (b (by omega)) (b (by omega)) (b (by omega))
    (h1.mul (Zp_rp v1 v2 v3 j1 j2 j3) (q2.mul q3) (Zp_bd v1 v2 v3 j1 j2 j3) (by norm_num))
    (h2.mul (Zp_rp v2 v3 v1 j2 j3 j1) (q3.mul q1) (Zp_bd v2 v3 v1 j2 j3 j1) (by norm_num))
    (h3.mul (Zp_rp v3 v1 v2 j3 j1 j2) (q1.mul q2) (Zp_bd v3 v1 v2 j3 j1 j2) (by norm_num))
    (((q2.mul q3).mul (Zp_bd v1 v2 v3 j1 j2 j3)).mono (by norm_num) (by norm_num))
    (((q3.mul q1).mul (Zp_bd v2 v3 v1 j2 j3 j1)).mono (by norm_num) (by norm_num))
    (((q1.mul q2).mul (Zp_bd v3 v1 v2 j3 j1 j2)).mono (by norm_num) (by norm_num))
theorem Vv_bd : Bd (Vv c1 c2 c3 r1 r2 r3) 6 (2^96) :=
  (((Sp_bd (uv2 hc1 hc2 hc3)).mul (Sp_bd (uv3 hc1 hc2 hc3))).mul (Sp_bd (uv1 hc1 hc2 hc3))).mono (by norm_num) (by norm_num)
end

/-! ### The error numbers -/
theorem div_fl' (n : ℕ) {d : ℕ} (h : 0 < d) : (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
  have h' : (0:ℝ) < d := by exact_mod_cast h
  rw [div_lt_iff₀ h']
  have := Nat.lt_div_mul_add (a := n) h
  have k : n < (n / d + 1) * d := by rw [add_mul, one_mul]; exact this
  exact_mod_cast k
theorem div_err {a b u d : ℕ} (hu : 0 < u) (hd : 0 < d) : ((a : ℝ) + b / u) ≤ (((u * a + b) / (u * d) + 1 : ℕ) : ℝ) * d := by
  have h := (div_fl' (u * a + b) (Nat.mul_pos hu hd)).le
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  push_cast at h ⊢
  calc (a : ℝ) + b / u = ((u * a + b) / (u * d)) * d := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h hd'.le
theorem eA_spec {kp uR m eR nN R V L : ℕ} (hu : 0 < uR) (hV : 0 < V) (hL : nl R = L) :
    (L + 5 * m * nN * eR / (8 * uR) : ℝ) ≤ (eA kp uR m eR nN R V : ℕ) * (40000 * V * 2^kp) := by
  have := div_err (a := L) (b := 5 * m * nN * eR) (u := 8 * uR) (d := 40000 * V * 2^kp) (by omega) (by positivity)
  rw [eA]; simp only [r_mul, r_add, r_div, r_shl, QQ_eq, hL]
  push_cast at this ⊢; exact this
theorem kA_spec {kp uR m kR nN R V L : ℕ} (hu : 0 < uR) (hV : 0 < V) (hL : nh 10 R = L) :
    (L + 5 * m * nN * kR / (8 * uR) : ℝ) ≤ 4 * (kA kp uR m kR nN R V : ℕ) * (40000 * V * 2^kp) := by
  have := div_err (a := L) (b := 5 * m * nN * kR) (u := 8 * uR) (d := 4 * (40000 * V * 2^kp)) (by omega) (by positivity)
  rw [show 8 * uR * (4 * (40000 * V * 2^kp)) = 32 * uR * (40000 * V * 2^kp) by ring] at this
  rw [kA]; simp only [r_mul, r_add, r_div, r_shl, QQ_eq, hL]
  push_cast at this ⊢
  refine this.trans (le_of_eq (by ring))
theorem eG_spec {uR m eR nG : ℕ} (hu : 0 < uR) : (5 * m * nG * eR / (8 * uR) : ℝ) ≤ (eG uR m eR nG : ℕ) := by
  have := div_err (a := 0) (b := 5 * m * nG * eR) (u := 8 * uR) (d := 1) (by omega) (by norm_num)
  rw [eG]; simp only [r_mul, r_div]
  push_cast at this ⊢; simpa using this
/-- crude bounds -/
theorem err_le {a b u d M N : ℕ} (hd : 0 < d) (hu : 0 < u) (ha : a ≤ M) (hb : b ≤ u * N) : (u * a + b) / (u * d) + 1 ≤ M + N + 1 := by
  refine Nat.succ_le_succ ?_
  refine (Nat.div_le_div_left (Nat.le_mul_of_pos_right u hd) hu).trans ?_
  refine Nat.div_le_of_le_mul ?_
  calc u * a + b ≤ u * M + u * N := Nat.add_le_add (Nat.mul_le_mul_left _ ha) hb
    _ = u * (M + N) := by ring
end P24.PriceCalc
