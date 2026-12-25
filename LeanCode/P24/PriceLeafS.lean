import P24.PriceLeaf
/-!
# Soundness of `leaf`
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.Curv P24.CaseGeometry
open MvPolynomial (X C)
theorem As_eq (c1 c2 c3 r1 r2 r3 l1 l2 l3 : ℕ) (x : Fin 3 → ℝ) : As c1 c2 c3 r1 r2 r3 l1 l2 l3 x =
  l1 * angle (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) + l2 * angle (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) (uu c1 r1 (x 0)) +
    l3 * angle (uu c3 r3 (x 2)) (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) := rfl
theorem uu_zero (c r : ℕ) (y : ℝ) : uu c r (0 * y) = c / 40000 := by simp [uu]
theorem eA_le {kp uR m eR nN R V M N : ℕ} (hu : 0 < uR) (hV : 0 < V) (hL : nl R ≤ M) (hm : m * nN ≤ N) (hR : 5 * eR ≤ uR) : eA kp uR m eR nN R V ≤ M + N + 1 := by
  rw [eA]; simp only [r_mul, r_add, r_div, r_shl, QQ_eq]
  refine err_le (u := 8 * uR) (d := 40000 * V * 2^kp) (by positivity) (by omega) hL ?_
  calc 5 * m * nN * eR = (m * nN) * (5 * eR) := by ring
    _ ≤ N * (8 * uR) := Nat.mul_le_mul hm (by omega)
    _ = _ := by ring
theorem kA_le {kp uR m eR nN R V M N : ℕ} (hu : 0 < uR) (hV : 0 < V) (hL : nh 10 R ≤ M) (hm : m * nN ≤ N) (hR : 5 * eR ≤ uR) : kA kp uR m eR nN R V ≤ M + N + 1 := by
  rw [kA]; simp only [r_mul, r_add, r_div, r_shl, QQ_eq]
  rw [show 32 * uR * (40000 * V * 2^kp) = 8 * uR * (4 * (40000 * V * 2^kp)) by ring]
  refine err_le (by positivity) (by omega) hL ?_
  calc 5 * m * nN * eR = (m * nN) * (5 * eR) := by ring
    _ ≤ N * (8 * uR) := Nat.mul_le_mul hm (by omega)
    _ = _ := by ring
theorem eG_le {uR m eR nG N : ℕ} (hu : 0 < uR) (hm : m * nG ≤ N) (hR : 5 * eR ≤ uR) : eG uR m eR nG ≤ N + 1 := by
  rw [eG]; simp only [r_mul, r_div]
  have := err_le (a := 0) (b := 5 * m * nG * eR) (u := 8 * uR) (d := 1) (M := 0) (N := N) (by norm_num) (by omega) le_rfl (by
    calc 5 * m * nG * eR = (m * nG) * (5 * eR) := by ring
      _ ≤ N * (8 * uR) := Nat.mul_le_mul hm (by omega)
      _ = _ := by ring)
  simpa using this
theorem kV_le {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) {a r : ℕ} (har : a + r ≤ 40000) {yD : ℕ} (hD : 0 < yD) : kV 78 yD (hor C a r) ≤ 2^182 := by
  have b := (hor_bal h har).nrs (by norm_num) (by norm_num) (S := Ico 4 15) (by intro e he; simp at he ⊢; omega)
  have b2 : (∑ e ∈ Ico 4 15, (cf 15 (pC c a r) e).natAbs) ≤ 11 * (15 * (2^95 * 40000^14)) := by
    refine (sum_le_card_nsmul _ _ _ fun e _ => (cf_le 15 (pC c a r) e).trans (pC_bd h.bd har).2).trans (le_of_eq ?_)
    rw [Nat.card_Ico, smul_eq_mul]
  rw [kV, r_div, r_mul, r_shl, J414_eq, b, Q14_eq]
  have : (∑ e ∈ Ico 4 15, (cf 15 (pC c a r) e).natAbs) * 2^78 / (yD * 40000^14) ≤ 11 * 15 * 2^95 * 2^78 := by
    refine Nat.div_le_of_le_mul ?_
    calc _ ≤ 11 * (15 * (2^95 * 40000^14)) * 2^78 := Nat.mul_le_mul_right _ b2
      _ = 1 * 40000^14 * (11 * 15 * 2^95 * 2^78) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD)
  exact (Nat.succ_le_succ this).trans (by norm_num)
theorem SQ_le : SQ ≤ 2^135 := by decide +kernel
theorem SQ_pos : 0 < SQ := by decide +kernel
set_option exponentiation.threshold 600 in
theorem EK_le {e ky g : ℕ} (he : e ≤ 2^244) (hk : ky ≤ 2^184) (hg : g ≤ 2^245) :
    Nat.add (Nat.mul SQ (Nat.add (Nat.shiftLeft e 40) ky)) g ≤ 2^424 := by
  rw [r_add, r_mul, r_add, r_shl]
  calc SQ * (e * 2^40 + ky) + g ≤ 2^135 * (2^244 * 2^40 + 2^184) + 2^245 := by
        refine Nat.add_le_add (Nat.mul_le_mul SQ_le ?_) hg
        exact Nat.add_le_add (Nat.mul_le_mul_right _ he) hk
    _ ≤ _ := by norm_num
set_option exponentiation.threshold 600 in
/-- the second part of the check of a box -/
theorem leaf2_sound {F : Fn} {co1 co2 co3 : ℕ → ℤ} (hF : FnOk F co1 co2 co3) {c1 c2 c3 r1 r2 r3 : ℕ} (hc1 : c1 + r1 < 40000) (hc2 : c2 + r2 < 40000) (hc3 : c3 + r3 < 40000)
    {l1 m1 l2 m2 l3 m3 : ℕ} (b1 : l1 ≤ 16) (b1' : m1 ≤ 16) (b2 : l2 ≤ 16) (b2' : m2 ≤ 16) (b3 : l3 ≤ 16) (b3' : m3 ≤ 16)
    {s1 s2 s3 z : ℕ} (hz : Gd 44 z) (o1 : okS F.fl 78 s1 c1 = true) (o2 : okS F.fl 78 s2 c2 = true) (o3 : okS F.fl 78 s3 c3 = true)
    {x : Fin 3 → ℝ} (x1 : |x 0| ≤ 1) (x2 : |x 1| ≤ 1) (x3 : |x 2| ≤ 1)
    (hA0 : (at' (fun i => 0 * x i) (Tp 44 z)) * 4 ≤ As c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3 (fun i => 0 * x i))
    (hx1 : -(l1 : ℝ) ≤ 16 * x 0 ∧ 16 * x 0 ≤ m1) (hx2 : -(l2 : ℝ) ≤ 16 * x 1 ∧ 16 * x 1 ≤ m2) (hx3 : -(l3 : ℝ) ≤ 16 * x 2 ∧ 16 * x 2 ≤ m3)
    {t : Pol} {V p1 p2 p3 T : ℕ} (bt : Bd t 3 (20 * 2^43)) (ht : Rp 3 t T) (hV : Rp 6 (Vv c1 c2 c3 r1 r2 r3) V)
    (h1 : Rp 4 (Sp (up c2 r2 1) * Sp (up c3 r3 2)) p1) (h2 : Rp 4 (Sp (up c3 r3 2) * Sp (up c1 r1 0)) p2) (h3 : Rp 4 (Sp (up c1 r1 0) * Sp (up c2 r2 1)) p3)
    (h0 : (nm t : ℤ) < 2 * t.coeff 0) (h5 : 5 * (lo 3 (Rr 38 c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr 38 c1 c2 c3 r1 r2 r3 t)) ≤ uR0 38)
    (h : leaf2 F c1 c2 c3 r1 r2 r3 l1 m1 l2 m2 l3 m3 s1 s2 s3 z (xv r1 1) (xv r2 11) (xv r3 121) (Nat.add c1 (xv r1 1)) (Nat.add c2 (xv r2 11)) (Nat.add c3 (xv r3 121)) V p1 p2 p3 T
      (nm t) (lo 3 (Rr 38 c1 c2 c3 r1 r2 r3 t)) (hi 3 (Rr 38 c1 c2 c3 r1 r2 r3 t)) (uR0 38) = true) :
    0 < Fv F co1 co2 co3 (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) := by
  have v1 := uv1 hc1 hc2 hc3; have v2 := uv2 hc1 hc2 hc3; have v3 := uv3 hc1 hc2 hc3
  have bt' : Bd t 3 (2^48) := bt.mono le_rfl (by norm_num)
  obtain ⟨hN, bN⟩ := nuA_rp hc1 hc2 hc3 hF.a1 hF.a2 hF.a3 h1 h2 h3
  have bV := Vv_bd hc1 hc2 hc3
  have BN := Ba.of_rp (by norm_num) hN bN (by norm_num)
  have BR := rsA_ba (kp := 40) (by norm_num) (by norm_num) (by norm_num) ht hN hV bt' bN bV hz
  obtain ⟨G1, G2, G3⟩ := Gs_rp v1 v2 v3 hF.h1 hF.h2 hF.h3
  have TG := ht.mul G1 bt G3 (by norm_num)
  have bTG := bt.mul G3
  have BTG := Ba.of_rp (d := 10) (by norm_num) TG bTG (by norm_num)
  have P := pol_ba (F := F) hF.w hF.w0 hz TG bTG (vo_bd hF.w1 hF.yD hF.fl hc1 o1) (vo_bd hF.w2 hF.yD hF.fl hc2 o2) (vo_bd hF.w3 hF.yD hF.fl hc3 o3)
  have hD0 : 0 < F.yD := lt_of_lt_of_le (by norm_num) hF.yD
  have uR : 0 < uR0 38 := by unfold uR0; positivity
  obtain ⟨vm0, -⟩ := Vv_le hc1 hc2 hc3 (y := fun _ => 0) (fun _ => by simp)
  rw [leaf2] at h; beta_reduce at h
  rw [BN.na (by norm_num)] at h
  -- the numbers of the errors
  set e : ℕ := eA 40 (uR0 38) (nm t) (lo 3 (Rr 38 c1 c2 c3 r1 r2 r3 t)) (nm (Nn c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3)) (rsA 40 44 T (nuA (xv r1 1) (xv r2 11) (xv r3 121) (Nat.add c1 (xv r1 1)) (Nat.add c2 (xv r2 11)) (Nat.add c3 (xv r3 121)) F.a1 F.a2 F.a3 p1 p2 p3) V z) (vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3)) with he
  set k : ℕ := kA 40 (uR0 38) (nm t) (hi 3 (Rr 38 c1 c2 c3 r1 r2 r3 t)) (nm (Nn c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3)) (rsA 40 44 T (nuA (xv r1 1) (xv r2 11) (xv r3 121) (Nat.add c1 (xv r1 1)) (Nat.add c2 (xv r2 11)) (Nat.add c3 (xv r3 121)) F.a1 F.a2 F.a3 p1 p2 p3) V z) (vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3)) with hk
  have es := eA_spec (kp := 40) (m := nm t) (eR := lo 3 (Rr 38 c1 c2 c3 r1 r2 r3 t)) (nN := nm (Nn c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3)) uR vm0 (BR.nl (by norm_num) (by norm_num))
  have ks := kA_spec (kp := 40) (m := nm t) (kR := hi 3 (Rr 38 c1 c2 c3 r1 r2 r3 t)) (nN := nm (Nn c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3)) uR vm0 (BR.nh (by norm_num) (by norm_num))
  rw [← he] at es; rw [← hk] at ks
  have mN : nm t * nm (Nn c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3) ≤ 2^48 * 2^162 := Nat.mul_le_mul bt'.2 bN.2
  have RN : lo 3 (Rs 44 40 c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3 t z) + hi 3 (Rs 44 40 c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3 t z) < 2^243 := by rw [lo_add_hi]; exact BR.nm
  have e244 : e ≤ 2^244 := (eA_le uR vm0 ((BR.nl (by norm_num) (by norm_num)).le.trans ((Nat.le_add_right _ _).trans RN.le)) mN (by omega)).trans (by norm_num)
  have k244 : k ≤ 2^244 := (kA_le uR vm0 ((BR.nh (by norm_num) (by norm_num)).le.trans ((Nat.le_add_left _ _).trans RN.le)) mN (by omega)).trans (by norm_num)
  -- values
  set n : ℝ := Max.max (|x 0|) (Max.max (|x 1|) (|x 2|)) with hn
  have hx : ∀ i, |x i| ≤ n := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have n0 : 0 ≤ n := (abs_nonneg _).trans (hx 0)
  have n1 : n ≤ 1 := max_le x1 (max_le x2 x3)
  have n4 : n^4 ≤ x 0^2 + x 1^2 + x 2^2 := by
    have n2 : n^4 ≤ n^2 := pow_le_pow_of_le_one n0 n1 (by norm_num)
    refine n2.trans ?_
    have s0 := sq_nonneg (x 0); have s1 := sq_nonneg (x 1); have s2 := sq_nonneg (x 2)
    rcases max_choice (|x 0|) (Max.max (|x 1|) (|x 2|)) with g | g
    · rw [hn, g, sq_abs]; linarith
    · rcases max_choice (|x 1|) (|x 2|) with g' | g'
      · rw [hn, g, g', sq_abs]; linarith
      · rw [hn, g, g', sq_abs]; linarith
  obtain ⟨T0, D0, Tb⟩ := delta_pt (tau := 38) h0 h5 hx n1
  have Tm := (le_abs_self _).trans (at_le hx n1 t)
  have Gb := at_le hx n1 (GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) F.h1 F.h2 F.h3)
  have hG := at_Gs x _ _ _ (at_up x c1 r1 0) (at_up x c2 r2 1) (at_up x c3 r3 2) F.h1 F.h2 F.h3
  have O1 := one_lower hF.w1 hD0 hF.fl hc1 o1 x1
  have O2 := one_lower hF.w2 hD0 hF.fl hc2 o2 x2
  have O3 := one_lower hF.w3 hD0 hF.fl hc3 o3 x3
  have A := As_lower hc1 hc2 hc3 (κ := 1/4) (kp := 40) (by norm_num) F.a1 F.a2 F.a3 z h0 h5 hx n1 (a := e) (k := k) es ks
  have hhb := at_lw hx n1 (t * GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) F.h1 F.h2 F.h3)
  rw [G2.na (by norm_num)] at h
  rw [leaf3, BTG.nh (by norm_num) (by norm_num)] at h
  have pV (i : Fin 3) (v : Fin 4 → ℤ) := at_yp x i v
  have PB : Bd (PP F.w F.w0 z (vo 78 F.yD (hor F.y1 c1 r1) s1 (40000 - c1) r1) (vo 78 F.yD (hor F.y2 c2 r2) s2 (40000 - c2) r2) (vo 78 F.yD (hor F.y3 c3 r3) s3 (40000 - c3) r3)
      (t * GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) F.h1 F.h2 F.h3)) 10 _ := ⟨fun m hm => Nat.lt_succ_iff.mp (P.dg m hm), le_rfl⟩
  have g45 : nm t * nm (GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) F.h1 F.h2 F.h3) ≤ 20 * 2^43 * (6 * (2^45*(1344*10^41))) := Nat.mul_le_mul bt.2 G3.2
  have hi_le : hi 3 (t * GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) F.h1 F.h2 F.h3) ≤ 20 * 2^43 * (6 * (2^45*(1344*10^41))) := by
    refine le_trans ?_ bTG.2; rw [← lo_add_hi 3]; exact Nat.le_add_left _ _
  have ky1 := kV_le hF.w1 hc1.le hD0; have ky2 := kV_le hF.w2 hc2.le hD0; have ky3 := kV_le hF.w3 hc3.le hD0
  have key := tst_sound (res_rz P) ((EK_le e244 (by norm_num) ((eG_le uR g45 (by omega)).trans (by norm_num))).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (EK_le k244 (by rw [r_add, r_add]; omega) (by rw [r_add]; exact (Nat.add_le_add (eG_le uR g45 (by omega)) hi_le).trans (by norm_num))) b1 b1' b2 b2' b3 b3' h hx1 hx2 hx3
  have lt := lw_terms PB (by norm_num) (by norm_num) x
  replace key := lt.symm ▸ key
  have lsm : lw x (PP F.w F.w0 z (vo 78 F.yD (hor F.y1 c1 r1) s1 (40000 - c1) r1) (vo 78 F.yD (hor F.y2 c2 r2) s2 (40000 - c2) r2) (vo 78 F.yD (hor F.y3 c3 r3) s3 (40000 - c3) r3)
      (t * GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) F.h1 F.h2 F.h3)) = _ :=
    lw_smul x _ _ ⟨_, PP_low_bd (z := z) hF.w hF.w0 (vo_bd hF.w1 hF.yD hF.fl hc1 o1) (vo_bd hF.w2 hF.yD hF.fl hc2 o2) (vo_bd hF.w3 hF.yD hF.fl hc3 o3)⟩
  rw [lsm] at key
  simp only [map_add, map_sub, map_mul, at_C, at_yp, vo, vj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at key
  simp only [r_add, r_mul, r_shl] at key
  push_cast at key
  set eR := lo 3 (Rr 38 c1 c2 c3 r1 r2 r3 t) with heR
  set kR := hi 3 (Rr 38 c1 c2 c3 r1 r2 r3 t) with hkR
  set gp := GsP (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) F.h1 F.h2 F.h3 with hgp
  have uR' : (0:ℝ) < uR0 38 := by exact_mod_cast uR
  have eg1 := eG_spec (m := nm t) (eR := eR) (nG := nm gp) uR
  have eg2 := eG_spec (m := nm t) (eR := kR) (nG := nm gp) uR
  have n40 : 0 ≤ n^4 := by positivity
  have SQ0 : (0:ℝ) < SQ := by exact_mod_cast SQ_pos
  have kx (i : Fin 3) (kk : ℕ) : (kk:ℝ) * |x i|^4 ≤ kk * n^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx i) 4) (Nat.cast_nonneg _)
  have kx1 := kx 0 (kV 78 F.yD (hor F.y1 c1 r1)); have kx2 := kx 1 (kV 78 F.yD (hor F.y2 c2 r2)); have kx3 := kx 2 (kV 78 F.yD (hor F.y3 c3 r3))
  have KP : 0 ≤ ((SQ : ℕ) : ℝ) * ((k:ℝ) * 2^40 + ((kV 78 F.yD (hor F.y1 c1 r1) : ℕ) + (kV 78 F.yD (hor F.y2 c2 r2) : ℕ) + (kV 78 F.yD (hor F.y3 c3 r3) : ℕ))) + (((eG (uR0 38) (nm t) kR (nm gp) : ℕ) : ℝ) + ((hi 3 (t * gp) : ℕ) : ℝ)) :=
    add_nonneg (mul_nonneg SQ0.le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine leaf_alg (S := SQ) (Y := (((V0 78 F.yD (hor F.y1 c1 r1) s1 : ℕ) - ofV 78 F.yD : ℝ) + ((V1 78 F.yD (hor F.y1 c1 r1) s1 (40000 - c1) r1 : ℕ) - ofV 78 F.yD : ℝ) * x 0 + ((V2 78 F.yD (hor F.y1 c1 r1) s1 (40000 - c1) r1 : ℕ) - ofV 78 F.yD : ℝ) * x 0^2 + ((V3 78 F.yD (hor F.y1 c1 r1) s1 (40000 - c1) r1 : ℕ) - ofV 78 F.yD : ℝ) * x 0^3) +
      (((V0 78 F.yD (hor F.y2 c2 r2) s2 : ℕ) - ofV 78 F.yD : ℝ) + ((V1 78 F.yD (hor F.y2 c2 r2) s2 (40000 - c2) r2 : ℕ) - ofV 78 F.yD : ℝ) * x 1 + ((V2 78 F.yD (hor F.y2 c2 r2) s2 (40000 - c2) r2 : ℕ) - ofV 78 F.yD : ℝ) * x 1^2 + ((V3 78 F.yD (hor F.y2 c2 r2) s2 (40000 - c2) r2 : ℕ) - ofV 78 F.yD : ℝ) * x 1^3) +
      (((V0 78 F.yD (hor F.y3 c3 r3) s3 : ℕ) - ofV 78 F.yD : ℝ) + ((V1 78 F.yD (hor F.y3 c3 r3) s3 (40000 - c3) r3 : ℕ) - ofV 78 F.yD : ℝ) * x 2 + ((V2 78 F.yD (hor F.y3 c3 r3) s3 (40000 - c3) r3 : ℕ) - ofV 78 F.yD : ℝ) * x 2^2 + ((V3 78 F.yD (hor F.y3 c3 r3) s3 (40000 - c3) r3 : ℕ) - ofV 78 F.yD : ℝ) * x 2^3))
    (O1 := 2^78 * (F.fl * fE (uu c1 r1 (x 0)) / 2 + cpv co1 F.yD (uu c1 r1 (x 0))))
    (O2 := 2^78 * (F.fl * fE (uu c2 r2 (x 1)) / 2 + cpv co2 F.yD (uu c2 r2 (x 1))))
    (O3 := 2^78 * (F.fl * fE (uu c3 r3 (x 2)) / 2 + cpv co3 F.yD (uu c3 r3 (x 2))))
    (A1 := As c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3 x) (A0 := As c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3 (fun i => 0 * x i))
    (qx := at' x (Tp 44 z)) (q0 := at' (fun i => 0 * x i) (Tp 44 z)) (e := e) (k := k) (n4 := n^4)
    (ky := (kV 78 F.yD (hor F.y1 c1 r1) : ℕ) + (kV 78 F.yD (hor F.y2 c2 r2) : ℕ) + (kV 78 F.yD (hor F.y3 c3 r3) : ℕ))
    (H := F.h1 * hE (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) + F.h2 * hE (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) (uu c1 r1 (x 0)) + F.h3 * hE (uu c3 r3 (x 2)) (uu c1 r1 (x 0)) (uu c2 r2 (x 1)))
    (Dx := 2^38 / √(Db c1 c2 c3 r1 r2 r3 x)) (G := at' x gp) (T := at' x t) (m := nm t) (nG := nm gp) (R := 5 * (eR + kR * n^4) / (8 * uR0 38))
    (g1 := (eG (uR0 38) (nm t) eR (nm gp) : ℕ)) (g2 := (eG (uR0 38) (nm t) kR (nm gp) : ℕ)) (hh := (hi 3 (t * gp) : ℕ)) (lg := lw x (t * gp)) (sq := x 0^2 + x 1^2 + x 2^2) (w := F.w) (w0 := F.w0)
    SQ0 ?_ A hA0 ?_ Tb T0 Tm Gb (by positivity) ?_ ?_ n40 n4 KP ?_ ?_
  · simp only [uu]; linarith [O1, O2, O3, kx1, kx2, kx3]
  · rw [hG]
    have D' : 0 < √(Db c1 c2 c3 r1 r2 r3 x) := Real.sqrt_pos.mpr D0
    have q2 : Dl (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) (uu c1 r1 (x 0)) = Db c1 c2 c3 r1 r2 r3 x := by unfold Db Dl; ring
    have q3 : Dl (uu c3 r3 (x 2)) (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) = Db c1 c2 c3 r1 r2 r3 x := by unfold Db Dl; ring
    rw [hE, hE, hE, q2, q3, show Dl (uu c1 r1 (x 0)) (uu c2 r2 (x 1)) (uu c3 r3 (x 2)) = Db c1 c2 c3 r1 r2 r3 x from rfl]
    generalize ((SQ : ℕ) : ℝ) = S
    field_simp
  · refine le_trans (le_of_eq ?_) (add_le_add eg1 (mul_le_mul_of_nonneg_right eg2 n40))
    generalize ((uR0 38 : ℕ) : ℝ) = U at uR'
    field_simp
  · rw [← map_mul]; exact hhb
  · refine lt_of_lt_of_eq key ?_
    generalize ((SQ : ℕ) : ℝ) = S
    ring
  · rw [Fv, As_eq]
    simp only [uu]
    ring
theorem ok0_sound {F : Fn} {z f1 f2 f3 c1 c2 c3 r1 r2 r3 : ℕ} (d1 : c1 < 40000) (d2 : c2 < 40000) (d3 : c3 < 40000) (h1 : ang f1 c1 c2 c3 = true) (h2 : ang f2 c2 c3 c1 = true) (h3 : ang f3 c3 c1 c2 = true)
    (h : ok0 F z f1 f2 f3 = true) (x : Fin 3 → ℝ) :
    (at' (fun i => 0 * x i) (Tp 44 z)) * 4 ≤ As c1 c2 c3 r1 r2 r3 F.a1 F.a2 F.a3 (fun i => 0 * x i) := by
  have a1 := ang_sound d1 d2 d3 h1; have a2 := ang_sound d2 d3 d1 h2; have a3 := ang_sound d3 d1 d2 h3
  rw [Tp_zero, As_eq]
  simp only [uu_zero]
  rw [ok0, r_ble] at h
  simp only [r_mul, r_add, r_shl, r_and] at h
  rw [show (17592186044415 : ℕ) = 2^44 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod] at h
  have h' : ((z % 2^44 : ℕ) : ℝ) * 2^46 ≤ F.a1 * f1 + (F.a2 * f2 + F.a3 * f3) + 8796093022208 * 2^46 := by exact_mod_cast h
  have b1 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) F.a1)
  have b2 := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg (α := ℝ) F.a2)
  have b3 := mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (α := ℝ) F.a3)
  have e : (F.a1:ℝ) * (f1 / 2^44) + F.a2 * (f2 / 2^44) + F.a3 * (f3 / 2^44) = (F.a1 * f1 + (F.a2 * f2 + F.a3 * f3)) / 2^44 := by ring
  norm_num at h' e b1 b2 b3 ⊢
  linarith
/-- one box -/
theorem leaf_sound {F : Fn} {co1 co2 co3 : ℕ → ℤ} (hF : FnOk F co1 co2 co3) {a1 b1 a2 b2 a3 b3 c1 c2 c3 s1 s2 s3 f1 f2 f3 hT hq : ℕ} (h : leaf F a1 b1 a2 b2 a3 b3 c1 c2 c3 s1 s2 s3 f1 f2 f3 hT hq = true)
    {u v w : ℝ} (u1 : (a1:ℝ) ≤ 40000 * u) (u2 : 40000 * u ≤ b1) (v1 : (a2:ℝ) ≤ 40000 * v) (v2 : 40000 * v ≤ b2) (w1 : (a3:ℝ) ≤ 40000 * w) (w2 : 40000 * w ≤ b3) :
    0 < Dl u v w ∧ 0 < Fv F co1 co2 co3 u v w := by
  rw [leaf] at h; beta_reduce at h
  simp only [r_bt] at h
  obtain ⟨g1, g2, g3, o1, o2, o3, t1, t2, t3, k0, hb⟩ := h
  obtain ⟨hc1, p1, p1', x, rfl, x1, y1⟩ := box_co rfl g1 u1 u2
  obtain ⟨hc2, p2, p2', y, rfl, x2, y2⟩ := box_co rfl g2 v1 v2
  obtain ⟨hc3, p3, p3', z, rfl, x3, y3⟩ := box_co rfl g3 w1 w2
  obtain ⟨t, V, q1, q2, q3, T, bt, ht, hV, k1, k2, k3, h0, h5, -, hk⟩ := box_sound hc1 hc2 hc3 (by norm_num) (by norm_num) (by norm_num) hb
  have hz := gat_gd 44 hq
  have hx : ∀ i, |(![x, y, z] : Fin 3 → ℝ) i| ≤ 1 := by intro i; fin_cases i; exacts [x1, x2, x3]
  refine ⟨(delta_pt h0 h5 hx le_rfl).2.1, ?_⟩
  exact leaf2_sound (x := ![x, y, z]) hF hc1 hc2 hc3 p1 p1' p2 p2' p3 p3' hz o1 o2 o3 x1 x2 x3 (ok0_sound (by omega) (by omega) (by omega) t1 t2 t3 k0 _) y1 y2 y3 bt ht hV k1 k2 k3 h0 h5 hk
end P24.PriceCalc
