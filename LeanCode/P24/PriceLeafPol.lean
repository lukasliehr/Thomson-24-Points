import P24.PriceBoxK
import P24.PriceCalcOne
/-!
# The polynomial of a face function on a box
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC
open MvPolynomial (X C)

/-- `v0 + v1 x + v2 x² + v3 x³` -/
def yp (i : Fin 3) (v : Fin 4 → ℤ) : Pol := C (v 0) + C (v 1) * X i + C (v 2) * (X i * X i) + C (v 3) * (X i * (X i * X i))
theorem at_yp (x : Fin 3 → ℝ) (i : Fin 3) (v : Fin 4 → ℤ) : at' x (yp i v) = v 0 + v 1 * x i + v 2 * x i^2 + v 3 * x i^3 := by
  simp only [yp, map_add, map_mul, at_C, at_X]; ring
theorem yp_bd (i : Fin 3) {v : Fin 4 → ℤ} {B : ℕ} (h : ∀ j, (v j).natAbs ≤ B) : Bd (yp i v) 3 (4 * B) := by
  have x := Bd.X i
  have c (j : Fin 4) : Bd (C (v j)) 0 B := (Bd.C (v j)).mono le_rfl (h j)
  refine ((((c 0).add ((c 1).mul x)).add ((c 2).mul (x.mul x))).add ((c 3).mul (x.mul (x.mul x)))).mono (by norm_num) (by omega)
/-- the four numbers of a function of one product -/
def vj (M yD H s q r : ℕ) (j : Fin 4) : ℕ := ![V0 M yD H s, V1 M yD H s q r, V2 M yD H s q r, V3 M yD H s q r] j
def vo (M yD H s q r : ℕ) (j : Fin 4) : ℤ := (vj M yD H s q r j : ℤ) - ofV M yD
theorem vP_ev {s : ℕ} {i : Fin 3} (hs : Ev (X i) = 2^(256 * s)) (v0 v1 v2 v3 : ℕ) : ((vP v0 v1 v2 v3 s : ℕ) : ℤ) = Ev (yp i ![(v0:ℤ), v1, v2, v3]) := by
  simp only [vP, r_add, r_shl, r_mul, yp, map_add, map_mul, hs, ev_C]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  push_cast; rw [show 512 * s = 256 * s * 2 by ring, show 768 * s = 256 * s * 3 by ring, pow_mul 2 (256 * s) 2, pow_mul 2 (256 * s) 3]; ring
theorem yP_ev {s : ℕ} {i : Fin 3} (hs : Ev (X i) = 2^(256 * s)) (M yD H r sq q : ℕ) :
    ((yP M yD H r s sq q : ℕ) : ℤ) = Ev (yp i (vo M yD H sq q r)) + ofV M yD * ((vP 1 1 1 1 s : ℕ) : ℤ) := by
  rw [yP, vP_ev hs, vP_ev hs]
  simp only [yp, map_add, map_mul, ev_C, vo, vj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  push_cast; ring
theorem x0_ev : Ev (X 0) = 2^(256 * 1) := by rw [ev_X0]
theorem x1_ev : Ev (X 1) = 2^(256 * 11) := by rw [ev_X1]
theorem x2_ev : Ev (X 2) = 2^(256 * 121) := by rw [ev_X2]
theorem JY_ev : ((JY : ℕ) : ℤ) = ((vP 1 1 1 1 1 : ℕ) : ℤ) + (((vP 1 1 1 1 11 : ℕ) : ℤ) + ((vP 1 1 1 1 121 : ℕ) : ℤ)) := by rw [JY, r_add, r_add]; push_cast; rfl

/-- the polynomial of the whole function times `SQ`; `z` = digits of the angle sum, `y` = functions of one product, `g` = `T G` -/
def PP (w w0 z : ℕ) (y1 y2 y3 : Fin 4 → ℤ) (g : Pol) : Pol :=
  C ((SQ : ℕ) : ℤ) * (C (2^40) * Tp 44 z + (yp 0 y1 + (yp 1 y2 + yp 2 y3)) + C ((w0 : ℕ) : ℤ) - C ((w : ℕ) : ℤ)) - g
theorem lw_smul (x : Fin 3 → ℝ) (p q : Pol) (h : ∃ M, Bd p 3 M) : lw x (p - q) = at' x p - lw x q := by
  obtain ⟨M, h⟩ := h; rw [lw_sub, at_low h]
/-- bound of the numbers of one function, large enough for all tables -/
def YB : ℕ := 26 * 10^30
theorem PP_low_bd {w w0 z : ℕ} (hw : w ≤ 2^100) (hw0 : w0 ≤ 2^100) {y1 y2 y3 : Fin 4 → ℤ} (h1 : ∀ j, (y1 j).natAbs ≤ YB) (h2 : ∀ j, (y2 j).natAbs ≤ YB) (h3 : ∀ j, (y3 j).natAbs ≤ YB) :
    Bd (C ((SQ : ℕ) : ℤ) * (C (2^40) * Tp 44 z + (yp 0 y1 + (yp 1 y2 + yp 2 y3)) + C ((w0 : ℕ) : ℤ) - C ((w : ℕ) : ℤ))) 3 (SQ * (2^40 * (20 * 2^43) + (4 * YB + (4 * YB + 4 * YB)) + 2^100 + 2^100)) := by
  have b0 : Bd (C (2^40)) 0 (2^40) := (Bd.C _).mono le_rfl (by norm_num)
  exact ((Bd.c SQ).mul ((((b0.mul (Tp_bd (wd := 44) (by norm_num) z)).add ((yp_bd 0 h1).add ((yp_bd 1 h2).add (yp_bd 2 h3)))).add ((Bd.c w0).mono le_rfl hw0)).sub ((Bd.c w).mono le_rfl hw))).mono (by norm_num) le_rfl
theorem pol_ba {F : Fn} (hw : F.w ≤ 2^100) (hw0 : F.w0 ≤ 2^100) {z : ℕ} (hz : Gd 44 z) {r1 r2 r3 s1 s2 s3 q1 q2 q3 H1 H2 H3 TG : ℕ} {g : Pol}
    (hg : Rp 10 g TG) (bg : Bd g 10 (20 * 2^43 * (6 * (2^45*(1344*10^41)))))
    (h1 : ∀ j, (vo 78 F.yD H1 s1 q1 r1 j).natAbs ≤ YB) (h2 : ∀ j, (vo 78 F.yD H2 s2 q2 r2 j).natAbs ≤ YB) (h3 : ∀ j, (vo 78 F.yD H3 s3 q3 r3 j).natAbs ≤ YB) :
    Ba 10 (PP F.w F.w0 z (vo 78 F.yD H1 s1 q1 r1) (vo 78 F.yD H2 s2 q2 r2) (vo 78 F.yD H3 s3 q3 r3) g)
      (pol F z (Nat.add (yP 78 F.yD H1 r1 1 s1 q1) (Nat.add (yP 78 F.yD H2 r2 11 s2 q2) (yP 78 F.yD H3 r3 121 s3 q3))) TG) := by
  rw [pol]; simp only [r_add, r_sub, r_shl, r_mul, of_eq]
  refine Ba.of_sub (by norm_num) (((PP_low_bd hw hw0 h1 h2 h3).sub bg).mono (by norm_num) le_rfl) (by unfold SQ SH YB; rw [r_mul, QQ_eq]; norm_num) ?_
  have e1 := yP_ev x0_ev 78 F.yD H1 r1 s1 q1
  have e2 := yP_ev x1_ev 78 F.yD H2 r2 s2 q2
  have e3 := yP_ev x2_ev 78 F.yD H3 r3 s3 q3
  have e4 := hz.ev (by norm_num)
  have e5 := JY_ev
  rw [Rp] at hg
  push_cast
  rw [e1, e2, e3, e4, e5, hg, PP]
  simp only [map_sub, map_add, map_mul, ev_C]
  push_cast; ring
/-- bounds of the numbers -/
theorem vo_bd {C' : ℕ} {c : ℕ → ℤ} (h : Cw C' c) {fl s a r yD : ℕ} (hD : 24 * 2^68 ≤ yD) (hf : fl ≤ 1) (har : a + r < 40000) (hs : okS fl 78 s a = true) (j : Fin 4) :
    (vo 78 yD (hor C' a r) s (40000 - a) r j).natAbs ≤ YB := by
  have hD0 : 0 < yD := lt_of_lt_of_le (by norm_num) hD
  have s1 : s ≤ 2^85 := by
    rw [okS, r_bt, r_ble, r_blt] at hs
    rw [QQ_eq] at hs; simp only [r_mul, r_sub, r_shl, sqr] at hs
    have : s * s * 8 ≤ 40000 * 2^156 := by
      calc s * s * 8 ≤ s * s * (8 * (40000 - a)) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ fl * (40000 * 2^(2*78)) := hs.1
        _ ≤ 1 * (40000 * 2^156) := Nat.mul_le_mul_right _ hf
        _ = _ := one_mul _
    by_contra n
    have n : 2^85 < s := by omega
    have := Nat.mul_le_mul n.le n.le
    have t : (2:ℕ)^85 * 2^85 * 8 ≤ 40000 * 2^156 := (Nat.mul_le_mul_right 8 this).trans ‹_›
    norm_num at t
  have q0 : 0 < 40000 - a := by omega
  have rq : r ≤ 40000 - a := by omega
  have m2 : r * r ≤ (40000 - a) * (40000 - a) := Nat.mul_le_mul rq rq
  have m3 : r * (r * r) ≤ (40000 - a) * ((40000 - a) * (40000 - a)) := Nat.mul_le_mul rq m2
  have d1 : s * r / (2 * (40000 - a)) ≤ s := Nat.div_le_of_le_mul (by nlinarith)
  have d2 : 3 * (s * (r * r)) / (8 * ((40000 - a) * (40000 - a))) ≤ s := Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_left s m2])
  have d3 : 5 * (s * (r * (r * r))) / (16 * ((40000 - a) * ((40000 - a) * (40000 - a)))) ≤ s := Nat.div_le_of_le_mul (by
    rw [show 16 * ((40000 - a) * ((40000 - a) * (40000 - a))) * s = 16 * (s * ((40000 - a) * ((40000 - a) * (40000 - a)))) by ring]
    exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left s m3))
  have tb (e : ℕ) := tc_bd h har.le (M := 78) hD0 (B := 15 * 2^105 / 24) (by
    have : (24 * 2^68 : ℝ) ≤ yD := by exact_mod_cast hD
    rw [div_le_div_iff₀ (by linarith [show (0:ℝ) < 24 * 2^68 by positivity]) (by norm_num)]
    nlinarith) e
  have key (e : ℕ) (he : e < 15) (k : ℕ) (hk : k ≤ s) : (((rV 78 yD (hor C' a r) e + k : ℕ) : ℤ) - ofV 78 yD).natAbs ≤ YB := by
    have v := rV_bd h har.le (M := 78) hD0 he
    obtain ⟨t1, t2⟩ := abs_le.mp (tb e)
    have k1 : (k : ℝ) ≤ 38685626227668133590597632 := by exact_mod_cast hk.trans (s1.trans (by norm_num))
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have : |(((rV 78 yD (hor C' a r) e + k : ℕ) : ℤ) - (ofV 78 yD : ℕ) : ℤ)| ≤ (YB : ℕ) := by
      rw [← Int.cast_le (R := ℝ), Int.cast_abs, abs_le]; unfold YB; push_cast
      norm_num at t1 t2 ⊢
      constructor <;> linarith [v.1, v.2]
    rw [← Int.natCast_natAbs] at this; exact_mod_cast this
  unfold vo vj
  fin_cases j
  · exact key 0 (by norm_num) s le_rfl
  · exact key 1 (by norm_num) _ d1
  · exact key 2 (by norm_num) _ d2
  · exact key 3 (by norm_num) _ d3
end P24.PriceCalc
