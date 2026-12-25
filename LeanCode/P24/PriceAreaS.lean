import P24.PriceTree
import P24.PriceCw
import P24.PriceArea
import P24.PriceStmt
import P24.PriceSum
/-!
# The area inequality for one face (certificate C14)
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.Curv P24.CaseGeometry
theorem gram_Dl (u v w : ℝ) : gram3 u v w = Dl u v w := by unfold gram3 Dl; ring
theorem polyH_eq (u : ℝ) : polyH u = Hr u := rfl
theorem hE_eq (u v w : ℝ) : polyH u * hinge u v w = hE u v w := by rw [polyH_eq, hinge, gram_Dl, hE, mul_comm]
/-- the coefficients of `21^6 10^12 F` -/
def Fc : List ℤ := [-1482667399395537423422, 16303012260994744545600, -72879164436533363520000, 170500146162167896000000, -220734893032171200000000, 150260243373600000000000, -42122403488000000000000]
theorem polyF_eq (u : ℝ) : 85766121000000000000 * polyF u = ∑ m ∈ range 15, (Fc.getD m 0 : ℝ) * u^m := by
  simp only [sum_range_succ, sum_range_zero, Fc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, polyF, cheb6]
  push_cast; ring
theorem CF_le : ∀ m < 15, cd CF m * 85766121000000000000 ≤ -(2^80 * Fc.getD m 0) := by decide +kernel
theorem cpF {u : ℝ} (hu : 0 ≤ u) : cpv (cd CF) FA.yD u ≤ -polyF u := by
  have e : ((FA.yD : ℕ) : ℝ) = 2^80 := by rw [FA, r_pw, Nat.cast_pow, Nat.cast_ofNat]
  rw [cpv, e, div_le_iff₀ (by positivity)]
  have k : (∑ m ∈ range 15, (cd CF m : ℝ) * u^m) * 85766121000000000000 ≤ -(2^80 * ∑ m ∈ range 15, (Fc.getD m 0 : ℝ) * u^m) := by
    rw [mul_sum, sum_mul, ← sum_neg_distrib]
    refine sum_le_sum fun m hm => ?_
    have h := CF_le m (mem_range.mp hm)
    have h' : (cd CF m : ℝ) * 85766121000000000000 ≤ -(2^80 * (Fc.getD m 0 : ℝ)) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (pow_nonneg hu m)]
  rw [← polyF_eq] at k
  linarith
theorem FA_ok : FnOk FA (cd CF) (cd CF) (cd CF) := by
  refine ⟨CF_cw, CF_cw, CF_cw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem w_pi : 12 * Real.pi / 11 < (FA.w : ℕ) / 2^78 := by
  have p := Real.pi_lt_d20
  have e : ((FA.w : ℕ) : ℝ) = 1035805220082637794762788 := by rw [FA]; norm_num
  rw [e, lt_div_iff₀ (by positivity)]
  norm_num at p ⊢
  linarith
/-- sorted products -/
theorem area_sorted {u v w : ℝ} (hu : 0.4112 < u) (hw : w ≤ 0.811) (huv : u ≤ v) (hvw : v ≤ w) (h54 : 0.54 ≤ v)
    (hs : Supported u v w) : 12 * Real.pi / 11 < angle u v w + angle v w u + angle w u v - (polyF u + polyF v + polyF w) -
      (polyH u * hinge u v w + polyH v * hinge v w u + polyH w * hinge w u v) := by
  have S : Srt u v w := by
    refine ⟨?_, huv, hvw⟩
    have := hs.2; rw [gram_Dl] at this; norm_num at this; linarith
  have r {a b : ℕ} {t : ℝ} (h1 : (a:ℝ) < 40000 * t) (h2 : 40000 * t ≤ b) : Rgn true a b t := ⟨h1.le, fun _ => h1, h2⟩
  have key : 0 < Fv FA (cd CF) (cd CF) (cd CF) u v w := by
    rcases le_or_gt u 0.54 with g | g
    · exact (tree_sound FA_ok (fun _ => S) ar1 area1 (r (by norm_num; linarith) (by norm_num; linarith)) (r (by norm_num; linarith) (by norm_num; linarith)) (r (by norm_num; linarith) (by norm_num; linarith))).2
    · exact (tree_sound FA_ok (fun _ => S) ar0 area0 (r (by norm_num; linarith) (by norm_num; linarith)) (r (by norm_num; linarith) (by norm_num; linarith)) (r (by norm_num; linarith) (by norm_num; linarith))).2
  have f1 := cpF (u := u) (by linarith); have f2 := cpF (u := v) (by linarith); have f3 := cpF (u := w) (by linarith)
  have W := w_pi
  rw [hE_eq, hE_eq, hE_eq]
  rw [Fv, show FA.fl = 0 from rfl, show FA.w0 = 0 from rfl, show FA.a1 = pw 40 from rfl, show FA.a2 = pw 40 from rfl, show FA.a3 = pw 40 from rfl,
    show FA.h1 = pw 40 from rfl, show FA.h2 = pw 40 from rfl, show FA.h3 = pw 40 from rfl, r_pw] at key
  have a : ((((2^40 : ℕ) : ℝ) * angle u v w + ((2^40 : ℕ) : ℝ) * angle v w u + ((2^40 : ℕ) : ℝ) * angle w u v) / 2^40) = angle u v w + angle v w u + angle w u v := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp
  have b : ((((2^40 : ℕ) : ℝ) * hE u v w + ((2^40 : ℕ) : ℝ) * hE v w u + ((2^40 : ℕ) : ℝ) * hE w u v) / 2^40) = hE u v w + hE v w u + hE w u v := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp
  rw [a, b] at key
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, sub_zero] at key
  linarith
/-- the face function of the area certificate -/
def aG (u v w : ℝ) : ℝ := angle u v w + angle v w u + angle w u v - (polyF u + polyF v + polyF w) -
      (polyH u * hinge u v w + polyH v * hinge v w u + polyH w * hinge w u v)
theorem aG_sw (u v w : ℝ) : aG u v w = aG u w v := by
  unfold aG; rw [angle_sw u v w, angle_sw v w u, angle_sw w u v, hinge_sw u v w, hinge_sw v w u, hinge_sw w u v]; ring
theorem aG_ro (u v w : ℝ) : aG u v w = aG v w u := by unfold aG; ring
theorem sup_sw {u v w : ℝ} (h : Supported u v w) : Supported u w v := by
  unfold Supported at *; rw [gram_sw u w v]; refine ⟨h.1, le_of_eq_of_le ?_ h.2⟩; ring
theorem sup_ro {u v w : ℝ} (h : Supported u v w) : Supported v w u := by
  unfold Supported at *; rw [← gram_ro u v w]; refine ⟨h.1, le_of_eq_of_le ?_ h.2⟩; ring
/-- **C14** -/
theorem area_ineq {u v w : ℝ} (hd : FaceDom u v w) (hu : 0.4112 < u) (hv : 0.4112 < v) (hw : 0.4112 < w) (hs : Supported u v w) : 12 * Real.pi / 11 < aG u v w := by
  obtain ⟨⟨-, u1⟩, ⟨-, v1⟩, ⟨-, w1⟩, d1, d2, d3⟩ := hd
  have key {x y z : ℝ} (x0 : 0.4112 < x) (z1 : z ≤ 0.811) (xy : x ≤ y) (yz : y ≤ z) (d : 0.54 ≤ x ∨ 0.54 ≤ y) (s : Supported x y z) : 12 * Real.pi / 11 < aG x y z :=
    area_sorted x0 z1 xy yz (by rcases d with d | d <;> linarith) s
  rcases le_total u v with a | a <;> rcases le_total v w with b | b <;> rcases le_total u w with c | c
  · exact key hu w1 a b d1 hs
  · exact key hu w1 a b d1 hs
  · rw [aG_sw]; exact key hu v1 c b d2 (sup_sw hs)
  · rw [aG_ro, aG_ro]; exact key hw v1 c a d2.symm (sup_ro (sup_ro hs))
  · rw [aG_ro, aG_sw]; exact key hv w1 a c d1.symm (sup_sw (sup_ro hs))
  · rw [aG_ro]; exact key hv u1 b c d3 (sup_ro hs)
  · rw [aG_sw, aG_ro]; exact key hw u1 b a d3.symm (sup_ro (sup_sw hs))
  · rw [aG_sw, aG_ro]; exact key hw u1 b a d3.symm (sup_ro (sup_sw hs))
end P24.PriceCalc
