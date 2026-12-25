import P24.PriceLeafPol
import P24.PriceCalcTst
/-!
# Soundness of the test of one box: a face function is positive there
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.Curv P24.CaseGeometry
open MvPolynomial (X C)

/-- what the program needs to know about a face function -/
structure FnOk (F : Fn) (c1 c2 c3 : ℕ → ℤ) : Prop where
  w1 : Cw F.y1 c1
  w2 : Cw F.y2 c2
  w3 : Cw F.y3 c3
  fl : F.fl ≤ 1
  yD : 24 * 2^68 ≤ F.yD
  a1 : F.a1 ≤ 2^45
  a2 : F.a2 ≤ 2^45
  a3 : F.a3 ≤ 2^45
  h1 : F.h1 ≤ 2^45
  h2 : F.h2 ≤ 2^45
  h3 : F.h3 ≤ 2^45
  w : F.w ≤ 2^100
  w0 : F.w0 ≤ 2^100
/-- the face function -/
def Fv (F : Fn) (c1 c2 c3 : ℕ → ℤ) (u v w : ℝ) : ℝ :=
  (F.fl * fE u / 2 + cpv c1 F.yD u) + (F.fl * fE v / 2 + cpv c2 F.yD v) + (F.fl * fE w / 2 + cpv c3 F.yD w) +
    (F.a1 * angle u v w + F.a2 * angle v w u + F.a3 * angle w u v) / 2^40 - (F.h1 * hE u v w + F.h2 * hE v w u + F.h3 * hE w u v) / 2^40 -
    (F.w - F.w0) / 2^78

/-- the last step -/
theorem leaf_alg {S V Y O1 O2 O3 A1 A0 qx q0 e k n4 H Dx G T m nG R g1 g2 ky hh lg sq w w0 : ℝ} (S0 : 0 < S) (hO : Y - 18 - ky * n4 ≤ O1 + O2 + O3)
    (hA : 1/4 * A0 + (qx - q0) - e - k * n4 ≤ 1/4 * A1) (h0 : q0 * 4 ≤ A0) (hG : 2^38 * H * S = Dx * G) (hD : |Dx - T| ≤ R * T) (T0 : 0 < T) (Tm : T ≤ m) (Gb : |G| ≤ nG)
    (R0 : 0 ≤ R) (hR : m * nG * R ≤ g1 + g2 * n4) (hh1 : |T * G - lg| ≤ hh * n4) (n0 : 0 ≤ n4) (nsq : n4 ≤ sq)
    (kp : 0 ≤ S * (k * 2^40 + ky) + (g2 + hh)) (test : 0 < (S * (2^40 * qx + Y + w0 - w) - lg) - (S * (e * 2^40 + 18) + g1) - (S * (k * 2^40 + ky) + (g2 + hh)) * sq)
    (hV : 2^78 * V = O1 + O2 + O3 + 2^38 * A1 - 2^38 * H - w + w0) : 0 < V := by
  have b1 : Dx * G ≤ T * G + (g1 + g2 * n4) := by
    have : (Dx - T) * G ≤ R * m * nG := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hD.trans (mul_le_mul_of_nonneg_left Tm R0)) Gb (abs_nonneg _) (mul_nonneg R0 (T0.le.trans Tm))
    nlinarith
  have b2 := (abs_le.mp hh1).2
  have b3 := mul_le_mul_of_nonneg_left nsq kp
  have p : 0 < S * (2^78 * V) := by
    rw [hV]
    have c1 := mul_le_mul_of_nonneg_left hO S0.le
    have c2 := mul_le_mul_of_nonneg_left hA S0.le
    have c3 := mul_le_mul_of_nonneg_left h0 S0.le
    nlinarith
  have := (mul_pos_iff_of_pos_left S0).mp p
  linarith

theorem rat_spec {d r : ℕ} (hr : 0 < r) (hd : d ≤ r) : rat d r ≤ 16 ∧ (16 * d : ℝ) / r ≤ rat d r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [rat, r_div, r_add, r_mul, r_sub]
  constructor
  · rw [Nat.div_le_iff_le_mul_add_pred hr]
    have : 16 * d ≤ r * 16 := by omega
    omega
  · rw [div_le_iff₀ hr']
    have := Nat.lt_div_mul_add (a := 16 * d + (r - 1)) hr
    have k : 16 * d ≤ (16 * d + (r - 1)) / r * r := by omega
    exact_mod_cast k
/-- coordinates in the box -/
theorem box_co {a c b r : ℕ} (hr : r = P24.PC.max (Nat.sub c a) (Nat.sub b c)) (h : rng a c b r = true) {u : ℝ} (h1 : (a:ℝ) ≤ 40000 * u) (h2 : 40000 * u ≤ b) :
    c + r < 40000 ∧ rat (Nat.sub c a) r ≤ 16 ∧ rat (Nat.sub b c) r ≤ 16 ∧ ∃ x : ℝ, uu c r x = u ∧ |x| ≤ 1 ∧ -((rat (Nat.sub c a) r : ℕ) : ℝ) ≤ 16 * x ∧ 16 * x ≤ (rat (Nat.sub b c) r : ℕ) := by
  rw [rng, r_bt, r_bt, r_bt, r_ble, r_ble, r_blt, r_blt, QQ_eq, r_add] at h
  obtain ⟨ac, cb, r0, cr⟩ := h
  have m1 : Nat.sub c a ≤ r ∧ Nat.sub b c ≤ r := by
    rw [hr, P24.PC.max, r_cnd]; split_ifs with g
    · exact ⟨r_ble.mp g, le_rfl⟩
    · rw [r_ble] at g; exact ⟨le_rfl, (not_le.mp g).le⟩
  clear hr
  have r0' : (0:ℝ) < r := by exact_mod_cast r0
  obtain ⟨s1, t1⟩ := rat_spec r0 m1.1
  obtain ⟨s2, t2⟩ := rat_spec r0 m1.2
  have d1 : ((Nat.sub c a : ℕ) : ℝ) = c - a := Nat.cast_sub ac
  have d2 : ((Nat.sub b c : ℕ) : ℝ) = b - c := Nat.cast_sub cb
  have m1' : (c:ℝ) - a ≤ r := by rw [← d1]; exact_mod_cast m1.1
  have m2' : (b:ℝ) - c ≤ r := by rw [← d2]; exact_mod_cast m1.2
  refine ⟨cr, s1, s2, (40000 * u - c) / r, by unfold uu; field_simp; ring, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor
    · rw [le_div_iff₀ r0']; linarith
    · rw [div_le_iff₀ r0']; linarith
  · refine le_trans (neg_le_neg t1) ?_
    rw [d1, ← neg_div, mul_div_assoc', div_le_div_iff_of_pos_right r0']; linarith
  · refine le_trans ?_ t2
    rw [d2, mul_div_assoc', div_le_div_iff_of_pos_right r0']; linarith
end P24.PriceCalc
