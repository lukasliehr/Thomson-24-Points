import P24.TermBound
import P24.RefMain

/-! # The rounded products of the reference configuration -/

noncomputable section
namespace P24.Term
open Finset
open scoped RealInnerProductSpace

/-- the products of the reference configuration by the relative label, in the unit `2 ^ (-45)`; the entry 0 is not used -/
def tauN (a : Label) : ℤ := ![0, 17056094609265, -21463713216328, -30776753481769, 26120233349048, 26120233349048, -18343638249158,
  -33896828448939, 24568818936978, 2203809303532, 2203809303532, -28976437544042, 24861706849874, -9687516490562, 1910921390671,
  -17085111749948, 24861706849874, 1910921390671, -17085111749948, -9687516490562, 6860329436252, 8313860923060, 6860329436252,
  -22034519795564] a

/-- the products of the coordinates of the first point in the unit `10 ^ (-13)` -/
def lat (i k : Fin 3) : ℤ := (![![7423816825010, 3804619302700, 2156382146169], ![3804619302700, 1949822898338, 1105120631435],
  ![2156382146169, 1105120631435, 626360276650]] : Fin 3 → Fin 3 → ℤ) i k

theorem tau_near {b c : ℝ} (h : Critical b c) (a : Label) (ha : a ≠ 0) :
    |(tauN a : ℝ) / 2 ^ 45 - Ref.sR b c a| ≤ 1 / 10 ^ 11 := by
  obtain ⟨b1, b2, c1, c2, -, -⟩ := Ref.digits h
  have b1' : (512488305191310 / 10 ^ 15 : ℝ) ≤ b := le_trans (by unfold b0; norm_num) b1.le
  have b2' : b ≤ (512488305191311 / 10 ^ 15 : ℝ) := b2.le.trans (by unfold b0; norm_num)
  have c1' : (290468124012041 / 10 ^ 15 : ℝ) ≤ c := le_trans (by unfold c0; norm_num) c1.le
  have c2' : c ≤ (290468124012042 / 10 ^ 15 : ℝ) := c2.le.trans (by unfold c0; norm_num)
  have hs : Ref.scale b c ^ 2 * (1 + b ^ 2 + c ^ 2) = 1 := by
    rw [Ref.scale_sq]; exact inv_mul_cancel₀ (by positivity)
  have hp := Ref.scale_pos b c
  set s := Ref.scale b c with hsd
  have q : (0 : ℝ) ≤ s ^ 2 := by positivity
  have p1 := mul_le_mul_of_nonneg_left b1' q
  have p2 := mul_le_mul_of_nonneg_left b2' q
  have p3 := mul_le_mul_of_nonneg_left c1' q
  have p4 := mul_le_mul_of_nonneg_left c2' q
  have hb0 : (0 : ℝ) ≤ b := le_trans (by norm_num) b1'
  have hc0 : (0 : ℝ) ≤ c := le_trans (by norm_num) c1'
  have p5 := mul_le_mul_of_nonneg_left (mul_le_mul b1' b1' (by norm_num) hb0) q
  have p6 := mul_le_mul_of_nonneg_left (mul_le_mul b2' b2' hb0 (by norm_num)) q
  have p7 := mul_le_mul_of_nonneg_left (mul_le_mul c1' c1' (by norm_num) hc0) q
  have p8 := mul_le_mul_of_nonneg_left (mul_le_mul c2' c2' hc0 (by norm_num)) q
  have p9 := mul_le_mul_of_nonneg_left (mul_le_mul b1' c1' (by norm_num) hb0) q
  have p10 := mul_le_mul_of_nonneg_left (mul_le_mul b2' c2' hc0 (by norm_num)) q
  let X : Fin 3 → Fin 3 → ℝ := fun i k => s ^ 2 * ((![1, b, c] : Fin 3 → ℝ) i * (![1, b, c] : Fin 3 → ℝ) k)
  have hX : ∀ i k, |X i k - (lat i k : ℝ) / 10 ^ 13| ≤ 2 / 10 ^ 13 := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp only [X, lat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_le] <;>
      push_cast <;> constructor <;> linarith
  have e : Ref.sR b c a = ∑ i, ∑ k, (Ref.mat a i k : ℝ) * X i k := by
    have t : Ref.xv b c = fun i => s * (![1, b, c] : Fin 3 → ℝ) i := by
      funext i; fin_cases i <;> simp [Ref.xv, mul_comm, hsd]
    simp only [Ref.sR, Ref.dot, Ref.act, t, X, Fin.sum_univ_three]
    ring
  have hM : ∀ i k, |(Ref.mat a i k : ℝ)| ≤ 1 := by
    intro i k
    have : ∀ (a : Fin 24) (i k : Fin 3), |Ref.mat a i k| ≤ 1 := by decide +kernel
    exact_mod_cast this a i k
  have d1 : |∑ i, ∑ k, (Ref.mat a i k : ℝ) * (X i k - (lat i k : ℝ) / 10 ^ 13)| ≤ 18 / 10 ^ 13 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k _ => (abs_mul _ _).le.trans (mul_le_mul (hM i k) (hX i k) (abs_nonneg _) zero_le_one))).trans ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have d2 : |(tauN a : ℝ) / 2 ^ 45 - ∑ i, ∑ k, (Ref.mat a i k : ℝ) * ((lat i k : ℝ) / 10 ^ 13)| ≤ 1 / 10 ^ 12 := by
    have t : ∀ a : Fin 24, a ≠ 0 → |tauN a * 10 ^ 13 - 2 ^ 45 * ∑ i, ∑ k, Ref.mat a i k * lat i k| ≤ 10 * 2 ^ 45 := by decide +kernel
    have t' : |(tauN a : ℝ) * 10 ^ 13 - 2 ^ 45 * ∑ i, ∑ k, (Ref.mat a i k : ℝ) * lat i k| ≤ 10 * 2 ^ 45 := by exact_mod_cast t a ha
    have t2 : (tauN a : ℝ) / 2 ^ 45 - ∑ i, ∑ k, (Ref.mat a i k : ℝ) * ((lat i k : ℝ) / 10 ^ 13) =
        ((tauN a : ℝ) * 10 ^ 13 - 2 ^ 45 * ∑ i, ∑ k, (Ref.mat a i k : ℝ) * lat i k) / (2 ^ 45 * 10 ^ 13) := by
      simp only [Fin.sum_univ_three]; field_simp
    rw [t2, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 45 * 10 ^ 13 by positivity), div_le_iff₀ (by positivity)]
    refine t'.trans (le_of_eq (by norm_num))
  have d3 : (tauN a : ℝ) / 2 ^ 45 - Ref.sR b c a = ((tauN a : ℝ) / 2 ^ 45 - ∑ i, ∑ k, (Ref.mat a i k : ℝ) * ((lat i k : ℝ) / 10 ^ 13)) -
      ∑ i, ∑ k, (Ref.mat a i k : ℝ) * (X i k - (lat i k : ℝ) / 10 ^ 13) := by
    rw [e]; simp only [mul_sub, sum_sub_distrib]; ring
  rw [d3]
  refine (abs_sub _ _).trans ((add_le_add d2 d1).trans (by norm_num))

theorem rel_mul : ∀ i j, rel i j = Ref.mul (Ref.inv i) j := by decide +kernel

theorem ref_near {b c : ℝ} (h : Critical b c) :
    gram2 (fun i j => (tauN (rel i j) : ℝ) / 2 ^ 45) (prod (conf b c)) ≤ (1 / 10 ^ 9) ^ 2 := by
  have k : ∀ i j : Label, (if i < j then ((tauN (rel i j) : ℝ) / 2 ^ 45 - prod (conf b c) i j) ^ 2 else 0) ≤ (1 / 10 ^ 11) ^ 2 := by
    intro i j
    split_ifs with hij
    · have := tau_near h (rel i j) (rel_ne hij.ne)
      rw [prod, Ref.inner_quot, ← rel_mul]
      exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    · positivity
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => k i j).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end P24.Term
end
