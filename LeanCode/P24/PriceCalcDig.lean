import P24.PriceCalcKron
/-!
# The polynomials of degree 3 that a certificate proposes, and their radial derivatives
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset MvPolynomial P24.Walk P24.PC
/-- digits of `z` in a set of lanes -/
def zd (wd z e : ℕ) : ℕ := (z >>> (256 * e)) % 2^wd
theorem zd_lt (wd z e : ℕ) : zd wd z e < 2^wd := Nat.mod_lt _ (by positivity)
theorem and_ls {wd : ℕ} (hw : wd ≤ 256) (z : ℕ) (S : Finset ℕ) : z &&& (ls 256 S * (2^wd - 1)) = ∑ e ∈ S, zd wd z e * 2^(256 * e) := by
  obtain ⟨n, hn⟩ : ∃ n, S ⊆ range n := ⟨S.sup id + 1, fun e he => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) he))⟩
  have pp : 2^wd ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) hw
  have p0 : 0 < 2^wd := by positivity
  have e1 : ∑ e ∈ S, zd wd z e * 2^(256 * e) = pl 256 (Fin.val : Fin n → ℕ) (fun e => if (e : ℕ) ∈ S then zd wd z e else 0) := by
    rw [← lane_sum 256 n (fun e => if e ∈ S then zd wd z e else 0)]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hn]
  rw [e1, ls_eq hn, pl_mul]
  have inj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  apply nat_ext; intro t
  rw [and_bit, testBit_pl inj (fun a => ?_), testBit_pl inj (fun a => ?_)]
  · constructor
    · rintro ⟨a, e, he, b⟩
      refine ⟨e, he, ?_⟩
      by_cases s : (e : ℕ) ∈ S
      · rw [if_pos s, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at b
        rw [if_pos s, zd, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, he, Nat.div_add_mod, a, decide_eq_true b]; rfl
      · rw [if_neg s, zero_mul, Nat.zero_testBit] at b; exact absurd b (by decide)
    · rintro ⟨e, he, b⟩
      by_cases s : (e : ℕ) ∈ S
      · rw [if_pos s, zd, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, he, Nat.div_add_mod, Bool.and_eq_true, decide_eq_true_eq] at b
        exact ⟨b.2, e, he, by rw [if_pos s, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true b.1]⟩
      · rw [if_neg s, Nat.zero_testBit] at b; exact absurd b (by decide)
  · split_ifs
    · exact (zd_lt _ _ _).trans_le pp
    · positivity
  · split_ifs
    · omega
    · rw [zero_mul]; positivity

/-- exponents of degree at most 3 -/
def tri : Finset (ℕ × ℕ × ℕ) := (range 4 ×ˢ range 4 ×ˢ range 4).filter fun t => t.1 + t.2.1 + t.2.2 ≤ 3
def tw (t : ℕ × ℕ × ℕ) : ℕ := t.1 + 11 * t.2.1 + 121 * t.2.2
noncomputable def tm (t : ℕ × ℕ × ℕ) : Mon := Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2]
@[simp] theorem tm0 (t : ℕ × ℕ × ℕ) : tm t 0 = t.1 := rfl
@[simp] theorem tm1 (t : ℕ × ℕ × ℕ) : tm t 1 = t.2.1 := rfl
@[simp] theorem tm2 (t : ℕ × ℕ × ℕ) : tm t 2 = t.2.2 := rfl
theorem wt_tm (t : ℕ × ℕ × ℕ) : wt 11 (tm t) = tw t := by simp [wt, tw]
theorem dg_tm (t : ℕ × ℕ × ℕ) : dg (tm t) = t.1 + t.2.1 + t.2.2 := by simp [dg]
theorem SL_img : SL = tri.image tw := by decide +kernel
theorem tw_inj : Set.InjOn tw (tri : Set (ℕ × ℕ × ℕ)) := by
  have : ∀ a ∈ tri, ∀ b ∈ tri, tw a = tw b → a = b := by decide +kernel
  exact fun a ha b hb h => this a ha b hb h
theorem sum_SL {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ e ∈ SL, f e = ∑ t ∈ tri, f (tw t) := by
  rw [SL_img, sum_image tw_inj]
/-- the polynomial with the digits minus `2^(wd-1)`, and `Σ x_i ∂_i` of it -/
noncomputable def Tp (wd z : ℕ) : Pol := ∑ t ∈ tri, monomial (tm t) ((zd wd z (tw t) : ℤ) - 2^(wd - 1))
noncomputable def Tw (wd z : ℕ) : Pol := ∑ t ∈ tri, monomial (tm t) (((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) * ((zd wd z (tw t) : ℤ) - 2^(wd - 1)))
theorem dig_abs {wd : ℕ} (h : 0 < wd) (z e : ℕ) : ((zd wd z e : ℤ) - 2^(wd - 1)).natAbs ≤ 2^(wd - 1) := by
  have := zd_lt wd z e
  have k : 2^wd = 2 * 2^(wd - 1) := by rw [← pow_succ']; congr 1; omega
  rw [k] at this
  zify; rw [abs_le]
  have : (zd wd z e : ℤ) < 2 * 2^(wd - 1) := by exact_mod_cast this
  constructor <;> [linarith [Int.natCast_nonneg (zd wd z e)]; linarith]
theorem tri_deg {t : ℕ × ℕ × ℕ} (h : t ∈ tri) : t.1 + t.2.1 + t.2.2 ≤ 3 := (mem_filter.mp h).2
theorem Tp_bd {wd : ℕ} (h : 0 < wd) (z : ℕ) : Bd (Tp wd z) 3 (20 * 2^(wd - 1)) := by
  refine (Bd.sum tri _ 3 (fun _ => 2^(wd - 1)) fun t ht => (Bd.monomial _ _).mono (by rw [dg_tm]; exact tri_deg ht) (dig_abs h _ _)).mono le_rfl ?_
  rw [sum_const, show tri.card = 20 by decide +kernel, smul_eq_mul]
theorem Tw_bd {wd : ℕ} (h : 0 < wd) (z : ℕ) : Bd (Tw wd z) 3 (60 * 2^(wd - 1)) := by
  refine (Bd.sum tri _ 3 (fun _ => 3 * 2^(wd - 1)) fun t ht => (Bd.monomial _ _).mono (by rw [dg_tm]; exact tri_deg ht) ?_).mono le_rfl ?_
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (tri_deg ht) (dig_abs h _ _)
  · rw [sum_const, show tri.card = 20 by decide +kernel, smul_eq_mul]; omega
/-- `z` has digits in the lanes of the monomials of degree at most 3 only -/
def Gd (wd z : ℕ) : Prop := z &&& (JL * (2^wd - 1)) = z
theorem gat_gd (wd h : ℕ) : Gd wd (gat wd h) := by
  rw [Gd, gat]; simp only [r_and, r_mul, r_sub, r_pw]; rw [Nat.and_assoc, Nat.and_self]
theorem Gd.sum {wd z : ℕ} (hw : wd ≤ 256) (h : Gd wd z) : z = ∑ t ∈ tri, zd wd z (tw t) * 2^(256 * tw t) := by
  conv_lhs => rw [← h]
  rw [JL_eq, and_ls hw, sum_SL fun e => zd wd z e * 2^(256 * e)]
theorem Ev_tri (c : ℕ × ℕ × ℕ → ℤ) : Ev (∑ t ∈ tri, monomial (tm t) (c t)) = ∑ t ∈ tri, c t * 2^(256 * tw t) := by
  rw [map_sum]; exact sum_congr rfl fun t _ => by rw [ev_monomial, wt_tm]
theorem JL_int : ((JL : ℕ) : ℤ) = ∑ t ∈ tri, 2^(256 * tw t) := by
  rw [JL_eq, ls_int, sum_SL fun e => (2:ℤ)^(256 * e)]
/-- the digits as polynomial -/
theorem Gd.ev {wd z : ℕ} (hw : wd ≤ 256) (h : Gd wd z) : (z : ℤ) = Ev (Tp wd z) + 2^(wd - 1) * (JL : ℕ) := by
  rw [Tp, Ev_tri, JL_int, mul_sum, ← sum_add_distrib]
  conv_lhs => rw [h.sum hw]
  push_cast
  exact sum_congr rfl fun t _ => by ring
theorem Gd.unp {wd z : ℕ} (h0 : 0 < wd) (hw : wd ≤ 128) (h : Gd wd z) : Rp 3 (Tp wd z) (unp wd z) := by
  rw [P24.PC.unp]; simp only [r_add, r_sub, r_shl, of_eq]
  refine Rp.of_sub ?_ (Tp_bd h0 z) ?_
  · push_cast; rw [h.ev (by omega)]; ring
  · calc 20 * 2^(wd - 1) ≤ 20 * 2^127 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2^255 := by norm_num
def S1 : Finset ℕ := {1, 11, 121}
def S2 : Finset ℕ := {2, 12, 22, 122, 132, 242}
def S3 : Finset ℕ := {3, 13, 23, 33, 123, 133, 143, 243, 253, 363}
theorem J1_eq : J1 = ls 256 S1 := by decide +kernel
theorem J2_eq : J2 = ls 256 S2 := by decide +kernel
theorem J3_eq : J3 = ls 256 S3 := by decide +kernel
theorem S123 : (S1 = (tri.filter fun t => t.1 + t.2.1 + t.2.2 = 1).image tw) ∧ (S2 = (tri.filter fun t => t.1 + t.2.1 + t.2.2 = 2).image tw) ∧
    (S3 = (tri.filter fun t => t.1 + t.2.1 + t.2.2 = 3).image tw) := by decide +kernel
theorem sum_lay {S : Finset ℕ} {k : ℕ} (h : S = (tri.filter fun t => t.1 + t.2.1 + t.2.2 = k).image tw) (f : ℕ → ℤ) :
    ∑ e ∈ S, f e = ∑ t ∈ tri, if t.1 + t.2.1 + t.2.2 = k then f (tw t) else 0 := by
  rw [h, sum_image (tw_inj.mono fun t ht => (mem_filter.mp ht).1), sum_filter]
theorem lay (f : ℕ → ℤ) : ∑ e ∈ S1, f e + 2 * ∑ e ∈ S2, f e + 3 * ∑ e ∈ S3, f e = ∑ t ∈ tri, ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) * f (tw t) := by
  rw [sum_lay S123.1, sum_lay S123.2.1, sum_lay S123.2.2, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have := tri_deg ht
  generalize t.1 + t.2.1 + t.2.2 = k at *
  interval_cases k <;> simp
theorem Gd.unw {wd z : ℕ} (h0 : 0 < wd) (hw : wd ≤ 128) (h : Gd wd z) : Rp 3 (Tw wd z) (unw wd z) := by
  rw [P24.PC.unw]; simp only [r_add, r_sub, r_shl, r_mul, r_and, r_pw, of_eq]
  refine Rp.of_sub ?_ (Tw_bd h0 z) ?_
  · rw [J1_eq, J2_eq, J3_eq, and_ls (by omega), and_ls (by omega), and_ls (by omega)]
    push_cast
    rw [ls_int, ls_int, ls_int, Tw, Ev_tri]
    have a := lay fun e => (zd wd z e : ℤ) * 2^(256 * e)
    have b := lay fun e => (2:ℤ)^(256 * e)
    have c : ∑ t ∈ tri, (((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) * ((zd wd z (tw t) : ℤ) - 2^(wd - 1))) * 2^(256 * tw t)
        = ∑ t ∈ tri, ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) * ((zd wd z (tw t) : ℤ) * 2^(256 * tw t)) - (∑ t ∈ tri, ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) * 2^(256 * tw t)) * 2^(wd - 1) := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
    rw [c, ← a, ← b]; ring
  · calc 60 * 2^(wd - 1) ≤ 60 * 2^127 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2^255 := by norm_num

/-! ### Along a ray -/
theorem mo_smul (x : Fin 3 → ℝ) (s : ℝ) (m : Mon) : mo (fun i => s * x i) m = s ^ dg m * mo x m := by
  unfold mo dg; rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add]; ring
theorem at_tri (x : Fin 3 → ℝ) (c : ℕ × ℕ × ℕ → ℤ) : at' x (∑ t ∈ tri, monomial (tm t) (c t)) = ∑ t ∈ tri, (c t : ℝ) * mo x (tm t) := by
  rw [map_sum]; exact sum_congr rfl fun t _ => at_monomial _ _ _
/-- `s d/ds` of the first polynomial on a ray is the second -/
theorem ray (wd z : ℕ) (x : Fin 3 → ℝ) (s : ℝ) : ∃ d : ℝ, HasDerivAt (fun s => at' (fun i => s * x i) (Tp wd z)) d s ∧ s * d = at' (fun i => s * x i) (Tw wd z) := by
  refine ⟨∑ t ∈ tri, (((zd wd z (tw t) : ℤ) - 2^(wd - 1) : ℤ) : ℝ) * ((((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ) * s ^ (t.1 + t.2.1 + t.2.2 - 1)) * mo x (tm t)), ?_, ?_⟩
  · have e : (fun s => at' (fun i => s * x i) (Tp wd z)) =
        fun s => ∑ t ∈ tri, (((zd wd z (tw t) : ℤ) - 2^(wd - 1) : ℤ) : ℝ) * (s ^ (t.1 + t.2.1 + t.2.2) * mo x (tm t)) := by
      funext s; rw [Tp, at_tri]; exact sum_congr rfl fun t _ => by rw [mo_smul, dg_tm]
    rw [e]
    exact HasDerivAt.fun_sum fun t _ => ((hasDerivAt_pow _ s).mul_const _).const_mul _
  · rw [Tw, at_tri, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mo_smul, dg_tm]
    generalize t.1 + t.2.1 + t.2.2 = k
    cases k with
    | zero => simp
    | succ k => push_cast; rw [pow_succ]; ring
end P24.PriceCalc
