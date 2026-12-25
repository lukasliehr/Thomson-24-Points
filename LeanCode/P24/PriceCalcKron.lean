import P24.PriceCalcLane
/-!
# Numbers that stand for polynomials in three variables (lanes of 256 bits, `x_2 = x_1^11`, `x_3 = x_1^121`)

`Pl p N`: `N` is the value of `p`; `Rp d p N`: `N` is the value plus the offset for the degree `d`; `Ba d p N`: the lanes of `N` contain the coefficients plus `2^243`.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset MvPolynomial P24.Walk P24.PC
noncomputable abbrev Ev : Pol →+* ℤ := ev 11 256
def Pl (p : Pol) (N : ℕ) : Prop := (N : ℤ) = Ev p
def Rp (d : ℕ) (p : Pol) (N : ℕ) : Prop := (N : ℤ) = Ev p + 2^(ke d)
def Ba (d : ℕ) (p : Pol) (N : ℕ) : Prop := Bal 11 256 (121 * d + 1) p N

theorem ke_eq (d : ℕ) : ke d = 256 * (121 * d) + 255 := by rw [ke, r_add, r_mul]; ring
theorem of_eq (d : ℕ) : of d = 2^(ke d) := r_pw _
theorem wt_le {m : Mon} {d : ℕ} (h : dg m ≤ d) : wt 11 m ≤ 121 * d := by unfold wt dg at *; omega
theorem Ev_abs {p : Pol} {d M : ℕ} (h : Bd p d M) (hM : M < 2^255) : |Ev p| < 2^(ke d) := by
  refine (ev_abs (D := 11) (n := 121 * d) 256 fun m hm => wt_le (h.1 m hm)).trans_lt ?_
  rw [ke_eq, pow_add, mul_comm]
  have : ((nm p : ℕ) : ℤ) < 2^255 := by exact_mod_cast h.2.trans_lt hM
  exact mul_lt_mul_of_pos_left this (by positivity)
theorem Rp.of_sub {p : Pol} {d M A B : ℕ} (e : (A : ℤ) - B = Ev p + 2^(ke d)) (h : Bd p d M) (hM : M < 2^255) : Rp d p (A - B) := by
  have := (abs_lt.mp (Ev_abs h hM)).1
  have : B ≤ A := by have : (B : ℤ) ≤ A := by linarith
                     exact_mod_cast this
  rw [Rp, Nat.cast_sub this, e]
theorem Jd_eq (d : ℕ) : Jd d = ls 256 (range (121 * d + 1)) := by
  rw [Jd, r_add, r_mul, ones_eq (by norm_num), ls]
theorem ls_int (S : Finset ℕ) : ((ls 256 S : ℕ) : ℤ) = ∑ e ∈ S, 2^(256 * e) := by rw [ls]; push_cast; rfl
theorem Ba.mk {p : Pol} {d M N : ℕ} (hd : d ≤ 10) (h : Bd p d M) (hM : M < 2^243) (e : (N : ℤ) = Ev p + 2^243 * (Jd d : ℕ)) : Ba d p N where
  wt m hm := by have := wt_le (h.1 m hm); omega
  dg m hm := by have := h.1 m hm; omega
  nm := h.2.trans_lt hM
  val := by rw [e, Jd_eq, ls_int]
theorem Ba.of_sub {p : Pol} {d M A B : ℕ} (hd : d ≤ 10) (h : Bd p d M) (hM : M < 2^243) (e : (A : ℤ) - B = Ev p + 2^243 * (Jd d : ℕ)) : Ba d p (A - B) := by
  refine Ba.mk hd h hM ?_
  have nn : 0 ≤ Ev p + 2^243 * (Jd d : ℕ) := by
    rw [Ev, ev_cf (n := 121 * d + 1) 256 (fun m hm => by have := wt_le (h.1 m hm); omega), Jd_eq, ls_int, mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun e => (2:ℤ)^243 * 2^(256 * e)), ← sum_add_distrib]
    refine sum_nonneg fun k _ => ?_
    rw [← add_mul]
    have a : ((cf 11 p k).natAbs : ℤ) < 2^243 := by exact_mod_cast (cf_le 11 p k).trans_lt (h.2.trans_lt hM)
    rw [Int.natCast_natAbs] at a
    have := (abs_lt.mp a).1
    exact mul_nonneg (by linarith) (by positivity)
  have : B ≤ A := by have : (B : ℤ) ≤ A := by linarith
                     exact_mod_cast this
  rw [Nat.cast_sub this, e]

/-! ### The polynomial of a word -/
theorem Pl.const (c : ℕ) : Pl (C (c : ℤ)) c := by rw [Pl, ev_C]
theorem Pl.add {p q : Pol} {a b : ℕ} (h : Pl p a) (k : Pl q b) : Pl (p + q) (Nat.add a b) := by rw [Pl, r_add, map_add, ← h, ← k]; push_cast; rfl
theorem Pl.mul {p q : Pol} {a b : ℕ} (h : Pl p a) (k : Pl q b) : Pl (p * q) (Nat.mul a b) := by rw [Pl, r_mul, map_mul, ← h, ← k]; push_cast; rfl
theorem Pl.shl {p : Pol} {a : ℕ} (h : Pl p a) (k : ℕ) : Pl (p * C (2^k)) (Nat.shiftLeft a k) := by
  rw [Pl, r_shl, map_mul, ev_C, ← h]; push_cast; rfl
theorem Pl.xv0 (r : ℕ) : Pl (C (r : ℤ) * X 0) (xv r 1) := by
  rw [Pl, xv, r_shl, map_mul, ev_C, ev_X0]; push_cast; rfl
theorem Pl.xv1 (r : ℕ) : Pl (C (r : ℤ) * X 1) (xv r 11) := by
  rw [Pl, xv, r_shl, map_mul, ev_C, ev_X1]; push_cast; rfl
theorem Pl.xv2 (r : ℕ) : Pl (C (r : ℤ) * X 2) (xv r 121) := by
  rw [Pl, xv, r_shl, map_mul, ev_C, ev_X2]; push_cast; rfl
theorem Rp.mul {p q : Pol} {d e M N a b : ℕ} (h : Rp d p a) (k : Rp e q b) (hp : Bd p d M) (hq : Bd q e N) (hM : M * N < 2^255) :
    Rp (d + e) (p * q) (mD d e a b) := by
  rw [mD]; simp only [r_add, r_sub, r_mul, r_shl, r_pw, of_eq]
  refine Rp.of_sub ?_ (hp.mul hq) hM
  push_cast; rw [h, k, map_mul, pow_add]; ring
theorem Ba.of_rp {p : Pol} {d M N : ℕ} (hd : d ≤ 10) (h : Rp d p N) (hp : Bd p d M) (hM : M < 2^243) : Ba d p (ba d N) := by
  rw [ba]; simp only [r_add, r_sub, r_shl, of_eq]
  refine Ba.of_sub hd hp hM ?_
  push_cast; rw [h]; ring

/-! ### Lanes of the monomials of degree at most 3 -/
def SL : Finset ℕ := {0, 1, 11, 121, 2, 12, 22, 122, 132, 242, 3, 13, 23, 33, 123, 133, 143, 243, 253, 363}
theorem JL_eq : JL = ls 256 SL := by decide +kernel
theorem lanes_low : ∀ a < 11, ∀ b < 11, ∀ c < 11, (a + 11 * b + 11 * 11 * c ∈ SL ↔ a + b + c ≤ 3) := by decide +kernel
theorem mem_SL {m : Mon} (h : dg m ≤ 10) : wt 11 m ∈ SL ↔ dg m ≤ 3 := by
  unfold dg wt at *
  exact lanes_low (m 0) (by omega) (m 1) (by omega) (m 2) (by omega)
theorem SL_sub {d : ℕ} (hd : 3 ≤ d) : SL ⊆ range (121 * d + 1) := by
  have : SL ⊆ range 364 := by decide +kernel
  exact this.trans (range_subset_range.mpr (by omega))
theorem Ba.nl {p : Pol} {d N : ℕ} (h : Ba d p N) (h3 : 3 ≤ d) (hd : d ≤ 10) : nl N = lo 3 p := by
  rw [P24.PC.nl, JL_eq, Bal.nrm h (by norm_num) (by omega) (SL_sub h3), lo]
  refine sum_congr (filter_congr fun m hm => mem_SL (by have := h.dg m hm; omega)) fun _ _ => rfl
theorem Ba.nh {p : Pol} {d N : ℕ} (h : Ba d p N) (h3 : 3 ≤ d) (hd : d ≤ 10) : nh d N = hi 3 p := by
  have : Nat.sub (Jd d) JL = ls 256 (range (121 * d + 1) \ SL) := by
    rw [r_sub, Jd_eq, JL_eq, ls, ls, ls, ← sum_sdiff (SL_sub h3), Nat.add_sub_cancel]
  rw [P24.PC.nh, this, Bal.nrm h (by norm_num) (by omega) sdiff_subset, hi]
  refine sum_congr (filter_congr fun m hm => ?_) fun _ _ => rfl
  rw [mem_sdiff, mem_SL (by have := h.dg m hm; omega)]
  exact ⟨fun a => a.2, fun a => ⟨mem_range.mpr (h.wt m hm), a⟩⟩
theorem Ba.na {p : Pol} {d N : ℕ} (h : Ba d p N) (hd : d ≤ 10) : na d N = nm p := by
  rw [P24.PC.na, Jd_eq, Bal.nrm h (by norm_num) (by omega) subset_rfl, PriceCalc.nm]
  exact sum_congr (filter_true_of_mem fun m hm => mem_range.mpr (h.wt m hm)) fun _ _ => rfl
theorem Ba.dgt {p : Pol} {d N : ℕ} (h : Ba d p N) (hd : d ≤ 10) {m : Mon} (hm : PriceCalc.dg m ≤ d) :
    (P24.PC.dgt 256 N (PriceCalc.wt 11 m) : ℤ) = p.coeff m + 2^243 :=
  Bal.dgt h (by norm_num) (by omega) (by have := wt_le hm; omega)
end P24.PriceCalc
