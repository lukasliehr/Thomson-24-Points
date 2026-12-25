import P24.PriceCalcPoly
import P24.PriceKernel
/-!
# The lanes of a number that stands for a polynomial

`Bal D w n p B`: the `n` lanes of width `w` of `B` contain the coefficients of `p` plus `2^(w-13)`.  Then `dgt` gives a coefficient and `nrm` the sum of the
absolute values of the coefficients in a set of lanes.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset MvPolynomial P24.Walk P24.PC
theorem r_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem r_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem r_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem r_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem r_div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem r_and (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem r_or (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem r_shr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem r_shl (a b : ℕ) : Nat.shiftLeft a b = a * 2^b := Nat.shiftLeft_eq a b
theorem r_pw (a : ℕ) : pw a = 2^a := by rw [pw, r_shl, one_mul]
theorem r_bt {a b : Bool} : bt a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [bt]
theorem r_cnd {α : Type} (b : Bool) (x y : α) : cnd b x y = if b = true then x else y := by cases b <;> rfl
theorem r_ble {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem r_blt {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]
theorem r_beq {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

theorem QQ_eq : QQ = 40000 := rfl
theorem ones_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : ones w n = ∑ e ∈ range n, 2^(w * e) := by
  rw [ones, r_div, r_sub, r_sub, r_pw, r_pw, r_mul]
  have : 2 ≤ 2^w := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
  rw [pow_mul, ← Nat.geomSum_eq this]
  exact sum_congr rfl fun e _ => by rw [pow_mul]
theorem lane_sum (w n : ℕ) (f : ℕ → ℕ) : ∑ e ∈ range n, f e * 2^(w * e) = pl w (Fin.val : Fin n → ℕ) (fun e => f e) :=
  (Fin.sum_univ_eq_sum_range (fun e => f e * 2^(w * e)) n).symm

structure Bal (D w n : ℕ) (p : Pol) (B : ℕ) : Prop where
  wt : ∀ m ∈ p.support, wt D m < n
  dg : ∀ m ∈ p.support, dg m < D
  nm : nm p < 2^(w - 13)
  val : (B : ℤ) = ev D w p + 2^(w - 13) * ∑ e ∈ range n, 2^(w * e)
/-- the content of a lane -/
noncomputable def lc (D w : ℕ) (p : Pol) (e : ℕ) : ℕ := (cf D p e + 2^(w - 13)).toNat
variable {D w n : ℕ} {p : Pol} {B : ℕ}
theorem Bal.cf_abs (h : Bal D w n p B) (e : ℕ) : |cf D p e| < 2^(w - 13) := by
  rw [← Int.natCast_natAbs]; exact_mod_cast (cf_le D p e).trans_lt h.nm
theorem Bal.lc (h : Bal D w n p B) (e : ℕ) : (lc D w p e : ℤ) = cf D p e + 2^(w - 13) := by
  have := (abs_lt.mp (h.cf_abs e)).1
  exact Int.toNat_of_nonneg (by linarith)
theorem Bal.lc_lt (h : Bal D w n p B) (e : ℕ) : PriceCalc.lc D w p e < 2^(w - 13 + 1) := by
  have := (abs_lt.mp (h.cf_abs e)).2
  have k := h.lc e
  have : (PriceCalc.lc D w p e : ℤ) < 2^(w - 13 + 1) := by rw [k, pow_succ]; linarith
  exact_mod_cast this
theorem Bal.eq_pl (h : Bal D w n p B) : B = pl w (Fin.val : Fin n → ℕ) (fun e => PriceCalc.lc D w p e) := by
  have : (B : ℤ) = (pl w (Fin.val : Fin n → ℕ) (fun e => PriceCalc.lc D w p e) : ℕ) := by
    rw [h.val, ev_cf w h.wt, mul_sum, ← Fin.sum_univ_eq_sum_range (fun e => (2:ℤ)^(w - 13) * 2^(w * e)) n, ← sum_add_distrib, pl, Nat.cast_sum]
    exact sum_congr rfl fun e _ => by rw [Nat.cast_mul, h.lc]; push_cast; ring
  exact_mod_cast this
theorem wide (hw : 13 < w) {x : ℕ} (h : x < 2^(w - 13 + 1)) : x < 2^w := h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem Bal.dgt (h : Bal D w n p B) (hw : 13 < w) {m : Mon} (hm : PriceCalc.dg m < D) (hn : PriceCalc.wt D m < n) :
    (P24.PC.dgt w B (PriceCalc.wt D m) : ℤ) = p.coeff m + 2^(w - 13) := by
  have k : P24.PC.dgt w B (PriceCalc.wt D m) = PriceCalc.lc D w p (PriceCalc.wt D m) := by
    rw [P24.PC.dgt, r_and, r_shr, r_sub, r_pw, r_mul, r_sub, h.eq_pl]
    have := pl_lane (w := w) (e := (Fin.val : Fin n → ℕ)) Fin.val_injective (f := fun e => PriceCalc.lc D w p e) (fun a => wide hw (h.lc_lt a))
      ⟨PriceCalc.wt D m, hn⟩ (c := w - 12) (by omega)
    refine this.trans (Nat.mod_eq_of_lt ?_)
    rw [show w - 12 = w - 13 + 1 by omega]; exact h.lc_lt _
  rw [k, h.lc, cf_wt (d := D - 1) (fun k hk => by have := h.dg k hk; omega) (by omega) m (by omega)]

/-- the lanes `S` -/
def ls (w : ℕ) (S : Finset ℕ) : ℕ := ∑ e ∈ S, 2^(w * e)
theorem ls_eq {S : Finset ℕ} (hS : S ⊆ range n) : ls w S = pl w (Fin.val : Fin n → ℕ) (fun e => if (e : ℕ) ∈ S then 1 else 0) := by
  rw [← lane_sum w n (fun e => if e ∈ S then 1 else 0), ls]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]
theorem lsum_pl {f : Fin n → ℕ} (hn : n < 2^12) (hw : 13 < w) (hf : ∀ e, f e < 2^(w - 13 + 1)) :
    lsum w (pl w (Fin.val : Fin n → ℕ) f) = ∑ e, f e := by
  rw [lsum, r_mod, r_sub, r_pw]
  refine pl_mod w _ f ?_
  have h1 : ∑ e, f e ≤ n * (2^(w - 13 + 1) - 1) := by
    refine (sum_le_card_nsmul univ f (2^(w - 13 + 1) - 1) fun e _ => Nat.le_sub_one_of_lt (hf e)).trans ?_
    simp
  have h2 : 2^12 * 2^(w - 13 + 1) = 2^w := by rw [← pow_add]; congr 1; omega
  have h3 : 0 < 2^(w - 13 + 1) := by positivity
  generalize 2^(w - 13 + 1) = a at *
  have h4 : n * (a - 1) ≤ (2^12 - 1) * (a - 1) := Nat.mul_le_mul_right _ (by omega)
  have : 1 ≤ 2^12 * a := by omega
  omega

/-- the absolute values of the coefficients in a set of lanes -/
theorem sum_cf (h : ∀ m ∈ p.support, PriceCalc.dg m < D) (hn : ∀ m ∈ p.support, PriceCalc.wt D m < n) (S : Finset ℕ) :
    ∑ e : Fin n, (if (e : ℕ) ∈ S then (cf D p e).natAbs else 0) = ∑ m ∈ p.support with PriceCalc.wt D m ∈ S, (p.coeff m).natAbs := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun e => if e ∈ S then (cf D p e).natAbs else 0) n,
    ← sum_fiberwise_of_maps_to (s := p.support.filter fun m => PriceCalc.wt D m ∈ S) (t := range n) (g := PriceCalc.wt D)
      (fun m hm => mem_range.mpr (hn m (mem_filter.mp hm).1))]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ S
  · rw [if_pos he, cf]
    have : (p.support.filter fun m => PriceCalc.wt D m ∈ S).filter (fun m => PriceCalc.wt D m = e) = p.support.filter fun m => PriceCalc.wt D m = e := by
      ext m; simp only [mem_filter]
      exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, a.2 ▸ he⟩, a.2⟩⟩
    rw [this]
    have card : (p.support.filter fun m => PriceCalc.wt D m = e).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
      obtain ⟨a1, a2⟩ := mem_filter.mp ha
      obtain ⟨b1, b2⟩ := mem_filter.mp hb
      exact wt_inj (h a a1) (h b b1) (a2.trans b2.symm)
    rcases (p.support.filter fun m => PriceCalc.wt D m = e).eq_empty_or_nonempty with k|⟨m, hm⟩
    · rw [k]; rfl
    · rw [card_le_one.mp card |> fun f => eq_singleton_iff_unique_mem.mpr ⟨hm, fun y hy => f y hy m hm⟩, sum_singleton, sum_singleton]
  · rw [if_neg he, sum_eq_zero]
    intro m hm
    simp only [mem_filter] at hm
    exact absurd (hm.2 ▸ hm.1.2) he

theorem Bal.nrm (h : Bal D w n p B) (hw : 13 < w) (hn : n < 2^12) {S : Finset ℕ} (hS : S ⊆ range n) :
    P24.PC.nrm w (ls w S) B = ∑ m ∈ p.support with PriceCalc.wt D m ∈ S, (p.coeff m).natAbs := by
  rw [← sum_cf h.dg h.wt S]
  have inj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  set b := w - 13 with hb
  have hb1 : b + 1 = w - 12 := by omega
  have eP : B = _ := h.eq_pl
  set F : Fin n → ℕ := fun e => PriceCalc.lc D w p e with hF
  have F1 (e) : F e < 2^(b + 1) := h.lc_lt e
  have F2 (e) : F e < 2^w := wide hw (F1 e)
  set I : Fin n → ℕ := fun e => if (e : ℕ) ∈ S then 1 else 0 with hI
  have I1 (e) : I e ≤ 1 := by simp only [hI]; split_ifs <;> omega
  set T : Fin n → ℕ := fun e => if (e : ℕ) ∈ S ∧ 0 ≤ cf D p e then 1 else 0 with hT
  have T1 (e) : T e ≤ I e := by simp only [hI, hT]; split_ifs <;> simp_all
  have two : 1 ≤ 2^b := Nat.one_le_two_pow
  have pwb : 2^(b + 1) = 2 * 2^b := by rw [pow_succ]; ring
  have small {x : ℕ} (hx : x ≤ 1) : x < 2^(b + 1) := by omega
  have bit (e) : (F e >>> b) &&& I e = T e := by
    have k := h.lc e
    have a := abs_lt.mp (h.cf_abs e)
    rw [Nat.shiftRight_eq_div_pow]
    by_cases s : (e : ℕ) ∈ S
    · have i1 : I e = 1 := if_pos s
      rw [i1, Nat.and_one_is_mod]
      by_cases c : 0 ≤ cf D p e
      · have t1 : T e = 1 := if_pos ⟨s, c⟩
        have : 2^b ≤ F e := by have : (2^b : ℤ) ≤ (F e : ℕ) := by rw [hF]; dsimp only; rw [k]; linarith
                               exact_mod_cast this
        rw [t1, Nat.div_eq_of_lt_le (k := 1) (by omega) (by have := F1 e; omega)]
      · have t1 : T e = 0 := if_neg fun g => c g.2
        have : F e < 2^b := by have : ((F e : ℕ) : ℤ) < 2^b := by rw [hF]; dsimp only; rw [k]; linarith
                               exact_mod_cast this
        rw [t1, Nat.div_eq_of_lt this]
    · have i1 : I e = 0 := if_neg s
      have t1 : T e = 0 := if_neg fun g => s g.1
      rw [i1, t1, Nat.and_zero]
  have eT : (B &&& (ls w S * 2^b)) >>> b = pl w (Fin.val : Fin n → ℕ) T := by
    rw [Nat.shiftRight_and_distrib, ← Nat.shiftLeft_eq, Nat.shiftLeft_shiftRight, ls_eq hS]
    conv_lhs => rw [eP]
    rw [pl_shr_and inj b (by omega) F2 (fun a => (Nat.lt_succ_of_le (I1 a)).trans_le (by
      calc 1 + 1 = 2^1 := rfl
        _ ≤ 2^(w - b) := Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact congrArg _ (funext bit)
  have msk (U : Fin n → ℕ) (hU : ∀ e, U e ≤ 1) : B &&& (pl w (Fin.val : Fin n → ℕ) U * (2^(b + 1) - 1)) = pl w Fin.val fun e => U e * F e := by
    conv_lhs => rw [eP]
    rw [pl_mul, pl_and inj F2 (fun a => ?_)]
    · refine congrArg _ (funext fun e => ?_)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hU e) with u|u
      · rw [u, zero_mul, zero_mul, Nat.and_zero]
      · rw [u, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (F1 e)]
    · refine wide hw ((Nat.mul_le_mul_right _ (hU a)).trans_lt ?_)
      rw [← hb]; omega
  have UF (U : Fin n → ℕ) (hU : ∀ e, U e ≤ 1) (e) : U e * F e < 2^(w - 13 + 1) := (Nat.mul_le_mul_right _ (hU e)).trans_lt (by rw [one_mul]; exact F1 e)
  rw [P24.PC.nrm, nrm3]
  simp only [r_add, r_sub, r_mul, r_and, r_shr, r_shl, r_pw]
  rw [← hb, ← hb1, eT, msk T fun e => (T1 e).trans (I1 e), ls_eq hS, pl_sub w _ T1, msk (fun e => I e - T e) fun e => (Nat.sub_le _ _).trans (I1 e),
    lsum_pl hn hw (UF T fun e => (T1 e).trans (I1 e)), lsum_pl hn hw (fun e => small ((Nat.sub_le _ _).trans (I1 e))),
    lsum_pl hn hw (fun e => small ((T1 e).trans (I1 e))), lsum_pl hn hw (UF (fun e => I e - T e) fun e => (Nat.sub_le _ _).trans (I1 e)),
    sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  have each (e : Fin n) : T e * F e + (I e - T e) * 2^b = (if (e : ℕ) ∈ S then (cf D p e).natAbs else 0) + (T e * 2^b + (I e - T e) * F e) := by
    have k := h.lc e
    have k' : ((F e : ℕ) : ℤ) = cf D p e + 2^b := k
    by_cases s : (e : ℕ) ∈ S
    · have i1 : I e = 1 := if_pos s
      by_cases c : 0 ≤ cf D p e
      · have t1 : T e = 1 := if_pos ⟨s, c⟩
        rw [i1, t1, if_pos s]; zify; rw [abs_of_nonneg c, k']; push_cast; ring
      · have t1 : T e = 0 := if_neg fun g => c g.2
        rw [i1, t1, if_pos s]; zify; rw [abs_of_neg (not_le.mp c), k']; push_cast; ring
    · have i1 : I e = 0 := if_neg s
      have t1 : T e = 0 := if_neg fun g => s g.1
      rw [i1, t1, if_neg s]; simp
  rw [sum_congr rfl fun e _ => each e, sum_add_distrib, Nat.add_sub_cancel]
end P24.PriceCalc
