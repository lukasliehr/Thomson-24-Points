import P24.SharePol
import T24.Price.All
/-!
# The vertex prices

`vertP`: the stored number `v` of a label is at least `10^9 (2 π λ_a + Σ_k Z^d_k)`.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Price
open Finset T24.Price P24.PriceCalc
noncomputable section
set_option Elab.async false in
theorem vlen_ok : (tbs.all fun T => Nat.beq (T24.Price.len T.v) T.n && (List.range T.n).all fun a => Nat.blt (nth T.lam a) (2^64)) = true := by decide +kernel
theorem valid_of {T : Tb} (hT : T ∈ tbs) : Valid T := by
  simp only [tbs, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [valid_0, valid_1, valid_2, valid_3, valid_4, valid_5, valid_6, valid_7, valid_8, valid_9, valid_10, valid_11, valid_12, valid_13, valid_14, valid_15, valid_16,
    valid_17, valid_18, valid_19, valid_20, valid_21, valid_22, valid_23, valid_24, valid_25, valid_26, valid_27, valid_28, valid_29, valid_30, valid_31, valid_32]
theorem sum_getD (f : Fa → ℤ) (d : Fa) (l : List Fa) : ∑ i ∈ range l.length, f (l.getD i d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; rfl
theorem zds_c (T : Tb) (a : ℕ) (l : List Fa) :
    (((List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.mod (Nat.add (zd T a x) ih) MM) l : ℕ)) : Rm) = (((l.map (Zd T a)).sum : ℤ) : Rm) := by
  induction l with
  | nil => simp
  | cons x l ih => dsimp only; rw [mo_c, r_add, Nat.cast_add, zd_c, ih, List.map_cons, List.sum_cons, Int.cast_add]
set_option exponentiation.threshold 3000 in
/-- a residue in the lower half stands for a nonnegative number -/
theorem ps_nonneg {x : ℕ} {W : ℤ} (h : ps x ≠ 0) (hx : ((x : ℕ) : Rm) = ((W : ℤ) : Rm)) (hW : -2^2047 ≤ W) : 0 ≤ W := by
  have h1 : x % MM < 2^2047 := by
    by_contra g
    have : (Nat.shiftRight (Nat.mod x MM) 2047) ≠ 0 := by
      rw [r_shr, r_mod, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_pos (not_lt.mp g) (by positivity)).ne'
    apply h; unfold ps
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero this
    rw [hn]; rfl
  by_contra g
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff, Int.ModEq] at hx
  have e : W % ((MM : ℕ) : ℤ) = W + (MM : ℕ) := by
    have m : ((MM : ℕ) : ℤ) = 2^2047 + 2^2047 := by rw [MM_eq]; norm_num
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by rw [m]; linarith) (by linarith)]
  have m : ((MM : ℕ) : ℤ) = 2^2047 + 2^2047 := by rw [MM_eq]; norm_num
  have h2 : ((x : ℕ) : ℤ) % ((MM : ℕ) : ℤ) < 2^2047 := by exact_mod_cast h1
  rw [hx, e, m] at h2
  linarith
theorem alli_of' (l : List ℕ) {f : ℕ → ℕ → ℕ} (i : ℕ) (h : alli l f i ≠ 0) (a : ℕ) (ha : a < len l) : f (i + a) (nth l a) ≠ 0 := by
  induction l generalizing i a with
  | nil => exact absurd ha (Nat.not_lt_zero _)
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := an_ne (show an (f i x) (alli l f (i + 1)) ≠ 0 from h)
    cases a with
    | zero => exact h1
    | succ a => have := ih (i + 1) h2 a (Nat.lt_of_succ_lt_succ ha); rwa [Nat.add_right_comm] at this
theorem vx_int {T : Tb} (hT : T ∈ tbs) {a : ℕ} (ha : a < T.n) :
    10^9 * 6283185307179588 * (nth T.lam a : ℤ) * (24 * 2^54) + (T.fac.map (Zd T a)).sum * (10^24 * 2^40) ≤ (nth T.v a : ℤ) * (24 * 2^54 * (10^15 * 2^40)) := by
  have vl := List.all_eq_true.mp vlen_ok T hT
  rw [Bool.and_eq_true] at vl
  have l1 := Nat.eq_of_beq_eq_true vl.1
  have l2 : nth T.lam a < 2^64 := r_blt.mp (range_all vl.2 ha)
  have ok : pairsOK T ≠ 0 := by rw [(valid_of hT).2.1]; exact one_ne_zero
  have k := alli_of' T.v 0 (an_ne (an_ne (an_ne ok).2).2).1 a (l1 ▸ ha)
  rw [Nat.zero_add] at k
  have hS : |(T.fac.map (Zd T a)).sum| ≤ 14 * (1605 * 80000000^2) := by
    have : ∀ l : List Fa, (∀ x ∈ l, |Zd T a x| ≤ 1605 * 80000000^2) → |(l.map (Zd T a)).sum| ≤ l.length * (1605 * 80000000^2) := by
      intro l h
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast
        have h1 := abs_add_le (Zd T a x) (l.map (Zd T a)).sum
        have h2 := h x List.mem_cons_self
        have h3 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        linarith
    refine (this T.fac (Zd_bd hT ha)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast fac_len hT) (by norm_num))
  generalize hs : (T.fac.map (Zd T a)).sum = s at hS ⊢
  generalize hlm : nth T.lam a = lm at l2 ⊢
  generalize hv : nth T.v a = v at k ⊢
  rw [← sub_nonneg]
  refine ps_nonneg k ?_ ?_
  · have z := zds_c T a T.fac
    rw [hs] at z
    rw [sb_c, r_add, Nat.cast_add, show ∀ x y, mu x y = Nat.mod (Nat.mul x y) MM from fun _ _ => rfl, mo_c, hlm]
    simp only [r_mul, r_shl, Nat.cast_mul, z, show T24.Price.DEN = 24 * 2^54 from by decide +kernel]
    push_cast; ring
  · have p : (24 * 2^54 * (10^15 * 2^40) : ℤ) * 0 ≤ (24 * 2^54 * (10^15 * 2^40)) * v := mul_le_mul_of_nonneg_left (Int.natCast_nonneg _) (by norm_num)
    have q : (lm : ℤ) ≤ 2^64 := by exact_mod_cast l2.le
    have r := (abs_le.mp hS).2
    have big : (10^9 * 6283185307179588 * 2^64 * (24 * 2^54) + 14 * (1605 * 80000000^2) * (10^24 * 2^40) : ℤ) ≤ 2^2047 :=
      (show (10^9 * 6283185307179588 * 2^64 * (24 * 2^54) + 14 * (1605 * 80000000^2) * (10^24 * 2^40) : ℤ) ≤ 2^250 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (2:ℤ)^2047 = H at big ⊢
    linarith
/-- the vertex prices -/
theorem vertP : ∀ T ∈ T24.Price.tbs, VertP T := by
  intro T hT a ha
  have h := vx_int hT ha
  have e : leg T (Zd T a) 1 = ((T.fac.map (Zd T a)).sum : ℤ) / (24 * 2^54) := by
    rw [leg, DEN, ← sum_getD (Zd T a) ⟨[], []⟩]; simp only [Zonal.P_one, mul_one]; push_cast; rfl
  rw [e, lam]
  generalize (T.fac.map (Zd T a)).sum = s at h ⊢
  generalize nth T.lam a = l at h ⊢
  generalize nth T.v a = v at h ⊢
  have h' : 10^9 * 6283185307179588 * (l : ℝ) * (24 * 2^54) + (s : ℝ) * (10^24 * 2^40) ≤ (v : ℝ) * (24 * 2^54 * (10^15 * 2^40)) := by exact_mod_cast h
  have pi : 2 * Real.pi ≤ 6283185307179588 / 10^15 := by have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have b : 2 * Real.pi * ((l : ℝ) / 2^40) ≤ 6283185307179588 / 10^15 * ((l : ℝ) / 2^40) := mul_le_mul_of_nonneg_right pi (by positivity)
  have c : 6283185307179588 / 10^15 * ((l : ℝ) / 2^40) + (s : ℝ) / (24 * 2^54) ≤ (v : ℝ) / 10^9 := by
    have := div_le_div_of_nonneg_right h' (show (0:ℝ) ≤ 24 * 2^54 * (10^24 * 2^40) by positivity)
    calc _ = (10^9 * 6283185307179588 * (l : ℝ) * (24 * 2^54) + (s : ℝ) * (10^24 * 2^40)) / (24 * 2^54 * (10^24 * 2^40)) := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp
  rw [neg_div]; linarith
end
end P24.Price
