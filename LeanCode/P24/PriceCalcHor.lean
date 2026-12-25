import P24.PriceCalcUni
/-!
# The functions of one product: Taylor expansion in a box

`Cw C c`: the word `C` contains the coefficients `c_0, .., c_14` plus `2^95`, 104 bits each.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset MvPolynomial P24.Walk P24.PC
structure Cw (C : ℕ) (c : ℕ → ℤ) : Prop where
  val : (C : ℤ) = ∑ m ∈ range 15, (c m + 2^95) * 2^(104 * m)
  bd : ∀ m, |c m| ≤ 2^95
theorem meq {a b n : ℤ} (h : a = b) : a ≡ b [ZMOD n] := h ▸ Int.ModEq.refl _
/-- the list of the program, for `n` coefficients -/
def Kn (L n C q : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih C q => (Nat.sub (Nat.add (Nat.mul (Nat.land C 20282409603651670423947251286015) q) (pw L)) (Nat.shiftLeft q 95)) :: ih (Nat.shiftRight C 104) (Nat.div q QQ)) n C q
/-- Horner's rule modulo `2^L` -/
def hq (L z : ℕ) (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => rd L (Nat.add (Nat.mul ih z) a)) l
theorem hq_cons (L z a : ℕ) (l : List ℕ) : hq L z (a :: l) = rd L (Nat.add (Nat.mul (hq L z l) z) a) := rfl
theorem hor_def (C c r : ℕ) : hor C c r = rd 5760 (Nat.add (hq 5760 (Nat.add c (Nat.shiftLeft r 384)) (Kn 5760 15 C Q14)) (Nat.shiftLeft (ones 384 15) 371)) := rfl
theorem Kn_succ (L n C q : ℕ) : Kn L (n + 1) C q =
    (Nat.sub (Nat.add (Nat.mul (Nat.land C 20282409603651670423947251286015) q) (pw L)) (Nat.shiftLeft q 95)) :: Kn L n (Nat.shiftRight C 104) (Nat.div q QQ) := rfl
theorem Q14_eq : Q14 = 40000^14 := by decide +kernel
theorem and_m104 (a : ℕ) : a &&& 20282409603651670423947251286015 = a % 2^104 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod]
theorem ev_low {B n : ℕ} (d : ℕ → ℕ) (hd : ∀ m, d m < B) :
    (∑ m ∈ range (n + 1), d m * B^m) % B = d 0 ∧ (∑ m ∈ range (n + 1), d m * B^m) / B = ∑ m ∈ range n, d (m + 1) * B^m := by
  have e : ∑ m ∈ range (n + 1), d m * B^m = d 0 + B * ∑ m ∈ range n, d (m + 1) * B^m := by
    rw [sum_range_succ', mul_sum, add_comm, pow_zero, mul_one]
    exact congrArg _ (sum_congr rfl fun m _ => by rw [pow_succ]; ring)
  rw [e]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)], by rw [Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt (hd 0)), Nat.div_eq_of_lt (hd 0), zero_add]⟩
theorem hq_step (L z q a : ℕ) (c : ℤ) (hq' : q * 2^95 ≤ 2^L) (ha : (a : ℤ) = c + 2^95) (l : List ℕ) (S : ℤ) (hl : (hq L z l : ℤ) ≡ S [ZMOD (2^L : ℕ)]) :
    (hq L z ((a * q + 2^L - q * 2^95) :: l) : ℤ) ≡ S * z + c * q [ZMOD (2^L : ℕ)] := by
  rw [hq_cons, rd_eq, r_add, r_mul]
  generalize 2^L = N at *
  have e : ((a * q + N - q * 2^95 : ℕ) : ℤ) = c * q + N := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [ha]; ring
  have : ((hq L z l * z + (a * q + N - q * 2^95) : ℕ) : ℤ) ≡ S * z + c * q [ZMOD N] := by
    rw [Nat.cast_add, Nat.cast_mul, e, ← add_assoc]
    exact Int.add_modEq_right.trans ((hl.mul_right (z : ℤ)).add_right _)
  refine Int.ModEq.trans ?_ this
  rw [Int.natCast_mod]; exact Int.mod_modEq _ _
theorem hq_mod {L : ℕ} (hL : 40000^14 * 2^95 ≤ 2^L) (z : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ) (hd : ∀ m, d m < 2^104) (hn : n ≤ 14),
    (hq L z (Kn L (n + 1) (∑ m ∈ range (n + 1), d m * (2^104)^m) (40000^n)) : ℤ) ≡
      ∑ m ∈ range (n + 1), ((d m : ℤ) - 2^95) * 40000^(n - m) * z^m [ZMOD (2^L : ℕ)] := by
  intro n
  have q {n : ℕ} (hn : n ≤ 14) : 40000^n * 2^95 ≤ 2^L := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hn)).trans hL
  induction n with
  | zero =>
    intro d hd hn
    rw [Kn_succ]; simp only [r_add, r_sub, r_mul, r_and, r_shl, r_pw]
    rw [and_m104, (ev_low d hd).1]
    refine (hq_step L z (40000^0) (d 0) ((d 0 : ℤ) - 2^95) (q hn) (by ring) _ 0 (Int.ModEq.refl _)).trans (meq ?_)
    simp
  | succ n ih =>
    intro d hd hn
    rw [Kn_succ]; simp only [r_add, r_sub, r_mul, r_and, r_shl, r_pw, r_shr, r_div]
    rw [and_m104, Nat.shiftRight_eq_div_pow, (ev_low d hd).1, (ev_low d hd).2, show QQ = 40000 from rfl, pow_succ 40000 n, Nat.mul_div_cancel _ (by norm_num), ← pow_succ]
    refine (hq_step L z (40000^(n+1)) (d 0) ((d 0 : ℤ) - 2^95) (q hn) (by ring) _ _ (ih (fun m => d (m + 1)) (fun m => hd _) (by omega))).trans (meq ?_)
    rw [sum_range_succ' _ (n + 1), sum_mul, pow_zero, mul_one, Nat.sub_zero]
    push_cast
    refine congrArg (· + _) (sum_congr rfl fun m _ => ?_)
    ring
/-- the polynomial of the expansion -/
noncomputable def pC (c : ℕ → ℤ) (a r : ℕ) : Pol := ∑ m ∈ range 15, C (c m * 40000^(14 - m)) * (C (a : ℤ) + C (r : ℤ) * X 0)^m
theorem pC_uq (c : ℕ → ℤ) (a r : ℕ) : Uq (pC c a r) := Uq.sum _ _ fun m _ => (Uq.C _).mul (((Uq.C _).add ((Uq.C _).mul Uq.X)).pow m)
theorem pC_bd {c : ℕ → ℤ} (hc : ∀ m, |c m| ≤ 2^95) {a r : ℕ} (h : a + r ≤ 40000) : Bd (pC c a r) 14 (15 * (2^95 * 40000^14)) := by
  have b : Bd (C (a : ℤ) + C (r : ℤ) * X 0) 1 40000 := by
    refine ((Bd.C _).add ((Bd.C _).mul (Bd.X 0))).mono (by norm_num) ?_
    simp only [Int.natAbs_natCast]; omega
  refine (Bd.sum _ _ 14 (fun _ => 2^95 * 40000^14) fun m hm => ?_).mono le_rfl (by rw [sum_const, card_range, smul_eq_mul])
  have m14 : m ≤ 14 := by have := mem_range.mp hm; omega
  refine ((Bd.C _).mul (b.pow m)).mono (by omega) ?_
  rw [Int.natAbs_mul, mul_assoc]
  have : (c m).natAbs ≤ 2^95 := by have := hc m; zify; exact this
  refine Nat.mul_le_mul this (le_of_eq ?_)
  rw [Int.natAbs_pow, show (40000 : ℤ).natAbs = 40000 from rfl, ← pow_add]; congr 1; omega
theorem Cw.nat {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) : ∃ d : ℕ → ℕ, (∀ m, (d m : ℤ) = c m + 2^95) ∧ (∀ m, d m < 2^104) ∧ C = ∑ m ∈ range 15, d m * (2^104)^m := by
  have dv (m) : (((c m + 2^95).toNat : ℕ) : ℤ) = c m + 2^95 := Int.toNat_of_nonneg (by have := (abs_le.mp (h.bd m)).1; linarith)
  refine ⟨fun m => (c m + 2^95).toNat, dv, fun m => ?_, ?_⟩
  · have := (abs_le.mp (h.bd m)).2
    have : ((c m + 2^95).toNat : ℤ) < 2^104 := by rw [dv]; linarith
    exact_mod_cast this
  · have : (C : ℤ) = ((∑ m ∈ range 15, (c m + 2^95).toNat * (2^104)^m : ℕ) : ℤ) := by
      rw [h.val, Nat.cast_sum]; exact sum_congr rfl fun m _ => by rw [Nat.cast_mul, dv, ← pow_mul]; push_cast; rfl
    exact_mod_cast this
set_option exponentiation.threshold 500 in
theorem hor_bal {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) {a r : ℕ} (har : a + r ≤ 40000) : Bal 15 384 15 (pC c a r) (hor C a r) := by
  rw [hor_def, rd_eq, show 5760 = 384 * 15 from rfl]
  refine Bal.of_mod (D := 15) (w := 384) (M := 15 * (2^95 * 40000^14)) (by norm_num) (pC_uq c a r) (pC_bd h.bd har) (by norm_num) (by norm_num) ?_
  obtain ⟨d, dv, dl, eC⟩ := h.nat
  have key := hq_mod (L := 384 * 15) ((show 40000^14 * 2^95 ≤ 2^400 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))) (Nat.add a (Nat.shiftLeft r 384)) 14 d dl le_rfl
  rw [← eC, ← Q14_eq] at key
  rw [r_add (hq _ _ _), r_shl (ones _ _), ones_eq (by norm_num), Nat.cast_add]
  refine (key.add_right _).trans (meq ?_)
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [pC, map_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_add, ev_C, ev_X0]
    rw [dv, r_add, r_shl, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    push_cast; ring
  · rw [Nat.cast_mul, Nat.cast_sum, mul_comm]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
end P24.PriceCalc
