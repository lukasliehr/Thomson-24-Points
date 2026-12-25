import P24.PriceCalcTop
import P24.PriceCalcDig
import P24.PriceCheck
/-!
# Bernstein coefficients of degree (2,2,2) of a polynomial of degree 3: the program `lowL`
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
/-- `x^e` on `[-1,1]` in the Bernstein basis of degree 2; for `e = 3` the function `x` -/
def d0 : ℕ → ℕ → ℤ
  | 0, _ => 1
  | 2, 1 => -1
  | 2, _ => 1
  | _, j => (j : ℤ) - 1
def isC (t : ℕ × ℕ × ℕ) : Bool := t.1 == 3 || t.2.1 == 3 || t.2.2 == 3
def fac (t : ℕ × ℕ × ℕ) : ℤ := if isC t then 3 else 4
/-- indices for `x_1, x_2, x_3` of the entry `b` of the block `k` -/
def jt : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, b => (b % 3, b / 3 % 3, b / 9)
  | 1, b => (b / 3 % 3, b / 9, b % 3)
  | _, b => (b / 9, b % 3, b / 3 % 3)
def pt3 (t p : ℕ × ℕ × ℕ) : ℤ := fac t * (d0 t.1 p.1 * (d0 t.2.1 p.2.1 * d0 t.2.2 p.2.2))
def pte (t : ℕ × ℕ × ℕ) (β : ℕ) : ℤ := pt3 t (jt (β / 27) (β % 27))
def tl : List (ℕ × ℕ × ℕ) := [(0,0,0), (1,0,0), (2,0,0), (3,0,0), (0,1,0), (1,1,0), (2,1,0), (0,2,0), (1,2,0), (0,3,0), (0,0,1), (1,0,1), (2,0,1), (0,1,1), (1,1,1), (0,2,1), (0,0,2), (1,0,2), (0,1,2), (0,0,3)]
def mkPL (l : List (ℕ × ℕ × ℕ)) : PL := l.foldr (fun t r => .cons (tw t) (ln 72 81 fun β => (pte t β).toNat) (ln 72 81 fun β => (-pte t β).toNat) r) .nil
deriving instance DecidableEq for P24.PC.PL
set_option maxRecDepth 100000 in
theorem PT_eq : PT = mkPL tl := by decide +kernel
theorem ln_zero (w n : ℕ) : ln w n (fun _ => 0) = 0 := by simp [ln]
theorem dig26 (z s : ℕ) : Nat.land (Nat.shiftRight z (Nat.mul 256 s)) 67108863 = zd 26 z s := by
  rw [r_and, r_shr, r_mul, zd, show (67108863 : ℕ) = 2^26 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
theorem lanP_eq (z : ℕ) (l : List (ℕ × ℕ × ℕ)) : lanP z (mkPL l) = ln 72 81 fun β => (l.map fun t => zd 26 z (tw t) * (pte t β).toNat).sum := by
  induction l with
  | nil => exact (ln_zero _ _).symm
  | cons t l ih =>
    have e : lanP z (mkPL (t :: l)) = Nat.add (Nat.mul (Nat.land (Nat.shiftRight z (Nat.mul 256 (tw t))) 67108863) (ln 72 81 fun β => (pte t β).toNat)) (lanP z (mkPL l)) := rfl
    rw [e, ih, dig26, r_add, r_mul, mul_ln, ln_add]; simp only [List.map_cons, List.sum_cons]
theorem lanN_eq (z : ℕ) (l : List (ℕ × ℕ × ℕ)) : lanN z (mkPL l) = ln 72 81 fun β => (l.map fun t => zd 26 z (tw t) * (-pte t β).toNat).sum := by
  induction l with
  | nil => exact (ln_zero _ _).symm
  | cons t l ih =>
    have e : lanN z (mkPL (t :: l)) = Nat.add (Nat.mul (Nat.land (Nat.shiftRight z (Nat.mul 256 (tw t))) 67108863) (ln 72 81 fun β => (-pte t β).toNat)) (lanN z (mkPL l)) := rfl
    rw [e, ih, dig26, r_add, r_mul, mul_ln, ln_add]; simp only [List.map_cons, List.sum_cons]
theorem sumP_eq (l : List (ℕ × ℕ × ℕ)) : sumP (mkPL l) = ln 72 81 fun β => (l.map fun t => (pte t β).toNat).sum := by
  induction l with
  | nil => exact (ln_zero _ _).symm
  | cons t l ih =>
    have e : sumP (mkPL (t :: l)) = Nat.add (ln 72 81 fun β => (pte t β).toNat) (sumP (mkPL l)) := rfl
    rw [e, ih, r_add, ln_add]; simp only [List.map_cons, List.sum_cons]
theorem sumN_eq (l : List (ℕ × ℕ × ℕ)) : sumN (mkPL l) = ln 72 81 fun β => (l.map fun t => (-pte t β).toNat).sum := by
  induction l with
  | nil => exact (ln_zero _ _).symm
  | cons t l ih =>
    have e : sumN (mkPL (t :: l)) = Nat.add (ln 72 81 fun β => (-pte t β).toNat) (sumN (mkPL l)) := rfl
    rw [e, ih, r_add, ln_add]; simp only [List.map_cons, List.sum_cons]
theorem J81_eq : J81 = ln 72 81 fun _ => 1 := by rw [J81, ones_eq (by norm_num), ln]; simp only [one_mul]
theorem pte_le : ∀ t ∈ tl, ∀ β < 81, (pte t β).toNat ≤ 4 ∧ (-pte t β).toNat ≤ 4 := by decide +kernel
theorem lsum_le {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ t ∈ l, f t ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]; omega
theorem dst_eq (a b : ℕ) : ((dst a b : ℕ) : ℤ) = |(a : ℤ) - b| := by
  rw [dst]; simp only [r_add, r_sub]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
/-- sum of the coefficients of the pure cubic terms -/
def cub (z : ℕ) : ℤ := |(zd 26 z 3 : ℤ) - 2^25| + (|(zd 26 z 33 : ℤ) - 2^25| + |(zd 26 z 363 : ℤ) - 2^25|)
theorem top72 {n : ℕ} (hn : 0 < n) {x y : ℕ → ℕ} {c : ℕ} (hx : ∀ e < n, 2^71 ≤ x e ∧ x e < 2^71 + 2^69) (hy : ∀ e < n, y e < 2^69)
    (h : (ln 72 n x - ln 72 n fun e => c + y e) &&& ln 72 n (fun _ => 2^71) = ln 72 n fun _ => 2^71) : ∀ e < n, c + y e + 2^71 ≤ x e :=
  top_test (v := 69) hn hx hy h
theorem lowL_sound
 {z k c0 : ℕ} {ℓ : ℕ → ℕ} (hl : ∀ β < 81, ℓ β < 2^24) (hc : c0 ≤ 2^60) (h : lowL z k c0 (ln 72 81 ℓ) = true) :
    ∀ β < 81, 4 * (ℓ β : ℤ) + 4 * k + cub z ≤ 4 * c0 + (tl.map fun t => ((zd 26 z (tw t) : ℤ) - 2^25) * pte t β).sum := by
  rw [lowL] at h; beta_reduce at h
  rw [r_beq, PT_eq, lanP_eq, lanN_eq, sumP_eq, sumN_eq, J81_eq] at h
  simp only [r_add, r_sub, r_mul, r_shl, r_and, ln_mul, mul_ln, ln_add, one_mul, mul_one] at h
  have hz (s : ℕ) : zd 26 z s ≤ 2^26 := (zd_lt 26 z s).le
  have len : tl.length = 20 := rfl
  have hy : (ln 72 81 fun e => (List.map (fun t => zd 26 z (tw t) * (-pte t e).toNat) tl).sum + (List.map (fun t => (pte t e).toNat) tl).sum * 2 ^ 25 +
      (4 * ℓ e + (4 * k + (dg26 z 3 + (dg26 z 33 + dg26 z 363))))) = ln 72 81 fun β => (4 * k + (dg26 z 3 + (dg26 z 33 + dg26 z 363))) +
      ((tl.map fun t => zd 26 z (tw t) * (-pte t β).toNat).sum + (tl.map fun t => (pte t β).toNat).sum * 2^25 + 4 * ℓ β) := by
    refine ln_congr fun β _ => ?_
    generalize (List.map (fun t => zd 26 z (tw t) * (-pte t β).toNat) tl).sum = p
    generalize (List.map (fun t => (pte t β).toNat) tl).sum = q
    generalize dg26 z 3 + (dg26 z 33 + dg26 z 363) = r
    ring
  rw [hy] at h
  have T := top72 (n := 81) (by norm_num)

    (fun β hβ => by
      have a := lsum_le tl (fun t => zd 26 z (tw t) * (pte t β).toNat) (2^26 * 4) fun t ht => Nat.mul_le_mul (hz _) (pte_le t ht β hβ).1
      have b := lsum_le tl (fun t => (-pte t β).toNat) 4 fun t ht => (pte_le t ht β hβ).2
      rw [len] at a b
      constructor <;> omega)
    (fun β hβ => by
      have a := lsum_le tl (fun t => zd 26 z (tw t) * (-pte t β).toNat) (2^26 * 4) fun t ht => Nat.mul_le_mul (hz _) (pte_le t ht β hβ).2
      have b := lsum_le tl (fun t => (pte t β).toNat) 4 fun t ht => (pte_le t ht β hβ).1
      have := hl β hβ
      rw [len] at a b
      omega)
    h
  intro β hβ
  have t := T β hβ
  simp only [dg26, dig26] at t
  zify at t
  rw [show (33554432 : ℕ) = 2^25 by norm_num] at t
  rw [dst_eq, dst_eq, dst_eq] at t
  have e : ∀ l : List (ℕ × ℕ × ℕ), (l.map fun t => ((zd 26 z (tw t) : ℤ) - 2^25) * pte t β).sum =
      (((l.map fun t => zd 26 z (tw t) * (pte t β).toNat).sum : ℕ) : ℤ) + ((l.map fun t => (-pte t β).toNat).sum : ℕ) * 2^25 -
       (((l.map fun t => zd 26 z (tw t) * (-pte t β).toNat).sum : ℕ) + ((l.map fun t => (pte t β).toNat).sum : ℕ) * 2^25) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_mul]
      have p : pte a β = ((pte a β).toNat : ℤ) - ((-pte a β).toNat : ℤ) := by omega
      nth_rewrite 1 [p]; ring
  rw [e tl, cub]
  push_cast at t ⊢
  linarith
end P24.PriceCalc
