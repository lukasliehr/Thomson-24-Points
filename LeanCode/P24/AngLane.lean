import P24.WalkBits
import P24.AngFields
import T24.NodeOne

/-! # Lanes of 64 bits: general lemmas for the tables of the angular certificates -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open P24.Walk (pl pl_add pl_mul pl_shl pl_sub pl_and pl_shr_and testBit_pl_at)
open T24.One (at' lan eqL pos')
open Finset

/-! the operations of the program in the usual notation -/
theorem oa (a b : ℕ) : Nat.add a b = a + b := rfl
theorem os (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem om (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem on (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem oo (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem ol (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem or' (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem od (a b : ℕ) : Nat.div a b = a / b := rfl
theorem op (a b : ℕ) : Nat.pow a b = a ^ b := rfl

theorem rg_iff {n : ℕ} {p : ℕ → Bool} : T24.One.rg n p = true ↔ ∀ i < n, p i = true := by
  unfold T24.One.rg; rw [List.all_eq_true]
  exact ⟨fun h i hi => h i (List.mem_range.mpr hi), fun h i hi => h i (List.mem_range.mp hi)⟩

/-- numbers in `n` lanes of 64 bits -/
def pn (n : ℕ) (f : Fin n → ℕ) : ℕ := pl 64 (Fin.val : Fin n → ℕ) f
theorem fin_inj (n : ℕ) : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective

theorem pn_succ (n : ℕ) (f : Fin (n+1) → ℕ) : pn (n+1) f = f 0 + 2^64 * pn n fun i => f i.succ := by
  have h (i : Fin n) : f i.succ * 2^(64 * ((i.succ : Fin (n+1)) : ℕ)) = 2^64 * (f i.succ * 2^(64 * (i : ℕ))) := by
    rw [Fin.val_succ, mul_add, mul_one, pow_add, mul_comm (2^(64 * (i : ℕ))), mul_left_comm]
  unfold pn pl
  rw [Fin.sum_univ_succ, mul_sum, Fin.val_zero, mul_zero, pow_zero, mul_one, sum_congr rfl fun i _ => h i]

theorem foldr_pn (g : ℕ → ℕ) : ∀ n s, (List.range' s n).foldr (fun k a => a * 2^64 + g k) 0 = pn n fun i => g (s + i)
  | 0, s => by simp [pn, pl]
  | n+1, s => by
    rw [List.range'_succ, List.foldr_cons, foldr_pn g n (s+1), pn_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    rw [show (fun i : Fin n => g (s + 1 + i)) = fun i : Fin n => g (s + (i + 1)) from funext fun i => by congr 1; omega]
    ring

theorem lan_pn (f : ℕ → ℤ) : lan f = pn 26 fun n => (f n).toNat := by
  have := foldr_pn (fun k => (f k).toNat) 26 0
  simpa only [lan, List.range_eq_range', zero_add] using this

theorem eqL_spec {c : ℕ} {f : ℕ → ℤ} (h : eqL c f = true) : (∀ n < 26, 0 ≤ f n ∧ f n < 2^64) ∧ c = pn 26 fun n => (f n).toNat := by
  unfold eqL pos' at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun n hn => ?_, (Nat.eq_of_beq_eq_true h.2).trans (lan_pn f)⟩
  have := rg_iff.mp h.1 n hn
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  exact this

theorem rep_pl (w n : ℕ) (hw : 0 < w) : T24.Ang.rep w n = pl w (Fin.val : Fin n → ℕ) fun _ => 1 := by
  rw [T24.Ang.rep]; simp only [od, os, op, om]
  rw [pow_mul, ← Nat.geomSum_eq (Nat.one_lt_two_pow (by omega) : 2 ≤ 2^w), pl, Fin.sum_univ_eq_sum_range (fun i => 1 * 2^(w*i))]
  exact sum_congr rfl fun i _ => by rw [one_mul, pow_mul]

theorem mul_pl {ι : Type*} [Fintype ι] (w : ℕ) (e : ι → ℕ) (f : ι → ℕ) (c : ℕ) : c * pl w e f = pl w e fun a => c * f a := by
  rw [mul_comm, pl_mul]; exact congrArg _ (funext fun a => mul_comm _ _)

theorem pn_add (n : ℕ) (f g : Fin n → ℕ) : pn n f + pn n g = pn n fun a => f a + g a := pl_add _ _ _ _
theorem pn_mul (n : ℕ) (f : Fin n → ℕ) (c : ℕ) : pn n f * c = pn n fun a => f a * c := pl_mul _ _ _ _
theorem mul_pn (n : ℕ) (f : Fin n → ℕ) (c : ℕ) : c * pn n f = pn n fun a => c * f a := mul_pl _ _ _ _
theorem pn_sub (n : ℕ) {f g : Fin n → ℕ} (h : ∀ a, g a ≤ f a) : pn n f - pn n g = pn n fun a => f a - g a := pl_sub _ _ h
theorem pn_and (n : ℕ) {f g : Fin n → ℕ} (hf : ∀ a, f a < 2^64) (hg : ∀ a, g a < 2^64) : pn n f &&& pn n g = pn n fun a => f a &&& g a :=
  pl_and (fin_inj n) hf hg
theorem pn_shr_and (n : ℕ) {f g : Fin n → ℕ} (c : ℕ) (hc : c ≤ 64) (hf : ∀ a, f a < 2^64) (hg : ∀ a, g a < 2^(64 - c)) :
    (pn n f >>> c) &&& pn n g = pn n fun a => (f a >>> c) &&& g a := pl_shr_and (fin_inj n) c hc hf hg
theorem pn_congr (n : ℕ) {f g : Fin n → ℕ} (h : ∀ a, f a = g a) : pn n f = pn n g := congrArg _ (funext h)

theorem R26_eq : T24.Ang.R26 = pn 26 fun _ => 1 := by
  unfold T24.Ang.R26 pn; exact rep_pl 64 26 (by decide)
theorem T26_eq : T24.Ang.T26 = pn 26 fun _ => 2^63 := by
  unfold T24.Ang.T26; rw [ol, R26_eq, Nat.shiftLeft_eq, pn_mul]; exact pn_congr _ fun _ => one_mul _
theorem M58_eq : T24.Ang.M58 = pn 26 fun _ => 2^58 - 1 := by
  unfold T24.Ang.M58; rw [om, R26_eq, pn_mul]; exact pn_congr _ fun _ => one_mul _

/-- lanes moved up by one -/
def up {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ := if (i : ℕ) = 0 then 0 else f ⟨i - 1, by omega⟩
theorem pn_up {n : ℕ} (f : Fin (n+1) → ℕ) (h : f (Fin.last n) = 0) : pn (n+1) f <<< 64 = pn (n+1) (up f) := by
  have a : pn (n+1) f = pn n fun i => f i.castSucc := by
    unfold pn pl; rw [Fin.sum_univ_castSucc, h, zero_mul, add_zero]; rfl
  have b (i : Fin n) : up f i.succ = f i.castSucc := by
    unfold up; rw [if_neg (by simp)]; exact congrArg f (Fin.ext (by simp))
  rw [a, Nat.shiftLeft_eq, pn_succ n (up f), pn_congr n b, show up f 0 = 0 from if_pos rfl, zero_add, mul_comm]

/-- the top bit decides a comparison -/
theorem mx2_eq {e l : Fin 26 → ℕ} (he : ∀ i, e i < 2^58) (hl : ∀ i, l i < 2^58) :
    T24.Ang.mx2 (pn 26 e) (pn 26 l) = pn 26 fun i => max (e i) (l i) := by
  have t : (pn 26 e + T24.Ang.T26) - pn 26 l = pn 26 fun i => e i + 2^63 - l i := by
    rw [T26_eq, pn_add, pn_sub]; intro a; have := hl a; omega
  have b (i : Fin 26) : e i + 2^63 - l i < 2^64 := by have := he i; omega
  have c (i : Fin 26) : ((e i + 2^63 - l i) >>> 63 &&& 1) * (2^63 - 1) < 2^64 := by
    have : ((e i + 2^63 - l i) >>> 63 &&& 1) ≤ 1 := Nat.and_le_right
    calc _ ≤ 1 * (2^63 - 1) := Nat.mul_le_mul_right _ this
      _ < _ := by decide
  unfold T24.Ang.mx2
  simp only [oa, os, on, om, or']
  rw [t, R26_eq, show T24.Ang.L63 = 2^63 - 1 from rfl, pn_shr_and _ 63 (by decide) b (fun _ => by decide), pn_mul, pn_and _ b c, pn_add]
  refine pn_congr _ fun i => ?_
  have h1 := he i; have h2 := hl i
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases le_or_gt (l i) (e i) with h|h
  · have q : (e i + 2^63 - l i) / 2^63 = 1 := by omega
    rw [q, Nat.one_mod, one_mul, Nat.and_two_pow_sub_one_eq_mod, max_eq_left h]; omega
  · have q : (e i + 2^63 - l i) / 2^63 = 0 := by omega
    rw [q, Nat.zero_mod, zero_mul, Nat.and_zero, max_eq_right h.le, add_zero]

/-- positive part -/
theorem pos_eq {d : Fin 26 → ℕ} (h : ∀ i, d i < 2^63) : T24.Ang.pos (pn 26 d) = pn 26 fun i => (d i - 2^62) / 64 := by
  have h' (i) : d i < 2^64 := (h i).trans (by decide)
  have k (i : Fin 26) : (d i >>> 62 &&& 1) * (2^62 - 1) < 2^64 := by
    have : (d i >>> 62 &&& 1) ≤ 1 := Nat.and_le_right
    calc _ ≤ 1 * (2^62 - 1) := Nat.mul_le_mul_right _ this
      _ < _ := by decide
  unfold T24.Ang.pos
  simp only [on, om, or']
  rw [R26_eq, M58_eq, show T24.Ang.L62 = 2^62 - 1 from rfl, pn_shr_and _ 62 (by decide) h' (fun _ => by decide), pn_mul, pn_and _ h' k,
    pn_shr_and _ 6 (by decide) (fun i => Nat.and_lt_two_pow _ (k i)) (fun _ => by decide)]
  refine pn_congr _ fun i => ?_
  have := h i
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  rcases lt_or_ge (d i) (2^62) with a|a
  · rw [show d i / 2^62 = 0 by omega, Nat.zero_mod, zero_mul, Nat.and_zero]; omega
  · rw [show d i / 2^62 = 1 by omega, Nat.one_mod, one_mul, Nat.and_two_pow_sub_one_eq_mod]; omega

/-- if every lane has its top bit after the addition and no lane reaches `3 * 2^63`, every lane is at least `2^63` -/
theorem top_pn : ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, f i < 3 * 2^63) → (∀ i : Fin n, (pn n f).testBit (64 * i + 63) = true) → ∀ i, 2^63 ≤ f i
  | 0, _, _, _ => fun i => i.elim0
  | n+1, f, h, t => by
    have t0 := t 0
    have h0 := h 0
    rw [pn_succ] at t0
    have a0 : 2^63 ≤ f 0 ∧ f 0 < 2^64 := by
      rw [Fin.val_zero, mul_zero, zero_add, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at t0
      generalize pn n (fun i => f i.succ) = z at t0
      omega
    intro i
    refine Fin.cases a0.1 (fun k => ?_) i
    refine top_pn n (fun i => f i.succ) (fun i => h _) (fun j => ?_) k
    have := t j.succ
    rw [pn_succ, Fin.val_succ, show 64 * ((j : ℕ) + 1) + 63 = 64 + (64 * j + 63) by ring, add_comm (f 0), Nat.testBit_two_pow_mul_add _ a0.2] at this
    simpa using this
end P24.Ang
