import P24.WalkDeg
import T24.Dual
/-! # The packed programs of the class certificates: sums, loops, lanes and cyclic words -/
namespace P24.Class
open Finset P24.Walk
theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : T24.sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem allN_spec {n lo : ℕ} {f : ℕ → ℕ} (h : T24.allN n lo f ≠ 0) : ∀ i, lo ≤ i → i < n → f i ≠ 0 := by
  induction n with
  | zero => intro i _ hi; omega
  | succ n ih =>
    have h : T24.ifz (T24.allN n lo f) 0 (T24.ifz (lo - n) (f n) 1) ≠ 0 := h
    by_cases z : T24.allN n lo f = 0
    · rw [z, ifz_zero] at h; exact absurd rfl h
    rw [ifz_pos z] at h
    intro i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
    · exact ih z i h1 h3
    · rw [Nat.sub_eq_zero_of_le h1, ifz_zero] at h; exact h
theorem eqn_ne {x y : ℕ} : T24.eqn x y ≠ 0 ↔ x = y := by
  unfold T24.eqn; rw [ifz_ite]
  have : Nat.xor x y = 0 ↔ x = y := Nat.xor_eq_zero_iff
  split_ifs with h <;> simp_all
theorem eqn_val (x y : ℕ) : T24.eqn x y = if x = y then 1 else 0 := by
  unfold T24.eqn; rw [ifz_ite]
  have : Nat.xor x y = 0 ↔ x = y := Nat.xor_eq_zero_iff
  split_ifs <;> first | rfl | (exfalso; tauto)
/-! ### Lanes of 64 bits -/
section
variable {ι : Type*} [Fintype ι]
theorem lane_pl {e : ι → ℕ} (he : Function.Injective e) {f : ι → ℕ} (hf : ∀ a, f a < 2^64) (a : ι) : T24.lane (pl 64 e f) (e a) = f a := by
  have := pl_lane he hf a (c := 64) le_rfl
  unfold T24.lane
  change (pl 64 e f >>> (e a <<< 6)) &&& (2^64 - 1) = _
  rw [Nat.shiftLeft_eq, mul_comm, show 2^6 = 64 from rfl, this, Nat.mod_eq_of_lt (hf a)]
theorem rowL_pl {e : ι → ℕ} (he : Function.Injective e) {f : ι → ℕ} (hf : ∀ a, f a < 2^64) (n i : ℕ) {g : Fin n → ℕ} (hg : ∀ j, g j < 2^64)
    (h : ∀ j : Fin n, ∃ a, e a = i * n + j.val ∧ f a = g j) : T24.rowL n (pl 64 e f) i = pl 64 (Fin.val : Fin n → ℕ) g := by
  unfold T24.rowL
  change (pl 64 e f >>> ((i * n) <<< 6)) &&& ((1 <<< (n <<< 6)) - 1) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, show 2^6 = 64 from rfl]
  apply nat_ext; intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff, testBit_pl he hf, testBit_pl Fin.val_injective hg]
  have e1 : (i * n * 64 + t) / 64 = i * n + t / 64 := by omega
  have e2 : (i * n * 64 + t) % 64 = t % 64 := by omega
  rw [e1, e2]
  constructor
  · rintro ⟨⟨a, h1, h2⟩, h3⟩
    have lt : t / 64 < n := by omega
    obtain ⟨b, h4, h5⟩ := h ⟨t / 64, lt⟩
    obtain rfl := he (h1.trans h4.symm)
    exact ⟨⟨t / 64, lt⟩, rfl, h5 ▸ h2⟩
  · rintro ⟨j, h1, h2⟩
    obtain ⟨b, h4, h5⟩ := h j
    refine ⟨⟨b, by rw [h4, h1], by rw [h5]; exact h2⟩, ?_⟩
    have := j.isLt; omega
end
theorem ones_pl (n : ℕ) : T24.ones n = pl 64 (Fin.val : Fin n → ℕ) fun _ => 1 := by
  unfold T24.ones
  change ((1 <<< (n <<< 6)) - 1) / 18446744073709551615 = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, show 2^6 = 64 from rfl]
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  unfold pl
  simp only [one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^(64 * i)) n]
  have key : (∑ i ∈ range n, 2^(64 * i)) * 18446744073709551615 + 1 = 2^(n * 64) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, show (n + 1) * 64 = n * 64 + 64 by ring, pow_add, ← ih, show 64 * n = n * 64 by ring, ← ih]
      generalize ∑ i ∈ range n, 2^(64 * i) = x
      ring
  omega
/-- all lanes reach the threshold -/
theorem okL_spec {n : ℕ} {g : Fin n → ℕ} (hg : ∀ j, g j < 2^63) {acc th : ℕ} (ha : acc < 2^60) (ht : th ≤ 2^62) (h : T24.okL (T24.ones n) (pl 64 Fin.val g) acc th ≠ 0) (j : Fin n) :
    th ≤ g j + acc := by
  unfold T24.okL at h
  rw [ifz_ite] at h
  split_ifs at h with e
  · have e : (pl 64 Fin.val g + T24.ones n * ((acc + 2^62) - th)) &&& (T24.ones n <<< 62) = T24.ones n <<< 62 := Nat.xor_eq_zero_iff.mp e
    rw [ones_pl, pl_mul, pl_add, pl_shl] at e
    have t := congrArg (fun x => x.testBit (64 * j.val + 62)) e
    beta_reduce at t
    have b1 (a : Fin n) : g a + 1 * (acc + 2^62 - th) < 2^64 := by have := hg a; omega
    have b2 : ∀ a : Fin n, 1 <<< 62 < 2^64 := fun _ => by decide
    rw [Nat.testBit_and, testBit_pl_at Fin.val_injective b1 j (by norm_num), testBit_pl_at Fin.val_injective b2 j (by norm_num)] at t
    have t : (g j + 1 * (acc + 2^62 - th)).testBit 62 = true := by
      rw [show (1 <<< 62).testBit 62 = true by decide, Bool.and_true] at t; exact t
    have := Nat.ge_two_pow_of_testBit t
    omega
  · exact absurd rfl h
/-! ### Cyclic words -/
theorem cut_spec {acc : ℕ} {k : ℕ → ℕ} (h : T24.cut acc k ≠ 0) (ha : acc < 2^60) : k acc ≠ 0 := by
  unfold T24.cut at h
  rw [show Nat.shiftRight acc 60 = 0 by change acc >>> 60 = 0; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt ha, ifz_zero] at h
  exact h
/-- `A`, `B` contain the values `α p b q` of the windows, `F` the values of the pairs of distance 3 -/
structure Enc (n A B F : ℕ) (α : ℕ → ℕ → ℕ → ℕ) (φ : ℕ → ℕ → ℕ) : Prop where
  a : ∀ p b q, p < n → b < n → q < n → T24.lane A ((p * n + b) * n + q) = α p b q
  ar : ∀ p b, p < n → b < n → T24.rowL n A (p * n + b) = pl 64 Fin.val fun q : Fin n => α p b q
  br : ∀ p q, p < n → q < n → T24.rowL n B (p * n + q) = pl 64 Fin.val fun b : Fin n => α p b q
  f : ∀ p q, p < n → q < n → T24.lane F (p * n + q) = φ p q
  fr : ∀ p, p < n → T24.rowL n F p = pl 64 Fin.val fun q : Fin n => φ p q
  ha : ∀ p b q, α p b q ≤ 2^60
  hf : ∀ p q, φ p q ≤ 2^46
section
variable {n A B F : ℕ} {α : ℕ → ℕ → ℕ → ℕ} {φ : ℕ → ℕ → ℕ} (E : Enc n A B F α φ) {th s lo t1 t2 t3 t4 t5 t6 : ℕ}
include E
theorem word5_spec (ht : th ≤ 2^62) (h : T24.word5 n (T24.ones n) A B th s lo ≠ 0) (hs : s < n) (l1 : lo ≤ t1) (l2 : lo ≤ t2) (l3 : lo ≤ t3) (h1 : t1 < n) (h2 : t2 < n) (h3 : t3 < n) (h4 : t4 < n)
    (w1 : α s t1 t2 < 2^50) (w2 : α t1 t2 t3 < 2^50) : th ≤ α s t1 t2 + α t1 t2 t3 + α t2 t3 t4 + α t3 t4 s + α t1 s t4 := by
  unfold T24.word5 at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have h := allN_spec (allN_spec h t1 l1 h1) t2 l2 h2
  rw [E.a s t1 t2 hs h1 h2] at h
  have h := cut_spec h (show α s t1 t2 < 2^60 by omega)
  have h := allN_spec h t3 l3 h3
  rw [E.a t1 t2 t3 h1 h2 h3] at h
  have h := cut_spec h (show α s t1 t2 + α t1 t2 t3 < 2^60 by omega)
  rw [E.ar t2 t3 h2 h3, E.br t3 s h3 hs, E.ar t1 s h1 hs] at h
  rw [pl_add, pl_add] at h
  have := okL_spec (fun j => by have := E.ha t2 t3 j; have := E.ha t3 j s; have := E.ha t1 s j; omega) (show α s t1 t2 + α t1 t2 t3 < 2^60 by omega) ht h ⟨t4, h4⟩
  simp only at this; omega
theorem word6_spec (ht : th ≤ 2^62) (h : T24.word6 n (T24.ones n) A B F th s lo ≠ 0) (hs : s < n) (l1 : lo ≤ t1) (l2 : lo ≤ t2) (l3 : lo ≤ t3) (l4 : lo ≤ t4) (h1 : t1 < n) (h2 : t2 < n) (h3 : t3 < n) (h4 : t4 < n) (h5 : t5 < n)
    (w1 : α s t1 t2 < 2^50) (w2 : α t1 t2 t3 < 2^50) (w3 : α t2 t3 t4 < 2^50) :
    th ≤ α s t1 t2 + α t1 t2 t3 + α t2 t3 t4 + α t3 t4 t5 + α t4 t5 s + α t1 s t5 + (φ s t3 + φ t1 t4 + φ t2 t5) := by
  unfold T24.word6 at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have f1 := E.hf s t3; have f2 := E.hf t1 t4
  have h := allN_spec (allN_spec h t1 l1 h1) t2 l2 h2
  rw [E.a s t1 t2 hs h1 h2] at h
  have h := cut_spec h (show α s t1 t2 < 2^60 by omega)
  have h := allN_spec h t3 l3 h3
  rw [E.a t1 t2 t3 h1 h2 h3, E.f s t3 hs h3] at h
  have h := cut_spec h (show α s t1 t2 + (α t1 t2 t3 + φ s t3) < 2^60 by omega)
  have h := allN_spec h t4 l4 h4
  rw [E.a t2 t3 t4 h2 h3 h4, E.f t1 t4 h1 h4] at h
  have h := cut_spec h (show α s t1 t2 + (α t1 t2 t3 + φ s t3) + (α t2 t3 t4 + φ t1 t4) < 2^60 by omega)
  rw [E.ar t3 t4 h3 h4, E.br t4 s h4 hs, E.ar t1 s h1 hs, E.fr t2 h2] at h
  rw [pl_add, pl_add, pl_add] at h
  have := okL_spec (fun j => by have := E.ha t3 t4 j; have := E.ha t4 j s; have := E.ha t1 s j; have := E.hf t2 j; omega)
    (show α s t1 t2 + (α t1 t2 t3 + φ s t3) + (α t2 t3 t4 + φ t1 t4) < 2^60 by omega) ht h ⟨t5, h5⟩
  simp only at this; omega
theorem word7_spec (ht : th ≤ 2^62) (h : T24.word7 n (T24.ones n) A B F th s lo ≠ 0) (hs : s < n) (l1 : lo ≤ t1) (l2 : lo ≤ t2) (l3 : lo ≤ t3) (l4 : lo ≤ t4) (l5 : lo ≤ t5)
    (h1 : t1 < n) (h2 : t2 < n) (h3 : t3 < n) (h4 : t4 < n) (h5 : t5 < n) (h6 : t6 < n)
    (w1 : α s t1 t2 < 2^50) (w2 : α t1 t2 t3 < 2^50) (w3 : α t2 t3 t4 < 2^50) (w4 : α t3 t4 t5 < 2^50) :
    th ≤ α s t1 t2 + α t1 t2 t3 + α t2 t3 t4 + α t3 t4 t5 + α t4 t5 t6 + α t5 t6 s + α t1 s t6 + (φ s t3 + φ t1 t4 + φ s t4 + φ t2 t5 + φ t1 t5 + φ t2 t6 + φ t3 t6) := by
  unfold T24.word7 at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have f1 := E.hf s t3; have f2 := E.hf t1 t4; have f3 := E.hf s t4; have f4 := E.hf t2 t5; have f5 := E.hf t1 t5
  have h := allN_spec (allN_spec h t1 l1 h1) t2 l2 h2
  rw [E.a s t1 t2 hs h1 h2] at h
  have h := cut_spec h (show α s t1 t2 < 2^60 by omega)
  have h := allN_spec h t3 l3 h3
  rw [E.a t1 t2 t3 h1 h2 h3, E.f s t3 hs h3] at h
  have h := cut_spec h (show α s t1 t2 + (α t1 t2 t3 + φ s t3) < 2^60 by omega)
  have h := allN_spec h t4 l4 h4
  rw [E.a t2 t3 t4 h2 h3 h4, E.f t1 t4 h1 h4, E.f s t4 hs h4] at h
  have h := cut_spec h (show α s t1 t2 + (α t1 t2 t3 + φ s t3) + (α t2 t3 t4 + (φ t1 t4 + φ s t4)) < 2^60 by omega)
  have h := allN_spec h t5 l5 h5
  rw [E.a t3 t4 t5 h3 h4 h5, E.f t2 t5 h2 h5, E.f t1 t5 h1 h5] at h
  have h := cut_spec h (show α s t1 t2 + (α t1 t2 t3 + φ s t3) + (α t2 t3 t4 + (φ t1 t4 + φ s t4)) + (α t3 t4 t5 + (φ t2 t5 + φ t1 t5)) < 2^60 by omega)
  rw [E.ar t4 t5 h4 h5, E.br t5 s h5 hs, E.ar t1 s h1 hs, E.fr t2 h2, E.fr t3 h3] at h
  rw [pl_add, pl_add, pl_add, pl_add] at h
  have := okL_spec (fun j => by have := E.ha t4 t5 j; have := E.ha t5 j s; have := E.ha t1 s j; have := E.hf t2 j; have := E.hf t3 j; omega)
    (show α s t1 t2 + (α t1 t2 t3 + φ s t3) + (α t2 t3 t4 + (φ t1 t4 + φ s t4)) + (α t3 t4 t5 + (φ t2 t5 + φ t1 t5)) < 2^60 by omega) ht h ⟨t6, h6⟩
  simp only at this; omega
end
end P24.Class
