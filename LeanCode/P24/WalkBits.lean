import P24.GlobalContract
import Mathlib.Algebra.BigOperators.ModEq
/-! # Sums of distinct powers of two, and numbers in lanes -/
namespace P24.Walk
open Finset

theorem testBit_sum (E : Finset ℕ) (t : ℕ) : (∑ e ∈ E, 2^e).testBit t = decide (t ∈ E) := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have na : a ∉ s := fun e => lt_irrefl _ (h a e)
    have lt : ∑ e ∈ s, 2^e < 2^a := Nat.geomSum_lt (le_refl _) h
    rw [sum_insert na]
    rcases lt_trichotomy t a with k|k|k
    · rw [Nat.testBit_two_pow_add_gt k, ih]
      simp [mem_insert, k.ne]
    · subst k
      rw [Nat.testBit_two_pow_add_eq, ih]; simp [na]
    · have b : 2^a + ∑ e ∈ s, 2^e < 2^t := by
        have : 2^(a+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) k
        rw [pow_succ] at this; omega
      rw [Nat.testBit_lt_two_pow b]
      have : t ∉ s := fun e => absurd (h t e) (by omega)
      simp [this, k.ne']

section
variable {α β : Type*}
/-- the number with the bits `f a`, `a ∈ s` -/
def bw (f : α → ℕ) (s : Finset α) : ℕ := ∑ a ∈ s, 2^(f a)

theorem testBit_bw {f : α → ℕ} (hf : Function.Injective f) (s : Finset α) (t : ℕ) :
    (bw f s).testBit t = true ↔ ∃ a ∈ s, f a = t := by
  classical
  unfold bw
  rw [← sum_image (f := fun e => 2^e) (g := f) (fun a _ b _ h => hf h), testBit_sum]
  simp

theorem testBit_bw_at {f : α → ℕ} (hf : Function.Injective f) (s : Finset α) (a : α) :
    (bw f s).testBit (f a) = true ↔ a ∈ s := by
  rw [testBit_bw hf]
  exact ⟨fun ⟨b, hb, e⟩ => hf e ▸ hb, fun h => ⟨a, h, rfl⟩⟩

theorem nat_ext {x y : ℕ} (h : ∀ t, x.testBit t = true ↔ y.testBit t = true) : x = y :=
  Nat.eq_of_testBit_eq fun t => Bool.eq_iff_iff.mpr (h t)

theorem and_bit {x y t : ℕ} : (x &&& y).testBit t = true ↔ x.testBit t = true ∧ y.testBit t = true := by
  rw [Nat.testBit_and, Bool.and_eq_true]
theorem or_bit {x y t : ℕ} : (x ||| y).testBit t = true ↔ x.testBit t = true ∨ y.testBit t = true := by
  rw [Nat.testBit_or, Bool.or_eq_true]

/-- masking with a sum of distinct powers -/
theorem and_bw {f : α → ℕ} (hf : Function.Injective f) (x : ℕ) (s : Finset α) :
    x &&& bw f s = bw f (s.filter fun a => x.testBit (f a) = true) := by
  apply nat_ext; intro t
  rw [and_bit, testBit_bw hf, testBit_bw hf]
  constructor
  · rintro ⟨h, a, ha, rfl⟩; exact ⟨a, mem_filter.mpr ⟨ha, h⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨(mem_filter.mp ha).2, a, (mem_filter.mp ha).1, rfl⟩

variable [DecidableEq α]
theorem bw_and {f : α → ℕ} (hf : Function.Injective f) (s t : Finset α) : bw f s &&& bw f t = bw f (s ∩ t) := by
  rw [and_bw hf]; congr 1; ext a
  simp [testBit_bw_at hf, and_comm]
theorem bw_or {f : α → ℕ} (hf : Function.Injective f) (s t : Finset α) : bw f s ||| bw f t = bw f (s ∪ t) := by
  apply nat_ext; intro k
  rw [or_bit, testBit_bw hf, testBit_bw hf, testBit_bw hf]
  constructor
  · rintro (⟨a, h, e⟩|⟨a, h, e⟩)
    · exact ⟨a, mem_union_left _ h, e⟩
    · exact ⟨a, mem_union_right _ h, e⟩
  · rintro ⟨a, h, e⟩
    exact (mem_union.mp h).imp (fun h => ⟨a, h, e⟩) (fun h => ⟨a, h, e⟩)
theorem bw_add (f : α → ℕ) {s t : Finset α} (h : Disjoint s t) : bw f s + bw f t = bw f (s ∪ t) :=
  (sum_union h).symm
theorem bw_sub (f : α → ℕ) {s t : Finset α} (h : t ⊆ s) : bw f s - bw f t = bw f (s \ t) := by
  have : bw f (s \ t) + bw f t = bw f s := sum_sdiff h
  omega
omit [DecidableEq α] in
theorem bw_inj {f : α → ℕ} (hf : Function.Injective f) {s t : Finset α} : bw f s = bw f t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  classical
  ext a; rw [← testBit_bw_at hf, h, testBit_bw_at hf]
omit [DecidableEq α] in
@[simp] theorem bw_empty (f : α → ℕ) : bw f ∅ = 0 := rfl
omit [DecidableEq α] in
@[simp] theorem bw_single (f : α → ℕ) (a : α) : bw f {a} = 2^(f a) := by simp [bw]
omit [DecidableEq α] in
theorem bw_shift (f : α → ℕ) (s : Finset α) (k : ℕ) : bw f s <<< k = bw (fun a => f a + k) s := by
  simp only [bw, Nat.shiftLeft_eq, sum_mul, pow_add]
omit [DecidableEq α] in
theorem bw_mul (f : α → ℕ) (g : β → ℕ) (s : Finset α) (t : Finset β) :
    bw f s * bw g t = bw (fun p : α × β => f p.1 + g p.2) (s ×ˢ t) := by
  simp only [bw, sum_mul_sum, sum_product, pow_add]
omit [DecidableEq α] in
theorem bw_congr {f : α → ℕ} {g : β → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) {s : Finset α} {t : Finset β}
    (h : ∀ k, (∃ a ∈ s, f a = k) ↔ ∃ b ∈ t, g b = k) : bw f s = bw g t :=
  nat_ext fun k => by rw [testBit_bw hf, testBit_bw hg, h]
end

/-! ### Lanes -/
section
variable {ι : Type*} [Fintype ι]
/-- the number `f a` in the lane `e a` of width `w` -/
def pl (w : ℕ) (e : ι → ℕ) (f : ι → ℕ) : ℕ := ∑ a, f a * 2^(w * e a)

theorem bits_sum {x w : ℕ} (h : x < 2^w) : x = ∑ r ∈ (range w).filter (fun r => x.testBit r = true), 2^r := by
  apply nat_ext; intro t
  rw [testBit_sum]
  simp only [mem_filter, mem_range, decide_eq_true_eq]
  refine ⟨fun e => ⟨?_, e⟩, And.right⟩
  by_contra n
  have : x < 2^t := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow this] at e; exact Bool.false_ne_true e

theorem testBit_pl {w : ℕ} {e : ι → ℕ} (he : Function.Injective e) {f : ι → ℕ} (hf : ∀ a, f a < 2^w) (t : ℕ) :
    (pl w e f).testBit t = true ↔ ∃ a, e a = t / w ∧ (f a).testBit (t % w) = true := by
  classical
  rcases Nat.eq_zero_or_pos w with w0|w0
  · subst w0
    have z (a) : f a = 0 := by have := hf a; omega
    simp [pl, z]
  let s : Finset (ι × ℕ) := (univ ×ˢ range w).filter fun p => (f p.1).testBit p.2 = true
  let g : ι × ℕ → ℕ := fun p => w * e p.1 + p.2
  have eq : pl w e f = ∑ k ∈ s.image g, 2^k := by
    rw [sum_image]
    · unfold pl
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun a _ => ?_
      conv_lhs => rw [bits_sum (hf a)]
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun r _ => ?_
      simp only [g]
      split <;> simp [pow_add, mul_comm]
    · intro p hp q hq h
      have hp' := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
      have hq' := mem_range.mp (mem_product.mp (mem_filter.mp hq).1).2
      have h : w * e p.1 + p.2 = w * e q.1 + q.2 := h
      have a : e p.1 = e q.1 := by
        have := congrArg (· / w) h
        simpa [Nat.mul_add_div w0, Nat.div_eq_of_lt hp', Nat.div_eq_of_lt hq'] using this
      exact Prod.ext (he a) (by rw [a] at h; omega)
  rw [eq, testBit_sum]
  simp only [decide_eq_true_eq, mem_image, s, g, mem_filter, mem_product, mem_univ, true_and, mem_range, Prod.exists]
  constructor
  · rintro ⟨a, r, ⟨hr, hb⟩, rfl⟩
    refine ⟨a, ?_, ?_⟩
    · rw [Nat.mul_add_div w0, Nat.div_eq_of_lt hr, Nat.add_zero]
    · rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rintro ⟨a, h1, h2⟩
    exact ⟨a, t % w, ⟨Nat.mod_lt _ w0, h2⟩, by rw [h1]; exact Nat.div_add_mod t w⟩

theorem testBit_pl_at {w : ℕ} {e : ι → ℕ} (he : Function.Injective e) {f : ι → ℕ} (hf : ∀ a, f a < 2^w) (a : ι) {r : ℕ} (hr : r < w) :
    (pl w e f).testBit (w * e a + r) = (f a).testBit r := by
  apply Bool.eq_iff_iff.mpr
  have w0 : 0 < w := by omega
  rw [testBit_pl he hf, Nat.mul_add_div w0, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨fun ⟨b, h, k⟩ => he h ▸ k, fun h => ⟨a, rfl, h⟩⟩

theorem pl_add (w : ℕ) (e : ι → ℕ) (f g : ι → ℕ) : pl w e f + pl w e g = pl w e fun a => f a + g a := by
  simp only [pl, add_mul, sum_add_distrib]
theorem pl_mul (w : ℕ) (e : ι → ℕ) (f : ι → ℕ) (c : ℕ) : pl w e f * c = pl w e fun a => f a * c := by
  simp only [pl, sum_mul]; exact sum_congr rfl fun a _ => by ring
theorem pl_shl (w : ℕ) (e : ι → ℕ) (f : ι → ℕ) (c : ℕ) : pl w e f <<< c = pl w e fun a => f a <<< c := by
  simp only [Nat.shiftLeft_eq, pl_mul]
theorem pl_sub (w : ℕ) (e : ι → ℕ) {f g : ι → ℕ} (h : ∀ a, g a ≤ f a) : pl w e f - pl w e g = pl w e fun a => f a - g a := by
  have : (pl w e fun a => f a - g a) + pl w e g = pl w e f := by
    rw [pl_add]; exact congrArg _ (funext fun a => Nat.sub_add_cancel (h a))
  omega
theorem pl_and {w : ℕ} {e : ι → ℕ} (he : Function.Injective e) {f g : ι → ℕ} (hf : ∀ a, f a < 2^w) (hg : ∀ a, g a < 2^w) :
    pl w e f &&& pl w e g = pl w e fun a => f a &&& g a := by
  apply nat_ext; intro t
  rw [and_bit, testBit_pl he hf, testBit_pl he hg, testBit_pl he fun a => Nat.and_lt_two_pow _ (hg a)]
  constructor
  · rintro ⟨⟨a, h, k⟩, ⟨b, h', k'⟩⟩
    obtain rfl := he (h.trans h'.symm)
    exact ⟨a, h, and_bit.mpr ⟨k, k'⟩⟩
  · rintro ⟨a, h, k⟩
    exact ⟨⟨a, h, (and_bit.mp k).1⟩, a, h, (and_bit.mp k).2⟩
theorem pl_or {w : ℕ} {e : ι → ℕ} (he : Function.Injective e) {f g : ι → ℕ} (hf : ∀ a, f a < 2^w) (hg : ∀ a, g a < 2^w) :
    pl w e f ||| pl w e g = pl w e fun a => f a ||| g a := by
  apply nat_ext; intro t
  rw [or_bit, testBit_pl he hf, testBit_pl he hg, testBit_pl he fun a => Nat.or_lt_two_pow (hf a) (hg a)]
  constructor
  · rintro (⟨a, h, k⟩|⟨a, h, k⟩)
    · exact ⟨a, h, or_bit.mpr (.inl k)⟩
    · exact ⟨a, h, or_bit.mpr (.inr k)⟩
  · rintro ⟨a, h, k⟩
    exact (or_bit.mp k).imp (fun k => ⟨a, h, k⟩) fun k => ⟨a, h, k⟩
/-- a shift to the right followed by a mask of the low places of the lanes -/
theorem pl_shr_and {w : ℕ} {e : ι → ℕ} (he : Function.Injective e) {f g : ι → ℕ} (c : ℕ) (hc : c ≤ w) (hf : ∀ a, f a < 2^w)
    (hg : ∀ a, g a < 2^(w - c)) : (pl w e f >>> c) &&& pl w e g = pl w e fun a => (f a >>> c) &&& g a := by
  have hg' (a) : g a < 2^w := (hg a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have low {a r} (h : (g a).testBit r = true) : r < w - c := by
    by_contra n
    have : g a < 2^r := (hg a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow this] at h; exact Bool.false_ne_true h
  apply nat_ext; intro t
  rw [and_bit, testBit_pl he hg', testBit_pl he fun a => Nat.and_lt_two_pow _ (hg' a), Nat.testBit_shiftRight]
  constructor
  · rintro ⟨h, a, k, l⟩
    have lt := low l
    have w0 : 0 < w := by omega
    refine ⟨a, k, and_bit.mpr ⟨?_, l⟩⟩
    have eq : c + t = w * e a + (c + t % w) := by have := Nat.div_add_mod t w; rw [k]; omega
    rw [eq, testBit_pl_at he hf a (by omega)] at h
    rwa [Nat.testBit_shiftRight]
  · rintro ⟨a, k, l⟩
    obtain ⟨l1, l2⟩ := and_bit.mp l
    have lt := low l2
    refine ⟨?_, a, k, l2⟩
    have eq : c + t = w * e a + (c + t % w) := by have := Nat.div_add_mod t w; rw [k]; omega
    rw [eq, testBit_pl_at he hf a (by omega)]
    rwa [Nat.testBit_shiftRight] at l1
/-- the sum of the lanes -/
theorem pl_mod (w : ℕ) (e : ι → ℕ) (f : ι → ℕ) (h : ∑ a, f a < 2^w - 1) : pl w e f % (2^w - 1) = ∑ a, f a := by
  have one : 2^w ≡ 1 [MOD (2^w - 1)] := by
    have : 1 ≤ 2^w := Nat.one_le_two_pow
    exact ((Nat.modEq_iff_dvd' this).mpr (dvd_refl _)).symm
  have : pl w e f ≡ ∑ a, f a [MOD (2^w - 1)] := by
    unfold pl
    refine Nat.ModEq.sum fun a _ => ?_
    have := (one.pow (e a)).mul_left (f a)
    rwa [one_pow, mul_one, ← pow_mul] at this
  exact Eq.trans this (Nat.mod_eq_of_lt h)
theorem pl_lane {w : ℕ} {e : ι → ℕ} (he : Function.Injective e) {f : ι → ℕ} (hf : ∀ a, f a < 2^w) (a : ι) {c : ℕ} (hc : c ≤ w) :
    (pl w e f >>> (w * e a)) &&& (2^c - 1) = f a % 2^c := by
  apply nat_ext; intro t
  rw [and_bit, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases h : t < c
  · rw [testBit_pl_at he hf a (by omega)]; simp [h]
  · simp [h]
theorem bw_eq_pl {w : ℕ} (e : ι → ℕ) (s : Finset ι) [DecidablePred (· ∈ s)] (r : ℕ) :
    bw (fun a => w * e a + r) s = pl w e fun a => if a ∈ s then 2^r else 0 := by
  classical
  simp only [bw, pl, ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun a _ => by ring
/-- sums over fibres -/
theorem pl_fiber {κ : Type*} [Fintype κ] [DecidableEq ι] (w : ℕ) (e : ι → ℕ) (p : κ → ι) (f : κ → ℕ) :
    ∑ k, f k * 2^(w * e (p k)) = pl w e fun a => ∑ k, if p k = a then f k else 0 := by
  unfold pl
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp [ite_mul]
end
end P24.Walk
