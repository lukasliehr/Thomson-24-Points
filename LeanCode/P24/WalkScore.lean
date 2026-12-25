import P24.WalkRank
import P24.Interface
/-! # The packed scores are the scores of the interface -/
namespace P24.Walk
open Finset Hull24

/-! ### Marked lanes of a matrix -/
def ms (P : Finset VV) : ℕ := bw (fun p => 32 * eL p) P
theorem inj_32L : Function.Injective fun p : VV => 32 * eL p := fun a b h => inj_L (by simp only [] at h; omega)
theorem ms_mv (P : Finset VV) : ms P = mv fun p => if p ∈ P then 1 else 0 := bw_eq_pl (w := 32) eL P 0
theorem ms_and (P Q : Finset VV) : ms P &&& ms Q = ms (P ∩ Q) := bw_and inj_32L P Q
theorem ms_or (P Q : Finset VV) : ms P ||| ms Q = ms (P ∪ Q) := bw_or inj_32L P Q
theorem ms_sub {P Q : Finset VV} (h : Q ⊆ P) : ms P - ms Q = ms (P \ Q) := bw_sub _ h
theorem mv_bit {f : VV → ℕ} (hf : ∀ p, f p < 2^32) (p : VV) {r : ℕ} (hr : r < 32) : (mv f).testBit (32 * eL p + r) = (f p).testBit r :=
  testBit_pl_at inj_L hf p hr
theorem mv_shr_ms {f : VV → ℕ} (hf : ∀ p, f p < 2^32) (k : ℕ) (hk : k < 32) (P : Finset VV) :
    (mv f >>> k) &&& ms P = ms (P.filter fun p => (f p).testBit k = true) := by
  unfold ms; rw [and_bw inj_32L]; refine congrArg (bw _) (filter_congr fun p _ => ?_)
  rw [Nat.testBit_shiftRight, add_comm, mv_bit hf p hk]
theorem mv_add (f g : VV → ℕ) : mv f + mv g = mv fun p => f p + g p := pl_add 32 eL f g
theorem mv_congr {f g : VV → ℕ} (h : ∀ p, f p = g p) : mv f = mv g := congrArg mv (funext h)

theorem pick_ms (P : Finset VV) {f : VV → ℕ} (hf : ∀ p, f p < 2^32) : T24.pick (ms P) (mv f) = mv fun p => if p ∈ P then f p else 0 := by
  have h : ms P * 4294967295 = mv fun p => if p ∈ P then 4294967295 else 0 := by
    rw [ms_mv]; unfold mv; rw [pl_mul]; refine congrArg (pl 32 eL) (funext fun p => ?_); split_ifs <;> rfl
  change ms P * 4294967295 &&& mv f = _
  rw [h]; unfold mv
  rw [pl_and inj_L (fun p => by split_ifs <;> norm_num) hf]
  refine congrArg (pl 32 eL) (funext fun p => ?_)
  split_ifs
  · rw [Nat.land_comm, show 4294967295 = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf p)]
  · exact Nat.zero_and _
theorem pick2_ms (P Q : Finset VV) {f : VV → ℕ} (hf : ∀ p, f p < 2^32) :
    T24.pick2 (ms P) (ms Q) (mv f) = mv fun p => ((if p ∈ P then 1 else 0) + 2 * (if p ∈ Q then 1 else 0)) * f p := by
  change T24.pick (ms P) (mv f) + (T24.pick (ms Q) (mv f)) <<< 1 = _
  rw [pick_ms P hf, pick_ms Q hf]
  have : (mv fun p => if p ∈ Q then f p else 0) <<< 1 = mv fun p => (if p ∈ Q then f p else 0) <<< 1 := pl_shl 32 eL _ 1
  rw [this, mv_add]
  refine mv_congr fun p => ?_
  rw [Nat.shiftLeft_eq]; split_ifs <;> ring

/-! ### The sum of all lanes -/
def unL (k : ℕ) : VV := (Fin.ofNat 24 (k / 24), Fin.ofNat 24 (k % 24))
theorem unL_eL (p : VV) : unL (eL p) = p := by
  have a := p.1.isLt; have b := p.2.isLt
  unfold unL eL
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (24 * p.1.val + p.2.val) / 24 % 24 = p.1.val; omega
  · change (24 * p.1.val + p.2.val) % 24 % 24 = p.2.val; omega
theorem sum_unL (g : VV → ℕ → ℕ) : ∑ p : VV, g p (eL p) = ∑ k : Fin 576, g (unL k) k := by
  refine Fintype.sum_bijective (fun p : VV => (⟨eL p, by have a := p.1.isLt; have b := p.2.isLt; unfold eL; omega⟩ : Fin 576)) ⟨fun a b h => inj_L (congrArg Fin.val h), fun k => ⟨unL k, Fin.ext ?_⟩⟩ _ _ fun p => ?_
  · have := k.isLt
    change 24 * (k.val / 24 % 24) + k.val % 24 % 24 = k.val; omega
  · change _ = g (unL (eL p)) (eL p); rw [unL_eL]
theorem mv_sp (f : VV → ℕ) : mv f = sp 32 576 fun k => f (unL k) := by
  rw [sp_pl]; exact sum_unL fun p k => f p * 2^(32 * k)
theorem ME_eq : T24.ME = sp 64 288 fun _ => 4294967295 := by decide +kernel
theorem total_mv {f : VV → ℕ} (hf : ∀ p, f p < 2^32) : T24.total (mv f) = ∑ p, f p := by
  change ((mv f &&& T24.ME) + ((mv f >>> 32) &&& T24.ME)) % (2^64 - 1) = _
  have e : mv f = sp 64 288 fun k => f (unL (2*k)) + f (unL (2*k+1)) * 2^32 := by
    rw [mv_sp, show 576 = 2 * 288 from rfl, sp_pair]
  have b (k : ℕ) : f (unL (2*k)) + f (unL (2*k+1)) * 2^32 < 2^64 := by
    have := hf (unL (2*k)); have := hf (unL (2*k+1)); omega
  rw [e, ME_eq, sp_and (fun k _ => b k) (fun k _ => by norm_num), sp_shr_and 32 (by norm_num) (fun k _ => b k) (fun k _ => by norm_num), sp_add]
  have s : ∑ p : VV, f p = ∑ k : Fin 288, (f (unL (2*k)) + f (unL (2*k+1))) := by
    rw [sum_unL fun p _ => f p, Fin.sum_univ_eq_sum_range (fun k => f (unL k)) 576, show 576 = 288 * 2 from rfl,
      Fin.sum_univ_eq_sum_range (fun k => f (unL (2*k)) + f (unL (2*k+1))) 288]
    generalize 288 = N
    induction N with
    | zero => rfl
    | succ N ih => rw [sum_range_succ, ← ih, show (N+1)*2 = N*2+1+1 by ring, sum_range_succ, sum_range_succ, mul_comm N 2, add_assoc]
  have c : (sp 64 288 fun k => (f (unL (2*k)) + f (unL (2*k+1)) * 2^32 &&& 4294967295) + ((f (unL (2*k)) + f (unL (2*k+1)) * 2^32) >>> 32 &&& 4294967295))
      = sp 64 288 fun k => f (unL (2*k)) + f (unL (2*k+1)) := by
    refine sp_congr fun k _ => ?_
    rw [show 4294967295 = 2^32 - 1 from rfl, and_low _ _ _ (hf _), shr_low _ _ _ (hf _), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf _)]
  rw [c, sp_pl, pl_mod, s]
  rw [← s]
  calc ∑ p : VV, f p ≤ ∑ _p : VV, 2^32 := sum_le_sum fun p _ => (hf p).le
    _ < 2^64 - 1 := by rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; norm_num

/-! ### Row heads and edge lanes -/
theorem fib23 (f : Vertex → ℕ) (hf : ∀ i, f i < 2^24) (t : ℕ) : (∑ p : VV, if p.1.val + 23 * p.2.val = t then f p.1 else 0) < 2^32 := by
  rw [Fintype.sum_prod_type, sum_comm]
  have a (k : Vertex) : (∑ i : Vertex, if i.val + 23 * k.val = t then f i else 0) ≤ 2^24 := by
    by_cases h : ∃ i : Vertex, i.val + 23 * k.val = t
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single i]
      · rw [if_pos hi]; exact (hf i).le
      · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext (by omega))
      · simp
    · rw [sum_eq_zero]; · positivity
      intro i _; rw [if_neg fun hi => h ⟨i, hi⟩]
  calc _ ≤ ∑ _k : Vertex, 2^24 := sum_le_sum fun k _ => a k
    _ < 2^32 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; norm_num
theorem fib_at (f : Vertex → ℕ) (r : Vertex) : (∑ p : VV, if p.1.val + 23 * p.2.val = 24 * r.val then f p.1 else 0) = f r := by
  rw [Fintype.sum_eq_single (r, r)]
  · rw [if_pos (by change r.val + 23 * r.val = 24 * r.val; ring)]
  · intro p hp; rw [if_neg]; intro h; apply hp
    have := p.1.isLt; have := p.2.isLt; have := r.isLt
    exact Prod.ext (Fin.ext (by simp only []; omega)) (Fin.ext (by simp only []; omega))
theorem mul_K736 (f : Vertex → ℕ) (hf : ∀ i, f i < 2^24) (r : Vertex) {s : ℕ} (hs : s < 32) :
    (lv f * T24.K736).testBit (768 * r.val + s) = (f r).testBit s := by
  have e : lv f * T24.K736 = pl 32 (Fin.val : Fin 577 → ℕ) fun t => ∑ p : VV, if p.1.val + 23 * p.2.val = t.val then f p.1 else 0 := by
    rw [K736_eq]
    let q (p : VV) : Fin 577 := ⟨p.1.val + 23 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
    have a := pl_fiber 32 (Fin.val : Fin 577 → ℕ) q (fun p => f p.1)
    have b : lv f * bw (fun k : Vertex => 736 * k.val) univ = ∑ p : VV, f p.1 * 2^(32 * (q p).val) := by
      unfold lv pl bw
      rw [sum_mul_sum, ← Fintype.sum_prod_type']
      refine sum_congr rfl fun p _ => ?_
      rw [mul_assoc, ← pow_add]; refine congrArg (fun z => f p.1 * 2^z) ?_
      change 32 * p.1.val + 736 * p.2.val = 32 * (p.1.val + 23 * p.2.val); ring
    have c (t : Fin 577) : (∑ p : VV, if q p = t then f p.1 else 0) = ∑ p : VV, if p.1.val + 23 * p.2.val = t.val then f p.1 else 0 :=
      sum_congr rfl fun p _ => by simp only [Fin.ext_iff, q]
    rw [b, a]; simp only [c]
  have g := testBit_pl_at (w := 32) (e := (Fin.val : Fin 577 → ℕ)) Fin.val_injective (f := fun t => ∑ p : VV, if p.1.val + 23 * p.2.val = t.val then f p.1 else 0)
    (fun t => fib23 f hf t) ⟨24 * r.val, by have := r.isLt; omega⟩ hs
  rw [e, show 768 * r.val + s = 32 * (24 * r.val) + s by ring, g, fib_at]
theorem cl_ls (r : Finset Vertex) : T24.cl (ls r) = bw (fun k : Vertex => 768 * k.val) r := by
  have inj' : Function.Injective fun k : Vertex => 768 * k.val := fun a b h => Fin.ext (by simp only [] at h; omega)
  change (ls r * T24.K736) &&& T24.L768 = _
  rw [ls_eq, L768_eq, and_bw inj']
  refine congrArg (bw _) ?_
  ext i
  rw [mem_filter, show 768 * i.val = 768 * i.val + 0 from rfl, mul_K736 _ (fun i => by split_ifs <;> norm_num) i (by norm_num)]
  by_cases h : i ∈ r <;> simp [h]
theorem word_lv (G : AdjTable) : word G = lv fun i => wd (hood G i) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Bool.eq_iff_iff]
  unfold word lv
  rw [mb_bit, testBit_pl inj_V (fun i => (wd_lt _).trans (by norm_num))]
  constructor
  · rintro ⟨p, hp, h⟩
    have := p.2.isLt
    refine ⟨p.1, by unfold eV; omega, ?_⟩
    rw [show t % 32 = p.2.val by omega, wd_bit]; simpa using hp
  · rintro ⟨i, h1, h2⟩
    unfold eV at h1
    have lt : t % 32 < 24 := by
      by_contra k; rw [Nat.testBit_lt_two_pow ((wd_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp k)))] at h2; exact Bool.noConfusion h2
    refine ⟨(i, ⟨t % 32, lt⟩), ?_, by simp only []; omega⟩
    have := (wd_bit (hood G i) ⟨t % 32, lt⟩).mp h2
    simpa using this
theorem aux31 {a d c a' d' c' : ℕ} (hd : d < 24) (hc : c < 24) (hd' : d' < 24) (hc' : c' < 24)
    (h : 768 * a + d + 31 * c = 768 * a' + d' + 31 * c') : a = a' ∧ d = d' ∧ c = c' := by
  have h1 : a = a' := by
    rcases lt_trichotomy a a' with k|k|k
    · omega
    · exact k
    · omega
  subst h1
  have h2 : c = c' := by
    rcases lt_trichotomy c c' with k|k|k
    · omega
    · exact k
    · omega
  subst h2
  exact ⟨rfl, by omega, rfl⟩
theorem edg_word (G : AdjTable) : T24.edg (word G) = ms (dart G) := by
  have inj1 : Function.Injective fun p : VV => 768 * p.1.val + p.2.val := fun a b h => by
    have := a.2.isLt; have := b.2.isLt; simp only [] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have inj2 : Function.Injective fun q : VV × Vertex => 768 * q.1.1.val + q.1.2.val + 31 * q.2.val := fun a b h => by
    obtain ⟨⟨a, d⟩, c⟩ := a; obtain ⟨⟨a', d'⟩, c'⟩ := b
    obtain ⟨h1, h2, h3⟩ := aux31 d.isLt c.isLt d'.isLt c'.isLt h
    exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (Fin.ext h3)
  change (((word G * T24.K736) &&& T24.RA) * T24.K31) &&& T24.LL = _
  have a : (word G * T24.K736) &&& T24.RA = bw (fun p : VV => 768 * p.1.val + p.2.val) (dart G) := by
    rw [RA_eq, and_bw inj1]; refine congrArg (bw _) ?_
    ext p
    rw [mem_filter, word_lv, mul_K736 _ (fun i => wd_lt _) p.1 (p.2.isLt.trans (by norm_num)), wd_bit]; simp
  rw [a, K31_eq, LL_eq, bw_mul, and_bw inj_32L]
  refine congrArg (bw _) ?_
  ext p
  rw [mem_filter, testBit_bw inj2]
  constructor
  · rintro ⟨_, q, hq, h⟩
    have hp : q.1 = p := by
      unfold eL at h
      obtain ⟨h1, h2, _⟩ := aux31 q.1.2.isLt q.2.isLt p.2.isLt p.2.isLt (show 768 * q.1.1.val + q.1.2.val + 31 * q.2.val = 768 * p.1.val + p.2.val + 31 * p.2.val by omega)
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    rw [← hp]; exact (mem_product.mp hq).1
  · intro h
    exact ⟨mem_univ _, (p, p.2), mem_product.mpr ⟨h, mem_univ _⟩, by unfold eL; simp only []; ring⟩
theorem LN_ms : T24.LN = ms (univ.filter fun p => p.1 ≠ p.2) := LN_eq
end P24.Walk
