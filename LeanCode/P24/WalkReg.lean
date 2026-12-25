import P24.WalkPerm
import P24.WalkScore
import T24.Tables
/-! # Registered graphs -/
namespace P24.Walk
open Finset Hull24

theorem mul_K767 (R : Finset VV) : (mb R * T24.K767) &&& T24.LL = ms (R.image Prod.swap) := by
  have inj2 : Function.Injective fun q : VV × Vertex => eM q.1 + 767 * q.2.val := fun a b h => by
    obtain ⟨⟨a, d⟩, c⟩ := a; obtain ⟨⟨a', d'⟩, c'⟩ := b
    have h : 32 * a.val + d.val + 767 * c.val = 32 * a'.val + d'.val + 767 * c'.val := h
    have := a.isLt; have := a'.isLt; have := d.isLt; have := d'.isLt; have := c.isLt; have := c'.isLt
    have h3 : c.val = c'.val := by
      rcases lt_trichotomy c.val c'.val with k|k|k
      · omega
      · exact k
      · omega
    have h1 : a.val = a'.val := by omega
    exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext (by simp only []; omega))) (Fin.ext h3)
  rw [K767_eq, LL_eq, mb, bw_mul, and_bw inj_32L]
  refine congrArg (bw _) ?_
  ext p
  rw [mem_filter, testBit_bw inj2, mem_image]
  constructor
  · rintro ⟨_, q, hq, h⟩
    have h : 32 * q.1.1.val + q.1.2.val + 767 * q.2.val = 32 * (24 * p.1.val + p.2.val) := h
    have := q.1.1.isLt; have := q.1.2.isLt; have := q.2.isLt; have := p.1.isLt; have := p.2.isLt
    have h3 : q.2.val = p.1.val := by
      rcases lt_trichotomy q.2.val p.1.val with k|k|k
      · omega
      · exact k
      · omega
    exact ⟨q.1, (mem_product.mp hq).1, Prod.ext (Fin.ext (by change q.1.2.val = _; omega)) (Fin.ext (by change q.1.1.val = _; omega))⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_univ _, (q, q.2), mem_product.mpr ⟨hq, mem_univ _⟩, by change 32 * q.1.val + q.2.val + 767 * q.2.val = 32 * (24 * q.2.val + q.1.val); ring⟩
theorem ms_inj {P Q : Finset VV} : ms P = ms Q ↔ P = Q := bw_inj inj_32L
theorem mul_ne' {a b : ℕ} (h : Nat.mul a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := T24.mul_ne h
/-- the numbers of the tables are words of symmetric tables without loops -/
theorem graph_of {A : ℕ} (h : T24.isGraph A ≠ 0) : ∃ G : AdjTable, (∀ i j, G i j = G j i) ∧ (∀ i, G i i = false) ∧ A = word G := by
  obtain ⟨h1, h2⟩ := mul_ne' h
  have h1 : A &&& (T24.L32 * 16777215) = A := T24.eqn_spec h1
  have h2 : T24.edg A = ((A * T24.K767) &&& T24.LL) &&& T24.LN := T24.eqn_spec h2
  let G : AdjTable := fun i j => A.testBit (32 * i.val + j.val)
  have e : A = word G := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Bool.eq_iff_iff]
    have c : T24.L32 * 16777215 = lv fun _ => 16777215 := lv_const _
    unfold word; rw [mb_bit]
    constructor
    · intro ht
      have k : (A &&& (T24.L32 * 16777215)).testBit t = true := by rw [h1]; exact ht
      rw [and_bit, c] at k
      obtain ⟨i, hi, hb⟩ := (testBit_pl inj_V (f := fun _ => 16777215) (fun _ => by norm_num) t).mp k.2
      unfold eV at hi
      have lt : t % 32 < 24 := by
        by_contra n
        rw [show 16777215 = 2^24 - 1 from rfl, Nat.testBit_two_pow_sub_one] at hb; exact n (by simpa using hb)
      refine ⟨(i, ⟨t % 32, lt⟩), ?_, by simp only []; omega⟩
      rw [mem_dart]; change A.testBit (32 * i.val + t % 32) = true
      rwa [show 32 * i.val + t % 32 = t by omega]
    · rintro ⟨p, hp, rfl⟩; exact mem_dart.mp hp
  have k : dart G = (dart G).image Prod.swap ∩ univ.filter fun p => p.1 ≠ p.2 := by
    rw [← ms_inj, ← ms_and, ← edg_word, ← LN_ms, ← mul_K767]
    change T24.edg (word G) = ((word G * T24.K767) &&& T24.LL) &&& T24.LN
    rw [← e]; exact h2
  have a {i j : Vertex} (h : G i j = true) : G j i = true ∧ i ≠ j := by
    have : (i, j) ∈ dart G := by simpa using h
    rw [k, mem_inter, mem_image, mem_filter] at this
    obtain ⟨⟨q, hq, e⟩, _, h2⟩ := this
    refine ⟨?_, h2⟩
    have : q = (j, i) := by rw [← Prod.swap_swap q, e]; rfl
    rw [this] at hq; simpa using hq
  refine ⟨G, fun i j => ?_, fun i => ?_, e⟩
  · rw [Bool.eq_iff_iff]; exact ⟨fun h => (a h).1, fun h => (a h).1⟩
  · by_contra h; exact (a (by simpa using h)).2 rfl
theorem tabOf_word (G : AdjTable) : tabOf (word G) = G := by
  funext i j
  change ((word G >>> (8 * (4 * i.val))) &&& ((1 <<< (8 * 4)) - 1)).testBit j.val = _
  rw [show (1 <<< (8 * 4)) - 1 = 2^32 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, show 8 * (4 * i.val) + j.val = 32 * i.val + j.val by ring, word_bit]
  simp [j.isLt.trans (show 24 < 32 by norm_num)]
theorem key_graph (i : ℕ) : ∃ G : AdjTable, (∀ i j, G i j = G j i) ∧ (∀ i, G i i = false) ∧ T24.keyAt i = word G ∧ tabOf (T24.keyAt i) = G := by
  obtain ⟨G, h1, h2, h3⟩ := graph_of (T24.keys_table i).2
  exact ⟨G, h1, h2, h3, by rw [h3, tabOf_word]⟩

/-- the traversal below `G`, a graph of order `n`, succeeds -/
def Vis (n : ℕ) (G : AdjTable) : Prop := ∃ H, T24.walk T24.rootAt T24.keyAt (24 - n) n (word G) (dw G) (nb G) H ≠ 0
def Roots : Prop := ∀ i, i < 6689 → ∃ h, T24.rootGood (T24.rootAt i) h = 1
/-- a graph that occurs in the traversal up to the names of the vertices `0, ..., n-1` -/
def Seen (n : ℕ) (T : AdjTable) : Prop := ∃ R, (∃ σ : Equiv.Perm Vertex, (∀ i, n ≤ i.val → σ i = i) ∧ R = rel σ T) ∧ Vis n R
theorem fix_lt {σ : Equiv.Perm Vertex} {n : ℕ} (h : ∀ i, n ≤ i.val → σ i = i) (i : Vertex) : (σ i).val < n ↔ i.val < n := by
  constructor
  · intro k; by_contra c; rw [h i (not_lt.mp c)] at k; exact c k
  · intro k; by_contra c
    have := h _ (not_lt.mp c)
    rw [σ.injective this] at c; exact c k
theorem bel_word {G : AdjTable} (h : word G = 0) (i : Vertex) : hood G i = ∅ := by
  rw [← wd_zero, ← row_word, h]; unfold T24.row
  change (0 >>> _) &&& _ = 0
  rw [Nat.zero_shiftRight, Nat.zero_and]
theorem reg_sound (roots : Roots) {T : AdjTable} {n H : ℕ} (n0 : 0 < n) (hn : n ≤ 24) (sym : ∀ i j, T i j = T j i) (b : Bel T n)
    (ne : ∀ i : Vertex, i.val < n → hood T i ≠ ∅) (dg : ∀ i, dgr T i ≤ 7) (h : T24.reg T24.rootAt (word T) n H ≠ 0) : Seen n T := by
  -- the root and an isomorphism
  have ex : ∃ j R, (∀ i j, R i j = R j i) ∧ T24.rootAt j = word R ∧ ∃ σ : Equiv.Perm Vertex, (∀ i, n ≤ i.val → σ i = i) ∧ R = rel σ T := by
    unfold T24.reg at h
    set j := Nat.land (Nat.shiftRight H 1) 8191
    obtain ⟨R, s1, s2, s3⟩ := graph_of (T24.roots_table j).2
    refine ⟨j, R, s1, s3, ?_⟩
    rw [ifz_ite] at h
    split_ifs at h with h0
    · have := xor_zero_iff.mp (ifz_ne h).1
      refine ⟨Equiv.refl _, fun i _ => rfl, ?_⟩
      have e : word R = word T := by rw [← s3, this]
      rw [← tabOf_word R, e, tabOf_word]; rfl
    · have k := (ifz_ne' h).1
      rw [s3] at k
      obtain ⟨_, σ, h1, h2⟩ := iso_sound hn s1 sym b k
      exact ⟨σ, h1, funext fun i => funext fun j => h2 i j⟩
  obtain ⟨j, R, s1, s3, σ, h1, h2⟩ := ex
  have hood_ne (i : Vertex) (hi : i.val < n) : hood R i ≠ ∅ := by
    rw [h2, hood_rel, Ne, map_eq_empty]; exact ne _ ((fix_lt h1 i).mpr hi)
  have bR : Bel R n := fun i hi => by
    rw [h2, hood_rel, map_eq_empty]; exact b _ (not_lt.mp fun k => absurd ((fix_lt h1 i).mp k) (not_lt.mpr hi))
  have hj : j < 6689 := by
    by_contra k
    have : T24.rootAt j = 0 := (T24.roots_table j).1.mpr (not_lt.mp k)
    exact hood_ne ⟨0, by norm_num⟩ n0 (bel_word (by rw [← s3, this]) _)
  obtain ⟨hs, k⟩ := roots j hj
  refine ⟨R, ⟨σ, h1, h2⟩, T24.join hs, ?_⟩
  have dR (i : Vertex) : dgr R i ≤ 7 := by rw [h2, dgr_rel]; exact dg _
  unfold T24.rootGood T24.rootOK T24.rootOK1 at k
  rw [s3, ordOf_word hn bR hood_ne, degs_word, nbrs_word R dR] at k
  change T24.walk T24.rootAt T24.keyAt (24 - n) n (word R) (dw R) (nb R) (T24.join hs) = 1 at k
  rw [k]; exact one_ne_zero
end P24.Walk
