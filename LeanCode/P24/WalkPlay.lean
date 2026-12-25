import P24.WalkFin
/-! # Insertions and splits in the traversal -/
namespace P24.Walk
open Finset Hull24

/-! ### Insertion -/
theorem sw1 {k a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} {P : Prop} (h : T24.sw k a0 a1 a2 a3 a4 a5 a6 a7 ≠ 0)
    (h0 : a0 ≠ 0 → P) (h1 : a1 ≠ 0 → P) (h2 : a2 ≠ 0 → P) (h3 : a3 ≠ 0 → P) (h4 : a4 ≠ 0 → P) (h5 : a5 ≠ 0 → P) (h6 : a6 ≠ 0 → P) (h7 : a7 ≠ 0 → P) : P := by
  rcases sw_cases h with h | h | h | h | h | h | h | h
  exacts [h0 h, h1 h, h2 h, h3 h, h4 h, h5 h, h6 h, h7 h]
theorem edge_num (a b : Vertex) : (32 * a.val + b.val) >>> 5 = a.val ∧ (32 * a.val + b.val) &&& 31 = b.val := by
  have := b.isLt
  rw [Nat.shiftRight_eq_div_pow, show 31 = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem rkD_comm (T : AdjTable) (a b : Vertex) : rkD T a b = rkD T b a := by unfold rkD; rw [add_comm (dgr T a), add_comm (r1 T a), add_comm (r2 T a)]
/-- a loop over the bits of a set of pairs -/
theorem run_mb {f : ℕ → ℕ → ℕ} {E : Finset VV} {H : ℕ} (h : T24.run f (mb E) H ≠ 0) : H ≠ 0 ∧ ∀ a b, (a, b) ∈ E → ∃ H', f (32 * a.val + b.val) H' ≠ 0 := by
  obtain ⟨h1, h2⟩ := run_sound (mb_lt E) h
  exact ⟨h1, fun a b k => h2 _ ((mb_bit_at E (a, b)).mpr k)⟩
theorem run_wd {f : ℕ → ℕ → ℕ} {E : Finset Vertex} {H : ℕ} (h : T24.run f (wd E) H ≠ 0) : H ≠ 0 ∧ ∀ a ∈ E, ∃ H', f a.val H' ≠ 0 := by
  obtain ⟨h1, h2⟩ := run_sound ((wd_lt E).trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num))) h
  exact ⟨h1, fun a k => h2 _ ((wd_bit E a).mpr k)⟩
section
variable {R : AdjTable} {n a b c d : Vertex}
theorem set4 (a b c d : Vertex) : ({a, b} ∪ {c, d} : Finset Vertex) = {a, b, c, d} := by ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
theorem fins_sound {rt : ℕ → ℕ} {visit : ℕ → ℕ → ℕ → ℕ → ℕ} (loop : ∀ i, R i i = false) (h : Off R n) (ab : R a b = true) (cd : c ≠ d)
    (com : hood R a ∩ hood R b = {c, d}) (hG : ∀ i, dgr R i ≤ 7) (hH : ∀ i, dgr (insT R n a b ({a, b} ∪ {c, d})) i ≤ 7) {H : ℕ}
    (k : T24.fins rt visit n.val (word R) (dw R) (nb R) (32 * a.val + b.val) H ≠ 0) :
    let T := insT R n a b ({a, b} ∪ {c, d})
    (∃ H', visit (word T) (dw T) (nb T) H' ≠ 0) ∨ (∃ v, dgr T v = 4 ∧ rkV T n < rkV T v) ∨
      (hood T c ∩ hood T d = {a, b, n} ∧ rkD T a b < rkD T c d) ∨ ∃ H', T24.reg rt (word T) (n.val + 1) H' ≠ 0 := by
  intro T
  have ne : a ≠ b := fun e => by rw [e, loop] at ab; exact Bool.noConfusion ab
  have an := (h.ne ab).1
  have bn := (h.ne ab).2
  obtain ⟨x, y, xy, xe, xo, i1, i2, _⟩ := pair_low cd
  have com' : hood R a ∩ hood R b = {x, y} := by rw [xe]; exact com
  have T' : insT R n a b ({a, b} ∪ {x, y}) = T := by rw [xe]
  obtain ⟨s1, s2, s3⟩ := ins_state h ab xy com' hG (by rw [T']; exact hH)
  rw [T'] at s1 s2 s3
  unfold T24.fins at k
  rw [show Nat.shiftRight (32 * a.val + b.val) 5 = a.val from (edge_num a b).1, show Nat.land (32 * a.val + b.val) 31 = b.val from (edge_num a b).2] at k
  rw [show Nat.land (T24.row (word R) a.val) (T24.row (word R) b.val) = wd {c, d} by
    change T24.row (word R) a.val &&& T24.row (word R) b.val = _; rw [row_word, row_word, wd_and, com]] at k
  have k : T24.fin2 rt visit n.val (word R) (dw R) (nb R) H a.val b.val (T24.ix (T24.low (wd {c, d}))) (T24.ix (wd {c, d} - 1 <<< (T24.ix (T24.low (wd {c, d})))))
    (T24.insA (word R) n.val a.val b.val ((1 <<< a.val + 1 <<< b.val) + wd {c, d})) (T24.insD (dw R) n.val (wd {c, d})) ≠ 0 := k
  have dis : Disjoint ({a, b} : Finset Vertex) {c, d} := by
    rw [← com, disjoint_left]; intro z hz hz'
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_inter, hood_mem] at hz'
    rcases hz with rfl | rfl
    · rw [loop] at hz'; exact Bool.noConfusion hz'.1
    · rw [loop] at hz'; exact Bool.noConfusion hz'.2
  rw [i1, i2, two_shl ne, wd_add dis, ← xe, s1, s2] at k
  have k : T24.fin3 rt visit n.val a.val b.val x.val y.val (word T) (dw T) (T24.upd4 (nb R) (word R) (dw R) n.val a.val b.val x.val y.val (word T) (dw T)) (Nat.land H 7) (Nat.shiftRight H 3) ≠ 0 := k
  rw [s3] at k
  refine sw1 k (fun k => .inl ⟨_, k⟩) (fun k => .inr (.inl ?_)) (fun k => .inr (.inl ?_)) (fun k => .inr (.inl ?_)) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => .inr (.inr (.inr ⟨_, k⟩)))
  · exact rjv_sound hH (.inl rfl) k
  · exact rjv_sound hH (.inr (.inl rfl)) k
  · exact rjv_sound hH (.inr (.inr rfl)) k
  all_goals
    obtain ⟨h1, h2⟩ := rjd_sound hH ne an bn k
    refine .inr (.inr (.inl ?_))
    rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · rw [inter_comm, rkD_comm T y x]; exact ⟨h1, h2⟩

/-! ### Number of bits -/
theorem pc2_wd {s : Finset Vertex} (h : s.card ≤ 2) : T24.pc2 (wd s) = s.card := by
  change T24.ifz (wd s) 0 (T24.ifz (wd s &&& (wd s - 1)) 1 2) = _
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with h0 | h1 | h2
  · rw [h0, card_eq_zero.mp h0]; rfl
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    rw [wd_single, ifz_pos (by positivity), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self, ifz_zero, card_singleton]
  · obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp h2
    wlog lt : i < j generalizing i j
    · rw [pair_comm]; exact this j i ij.symm (by rwa [pair_comm]) (by rwa [pair_comm]) (lt_of_le_of_ne (not_lt.mp lt) ij.symm)
    have e : wd {i, j} = 2^i.val + 2^j.val := by rw [← two_shl ij, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
    have p : 2^i.val < 2^j.val := Nat.pow_lt_pow_right (by norm_num) lt
    have p0 : 0 < 2^i.val := by positivity
    have b1 : (wd {i, j}).testBit j.val = true := (wd_bit _ _).mpr (by simp)
    have b2 : (wd {i, j} - 1).testBit j.val = true := by
      rw [e, show 2^i.val + 2^j.val - 1 = 2^j.val + (2^i.val - 1) by omega, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
    have : wd {i, j} &&& (wd {i, j} - 1) ≠ 0 := by
      intro z
      have := and_bit.mpr ⟨b1, b2⟩
      rw [z, Nat.zero_testBit] at this; exact Bool.noConfusion this
    rw [ifz_pos (by rw [e]; omega), ifz_pos this, h2]

/-! ### Split -/
/-- the link of a vertex of degree 6, seen from the neighbour `a`: the cycle `a j k c m l` -/
structure Link6 (R : AdjTable) (u a j k c m l : Vertex) : Prop where
  hood_eq : hood R u = {a, j, k, c, m, l}
  card : dgr R u = 6
  ca : hood R u ∩ hood R a = {j, l}
  cj : hood R u ∩ hood R j = {a, k}
  cl : hood R u ∩ hood R l = {a, m}
theorem other_of_pair {s : Finset Vertex} (h : s.card = 2) {x : Vertex} (hx : x ∈ s) : ∃ y, x ≠ y ∧ s = {x, y} := by
  obtain ⟨y, hy⟩ := card_eq_one.mp (show (s.erase x).card = 1 by rw [card_erase_of_mem hx, h])
  refine ⟨y, fun e => ?_, ?_⟩
  · have : y ∈ s.erase x := by rw [hy]; simp
    exact (mem_erase.mp this).1 e.symm
  · rw [← insert_erase hx, hy]
theorem link_six (m : Mesh R) {u : Vertex} (d6 : dgr R u = 6) (ua : R u a = true) {j : Vertex} (hj : j ∈ hood R u ∩ hood R a) :
    ∃ k c m l, Link6 R u a j k c m l ∧ [a, j, k, c, m, l].Nodup := by
  have au : a ∈ hood R u := by simpa using ua
  have ca2 := m.adj _ _ ua
  obtain ⟨l, jl, ca⟩ := other_of_pair ca2 hj
  have hl : l ∈ hood R u ∩ hood R a := by rw [ca]; simp
  have hj' := mem_inter.mp hj
  have hl' := mem_inter.mp hl
  have aj : a ∈ hood R u ∩ hood R j := by rw [mem_inter]; exact ⟨au, by simpa using (m.sym j a).trans (by simpa using hj'.2)⟩
  have al : a ∈ hood R u ∩ hood R l := by rw [mem_inter]; exact ⟨au, by simpa using (m.sym l a).trans (by simpa using hl'.2)⟩
  obtain ⟨k, ak, cj⟩ := other_of_pair (m.adj u j (by simpa using hj'.1)) aj
  obtain ⟨q, aq, cl⟩ := other_of_pair (m.adj u l (by simpa using hl'.1)) al
  have hk : k ∈ hood R u ∩ hood R j := by rw [cj]; simp
  have hq : q ∈ hood R u ∩ hood R l := by rw [cl]; simp
  have hk' := mem_inter.mp hk
  have hq' := mem_inter.mp hq
  have free := m.hood_free u
  have ja : a ≠ j := fun e => by have := hj'.2; rw [← e] at this; simp [m.loop] at this
  have la : a ≠ l := fun e => by have := hl'.2; rw [← e] at this; simp [m.loop] at this
  have kj : j ≠ k := fun e => by have := hk'.2; rw [← e] at this; simp [m.loop] at this
  have ql : l ≠ q := fun e => by have := hq'.2; rw [← e] at this; simp [m.loop] at this
  -- no triangle in the link
  have tri {x y z : Vertex} (hx : x ∈ hood R u) (hy : y ∈ hood R u) (hz : z ∈ hood R u) (h1 : R x y = true) (h2 : R y z = true) (h3 : R x z = true) : False := by
    have := free x hx y hy z hz h1 h2; rw [m.sym, h3] at this; exact Bool.noConfusion this
  have Raj : R a j = true := by simpa using hj'.2
  have Ral : R a l = true := by simpa using hl'.2
  have Rjk : R j k = true := by simpa using hk'.2
  have Rlq : R l q = true := by simpa using hq'.2
  have kl : k ≠ l := fun e => by rw [e] at Rjk; exact tri au hj'.1 hl'.1 Raj Rjk Ral
  have qj : q ≠ j := fun e => by rw [e] at Rlq; exact tri au hl'.1 hj'.1 Ral Rlq Raj
  -- `k = q` would close a 4-cycle in the link
  have kq : k ≠ q := by
    intro e
    let S : Finset Vertex := {a, j, k, l}
    have cS : S.card = 4 := by
      rw [card_insert_of_notMem (by simp [ja, ak, la]), card_insert_of_notMem (by simp [kj, jl]), card_pair kl]
    have sub : S ⊆ hood R u := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl; exacts [au, hj'.1, hk'.1, hl'.1]
    obtain ⟨x, hx, hxS⟩ : ∃ x ∈ hood R u, x ∉ S := by
      by_contra no
      have : hood R u ⊆ S := fun x hx => by by_contra k; exact no ⟨x, hx, k⟩
      have := card_le_card this; unfold dgr at d6; omega
    have ck : hood R u ∩ hood R k = {j, l} := by
      obtain ⟨z, hz, e2⟩ := other_of_pair (m.adj u k (by simpa using hk'.1)) (x := j) (by rw [mem_inter]; exact ⟨hj'.1, by simpa using (m.sym k j).trans Rjk⟩)
      have : l ∈ hood R u ∩ hood R k := by rw [mem_inter]; exact ⟨hl'.1, by rw [e]; simpa using (m.sym q l).trans Rlq⟩
      rw [e2] at this ⊢
      rcases (by simpa using this : l = j ∨ l = z) with h | h
      · exact absurd h.symm jl
      · rw [h]
    have closed : ClosedOn R (hood R u) (· ∈ S) := by
      intro x y hx hy xy hxS
      simp only [S, mem_insert, mem_singleton] at hxS
      have mm {z : Vertex} (e : x = z) : y ∈ hood R u ∩ hood R z := by rw [mem_inter]; exact ⟨hy, by rw [← e]; simpa using xy⟩
      rcases hxS with h | h | h | h
      · have := mm h; rw [ca] at this; simp only [S, mem_insert, mem_singleton] at this ⊢; rcases this with h | h <;> simp only [h, true_or, or_true]
      · have := mm h; rw [cj] at this; simp only [S, mem_insert, mem_singleton] at this ⊢; rcases this with h | h <;> simp only [h, true_or, or_true]
      · have := mm h; rw [ck] at this; simp only [S, mem_insert, mem_singleton] at this ⊢; rcases this with h | h <;> simp only [h, true_or, or_true]
      · have := mm h; rw [cl, ← e] at this; simp only [S, mem_insert, mem_singleton] at this ⊢; rcases this with h | h <;> simp only [h, true_or, or_true]
    exact hxS (m.link u (· ∈ S) closed a au (by simp [S]) x hx)
  have c5 : ({a, j, k, q, l} : Finset Vertex).card = 5 := by
    rw [card_insert_of_notMem (by simp [ja, ak, la, aq]), card_insert_of_notMem (by simp [kj, jl, qj.symm]), card_insert_of_notMem (by simp [kq, kl]), card_pair ql.symm]
  have s5 : ({a, j, k, q, l} : Finset Vertex) ⊆ hood R u := by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl; exacts [au, hj'.1, hk'.1, hq'.1, hl'.1]
  obtain ⟨c, hc⟩ := card_eq_one.mp (show (hood R u \ {a, j, k, q, l}).card = 1 by rw [card_sdiff_of_subset s5, c5]; unfold dgr at d6; omega)
  have hc' := mem_sdiff.mp (hc ▸ mem_singleton_self c : c ∈ hood R u \ {a, j, k, q, l})
  have cn : c ≠ a ∧ c ≠ j ∧ c ≠ k ∧ c ≠ q ∧ c ≠ l := by simpa using hc'.2
  have he : hood R u = {a, j, k, c, q, l} := by
    rw [← sdiff_union_of_subset s5, hc]; ext x; simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
    · rintro (h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
  refine ⟨k, c, q, l, ⟨he, d6, ca, cj, cl⟩, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ja, ak, cn.1.symm, aq, la⟩, ⟨kj, cn.2.1.symm, qj.symm, jl⟩, ⟨cn.2.2.1.symm, kq, kl⟩, ⟨cn.2.2.2.1, cn.2.2.2.2⟩, ql.symm⟩
theorem eq5 (a j k q l : Vertex) : ({j, l} ∪ ({a, k} ∪ {a, q}) : Finset Vertex) = {a, j, k, q, l} := by
  ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
theorem opp_mov (m : Mesh R) {u : Vertex} (d6 : dgr R u = 6) (ua : R u a = true) :
    ∃ j k c m l, Link6 R u a j k c m l ∧ [a, j, k, c, m, l].Nodup ∧ T24.opp (word R) u.val a.val = c.val ∧ T24.mov (word R) u.val a.val = wd {j, k} := by
  have ca2 := m.adj _ _ ua
  obtain ⟨j, hj, i1, i2⟩ := ix_low (r := hood R u ∩ hood R a) (card_pos.mp (by omega))
  obtain ⟨k, c, q, l, L, nd⟩ := link_six m d6 ua hj
  refine ⟨j, k, c, q, l, L, nd, ?_, ?_⟩
  all_goals
    obtain ⟨he, _, ca, cj, cl⟩ := L
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
    obtain ⟨⟨ja, ak, ac, aq, al⟩, ⟨kj, jc, jq, jl⟩, ⟨kc, kq, kl⟩, ⟨cq, cl'⟩, ql⟩ := nd
  · have s5 : ({a, j, k, q, l} : Finset Vertex) ⊆ hood R u := by
      rw [he]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with h | h | h | h | h <;> simp only [h, true_or, or_true]
    have hc : hood R u \ {a, j, k, q, l} = {c} := by
      rw [he]; ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1 | h1 | h1 | h1 | h1, h2⟩
        · exact absurd (.inl h1) h2
        · exact absurd (.inr (.inl h1)) h2
        · exact absurd (.inr (.inr (.inl h1))) h2
        · exact h1
        · exact absurd (.inr (.inr (.inr (.inl h1)))) h2
        · exact absurd (.inr (.inr (.inr (.inr h1)))) h2
      · rintro rfl; exact ⟨.inr (.inr (.inr (.inl rfl))), by simp only [not_or]; exact ⟨Ne.symm ac, Ne.symm jc, Ne.symm kc, cq, cl'⟩⟩
    unfold T24.opp T24.opp1
    rw [row_word, row_word, show Nat.land (wd (hood R u)) (wd (hood R a)) = wd (hood R u ∩ hood R a) from wd_and _ _, i1]
    change T24.ix (wd (hood R u) - (wd (hood R u ∩ hood R a) ||| (wd (hood R u) &&& (T24.row (word R) j.val ||| T24.row (word R) (T24.ix (wd (hood R u ∩ hood R a) - 1 <<< j.val)))))) = c.val
    rw [ca, ix_other jl, row_word, row_word, wd_or, wd_and, wd_or, inter_union_distrib_left, cj, cl,
      eq5, wd_sub s5, hc, ix_single]
  · unfold T24.mov
    rw [row_word, row_word, show Nat.land (wd (hood R u)) (wd (hood R a)) = wd (hood R u ∩ hood R a) from wd_and _ _, i1]
    change 1 <<< j.val + ((wd (hood R u) &&& T24.row (word R) j.val) - 1 <<< a.val) = _
    rw [row_word, wd_and, cj, one_shl, one_shl, wd_sub (by simp), pair_sdiff ak, wd_add (by simpa using kj)]; rfl

end
/-- what the program finds out about a split -/
theorem fsp2_sound {rt : ℕ → ℕ} {visit : ℕ → ℕ → ℕ → ℕ → ℕ} {R : AdjTable} {n u a c p q : Vertex} (loop : ∀ i, R i i = false) (h : Off R n)
    (ac : a ≠ c) (pq : p ≠ q) (ua : R u a = true) (uc : R u c = true) (up : R u p = true) (uq : R u q = true)
    (ap : a ≠ p) (aq : a ≠ q) (cp : c ≠ p) (cq : c ≠ q) (hG : ∀ i, dgr R i ≤ 7) (hH : ∀ i, dgr (splT R n u (insert u ({a, c} ∪ {p, q})) {p, q}) i ≤ 7)
    (mT : Mesh (splT R n u (insert u ({a, c} ∪ {p, q})) {p, q})) {H : ℕ}
    (k : T24.fsp2 rt visit n.val (word R) (dw R) (nb R) u.val a.val c.val (wd {p, q}) (T24.splitA (word R) n.val u.val (wd {a, c}) (wd {p, q}))
      (T24.splD (dw R) n.val u.val (wd {a, c})) H ≠ 0) :
    let T := splT R n u (insert u ({a, c} ∪ {p, q})) {p, q}
    (∃ H', visit (word T) (dw T) (nb T) H' ≠ 0) ∨ (∃ y z, dgr T y = 5 ∧ dgr T z = 5 ∧ Mesh.Good T y z ∧ rkC T u n < rkC T y z) ∨
      ∃ H', T24.reg rt (word T) (n.val + 1) H' ≠ 0 := by
  intro T
  have un := (h.ne ua).1
  obtain ⟨x, y, xy, xe, xo, i1, i2, _⟩ := pair_low pq
  have T' : splT R n u (insert u ({a, c} ∪ {x, y})) {x, y} = T := by rw [xe]
  have facts : R u x = true ∧ R u y = true ∧ a ≠ x ∧ a ≠ y ∧ c ≠ x ∧ c ≠ y := by
    rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨up, uq, ap, aq, cp, cq⟩
    · exact ⟨uq, up, aq, ap, cq, cp⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts
  obtain ⟨s1, s2, s3⟩ := spl_state h un ac xy ua uc f1 f2 f3 f4 f5 f6 hG (by rw [T']; exact hH)
  rw [T'] at s1 s2 s3; rw [xe] at s1
  have dis : Disjoint ({a, c} : Finset Vertex) {p, q} := by
    rw [disjoint_left]; intro z hz hz'; simp only [mem_insert, mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    · exact ap h
    · exact aq h
    · exact cp h
    · exact cq h
  have ux {z : Vertex} (hz : R u z = true) : u ≠ z := fun e => by rw [← e, loop] at hz; exact Bool.noConfusion hz
  have word_eq : ((1 <<< u.val) + wd {a, c}) + wd {p, q} = wd (insert u ({a, c} ∪ {p, q})) := by
    rw [one_shl, wd_add (by simp [ux ua, ux uc]), wd_add (by
      rw [disjoint_union_left]; exact ⟨by simp [ux up, ux uq], dis⟩), union_assoc]; rfl
  have k : T24.fsp3 rt visit n.val u.val (T24.splA (word R) n.val u.val (((1 <<< u.val) + wd {a, c}) + wd {p, q}) (wd {p, q})) (T24.splD (dw R) n.val u.val (wd {a, c}))
      (T24.upd5 (nb R) (word R) (dw R) n.val u.val a.val c.val (T24.ix (T24.low (wd {p, q}))) (T24.ix (wd {p, q} - 1 <<< (T24.ix (T24.low (wd {p, q}))))) (T24.splA (word R) n.val u.val (((1 <<< u.val) + wd {a, c}) + wd {p, q}) (wd {p, q}))
        (T24.splD (dw R) n.val u.val (wd {a, c}))) (Nat.land H 7) (Nat.shiftRight H 3) ≠ 0 := k
  rw [i1, i2, word_eq, s1, s2, s3] at k
  refine sw1 k (fun k => .inl ⟨_, k⟩) (fun k => .inr (.inl ?_)) (fun k => .inr (.inl ?_)) (absurd rfl) (absurd rfl) (absurd rfl) (absurd rfl) (fun k => .inr (.inr ⟨_, k⟩))
  all_goals
    obtain ⟨y, z, h1, h2, h3, h4⟩ := rje_sound hH mT k
    exact ⟨y, z, h1, h2, h3, h4⟩
/-- the splits that are made: all vertices of degree 4 disappear, and at most one vertex of degree 7 is left -/
theorem fspl_sound {rt : ℕ → ℕ} {visit : ℕ → ℕ → ℕ → ℕ → ℕ} {R : AdjTable} {n u a c : Vertex} {j k : Vertex}
    (u6 : dgr R u = 6) (ua : R u a = true) (ac : a ≠ c) (o1 : T24.opp (word R) u.val a.val = c.val) (o2 : T24.mov (word R) u.val a.val = wd {j, k})
    (a7 : dgr R a ≠ 7) (c7 : dgr R c ≠ 7) (sev : (dset R 7).card + (({a, c} : Finset Vertex) ∩ dset R 6).card ≤ 1)
    (four : dset R 4 ⊆ {a, c}) (ord : dset R 4 = ∅ → c.val < a.val) (ord' : dset R 4 ≠ ∅ → T24.low (wd (dset R 4)) = wd {a}) {H : ℕ}
    (h : T24.fspl rt visit n.val (word R) (dw R) (nb R) (wd (dset R 4)) (wd (dset R 6)) (wd (dset R 7)) (dset R 7).card H ≠ 0) :
    H ≠ 0 ∧ ∃ H', T24.fsp2 rt visit n.val (word R) (dw R) (nb R) u.val a.val c.val (wd {j, k}) (T24.splitA (word R) n.val u.val (wd {a, c}) (wd {j, k}))
      (T24.splD (dw R) n.val u.val (wd {a, c})) H' ≠ 0 := by
  obtain ⟨h0, h1⟩ := run_wd h
  refine ⟨h0, ?_⟩
  obtain ⟨H1, h2⟩ := h1 u (mem_dset.mpr u6)
  have inner : ∃ E, a ∈ E ∧ Nat.land (T24.row (word R) u.val) (T24.ifz (wd (dset R 4)) 16777215 (T24.low (wd (dset R 4)))) = wd E := by
    by_cases e : dset R 4 = ∅
    · refine ⟨hood R u, by simpa using ua, ?_⟩
      rw [e, show wd ∅ = 0 from rfl, ifz_zero]
      change T24.row (word R) u.val &&& 16777215 = _
      rw [row_word, ← wd_univ, wd_and, inter_univ]
    · refine ⟨hood R u ∩ {a}, by simpa using ua, ?_⟩
      rw [ifz_pos (fun z => e (wd_zero.mp z)), ord' e, row_word]; exact wd_and _ _
  obtain ⟨E, aE, eE⟩ := inner
  have h2 : T24.run (fun a H => T24.fsp0 rt visit n.val (word R) (dw R) (nb R) (wd (dset R 4)) (wd (dset R 6)) (wd (dset R 7)) (dset R 7).card u.val a (T24.opp (word R) u.val a) H)
    (Nat.land (T24.row (word R) u.val) (T24.ifz (wd (dset R 4)) 16777215 (T24.low (wd (dset R 4))))) H1 ≠ 0 := h2
  rw [eE] at h2
  obtain ⟨H2, h3⟩ := (run_wd h2).2 a aE
  refine ⟨H2, ?_⟩
  have h3 : T24.fsp1 rt visit n.val (word R) (dw R) (nb R) (wd (dset R 4)) (wd (dset R 6)) (wd (dset R 7)) (dset R 7).card u.val a.val (T24.opp (word R) u.val a.val)
    (1 <<< a.val + 1 <<< (T24.opp (word R) u.val a.val)) (T24.mov (word R) u.val a.val) H2 ≠ 0 := h3
  rw [o1, o2, two_shl ac] at h3
  have cond : (wd {a, c} &&& wd (dset R 7)) + ((((dset R 7).card + T24.pc2 (wd {a, c} &&& wd (dset R 6))) - 1) + (wd (dset R 4) - (wd (dset R 4) &&& wd {a, c}))) = 0 := by
    rw [wd_and, wd_and, wd_and, pc2_wd ((card_le_card inter_subset_left).trans card_le_two), inter_eq_left.mpr four, Nat.sub_self,
      show ({a, c} : Finset Vertex) ∩ dset R 7 = ∅ by
        ext x; simp only [mem_inter, mem_insert, mem_singleton, mem_dset, notMem_empty, iff_false]; rintro ⟨rfl | rfl, h⟩ <;> contradiction]
    rw [show wd ∅ = 0 from rfl]; omega
  have cond2 : T24.ifz (wd (dset R 4)) (c.val - a.val) 0 = 0 := by
    by_cases e : dset R 4 = ∅
    · rw [e, show wd ∅ = 0 from rfl, ifz_zero]; have := ord e; omega
    · rw [ifz_pos (fun z => e (wd_zero.mp z))]
  have h3 : T24.ifz ((wd {a, c} &&& wd (dset R 7)) + ((((dset R 7).card + T24.pc2 (wd {a, c} &&& wd (dset R 6))) - 1) + (wd (dset R 4) - (wd (dset R 4) &&& wd {a, c}))))
    (T24.ifz (T24.ifz (wd (dset R 4)) (c.val - a.val) 0) (T24.fsp2 rt visit n.val (word R) (dw R) (nb R) u.val a.val c.val (wd {j, k}) (T24.splitA (word R) n.val u.val (wd {a, c}) (wd {j, k}))
      (T24.splD (dw R) n.val u.val (wd {a, c})) H2) H2) H2 ≠ 0 := h3
  rw [cond, ifz_zero, cond2, ifz_zero] at h3
  exact h3
end P24.Walk
