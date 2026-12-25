import P24.WalkClass
/-! # The filters of the moves into classes with several vertices of degree 7 keep the edge that is needed -/
namespace P24.Walk
open Finset Hull24
theorem has_bit {m q : ℕ} : T24.has m q ≠ 0 ↔ m.testBit q = true := by
  change (m >>> q) &&& 1 ≠ 0 ↔ _
  rw [show (m >>> q) &&& 1 = (m >>> q) % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]
  omega
theorem prd_vals {d e : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 7) (he : 5 ≤ e) (he' : e ≤ 7) :
    T24.prd d e = if d = 5 then e - 5 else if e = 5 then d - 5 else if d = 6 then e - 3 else if e = 6 then 4 else 5 := by
  interval_cases d <;> interval_cases e <;> decide
theorem prd_four {d e : ℕ} (hd : 4 ≤ d) (hd' : d ≤ 7) (he : 4 ≤ e) (he' : e ≤ 7) (h : T24.prd d e < 64) : 5 ≤ d ∧ 5 ≤ e := by
  interval_cases d <;> interval_cases e <;> first | omega | exact absurd h (by decide)
theorem ls_wd_mul (r t : Finset Vertex) : ls r * wd t = mb (r ×ˢ t) := by rw [ls, wd, bw_mul]; rfl
def pk (u k : ℕ) (S : Finset Vertex) : Finset Vertex := if u.testBit k = true then S else ∅
theorem on_wd (u k : ℕ) (S : Finset Vertex) : T24.on u k (wd S) = wd (pk u k S) := by
  have h := has_bit (m := u) (q := k)
  have l : T24.has u k ≤ 1 := Nat.and_le_right
  change T24.has u k * wd S = _
  unfold pk; split_ifs with e
  · rw [show T24.has u k = 1 by have := h.mpr e; omega, one_mul]
  · rw [show T24.has u k = 0 by by_contra c; exact e (h.mp c), zero_mul]; rfl
theorem pk_sub (u k : ℕ) (S : Finset Vertex) : pk u k S ⊆ S := by unfold pk; split_ifs; exacts [Subset.rfl, empty_subset _]
theorem mem_pk {u k : ℕ} {S : Finset Vertex} {x : Vertex} : x ∈ pk u k S ↔ u.testBit k = true ∧ x ∈ S := by
  unfold pk; split_ifs with h <;> simp [h]
theorem dset_disj {R : AdjTable} {i j : ℕ} (h : i ≠ j) : Disjoint (dset R i) (dset R j) := by
  rw [disjoint_left]; intro x hx hy; rw [mem_dset] at hx hy; exact h (hx ▸ hy)
section
variable {R : AdjTable}
theorem kept1_word (u : ℕ) : T24.kept1 u (wd (dset R 5)) (wd (dset R 6)) (wd (dset R 7)) (ls (dset R 5)) (ls (dset R 6)) (ls (dset R 7)) =
    mb (dset R 5 ×ˢ (pk u 0 (dset R 5) ∪ (pk u 6 (dset R 6) ∪ pk u 12 (dset R 7))) ∪
      (dset R 6 ×ˢ (pk u 6 (dset R 5) ∪ (pk u 18 (dset R 6) ∪ pk u 24 (dset R 7))) ∪ dset R 7 ×ˢ (pk u 12 (dset R 5) ∪ pk u 24 (dset R 6)))) := by
  have d (i j k l : ℕ) (h : i ≠ j) : Disjoint (pk u k (dset R i)) (pk u l (dset R j)) := disjoint_of_subset_left (pk_sub _ _ _) (disjoint_of_subset_right (pk_sub _ _ _) (dset_disj h))
  unfold T24.kept1
  rw [on_wd, on_wd, on_wd, on_wd, on_wd, on_wd, on_wd, on_wd]
  change ls (dset R 5) * (wd _ + (wd _ + wd _)) + (ls (dset R 6) * (wd _ + (wd _ + wd _)) + ls (dset R 7) * (wd _ + wd _)) = _
  rw [wd_add (d _ _ _ _ (by decide)), wd_add (d _ _ _ _ (by decide)), wd_add (d _ _ _ _ (by decide)), wd_add, wd_add, ls_wd_mul, ls_wd_mul, ls_wd_mul, mb_add, mb_add]
  · rw [disjoint_union_right]; constructor <;> exact disjoint_product.mpr (.inl (dset_disj (by decide)))
  · exact disjoint_product.mpr (.inl (dset_disj (by decide)))
  · rw [disjoint_union_right]; exact ⟨d _ _ _ _ (by decide), d _ _ _ _ (by decide)⟩
  · rw [disjoint_union_right]; exact ⟨d _ _ _ _ (by decide), d _ _ _ _ (by decide)⟩
theorem mask_bit : ∀ k, k = 0 ∨ k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24 → Nat.testBit 1090785345 k = true := by
  rintro k (rfl | rfl | rfl | rfl | rfl) <;> decide
/-- the pair `a b` stays, if its pattern with the lost pair of number `l` belongs to `m` -/
theorem kept_bit {l m M : ℕ} {a b : Vertex} (hM : M.testBit (32 * a.val + b.val) = true) (a5 : 5 ≤ dgr R a) (a7 : dgr R a ≤ 7) (b5 : 5 ≤ dgr R b) (b7 : dgr R b ≤ 7)
    (n7 : ¬(dgr R a = 7 ∧ dgr R b = 7)) (h : T24.has m (6 * T24.prd (dgr R a) (dgr R b) + l) ≠ 0) :
    (T24.kept l (wd (dset R 5)) (wd (dset R 6)) (wd (dset R 7)) (ls (dset R 5)) (ls (dset R 6)) (ls (dset R 7)) M m).testBit (32 * a.val + b.val) = true := by
  have key (k : ℕ) (hk : k = 0 ∨ k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24) (e : 6 * T24.prd (dgr R a) (dgr R b) = k) :
      (m >>> l).testBit k = true ∧ Nat.land (Nat.shiftRight m l) 1090785345 ≠ 0 := by
    have t : (m >>> l).testBit k = true := by rw [Nat.testBit_shiftRight, add_comm l k, ← e]; exact has_bit.mp h
    refine ⟨t, fun z => ?_⟩
    have : ((m >>> l) &&& 1090785345).testBit k = true := and_bit.mpr ⟨t, mask_bit k hk⟩
    rw [show (m >>> l) &&& 1090785345 = 0 from z, Nat.zero_testBit] at this; exact Bool.noConfusion this
  unfold T24.kept
  have go (k : ℕ) (hk : k = 0 ∨ k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24) (e : 6 * T24.prd (dgr R a) (dgr R b) = k)
      (mem : (m >>> l).testBit k = true → (a, b) ∈ dset R 5 ×ˢ (pk (m >>> l) 0 (dset R 5) ∪ (pk (m >>> l) 6 (dset R 6) ∪ pk (m >>> l) 12 (dset R 7))) ∪
      (dset R 6 ×ˢ (pk (m >>> l) 6 (dset R 5) ∪ (pk (m >>> l) 18 (dset R 6) ∪ pk (m >>> l) 24 (dset R 7))) ∪ dset R 7 ×ˢ (pk (m >>> l) 12 (dset R 5) ∪ pk (m >>> l) 24 (dset R 6)))) :
      (T24.ifz (Nat.land (Nat.shiftRight m l) 1090785345) 0 (Nat.land M (T24.kept1 (Nat.shiftRight m l) (wd (dset R 5)) (wd (dset R 6)) (wd (dset R 7)) (ls (dset R 5)) (ls (dset R 6)) (ls (dset R 7))))).testBit (32 * a.val + b.val) = true := by
    obtain ⟨t, ne⟩ := key k hk e
    rw [ifz_pos ne]
    refine and_bit.mpr ⟨hM, ?_⟩
    rw [kept1_word]
    exact (mb_bit_at _ (a, b)).mpr (mem t)
  have pv := prd_vals a5 a7 b5 b7
  have ca : dgr R a = 5 ∨ dgr R a = 6 ∨ dgr R a = 7 := by omega
  have cb : dgr R b = 5 ∨ dgr R b = 6 ∨ dgr R b = 7 := by omega
  rcases ca with e1 | e1 | e1 <;> rcases cb with e2 | e2 | e2 <;> rw [e1, e2] at pv
  · exact go 0 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact go 6 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact go 12 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact go 6 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact go 18 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact go 24 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact go 12 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact go 24 (by decide) (by rw [e1, e2, pv]; rfl) fun t => by simp [mem_pk, t, e1, e2]
  · exact absurd ⟨e1, e2⟩ n7
/-! ### The seven sets of `insX` -/
section
variable {f : ℕ → ℕ → ℕ → ℕ} {n4 oI tI oO tO o4 t : ℕ}
theorem insX_two {e : ℕ} (he : e ≤ 1) (h : (f 2 (if e = 1 then oI &&& o4 else oO &&& o4) (T24.cls n4 2 e)).testBit t = true) : (T24.insX n4 f oI tI oO tO o4).testBit t = true := by
  unfold T24.insX T24.insX1
  refine or_bit.mpr (.inl (or_bit.mpr (.inl (or_bit.mpr ?_))))
  interval_cases e
  · exact .inr h
  · exact .inl h
theorem insX_four {e : ℕ} (he : e ≤ 1) (h : (f 4 (if e = 1 then T24.minus oI (((tI ||| tO) ||| (oI &&& oO)) ||| o4) else T24.minus oO (((tI ||| tO) ||| (oI &&& oO)) ||| o4)) (T24.cls (n4 + 1) 2 e)).testBit t = true) :
    (T24.insX n4 f oI tI oO tO o4).testBit t = true := by
  unfold T24.insX T24.insX1
  refine or_bit.mpr (.inl (or_bit.mpr (.inr (or_bit.mpr ?_))))
  interval_cases e
  · exact .inr h
  · exact .inl h
theorem insX_five {e : ℕ} (he : e ≤ 2) (h : (f 5 (if e = 2 then tI else if e = 1 then oI &&& oO else tO) (T24.cls (n4 + 1) 3 e)).testBit t = true) :
    (T24.insX n4 f oI tI oO tO o4).testBit t = true := by
  unfold T24.insX T24.insX1
  refine or_bit.mpr (.inr (or_bit.mpr ?_))
  interval_cases e
  · exact .inr h
  · exact .inl (or_bit.mpr (.inr h))
  · exact .inl (or_bit.mpr (.inl h))
end
/-! ### Flips -/
theorem flips_word (n4 e : ℕ) (M : Finset VV) : T24.flips n4 (wd (dset R 5)) (wd (dset R 6)) (ls (dset R 5)) (ls (dset R 6)) e (mb M) =
    mb (M ∩ (dset R 5 ×ˢ (pk (T24.cls (n4+2) 3 e) 44 (dset R 5) ∪ pk (T24.cls (n4+1) 3 e) 43 (dset R 6)) ∪
      dset R 6 ×ˢ (pk (T24.cls (n4+1) 3 e) 43 (dset R 5) ∪ pk (T24.cls n4 3 e) 42 (dset R 6)))) := by
  have d (u v i j k l : ℕ) (h : i ≠ j) : Disjoint (pk u k (dset R i)) (pk v l (dset R j)) := disjoint_of_subset_left (pk_sub _ _ _) (disjoint_of_subset_right (pk_sub _ _ _) (dset_disj h))
  unfold T24.flips T24.flips1
  rw [on_wd, on_wd, on_wd, on_wd]
  change mb M &&& (ls (dset R 5) * (wd _ + wd _) + ls (dset R 6) * (wd _ + wd _)) = _
  rw [wd_add (d _ _ _ _ _ _ (by decide)), wd_add (d _ _ _ _ _ _ (by decide)), ls_wd_mul, ls_wd_mul, mb_add, mb_and]
  exact disjoint_product.mpr (.inl (dset_disj (by decide)))
/-- the flip of `a b` stays, if the pattern of the new edge belongs to its class -/
theorem flips_mem {n4 e : ℕ} {M : Finset VV} {a b : Vertex} (hM : (a, b) ∈ M) (a5 : dgr R a = 5 ∨ dgr R a = 6) (b5 : dgr R b = 5 ∨ dgr R b = 6)
    (h : T24.has (T24.cls (n4 + (({a, b} : Finset Vertex) ∩ dset R 5).card) 3 e) (42 + (({a, b} : Finset Vertex) ∩ dset R 5).card) ≠ 0) (ne : a ≠ b) :
    (T24.flips n4 (wd (dset R 5)) (wd (dset R 6)) (ls (dset R 5)) (ls (dset R 6)) e (mb M)).testBit (32 * a.val + b.val) = true := by
  rw [flips_word]
  refine (mb_bit_at _ (a, b)).mpr (mem_inter.mpr ⟨hM, ?_⟩)
  have h := has_bit.mp h
  rcases a5 with e1 | e1 <;> rcases b5 with e2 | e2
  · rw [show ({a, b} : Finset Vertex) ∩ dset R 5 = {a, b} by ext x; simp; rintro (rfl | rfl) <;> assumption, card_pair ne] at h
    simp [mem_pk, e1, e2, h]
  · rw [show ({a, b} : Finset Vertex) ∩ dset R 5 = {a} by ext x; simp; constructor; { rintro ⟨rfl | rfl, k⟩; rfl; omega }; { rintro rfl; exact ⟨.inl rfl, e1⟩ }, card_singleton] at h
    simp [mem_pk, e1, e2, h]
  · rw [show ({a, b} : Finset Vertex) ∩ dset R 5 = {b} by ext x; simp; constructor; { rintro ⟨rfl | rfl, k⟩; omega; rfl }; { rintro rfl; exact ⟨.inr rfl, e2⟩ }, card_singleton] at h
    simp [mem_pk, e1, e2, h]
  · rw [show ({a, b} : Finset Vertex) ∩ dset R 5 = ∅ by ext x; simp; rintro (rfl | rfl) <;> omega, card_empty] at h
    have h : (T24.cls n4 3 e).testBit 42 = true := h
    simp [mem_pk, e1, e2, h]
end
end P24.Walk
