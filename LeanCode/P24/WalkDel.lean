import P24.WalkFilt
import P24.WalkGrow
import P24.ClassCom
import T24.Tables
/-! # Listed deletions: class numbers of the larger graph, and the insertions into classes with several vertices of degree 7 -/
namespace P24.Walk
open Finset Hull24
theorem num_dset (T : AdjTable) (d : ℕ) : num T d = (dset T d).card := rfl
theorem cls_lt (n4 n7 e : ℕ) : T24.cls n4 n7 e < 2^48 := lt_of_le_of_lt Nat.and_le_right (by decide)
theorem open_cases {n4 n7 : ℕ} : (T24.isOpen n4 n7 = 1 ∧ n7 ≤ 3 ∧ n4 + n7 ≤ 6) ∨ T24.isOpen n4 n7 = 0 := by
  unfold T24.isOpen; rw [ifz_ite, show Nat.add (Nat.sub n7 3) (Nat.sub n4 (Nat.sub 6 n7)) = (n7 - 3) + (n4 - (6 - n7)) from rfl]
  split_ifs with h
  · exact .inl ⟨rfl, by omega, by omega⟩
  · exact .inr rfl
theorem pats_open {T : AdjTable} {q : ℕ} (h : T24.has (pats T) q ≠ 0) :
    pats T = T24.cls (num T 4) (num T 7) (e77 T) ∧ num T 7 ≤ 3 ∧ num T 4 + num T 7 ≤ 6 := by
  unfold pats at h ⊢
  rcases open_cases (n4 := num T 4) (n7 := num T 7) with ⟨e, h1, h2⟩ | e
  · exact ⟨by rw [e, one_mul], h1, h2⟩
  · rw [e, zero_mul] at h; exact absurd (by simp [T24.has]) h
section
variable {T : AdjTable}
theorem e77_split (sym : ∀ i j, T i j = T j i) (loop : ∀ i, T i i = false) {S P : Finset Vertex} (h : dset T 7 = S ∪ P) (S1 : S.card ≤ 1) (d : Disjoint S P) :
    2 * e77 T = 2 * (P.filter fun x => ∃ s ∈ S, T s x = true).card + ((P ×ˢ P).filter fun p => T p.1 p.2 = true).card := by
  rw [← e77_two sym loop]
  let X := (S ×ˢ P).filter fun p => T p.1 p.2 = true
  let Y := (P ×ˢ S).filter fun p => T p.1 p.2 = true
  let Z := (P ×ˢ P).filter fun p => T p.1 p.2 = true
  have m7 (i : Vertex) : dgr T i = 7 ↔ i ∈ S ∨ i ∈ P := by rw [← mem_dset, h, mem_union]
  have one {x y : Vertex} (hx : x ∈ S) (hy : y ∈ S) : x = y := card_le_one.mp S1 x hx y hy
  have e : p77 T = (X ∪ Y) ∪ Z := by
    ext ⟨x, y⟩
    simp only [p77, X, Y, Z, mem_filter, mem_univ, true_and, mem_union, mem_product, m7]
    constructor
    · rintro ⟨h1, h2 | h2, h3 | h3⟩
      · rw [one h2 h3, loop] at h1; exact Bool.noConfusion h1
      · exact .inl (.inl ⟨⟨h2, h3⟩, h1⟩)
      · exact .inl (.inr ⟨⟨h2, h3⟩, h1⟩)
      · exact .inr ⟨⟨h2, h3⟩, h1⟩
    · rintro ((⟨⟨h2, h3⟩, h1⟩ | ⟨⟨h2, h3⟩, h1⟩) | ⟨⟨h2, h3⟩, h1⟩)
      exacts [⟨h1, .inl h2, .inr h3⟩, ⟨h1, .inr h2, .inl h3⟩, ⟨h1, .inr h2, .inr h3⟩]
  have dj := disjoint_left.mp d
  have d1 : Disjoint X Y := by
    rw [disjoint_left]; intro p h1 h2; simp only [X, Y, mem_filter, mem_product] at h1 h2; exact dj h1.1.1 h2.1.1
  have d2 : Disjoint (X ∪ Y) Z := by
    rw [disjoint_left]; intro p h1 h2; simp only [X, Y, Z, mem_filter, mem_product, mem_union] at h1 h2
    rcases h1 with h1 | h1
    exacts [dj h1.1.1 h2.1.1, dj h1.1.2 h2.1.2]
  have cY : Y.card = X.card := by
    refine card_bij (fun p _ => (p.2, p.1)) (fun p h => ?_) (fun p _ q _ h => ?_) (fun p h => ⟨(p.2, p.1), ?_, rfl⟩)
    · simp only [X, Y, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, (sym _ _).trans h.2⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · simp only [X, Y, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, (sym _ _).trans h.2⟩
  have cX : X.card = (P.filter fun x => ∃ s ∈ S, T s x = true).card := by
    refine card_bij (fun p _ => p.2) (fun p h => ?_) (fun p hp q hq h => ?_) (fun x h => ?_)
    · simp only [X, mem_filter, mem_product] at h ⊢; exact ⟨h.1.2, p.1, h.1.1, h.2⟩
    · simp only [X, mem_filter, mem_product] at hp hq; exact Prod.ext (one hp.1.1 hq.1.1) h
    · simp only [mem_filter] at h; obtain ⟨h1, s, h2, h3⟩ := h
      exact ⟨(s, x), by simp only [X, mem_filter, mem_product]; exact ⟨⟨h2, h1⟩, h3⟩, rfl⟩
  rw [e, card_union_of_disjoint d2, card_union_of_disjoint d1, cY, cX, two_mul]
/-- at most three vertices of degree 7 have at most three adjacent pairs -/
theorem e77_lt (sym : ∀ i j, T i j = T j i) (loop : ∀ i, T i i = false) (h : num T 7 ≤ 3) : e77 T < 4 := by
  have h2 := e77_two sym loop
  have : p77 T ⊆ (dset T 7).offDiag := fun p hp => by
    simp only [p77, mem_filter, mem_univ, true_and] at hp
    rw [mem_offDiag, mem_dset, mem_dset]
    exact ⟨hp.2.1, hp.2.2, fun e => by rw [e, loop] at hp; exact Bool.noConfusion hp.1⟩
  have := card_le_card this
  rw [offDiag_card, ← num_dset] at this
  generalize num T 7 = k at *
  interval_cases k <;> omega
end
/-- `T` arises from `R` by adding one to the degrees in `P`, apart from the vertices of `E`, which do not have degree 7 -/
structure Bump (R T : AdjTable) (P E : Finset Vertex) : Prop where
  dT : ∀ i, i ∉ E → dgr T i = dgr R i + if i ∈ P then 1 else 0
  low : ∀ i ∈ P, 4 ≤ dgr R i
  dis : Disjoint P E
  r4 : ∀ i ∈ E, dgr R i ≠ 4
  r7 : ∀ i ∈ E, dgr R i ≠ 7
  t7 : ∀ i ∈ E, dgr T i ≠ 7
  hi : ∀ i ∈ P, dgr R i ≠ 7
section
variable {R T : AdjTable} {P E : Finset Vertex}
theorem Bump.num4 (h : Bump R T P E) : num T 4 = num R 4 - (P ∩ dset R 4).card + (E ∩ dset T 4).card := by
  have e : dset T 4 = (dset R 4 \ (P ∩ dset R 4)) ∪ (E ∩ dset T 4) := by
    ext i; simp only [mem_union, mem_sdiff, mem_inter, mem_dset]
    by_cases k : i ∈ E
    · have := h.r4 i k; tauto
    · have t := h.dT i k
      by_cases l : i ∈ P
      · have := h.low i l; rw [if_pos l] at t; simp [k, l, t]; omega
      · rw [if_neg l] at t; simp [k, l, t]
  rw [num_dset, num_dset]; conv_lhs => rw [e]
  rw [card_union_of_disjoint, card_sdiff_of_subset inter_subset_right]
  rw [disjoint_left]; intro i h1 h2
  exact h.r4 i (mem_inter.mp h2).1 (mem_dset.mp (mem_sdiff.mp h1).1)
theorem Bump.seven (h : Bump R T P E) : dset T 7 = dset R 7 ∪ (P ∩ dset R 6) := by
  ext i; simp only [mem_union, mem_inter, mem_dset]
  by_cases k : i ∈ E
  · have h1 := h.r7 i k; have h2 := h.t7 i k; have h3 : i ∉ P := fun l => disjoint_left.mp h.dis l k
    simp [h1, h2, h3]
  · have t := h.dT i k
    by_cases l : i ∈ P
    · have := h.hi i l; rw [if_pos l] at t; simp [l, t, this]
    · rw [if_neg l] at t; simp [l, t]
theorem Bump.dj (h : Bump R T P E) : Disjoint (dset R 7) (P ∩ dset R 6) := disjoint_of_subset_right inter_subset_right (dset_disj (by decide))
theorem Bump.num7 (h : Bump R T P E) : num T 7 = num R 7 + (P ∩ dset R 6).card := by
  rw [num_dset, num_dset, h.seven, card_union_of_disjoint h.dj]
theorem Bump.e77 (h : Bump R T P E) (sym : ∀ i j, T i j = T j i) (loop : ∀ i, T i i = false) (one : (dset R 7).card ≤ 1) (eq : ∀ s ∈ dset R 7, ∀ x ∈ P, T s x = R s x) :
    2 * e77 T = 2 * (P ∩ (dset R 6 ∩ nx7 R)).card + (((P ∩ dset R 6) ×ˢ (P ∩ dset R 6)).filter fun p => T p.1 p.2 = true).card := by
  rw [e77_split sym loop h.seven one h.dj]
  congr 3
  ext i; simp only [mem_filter, mem_inter, nx7, mem_univ, true_and, and_assoc]
  refine and_congr_right fun h1 => and_congr_right fun _ => exists_congr fun s => and_congr_right fun h2 => ?_
  rw [eq s h2 i h1]
theorem Bump.e77_free (h : Bump R T P E) (sym : ∀ i j, T i j = T j i) (loop : ∀ i, T i i = false) (one : (dset R 7).card ≤ 1) (eq : ∀ s ∈ dset R 7, ∀ x ∈ P, T s x = R s x)
    (fr : ∀ x ∈ P, ∀ y ∈ P, T x y = false) : P24.e77 T = (P ∩ (dset R 6 ∩ nx7 R)).card := by
  have := h.e77 sym loop one eq
  rw [filter_false_of_mem, card_empty] at this
  · omega
  · intro p hp; rw [mem_product, mem_inter, mem_inter] at hp; rw [fr _ hp.1.1 _ hp.2.1]; exact Bool.false_ne_true
end
end P24.Walk
