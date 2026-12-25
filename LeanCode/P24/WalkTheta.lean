import Mathlib.Combinatorics.SimpleGraph.Metric
import P24.WalkGrow
/-! # A flip keeps the property that induced cycles separate -/
namespace P24.Walk
open Finset Hull24
/-- an edge `y z` with the opposite vertices `p q` that can be flipped -/
structure FlipAt (T : AdjTable) (y z p q : Vertex) : Prop where
  m : Mesh T
  full : support T = univ
  conn : Linked T univ
  sep : Separates T
  yz : T y z = true
  com : hood T y ∩ hood T z = {p, q}
  ne : p ≠ q
  pq : T p q = false
  opp : hood T p ∩ hood T q = {y, z}
/-- the pair `y z` -/
def Two (y z a b : Vertex) : Prop := (a = y ∧ b = z) ∨ (a = z ∧ b = y)
theorem flp_iff {T : AdjTable} {y z p q a b : Vertex} (hyz : y ≠ p) (h1 : y ≠ q) (h2 : z ≠ p) (h3 : z ≠ q) :
    flpT T y z p q a b = true ↔ (T a b = true ∧ ¬Two y z a b) ∨ Two p q a b := by
  unfold flpT Two
  split_ifs with h h'
  · simp only [Bool.false_eq_true, false_iff]
    rintro (⟨-, k⟩ | k)
    · exact k h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> first | exact hyz k1 | exact h1 k1 | exact h2 k1 | exact h3 k1
  · simp [h']
  · simp [h, h']
section
variable {T : AdjTable} {y z p q : Vertex} (F : FlipAt T y z p q)
include F
theorem FlipAt.nb : (T y p = true ∧ T z p = true) ∧ (T y q = true ∧ T z q = true) := by
  have h1 : p ∈ hood T y ∩ hood T z := by rw [F.com]; simp
  have h2 : q ∈ hood T y ∩ hood T z := by rw [F.com]; simp
  simpa using And.intro h1 h2
theorem FlipAt.third {x : Vertex} (h1 : T y x = true) (h2 : T z x = true) : x = p ∨ x = q := by
  have : x ∈ hood T y ∩ hood T z := by simp [h1, h2]
  rw [F.com] at this; simpa using this
theorem FlipAt.four {x : Vertex} (h1 : T p x = true) (h2 : T q x = true) : x = y ∨ x = z := by
  have : x ∈ hood T p ∩ hood T q := by simp [h1, h2]
  rw [F.opp] at this; simpa using this
theorem FlipAt.nes : y ≠ p ∧ y ≠ q ∧ z ≠ p ∧ z ≠ q ∧ y ≠ z :=
  ⟨F.m.distinct F.nb.1.1, F.m.distinct F.nb.2.1, F.m.distinct F.nb.1.2, F.m.distinct F.nb.2.2, F.m.distinct F.yz⟩
theorem FlipAt.iff {a b : Vertex} : flpT T y z p q a b = true ↔ (T a b = true ∧ ¬Two y z a b) ∨ Two p q a b :=
  flp_iff F.nes.1 F.nes.2.1 F.nes.2.2.1 F.nes.2.2.2.1
/-- a shortest path from `y` to `z` that avoids the edge `y z` closes to an induced cycle -/
theorem FlipAt.cycle {K : Finset Vertex} (hy : y ∈ K) (hz : z ∈ K) (hp : p ∉ K) (hq : q ∉ K)
    (reach : ∀ P : Vertex → Prop, (∀ a ∈ K, ∀ b ∈ K, T a b = true → ¬Two y z a b → P a → P b) → P y → P z) :
    ∃ C ⊆ K, RingSet T C ∧ Linked T C ∧ y ∈ C ∧ z ∈ C := by
  let H : SimpleGraph Vertex :=
    { Adj := fun a b => a ∈ K ∧ b ∈ K ∧ T a b = true ∧ ¬Two y z a b
      symm := ⟨fun a b h => ⟨h.2.1, h.1, F.m.rev h.2.2.1, fun k => h.2.2.2 (by unfold Two at k ⊢; tauto)⟩⟩
      loopless := ⟨fun a h => by have := h.2.2.1; rw [F.m.loop] at this; exact absurd this (by simp)⟩ }
  have hr : H.Reachable y z := reach (fun v => H.Reachable y v) (fun a ha b hb e n h => h.trans (SimpleGraph.Adj.reachable (show H.Adj a b from ⟨ha, hb, e, n⟩))) (SimpleGraph.Reachable.refl _)
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  set n := H.dist y z with hn
  let v (i : ℕ) : Vertex := w.getVert i
  have v0 : v 0 = y := w.getVert_zero
  have vn : v n = z := by change w.getVert n = z; rw [← hw]; exact w.getVert_length
  have adj (i : ℕ) (hi : i < n) : H.Adj (v i) (v (i+1)) := w.adj_getVert_succ (by rw [hw]; exact hi)
  have reachv (i : ℕ) (hi : i ≤ n) : H.Reachable y (v i) := by
    induction i with
    | zero => rw [v0]
    | succ i ih => exact (ih (by omega)).trans (adj i (by omega)).reachable
  have up (i : ℕ) (hi : i ≤ n) : H.dist y (v i) ≤ i := by
    have := SimpleGraph.dist_le (w.take i)
    rw [SimpleGraph.Walk.take_length] at this
    exact this.trans (min_le_left _ _)
  have down (i : ℕ) (hi : i ≤ n) : H.dist (v i) z ≤ n - i := by
    have := SimpleGraph.dist_le (w.drop i)
    rw [SimpleGraph.Walk.drop_length, hw] at this
    exact this
  have dist (i : ℕ) (hi : i ≤ n) : H.dist y (v i) = i := by
    have h1 := up i hi; have h2 := down i hi
    have h3 : H.dist y z ≤ H.dist y (v i) + H.dist (v i) z := by
      obtain ⟨w1, h1⟩ := (reachv i hi).exists_walk_length_eq_dist
      obtain ⟨w2, h2⟩ := ((reachv i hi).symm.trans hr).exists_walk_length_eq_dist
      have := SimpleGraph.dist_le (w1.append w2)
      rw [SimpleGraph.Walk.length_append, h1, h2] at this; exact this
    omega
  have inj (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (e : v i = v j) : i = j := by rw [← dist i hi, ← dist j hj, e]
  have near (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (e : H.Adj (v i) (v j)) : j ≤ i + 1 := by
    obtain ⟨w1, h1⟩ := (reachv i hi).exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (w1.concat e)
    rw [SimpleGraph.Walk.length_concat, h1, dist i hi, dist j hj] at this; exact this
  have yz := F.nes.2.2.2.2
  have n0 : n ≠ 0 := fun e => yz (by rw [← v0, ← vn, e])
  have n1 : n ≠ 1 := fun e => by
    have := adj 0 (by omega); rw [zero_add, v0] at this
    rw [e] at vn; rw [vn] at this; exact this.2.2.2 (.inl ⟨rfl, rfl⟩)
  have mem (i : ℕ) (hi : i ≤ n) : v i ∈ K := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [v0]; exact hy
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      exact (adj j (by omega)).2.1
  have n2 : n ≠ 2 := fun e => by
    have a1 := adj 0 (by omega); have a2 := adj 1 (by omega)
    rw [zero_add, v0] at a1
    rw [e] at vn; rw [show 1 + 1 = 2 from rfl, vn] at a2
    have := mem 1 (by omega)
    rcases F.third a1.2.2.1 (F.m.rev a2.2.2.1) with h | h
    · rw [h] at this; exact hp this
    · rw [h] at this; exact hq this
  have edge (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : T (v i) (v j) = true ↔ (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0)) := by
    constructor
    · intro e
      by_cases t : Two y z (v i) (v j)
      · rcases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr (.inr (.inl ⟨inj i 0 hi (by omega) (h1.trans v0.symm), inj j n hj le_rfl (h2.trans vn.symm)⟩))
        · exact .inr (.inr (.inr ⟨inj i n hi le_rfl (h1.trans vn.symm), inj j 0 hj (by omega) (h2.trans v0.symm)⟩))
      · have a : H.Adj (v i) (v j) := ⟨mem i hi, mem j hj, e, t⟩
        have h1 := near i j hi hj a; have h2 := near j i hj hi a.symm
        have : i ≠ j := fun k => by rw [k] at e; rw [F.m.loop] at e; exact absurd e (by simp)
        omega
    · rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (adj i (by omega)).2.2.1
      · exact F.m.rev (adj j (by omega)).2.2.1
      · rw [v0, vn]; exact F.yz
      · rw [v0, vn]; exact F.m.rev F.yz
  let C : Finset Vertex := (range (n+1)).image v
  have memC (x : Vertex) : x ∈ C ↔ ∃ i, i ≤ n ∧ v i = x := by simp [C, Nat.lt_succ_iff]
  refine ⟨C, ?_, ⟨⟨y, (memC y).mpr ⟨0, by omega, v0⟩⟩, ?_, ?_⟩, ?_, (memC y).mpr ⟨0, by omega, v0⟩, (memC z).mpr ⟨n, le_rfl, vn⟩⟩
  · intro x hx; obtain ⟨i, hi, rfl⟩ := (memC x).mp hx; exact mem i hi
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (memC x).mp hx
    -- the two neighbours on the cycle
    have two (j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) (jk : j ≠ k)
        (h : ∀ l ≤ n, (l = i + 1 ∨ i = l + 1 ∨ (i = 0 ∧ l = n) ∨ (i = n ∧ l = 0)) ↔ (l = j ∨ l = k)) : (hood T (v i) ∩ C).card = 2 := by
      have : hood T (v i) ∩ C = {v j, v k} := by
        ext x
        rw [mem_inter, hood_mem, mem_insert, mem_singleton, memC]
        constructor
        · rintro ⟨e, l, hl, rfl⟩
          rcases (h l hl).mp ((edge i l hi hl).mp e) with rfl | rfl; exacts [.inl rfl, .inr rfl]
        · rintro (rfl | rfl)
          · exact ⟨(edge i j hi hj).mpr ((h j hj).mpr (.inl rfl)), j, hj, rfl⟩
          · exact ⟨(edge i k hi hk).mpr ((h k hk).mpr (.inr rfl)), k, hk, rfl⟩
      rw [this, card_pair (fun e => jk (inj j k hj hk e))]
    rcases Nat.eq_zero_or_pos i with e | e
    · exact two 1 n (by omega) le_rfl (by omega) (fun l hl => by omega)
    · by_cases en : i = n
      · exact two (i-1) 0 (by omega) (by omega) (by omega) (fun l hl => by omega)
      · exact two (i-1) (i+1) (by omega) (by omega) (by omega) (fun l hl => by omega)
  · intro a ha b hb c hc h1 h2
    obtain ⟨i, hi, rfl⟩ := (memC a).mp ha
    obtain ⟨j, hj, rfl⟩ := (memC b).mp hb
    obtain ⟨k, hk, rfl⟩ := (memC c).mp hc
    rw [edge i j hi hj] at h1; rw [edge j k hj hk] at h2
    apply Bool.eq_false_iff.mpr; intro h3; rw [Ne, edge k i hk hi] at *
    omega
  · intro P cl a ha pa b hb
    obtain ⟨i, hi, rfl⟩ := (memC a).mp ha
    obtain ⟨j, hj, rfl⟩ := (memC b).mp hb
    have step (l : ℕ) (hl : l < n) : P (v l) ↔ P (v (l+1)) :=
      ⟨cl _ _ ((memC _).mpr ⟨l, by omega, rfl⟩) ((memC _).mpr ⟨l+1, hl, rfl⟩) (adj l hl).2.2.1,
       cl _ _ ((memC _).mpr ⟨l+1, hl, rfl⟩) ((memC _).mpr ⟨l, by omega, rfl⟩) (F.m.rev (adj l hl).2.2.1)⟩
    have all (l : ℕ) : l ≤ n → (P (v l) ↔ P (v 0)) := by
      induction l with
      | zero => exact fun _ => Iff.rfl
      | succ l ih => exact fun h => (step l (by omega)).symm.trans (ih (by omega))
    exact (all j hj).mpr ((all i hi).mp pa)
end
end P24.Walk
