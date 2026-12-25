import P24.ClassSum
/-! # The share of a vertex as a sum along the cycle of its neighbours -/
namespace P24.Class
open Finset P24.Walk P24.Hull24
/-- two places of a cycle whose vertices have no common neighbour in the cycle and are not adjacent -/
def Off (d : ℕ) [NeZero d] (i j : Fin d) : Prop := i ≠ j ∧ ¬(j = i - 1 ∨ j = i + 1) ∧ ¬∃ k, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1)
instance (d : ℕ) [NeZero d] (i j : Fin d) : Decidable (Off d i j) := by unfold Off; infer_instance
theorem off4 : ∀ i j, ¬Off 4 i j := by decide
theorem off5 : ∀ i j, ¬Off 5 i j := by decide
theorem off6 : ∀ i j, Off 6 i j ↔ j = i + 3 := by decide
theorem off7 : ∀ i j, Off 7 i j ↔ j = i + 3 ∨ j = i + 4 := by decide
section
variable {T : AdjTable} (m : Mesh T) {v : Vertex} {d : ℕ} [NeZero d] {f : Fin d → Vertex} (C : Cyc T v d f)
include C
theorem Cyc.nb (i : Fin d) : T v (f i) = true := by rw [← hood_mem, C.hood_eq]; exact mem_image_of_mem _ (mem_univ _)
theorem Cyc.sum (g : Vertex → ℤ) : ∑ b ∈ hood T v, g b = ∑ i, g (f i) := by rw [C.hood_eq, sum_image fun _ _ _ _ h => C.inj h]
theorem Cyc.adj (i j : Fin d) : T (f i) (f j) = true ↔ j = i - 1 ∨ j = i + 1 := by
  have : f j ∈ hood T v ∩ hood T (f i) ↔ T (f i) (f j) = true := by rw [mem_inter, hood_mem, hood_mem]; exact and_iff_right (C.nb j)
  rw [← this, C.com i, mem_insert, mem_singleton, C.inj.eq_iff, C.inj.eq_iff]
theorem Cyc.far (i j : Fin d) : Far T v (f i) (f j) ↔ Off d i j := by
  unfold Far Off
  rw [ne_eq, C.inj.eq_iff, ← C.adj i j, Bool.not_eq_true]
  have : hood T v ∩ (hood T (f i) ∩ hood T (f j)) = ∅ ↔ ¬∃ k, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1) := by
    rw [eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨k, h1, h2⟩
      refine h (f k) ?_
      rw [mem_inter, mem_inter, hood_mem, hood_mem, hood_mem]; exact ⟨C.nb k, (C.adj i k).mpr h1, (C.adj j k).mpr h2⟩
    · intro h x hx
      rw [mem_inter, mem_inter, C.hood_eq] at hx
      obtain ⟨⟨k, -, rfl⟩, h1, h2⟩ := And.imp_left mem_image.mp hx
      exact h ⟨k, (C.adj i k).mp (hood_mem.mp h1), (C.adj j k).mp (hood_mem.mp h2)⟩
  rw [this]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨C.nb i, C.nb j, h.1, h.2.1, h.2.2⟩⟩
theorem Cyc.far_sum (g : Vertex → Vertex → ℤ) : (∑ x, ∑ z, if Far T v x z then g x z else 0) = ∑ i, ∑ j, if Off d i j then g (f i) (f j) else 0 := by
  have h1 : (∑ x, ∑ z, if Far T v x z then g x z else 0) = ∑ x ∈ hood T v, ∑ z ∈ hood T v, if Far T v x z then g x z else 0 := by
    symm
    trans ∑ x ∈ hood T v, ∑ z, if Far T v x z then g x z else 0
    · exact sum_congr rfl fun x _ => sum_subset (subset_univ _) fun z _ hz => if_neg fun h => hz (hood_mem.mpr h.2.1)
    · exact sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun z _ => if_neg fun h => hx (hood_mem.mpr h.1)
  rw [h1, C.sum]
  refine sum_congr rfl fun i _ => ?_
  rw [C.sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [C.far]
include m
theorem Cyc.ne (i : Fin d) : f (i - 1) ≠ f (i + 1) := by
  intro h
  have := m.adj _ _ (C.nb i)
  rw [C.com i, h, pair_eq_singleton, card_singleton] at this; omega
/-- a sum over the ordered pairs of the two common neighbours -/
theorem Cyc.two (i : Fin d) {g : Vertex → Vertex → ℤ} (hg : ∀ p q, g p q = g q p) :
    ∑ p ∈ hood T v ∩ hood T (f i), ∑ q ∈ hood T v ∩ hood T (f i), (if p = q then 0 else g p q) = 2 * g (f (i - 1)) (f (i + 1)) := by
  have ne := C.ne m i
  rw [C.com i, sum_pair ne, sum_pair ne, sum_pair ne, if_pos rfl, if_neg ne, if_neg ne.symm, if_pos rfl, hg (f (i + 1))]; ring
theorem Cyc.share {P : ℕ → Vertex → Vertex → ℤ} {F : Vertex → Vertex → Vertex → ℤ} (hP : ∀ k ≤ 3, ∀ x y, P k x y = P k y x) :
    share T P F v = 2 * ∑ i, (F v (f (i - 1)) (f i) + F v (f (i + 1)) (f i) - P 0 v (f i) + (P (hiM T v) (f (i - 1)) (f (i + 1)) - P (loM T v) (f (i - 1)) (f (i + 1)))) +
      2 * ∑ i, ∑ j, if Off d i j then P 1 (f i) (f j) - P 0 (f i) (f j) else 0 := by
  have h3 : hiM T v ≤ 3 := by unfold hiM; split <;> decide
  have l3 : loM T v ≤ 3 := by unfold loM; split <;> decide
  unfold Class.share
  rw [C.far_sum fun x z => P 1 x z - P 0 x z, C.sum]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [C.two m i (g := fun p q => P (hiM T v) p q - P (loM T v) p q) (fun p q => by rw [hP _ h3 p, hP _ l3 p]), C.com i, sum_pair (C.ne m i)]
  ring
end
theorem off_sum4 (g : Fin 4 → Fin 4 → ℤ) : (∑ i, ∑ j, if Off 4 i j then g i j else 0) = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg (off4 i j)
theorem off_sum5 (g : Fin 5 → Fin 5 → ℤ) : (∑ i, ∑ j, if Off 5 i j then g i j else 0) = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg (off5 i j)
theorem off_sum6 {g : Fin 6 → Fin 6 → ℤ} (hg : ∀ i j, g i j = g j i) : (∑ i, ∑ j, if Off 6 i j then g i j else 0) = 2 * (g 0 3 + g 1 4 + g 2 5) := by
  simp only [off6, sum_ite_eq', mem_univ, if_true, Fin.sum_univ_six]
  change g 0 3 + g 1 4 + g 2 5 + g 3 0 + g 4 1 + g 5 2 = _
  rw [hg 3, hg 4, hg 5]; ring
theorem off_sum7 {g : Fin 7 → Fin 7 → ℤ} (hg : ∀ i j, g i j = g j i) :
    (∑ i, ∑ j, if Off 7 i j then g i j else 0) = 2 * (g 0 3 + g 1 4 + g 0 4 + g 2 5 + g 1 5 + g 2 6 + g 3 6) := by
  have e (i : Fin 7) : (∑ j, if Off 7 i j then g i j else 0) = g i (i + 3) + g i (i + 4) := by
    have : ∀ i j : Fin 7, (if Off 7 i j then g i j else 0) = (if j = i + 3 then g i j else 0) + if j = i + 4 then g i j else 0 := by
      intro i j
      have ne : ∀ i : Fin 7, i + 3 ≠ i + 4 := by decide
      simp only [off7]
      by_cases h : j = i + 3
      · rw [if_pos (.inl h), if_pos h, if_neg (h ▸ ne i), add_zero]
      · by_cases k : j = i + 4
        · rw [if_pos (.inr k), if_neg h, if_pos k, zero_add]
        · rw [if_neg (not_or.mpr ⟨h, k⟩), if_neg h, if_neg k, add_zero]
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  simp only [e, Fin.sum_univ_seven]
  change g 0 3 + g 0 4 + (g 1 4 + g 1 5) + (g 2 5 + g 2 6) + (g 3 6 + g 3 0) + (g 4 0 + g 4 1) + (g 5 1 + g 5 2) + (g 6 2 + g 6 3) = _
  rw [hg 3 0, hg 4 0, hg 4 1, hg 5 1, hg 5 2, hg 6 2, hg 6 3]; ring
end P24.Class
