import P24.WalkPlay
/-! # The neighbours of a vertex in cyclic order -/
namespace P24.Class
open Finset P24.Walk P24.Hull24
section
variable {T : AdjTable} (m : Mesh T) {v s : Vertex}
include m
/-- walk around `v`, starting at the neighbour `s` -/
theorem link_walk (hs : T v s = true) : ∃ f : ℕ → Vertex, f 0 = s ∧ (∀ i, T v (f i) = true) ∧ (∀ i, hood T v ∩ hood T (f (i+1)) = {f i, f (i+2)}) ∧ ∀ i, f i ≠ f (i+2) := by
  let S := {p : Vertex × Vertex // T v p.1 = true ∧ T v p.2 = true ∧ T p.1 p.2 = true}
  have step (p : S) : ∃ c, p.1.1 ≠ c ∧ hood T v ∩ hood T p.1.2 = {p.1.1, c} :=
    other_of_pair (m.adj _ _ p.2.2.1) (by rw [mem_inter, hood_mem, hood_mem]; exact ⟨p.2.1, (m.sym _ _).trans p.2.2.2⟩)
  choose nx h1 h2 using step
  have ok (p : S) : T v p.1.2 = true ∧ T v (nx p) = true ∧ T p.1.2 (nx p) = true := by
    have := mem_inter.mp ((h2 p).symm ▸ mem_insert_of_mem (mem_singleton_self _) : nx p ∈ hood T v ∩ hood T p.1.2)
    exact ⟨p.2.2.1, hood_mem.mp this.1, hood_mem.mp this.2⟩
  obtain ⟨x, y, xy, e⟩ := card_eq_two.mp (m.adj _ _ hs)
  have hx := mem_inter.mp (e.symm ▸ mem_insert_self x {y} : x ∈ hood T v ∩ hood T s)
  let g : ℕ → S := fun n => Nat.rec ⟨(s, x), hs, hood_mem.mp hx.1, hood_mem.mp hx.2⟩ (fun _ p => ⟨(p.1.2, nx p), ok p⟩) n
  have gs (i : ℕ) : g (i+1) = ⟨((g i).1.2, nx (g i)), ok (g i)⟩ := rfl
  refine ⟨fun i => (g i).1.1, rfl, fun i => (g i).2.1, fun i => ?_, fun i => ?_⟩
  · have := h2 (g i); simp only [gs]; exact this
  · have := h1 (g i); simp only [gs]; exact this
theorem link_cycle (hs : T v s = true) : ∃ f : ℕ → Vertex, f 0 = s ∧ hood T v = (range (dgr T v)).image f ∧ (∀ i < dgr T v, ∀ j < dgr T v, f i = f j → i = j) ∧
    (∀ i, i + 2 < dgr T v → hood T v ∩ hood T (f (i+1)) = {f i, f (i+2)}) ∧ hood T v ∩ hood T (f 0) = {f (dgr T v - 1), f 1} ∧ hood T v ∩ hood T (f (dgr T v - 1)) = {f (dgr T v - 2), f 0} := by
  obtain ⟨f, f0, fv, fc, fn⟩ := link_walk m hs
  have adj (i : ℕ) : T (f (i+1)) (f i) = true ∧ T (f (i+1)) (f (i+2)) = true := by
    constructor
    · exact hood_mem.mp (mem_inter.mp ((fc i).symm ▸ mem_insert_self _ _ : f i ∈ hood T v ∩ hood T (f (i+1)))).2
    · exact hood_mem.mp (mem_inter.mp ((fc i).symm ▸ mem_insert_of_mem (mem_singleton_self _) : f (i+2) ∈ hood T v ∩ hood T (f (i+1)))).2
  have ne1 (i : ℕ) : f i ≠ f (i+1) := (m.distinct (adj i).1).symm
  -- the first repetition
  have rep : ∃ k, ∃ i < k, f k = f i := by
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne ne with h | h
    exacts [⟨j, i, h, e.symm⟩, ⟨i, j, h, e⟩]
  classical
  obtain ⟨k, ⟨i, ik, e⟩, mn⟩ : ∃ k, (∃ i < k, f k = f i) ∧ ∀ l < k, ¬∃ i < l, f l = f i := ⟨Nat.find rep, Nat.find_spec rep, fun l hl => Nat.find_min rep hl⟩
  have inj : ∀ i < k, ∀ j < k, f i = f j → i = j := by
    intro a ha b hb h
    rcases lt_trichotomy a b with l | l | l
    · exact absurd ⟨a, l, h.symm⟩ (mn b hb)
    · exact l
    · exact absurd ⟨b, l, h⟩ (mn a ha)
  have k3 : 3 ≤ k := by
    rcases k with _ | _ | _ | k
    · omega
    · obtain rfl : i = 0 := by omega
      exact absurd e.symm (ne1 0)
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact absurd e.symm (fn 0)
      · exact absurd e.symm (ne1 1)
    · exact Nat.le_add_left 3 k
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have last : f n ∈ hood T v ∩ hood T (f (n+1)) := by rw [mem_inter, hood_mem, hood_mem]; exact ⟨fv n, (adj n).1⟩
  have i0 : i = 0 := by
    by_contra z
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [e, fc j] at last
    simp only [mem_insert, mem_singleton] at last
    rcases last with h | h
    · have := inj n (by omega) j (by omega) h; omega
    · have : n = j + 2 := by
        by_cases c : j + 2 < n + 1
        · exact inj n (by omega) _ c h
        · obtain rfl : n = j + 1 := by omega
          exact absurd h (ne1 (j+1))
      subst this
      exact fn (j+1) e.symm
  subst i0
  have c0 : hood T v ∩ hood T (f 0) = {f n, f 1} := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [← e]; exact last
      · rw [mem_inter, hood_mem, hood_mem]; exact ⟨fv 1, (m.sym _ _).trans (adj 0).1⟩
    · rw [m.adj _ _ (fv 0), card_pair (fun h => by have := inj n (by omega) 1 (by omega) h; omega)]
  have cl : hood T v ∩ hood T (f n) = {f (n-1), f 0} := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [fc j, show j + 2 = j + 1 + 1 from rfl, e]; rfl
  have cm (j : ℕ) (hj : j < n + 1) : ∀ x ∈ hood T v, T (f j) x = true → ∃ i < n + 1, x = f i := by
    intro x hx hx'
    have hm : x ∈ hood T v ∩ hood T (f j) := mem_inter.mpr ⟨hx, hood_mem.mpr hx'⟩
    rcases Nat.eq_zero_or_pos j with rfl | p
    · rw [c0] at hm; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exacts [⟨n, by omega, h⟩, ⟨1, by omega, h⟩]
    · by_cases c : j = n
      · rw [c, cl] at hm; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exacts [⟨n-1, by omega, h⟩, ⟨0, by omega, h⟩]
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        rw [fc l] at hm; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exacts [⟨l, by omega, h⟩, ⟨l+2, by omega, h⟩]
  have im : hood T v = (range (n+1)).image f := by
    ext x; rw [mem_image]
    constructor
    · intro hx
      have := m.link v (fun x => ∃ i < n + 1, x = f i) (fun x y _ hy xy ⟨j, hj, e⟩ => cm j hj y hy (e ▸ xy)) (f 0) (hood_mem.mpr (fv 0)) ⟨0, by omega, rfl⟩ x hx
      obtain ⟨j, hj, e⟩ := this
      exact ⟨j, mem_range.mpr hj, e.symm⟩
    · rintro ⟨j, -, rfl⟩; exact hood_mem.mpr (fv j)
  have dk : dgr T v = n + 1 := by
    unfold dgr; rw [im, card_image_of_injOn (fun a ha b hb h => inj a (by simpa using ha) b (by simpa using hb) h), card_range]
  rw [dk]
  exact ⟨f, f0, im, inj, fun i _ => fc i, c0, cl⟩
end
/-- `f` lists the neighbours of `v` in cyclic order -/
structure Cyc (T : AdjTable) (v : Vertex) (d : ℕ) [NeZero d] (f : Fin d → Vertex) : Prop where
  inj : Function.Injective f
  hood_eq : hood T v = univ.image f
  com : ∀ i, hood T v ∩ hood T (f i) = {f (i - 1), f (i + 1)}
theorem cyc_of {T : AdjTable} (m : Mesh T) {v s : Vertex} (hs : T v s = true) (d : ℕ) [NeZero d] (hd : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) (dv : dgr T v = d) :
    ∃ f : Fin d → Vertex, f 0 = s ∧ Cyc T v d f := by
  obtain ⟨f, f0, h1, h2, h3, h4, h5⟩ := link_cycle m hs
  rw [dv] at h1 h2 h3 h4 h5
  refine ⟨fun i => f i.val, f0, fun i j h => Fin.ext (h2 _ i.isLt _ j.isLt h), ?_, ?_⟩
  · rw [h1]; ext x; simp only [mem_image, mem_range, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨i, e⟩ => ⟨i.val, i.isLt, e⟩⟩
  · rcases hd with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;>
      first | exact h4 | exact h3 0 (by norm_num) | exact h3 1 (by norm_num) | exact h3 2 (by norm_num) | exact h3 3 (by norm_num) | exact h3 4 (by norm_num) | exact h5
end P24.Class
