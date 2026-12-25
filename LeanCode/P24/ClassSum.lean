import P24.ClassLink
import P24.ClassCom
/-! # A33: the score as a sum over the vertices -/
namespace P24.Class
open Finset P24.Walk P24.Hull24
section
variable {T : AdjTable} (A : Adm T)
include A
/-- opposite neighbours of a vertex of degree 4 have two further common neighbours -/
theorem four_com {v x z : Vertex} (h4 : dgr T v = 4) (hx : T v x = true) (hz : T v z = true) (xz : x ≠ z) (n : T x z = false) :
    ∃ p q, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ p ∈ hood T x ∩ hood T z ∧ q ∈ hood T x ∩ hood T z := by
  have m := A.mesh
  obtain ⟨f, f0, C⟩ := cyc_of m hx 4 (.inl rfl) h4
  have im : z ∈ univ.image f := by rw [← C.hood_eq]; exact hood_mem.mpr hz
  obtain ⟨i, -, e⟩ := mem_image.mp im
  have c0 := C.com 0
  have nx (j : Fin 4) (hj : j = 0 - 1 ∨ j = 0 + 1) : f j ∈ hood T v ∩ hood T x := by
    rw [← f0, c0]; rcases hj with rfl | rfl <;> simp
  have i2 : i = 2 := by
    fin_cases i
    · exact absurd (f0.symm.trans e) xz
    · have := (mem_inter.mp (nx 1 (.inr rfl))).2; rw [hood_mem, show f 1 = z from e, n] at this; exact absurd this (by simp)
    · rfl
    · have := (mem_inter.mp (nx 3 (.inl rfl))).2; rw [hood_mem, show f 3 = z from e, n] at this; exact absurd this (by simp)
  subst i2
  have c2 := C.com 2
  rw [e] at c2
  have nz (j : Fin 4) (hj : j = 2 - 1 ∨ j = 2 + 1) : f j ∈ hood T v ∩ hood T z := by
    rw [c2]; rcases hj with rfl | rfl <;> simp
  have nv (j : Fin 4) : f j ≠ v := fun e => by
    have : f j ∈ hood T v := by rw [C.hood_eq]; exact mem_image_of_mem _ (mem_univ _)
    rw [e, hood_mem, m.loop] at this; exact absurd this (by simp)
  refine ⟨f 1, f 3, fun h => absurd (C.inj h) (by decide), nv _, nv _, ?_, ?_⟩
  · exact mem_inter.mpr ⟨(mem_inter.mp (nx 1 (.inr rfl))).2, (mem_inter.mp (nz 1 (.inl rfl))).2⟩
  · exact mem_inter.mpr ⟨(mem_inter.mp (nx 3 (.inl rfl))).2, (mem_inter.mp (nz 3 (.inr rfl))).2⟩
def hiM (T : AdjTable) (v : Vertex) : ℕ := if dgr T v = 4 then 3 else 2
def loM (T : AdjTable) (v : Vertex) : ℕ := if dgr T v = 4 then 2 else 0
/-- the share of a nonadjacent pair `x z` at its common neighbours -/
theorem pair_local {x z : Vertex} (xz : x ≠ z) (n : T x z = false) (P : ℕ → ℤ) :
    ∑ v ∈ hood T x ∩ hood T z, (((hood T v ∩ (hood T x ∩ hood T z)).card : ℤ) * (P (hiM T v) - P (loM T v)) + if hood T v ∩ (hood T x ∩ hood T z) = ∅ then 2 * (P 1 - P 0) else 0) =
      2 * (P (hood T x ∩ hood T z).card - P 0) := by
  have m := A.mesh
  have le := com_le A xz n
  set K := hood T x ∩ hood T z with hK
  have K1 {v : Vertex} (h : v ∈ K) : T v x = true ∧ T v z = true := by
    rw [hK, mem_inter, hood_mem, hood_mem] at h; exact ⟨(m.sym _ _).trans h.1, (m.sym _ _).trans h.2⟩
  have self (v : Vertex) : v ∉ hood T v := by rw [hood_mem, m.loop]; simp
  have c : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
  rcases c with c | c | c | c
  · rw [card_eq_zero.mp c]; simp
  · obtain ⟨v, hv⟩ := card_eq_one.mp c
    rw [hv, sum_singleton, inter_singleton_of_notMem (self v)]; simp
  · obtain ⟨v, w, vw, hv⟩ := card_eq_two.mp c
    have vK : v ∈ K := by rw [hv]; simp
    have wK : w ∈ K := by rw [hv]; simp
    have av : T v w = true := by
      by_contra k
      obtain ⟨u, h1, h2, h3, h4, h5⟩ := open_pair A vw (by simpa using k) xz n (K1 vK).1 (K1 wK).1 (K1 vK).2 (K1 wK).2
      have uK : u ∈ K := by
        have : u ∈ hood T v ∩ hood T w := by rw [h2]; simp
        have ux : T u x = true := by rw [← hood_mem, h1]; simp
        have uz : T u z = true := by rw [← hood_mem, h1]; simp
        rw [hK, mem_inter, hood_mem, hood_mem]; exact ⟨(m.sym _ _).trans ux, (m.sym _ _).trans uz⟩
      have nu : ∀ i ∈ K, T u i = true := fun i hi => by
        rw [hv] at hi; simp only [mem_insert, mem_singleton] at hi
        rw [← hood_mem, h1]; rcases hi with rfl | rfl <;> simp
      have := nu u uK; rw [m.loop] at this; exact absurd this (by simp)
    have d4 {u : Vertex} (hu : u ∈ K) : dgr T u ≠ 4 := fun h4 => by
      obtain ⟨p, q, pq, pu, qu, hp, hq⟩ := four_com A h4 (K1 hu).1 (K1 hu).2 xz n
      have : ({u, p, q} : Finset Vertex) ⊆ K := by
        intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl; exacts [hu, hp, hq]
      have := card_le_card this
      rw [card_insert_of_notMem (by simp [pu.symm, qu.symm]), card_pair pq] at this; omega
    have iv : hood T v ∩ {v, w} = {w} := by
      rw [inter_insert_of_notMem (self v)]
      exact inter_singleton_of_mem (hood_mem.mpr av)
    have iw : hood T w ∩ {v, w} = {v} := by
      rw [pair_comm, inter_insert_of_notMem (self w)]
      exact inter_singleton_of_mem (hood_mem.mpr ((m.sym _ _).trans av))
    rw [c, hv, sum_pair vw, iv, iw]
    simp only [hiM, loM, if_neg (d4 vK), if_neg (d4 wK), card_singleton, singleton_ne_empty, if_false]
    push_cast; ring
  · obtain ⟨v, hv, w, hw, vw, nvw⟩ : ∃ v ∈ K, ∃ w ∈ K, v ≠ w ∧ T v w = false := by
      by_contra no
      have := clique_pair A (v := x) (K := K) inter_subset_left fun i hi j hj ij => by
        by_contra k; exact no ⟨i, hi, j, hj, ij, by simpa using k⟩
      omega
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := open_pair A vw nvw xz n (K1 hv).1 (K1 hw).1 (K1 hv).2 (K1 hw).2
    have uu (i : Vertex) : T u i = true ↔ i = v ∨ i = x ∨ i = w ∨ i = z := by rw [← hood_mem, h1]; simp
    have uK : u ∈ K := by rw [hK, mem_inter, hood_mem, hood_mem]; exact ⟨(m.sym _ _).trans ((uu x).mpr (by simp)), (m.sym _ _).trans ((uu z).mpr (by simp))⟩
    have uv : T u v = true := (uu v).mpr (by simp)
    have uw : T u w = true := (uu w).mpr (by simp)
    have neu : u ≠ v := m.distinct uv
    have neu' : u ≠ w := m.distinct uw
    have eK : K = {u, v, w} := by
      symm; apply eq_of_subset_of_card_le
      · intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl; exacts [uK, hv, hw]
      · rw [c, card_insert_of_notMem (by simp [neu, neu']), card_pair vw]
    have dv : dgr T v ≠ 4 := A.four _ _ uv h5
    have dw : dgr T w ≠ 4 := A.four _ _ uw h5
    have iu : hood T u ∩ {u, v, w} = {v, w} := by
      ext i; simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, rfl | h⟩
        · rw [m.loop] at h; exact absurd h (by simp)
        · exact h
      · rintro (rfl | rfl); exacts [⟨uv, .inr (.inl rfl)⟩, ⟨uw, .inr (.inr rfl)⟩]
    have iv : hood T v ∩ {u, v, w} = {u} := by
      ext i; simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl⟩
        · rfl
        · rw [m.loop] at h; exact absurd h (by simp)
        · rw [nvw] at h; exact absurd h (by simp)
      · rintro rfl; exact ⟨(m.sym _ _).trans uv, .inl rfl⟩
    have iw : hood T w ∩ {u, v, w} = {u} := by
      ext i; simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl⟩
        · rfl
        · rw [m.sym, nvw] at h; exact absurd h (by simp)
        · rw [m.loop] at h; exact absurd h (by simp)
      · rintro rfl; exact ⟨(m.sym _ _).trans uw, .inl rfl⟩
    rw [c, eK, sum_insert (by simp [neu, neu']), sum_pair vw, iu, iv, iw, card_pair vw]
    simp only [hiM, loM, if_pos (show dgr T u = 4 from h5), if_neg dv, if_neg dw, card_singleton, singleton_ne_empty, if_false, (insert_nonempty v {w}).ne_empty]
    push_cast; ring
/-- `x z` have distance 3 in the link of `v` -/
def Far (T : AdjTable) (v x z : Vertex) : Prop := T v x = true ∧ T v z = true ∧ x ≠ z ∧ T x z = false ∧ hood T v ∩ (hood T x ∩ hood T z) = ∅
instance (T : AdjTable) (v x z : Vertex) : Decidable (Far T v x z) := by unfold Far; infer_instance
def total (T : AdjTable) (P : ℕ → Vertex → Vertex → ℤ) (F : Vertex → Vertex → Vertex → ℤ) : ℤ :=
  ∑ i, ∑ j, if i = j then 0 else if T i j = true then ∑ k ∈ hood T i ∩ hood T j, F k i j else P (hood T i ∩ hood T j).card i j
/-- the share of the vertex `v` in twice the score -/
def share (T : AdjTable) (P : ℕ → Vertex → Vertex → ℤ) (F : Vertex → Vertex → Vertex → ℤ) (v : Vertex) : ℤ :=
  ∑ b ∈ hood T v, (2 * ∑ p ∈ hood T v ∩ hood T b, F v p b - 2 * P 0 v b +
    ∑ p ∈ hood T v ∩ hood T b, ∑ q ∈ hood T v ∩ hood T b, if p = q then 0 else P (hiM T v) p q - P (loM T v) p q) +
  2 * ∑ x, ∑ z, if Far T v x z then P 1 x z - P 0 x z else 0
omit A in
theorem swap4 (g : Vertex → Vertex → Vertex → Vertex → ℤ) : ∑ v, ∑ b, ∑ p, ∑ q, g v b p q = ∑ p, ∑ q, ∑ v, ∑ b, g v b p q := by
  calc _ = ∑ v, ∑ p, ∑ b, ∑ q, g v b p q := sum_congr rfl fun v _ => sum_comm
    _ = ∑ p, ∑ v, ∑ b, ∑ q, g v b p q := sum_comm
    _ = ∑ p, ∑ v, ∑ q, ∑ b, g v b p q := sum_congr rfl fun p _ => sum_congr rfl fun v _ => sum_comm
    _ = _ := sum_congr rfl fun p _ => sum_comm
theorem total_share (P : ℕ → Vertex → Vertex → ℤ) (F : Vertex → Vertex → Vertex → ℤ) :
    2 * total T P F = ∑ v, share T P F v + 2 * ∑ i, ∑ j, P 0 i j - 2 * ∑ i, P 0 i i := by
  have m := A.mesh
  have on {f : Vertex → ℤ} (s : Finset Vertex) : ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by rw [sum_ite_mem, univ_inter]
  have onh (v : Vertex) {f : Vertex → ℤ} : ∑ i ∈ hood T v, f i = ∑ i, if T v i = true then f i else 0 := by rw [on]; simp only [hood_mem]
  have onc (v b : Vertex) {f : Vertex → ℤ} : ∑ i ∈ hood T v ∩ hood T b, f i = ∑ i, if T v i = true ∧ T b i = true then f i else 0 := by rw [on]; simp only [mem_inter, hood_mem]
  -- the pairs at the common neighbours
  let φ (v p q : Vertex) : ℤ := P (hiM T v) p q - P (loM T v) p q
  have e1 : ∑ v, ∑ b ∈ hood T v, ∑ p ∈ hood T v ∩ hood T b, ∑ q ∈ hood T v ∩ hood T b, (if p = q then 0 else φ v p q) + 2 * ∑ v, ∑ x, ∑ z, (if Far T v x z then P 1 x z - P 0 x z else 0) =
      2 * ∑ x, ∑ z, if x = z ∨ T x z = true then 0 else P (hood T x ∩ hood T z).card x z - P 0 x z := by
    have h1 : ∑ v, ∑ b ∈ hood T v, ∑ p ∈ hood T v ∩ hood T b, ∑ q ∈ hood T v ∩ hood T b, (if p = q then 0 else φ v p q) =
        ∑ p, ∑ q, ∑ v, ∑ b, if (T v b = true ∧ (T v p = true ∧ T b p = true) ∧ T v q = true ∧ T b q = true) ∧ p ≠ q then φ v p q else 0 := by
      rw [← swap4]
      refine sum_congr rfl fun v _ => ?_
      rw [onh]; refine sum_congr rfl fun b _ => ?_
      by_cases k : T v b = true
      · rw [if_pos k, onc]; refine sum_congr rfl fun p _ => ?_
        by_cases k' : T v p = true ∧ T b p = true
        · rw [if_pos k', onc]; refine sum_congr rfl fun q _ => ?_
          by_cases k'' : T v q = true ∧ T b q = true <;> by_cases pq : p = q <;> simp [k, k', k'', pq]
        · rw [if_neg k']; symm; exact sum_eq_zero fun q _ => if_neg fun h => k' h.1.2.1
      · rw [if_neg k]; symm; exact sum_eq_zero fun p _ => sum_eq_zero fun q _ => if_neg fun h => k h.1.1
    have h2 : ∑ v, ∑ x, ∑ z, (if Far T v x z then P 1 x z - P 0 x z else 0) = ∑ x, ∑ z, ∑ v, if Far T v x z then P 1 x z - P 0 x z else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    rw [h1, h2, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases k : x = z ∨ T x z = true
    · rw [if_pos k, sum_eq_zero, sum_eq_zero]
      · rfl
      · intro v _; apply if_neg; rintro ⟨-, -, h1, h2, -⟩; rcases k with k | k; exacts [h1 k, by rw [h2] at k; exact absurd k (by simp)]
      · intro v _; apply sum_eq_zero; intro b _; apply if_neg; rintro ⟨⟨h1, ⟨h2, h3⟩, h4, h5⟩, h6⟩
        rcases k with k | k
        · exact h6 k
        · have : ({x, z} : Finset Vertex) = hood T v ∩ hood T b := by
            apply eq_of_subset_of_card_le
            · intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_inter, hood_mem, hood_mem]; rcases hi with rfl | rfl; exacts [⟨h2, h3⟩, ⟨h4, h5⟩]
            · rw [m.adj _ _ h1, card_pair h6]
          rw [opp_free A h1 this.symm h6] at k; exact absurd k (by simp)
    · rw [if_neg k]
      obtain ⟨xz, n⟩ := not_or.mp k
      have n : T x z = false := by simpa using n
      rw [← pair_local A xz n fun k => P k x z, mul_sum, ← sum_add_distrib]
      symm; rw [on]
      refine sum_congr rfl fun v _ => ?_
      by_cases vK : v ∈ hood T x ∩ hood T z
      · have vK' := vK
        rw [mem_inter, hood_mem, hood_mem, m.sym, m.sym z] at vK'
        rw [if_pos vK]
        congr 1
        · rw [← sum_filter, sum_const, nsmul_eq_mul]
          congr 3
          ext b; rw [mem_inter, mem_inter, hood_mem, hood_mem, hood_mem, mem_filter]
          simp only [mem_univ, true_and, vK', xz, ne_eq, not_false_iff, and_true, m.sym b]
        · by_cases e : hood T v ∩ (hood T x ∩ hood T z) = ∅
          · rw [if_pos e, if_pos ⟨vK'.1, vK'.2, xz, n, e⟩]
          · rw [if_neg e, if_neg (fun h => e h.2.2.2.2)]; rfl
      · rw [if_neg vK, if_neg, sum_eq_zero]
        · rfl
        · intro b _; apply if_neg; rintro ⟨⟨-, ⟨h2, -⟩, h4, -⟩, -⟩
          exact vK (mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans h2), hood_mem.mpr ((m.sym _ _).trans h4)⟩)
        · rintro ⟨h2, h4, -⟩
          exact vK (mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans h2), hood_mem.mpr ((m.sym _ _).trans h4)⟩)
  -- the faces
  have e2 : ∑ v, ∑ b ∈ hood T v, ∑ p ∈ hood T v ∩ hood T b, F v p b = ∑ i, ∑ j, if T i j = true then ∑ k ∈ hood T i ∩ hood T j, F k i j else 0 := by
    have l : ∑ v, ∑ b ∈ hood T v, ∑ p ∈ hood T v ∩ hood T b, F v p b = ∑ v, ∑ b, ∑ p, if T v b = true ∧ T v p = true ∧ T b p = true then F v p b else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [onh]; refine sum_congr rfl fun b _ => ?_
      by_cases k : T v b = true
      · rw [if_pos k, onc]; refine sum_congr rfl fun p _ => ?_; simp only [k, true_and]
      · rw [if_neg k]; symm; exact sum_eq_zero fun p _ => if_neg fun h => k h.1
    have r : (∑ i, ∑ j, if T i j = true then ∑ k ∈ hood T i ∩ hood T j, F k i j else 0) = ∑ i, ∑ j, ∑ k, if T k j = true ∧ T k i = true ∧ T j i = true then F k i j else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases k : T i j = true
      · rw [if_pos k, onc]; refine sum_congr rfl fun p _ => ?_
        rw [m.sym i p, m.sym j p, m.sym j i]
        simp only [k, and_true]; simp only [and_comm]
      · rw [if_neg k]; symm; exact sum_eq_zero fun p _ => if_neg fun h => k ((m.sym _ _).trans h.2.2)
    rw [l, r]
    calc _ = ∑ v, ∑ p, ∑ b, _ := sum_congr rfl fun v _ => sum_comm
      _ = ∑ p, ∑ v, ∑ b, _ := sum_comm
      _ = _ := sum_congr rfl fun p _ => sum_comm
  have e3 : ∑ v, ∑ b ∈ hood T v, P 0 v b = ∑ i, ∑ j, if T i j = true then P 0 i j else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [onh]
  have e4 : total T P F = (∑ i, ∑ j, if T i j = true then ∑ k ∈ hood T i ∩ hood T j, F k i j else 0) +
      (∑ x, ∑ z, if x = z ∨ T x z = true then 0 else P (hood T x ∩ hood T z).card x z - P 0 x z) + ∑ i, ∑ j, P 0 i j - ∑ i, P 0 i i - ∑ i, ∑ j, if T i j = true then P 0 i j else 0 := by
    unfold total
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have d : P 0 i i = ∑ j, if i = j then P 0 i j else 0 := by rw [sum_ite_eq]; simp
    rw [d, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases ij : i = j
    · subst ij; rw [if_pos rfl, if_neg (by rw [m.loop]; simp), if_pos (.inl rfl), if_pos rfl, if_neg (by rw [m.loop]; simp)]; ring
    · by_cases k : T i j = true
      · simp only [ij, k, if_true, if_false, or_true]; ring
      · have o : ¬(i = j ∨ T i j = true) := not_or.mpr ⟨ij, k⟩
        simp only [if_neg ij, if_neg k, if_neg o]; ring
  have e5 : ∑ v, share T P F v = 2 * ∑ v, ∑ b ∈ hood T v, ∑ p ∈ hood T v ∩ hood T b, F v p b - 2 * ∑ v, ∑ b ∈ hood T v, P 0 v b +
      (∑ v, ∑ b ∈ hood T v, ∑ p ∈ hood T v ∩ hood T b, ∑ q ∈ hood T v ∩ hood T b, (if p = q then 0 else φ v p q) + 2 * ∑ v, ∑ x, ∑ z, (if Far T v x z then P 1 x z - P 0 x z else 0)) := by
    unfold share
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, φ]
    ring
  rw [e5, e1, e2, e3, e4]; ring
end
end P24.Class
