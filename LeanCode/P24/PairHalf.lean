import P24.PlanAdm

/-! A24: common neighbours of a nonadjacent pair, lower bounds, and part (c). -/

namespace P24.Pair
open Finset CaseGeometry Hull24 Plan
open scoped RealInnerProductSpace
noncomputable section

/-- The product of two unit vectors from their products with a third vector. -/
theorem half {P Q W : V} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) {c : ℝ} (c0 : 0 ≤ c) (h : c ≤ ⟪P, W⟫ + ⟪Q, W⟫) :
    c ^ 2 ≤ (2 + 2 * ⟪P, Q⟫) * ⟪W, W⟫ := by
  have e : ⟪P + Q, P + Q⟫ = 2 + 2 * ⟪P, Q⟫ := by
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, hP, hQ]; ring
  have k := real_inner_mul_inner_self_le (P + Q) W
  rw [e, inner_add_left] at k
  nlinarith

variable {Y : Config} {A : Faceted Y}

theorem mem_com {G : AdjTable} {i j v : Label} : v ∈ com G i j ↔ G i v = true ∧ G j v = true := by
  simp [com, hood]

theorem tri_of (K : Known A) {i j k : Label} (ij : A.tab i j = true) (jk : A.tab j k = true) (ik : A.tab i k = true) :
    Tri A i j k :=
  (tri_iff A K.fac i j k).mpr ⟨K.ne ij, K.ne jk, (K.ne ik).symm, ij, jk, K.sym ik⟩

/-- Two common neighbours: there are also two adjacent ones. -/
theorem adj_pair (K : Known A) (m : Adm A.tab) {i j : Label} (ij : i ≠ j) (no : A.tab i j = false)
    (h : 2 ≤ (com A.tab i j).card) :
    ∃ a b, A.tab a b = true ∧ A.tab i a = true ∧ A.tab i b = true ∧ A.tab j a = true ∧ A.tab j b = true := by
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp h
  rw [mem_com] at ha hb
  by_cases e : A.tab a b = true
  · exact ⟨a, b, e, ha.1, hb.1, ha.2, hb.2⟩
  · obtain ⟨v, hv⟩ := m.square i a j b ij ab ha.1 (K.sym ha.2) hb.2 (K.sym hb.1) no (by simpa using e)
    have k (x : Label) (hx : x ∈ ({i, a, j, b} : Finset Label)) : A.tab v x = true := by
      rw [← hv] at hx; simpa [hood] using hx
    exact ⟨v, a, k a (by simp), K.sym (k i (by simp)), ha.1, K.sym (k j (by simp)), ha.2⟩

theorem two_low (K : Known A) (m : Adm A.tab) {i j : Label} (ij : i ≠ j) (no : A.tab i j = false)
    (h : 2 ≤ (com A.tab i j).card) : -0.501 ≤ prod Y i j := by
  obtain ⟨a, b, ab, ia, ib, ja, jb⟩ := adj_pair K m ij no h
  have side {x : Label} (xa : A.tab x a = true) (xb : A.tab x b = true) : 0.9512 ≤ ⟪Y x, Y a + Y b⟫ := by
    have w := K.weak _ _ _ (tri_of K xa ab xb)
    have p := K.low _ _ xa
    have q := K.low _ _ xb
    rw [inner_add_right]
    unfold prod at *
    rcases w with w | w <;> linarith
  have s := K.sep a b (K.ne ab)
  have e : ⟪Y a + Y b, Y a + Y b⟫ = 2 + 2 * prod Y a b := by
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, K.hy.2, K.hy.2]; unfold prod; ring
  have k := half (K.hy.2 i) (K.hy.2 j) (W := Y a + Y b) (c := 1.9024) (by norm_num) (by linarith [side ia ib, side ja jb])
  rw [e] at k
  change _ ≤ (2 + 2 * prod Y i j) * _ at k
  by_contra! bad
  nlinarith [K.low _ _ ab]

/-- Part (c). -/
theorem outer_low (hy : admissible Y) {i j k l : Label} (e : prod Y i j ≤ 0.54) (ik : 0.54 ≤ prod Y i k)
    (jk : 0.54 ≤ prod Y j k) (il : 0.54 ≤ prod Y i l) (jl : 0.54 ≤ prod Y j l) : -0.243 < prod Y k l := by
  have n : ⟪Y i + Y j, Y i + Y j⟫ = 2 + 2 * prod Y i j := by
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, hy.2, hy.2]; unfold prod; ring
  have k := half (hy.2 k) (hy.2 l) (W := Y i + Y j) (c := 2.16) (by norm_num) (by
    rw [inner_add_right, inner_add_right, real_inner_comm (Y i), real_inner_comm (Y j), real_inner_comm (Y i) (Y l),
      real_inner_comm (Y j) (Y l)]
    unfold prod at *; linarith)
  rw [n] at k
  change _ ≤ (2 + 2 * prod Y _ _) * _ at k
  by_contra! bad
  have p : 0 ≤ 2 + 2 * prod Y i j := by rw [← n]; exact real_inner_self_nonneg
  nlinarith

/-- Three common neighbours: the pair is opposite at a vertex of degree 4. -/
theorem centre (K : Known A) (m : Adm A.tab) {i j : Label} (ij : i ≠ j) (no : A.tab i j = false)
    (h : (com A.tab i j).card = 3) : ∃ v a b, a ≠ b ∧ A.tab a b = false ∧ hood A.tab v = {i, a, j, b} := by
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.mp h
  have mem (x : Label) (hx : x ∈ ({a, b, c} : Finset Label)) : A.tab i x = true ∧ A.tab j x = true := by
    rw [← e] at hx; exact mem_com.mp hx
  have ha := mem a (by simp)
  have hb := mem b (by simp)
  have hc := mem c (by simp)
  have sq {x y : Label} (xy : x ≠ y) (hx : A.tab i x = true ∧ A.tab j x = true) (hy : A.tab i y = true ∧ A.tab j y = true)
      (n : A.tab x y = false) : ∃ v a b, a ≠ b ∧ A.tab a b = false ∧ hood A.tab v = {i, a, j, b} := by
    obtain ⟨v, hv⟩ := m.square i x j y ij xy hx.1 (K.sym hx.2) hy.2 (K.sym hy.1) no n
    exact ⟨v, x, y, xy, n, hv⟩
  by_cases h1 : A.tab a b = true
  · by_cases h2 : A.tab a c = true
    · by_cases h3 : A.tab b c = true
      · exfalso
        have two := A.two_incident K.hy (by norm_num : (0:ℝ) ≤ 0.84) K.cap K.fac a b h1
        have t (x : Label) (ax : A.tab a x = true) (bx : A.tab b x = true) : triangle A.mask a b x :=
          ⟨ab, K.ne bx, (K.ne ax).symm, h1, bx, K.sym ax⟩
        have sub : ({i, j, c} : Finset Label) ⊆ univ.filter fun x => triangle A.mask a b x := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases hx with rfl | rfl | rfl
          · exact t _ (K.sym ha.1) (K.sym hb.1)
          · exact t _ (K.sym ha.2) (K.sym hb.2)
          · exact t _ h2 h3
        have := (card_le_card sub).trans_eq two
        rw [card_eq_three.mpr ⟨i, j, c, ij, K.ne hc.1, K.ne hc.2, rfl⟩] at this
        omega
      · exact sq bc hb hc (by simpa using h3)
    · exact sq ac ha hc (by simpa using h2)
  · exact sq ab ha hb (by simpa using h1)

end
end P24.Pair
