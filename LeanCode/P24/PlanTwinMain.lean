import P24.PlanStar
import P24.PlanTwinLow

/-! S21 (A19): two vertices of degree 4 are not adjacent. -/

namespace P24.Plan.Twin
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
set_option maxRecDepth 10000

/-! ## The faces at a vertex of degree 4 -/
section
variable {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y 0.84) (f : faces A.mask ⊆ A.tiles)
include hy cap f

theorem thirds {i a x y : Label} (tx : triangle A.mask i a x) (ty : triangle A.mask i a y) (xy : x ≠ y) :
    (univ.filter fun k => triangle A.mask i a k) = {x, y} := by
  have cnt := A.two_incident hy (by norm_num : (0:ℝ) ≤ 0.84) cap f i a tx.2.2.2.1
  symm
  apply eq_of_subset_of_card_le
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [tx, ty]
  · rw [cnt, card_pair xy]

theorem star4 {i j a1 a2 : Label} (d : deg A.tab i = 4) (t1 : triangle A.mask i j a1) (t2 : triangle A.mask i j a2) (ne : a1 ≠ a2) :
    ∃ b, triangle A.mask i b a1 ∧ triangle A.mask i b a2 ∧ b ≠ j ∧ (∀ x, A.tab i x = true ↔ x = j ∨ x = a1 ∨ x = a2 ∨ x = b) ∧
      A.tab a1 a2 = false := by
  have ea {k : Label} (t : triangle A.mask i j k) : A.tab i k = true := (A.mask_sym ..).trans t.2.2.2.2.2
  have h3 : ({j, a1, a2} : Finset Label).card = 3 := by
    rw [card_insert_of_notMem (by simp [t1.2.1, t2.2.1]), card_pair ne]
  have sub : ({j, a1, a2} : Finset Label) ⊆ Hull24.hood A.tab i := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact t1.2.2.2.1
    · exact ea t1
    · exact ea t2
  have hc : (Hull24.hood A.tab i \ {j, a1, a2}).card = 1 := by
    rw [card_sdiff_of_subset sub, h3]; change deg A.tab i - 3 = 1; omega
  obtain ⟨b, hb⟩ := card_eq_one.mp hc
  have bm : b ∈ Hull24.hood A.tab i \ {j, a1, a2} := hb ▸ mem_singleton_self b
  obtain ⟨b1, b2⟩ := mem_sdiff.mp bm
  have eb : A.tab i b = true := (mem_filter.mp b1).2
  simp only [mem_insert, mem_singleton, not_or] at b2
  have all (x : Label) : A.tab i x = true ↔ x = j ∨ x = a1 ∨ x = a2 ∨ x = b := by
    constructor
    · intro hx
      by_contra! n
      have : x ∈ Hull24.hood A.tab i \ {j, a1, a2} := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, by simp [n.1, n.2.1, n.2.2.1]⟩
      rw [hb, mem_singleton] at this
      exact n.2.2.2 this
    · rintro (rfl | rfl | rfl | rfl)
      · exact t1.2.2.2.1
      · exact ea t1
      · exact ea t2
      · exact eb
  have cnt := A.two_incident hy (by norm_num : (0:ℝ) ≤ 0.84) cap f i b eb
  obtain ⟨x, y, xy, set2⟩ := card_eq_two.mp cnt
  have pick {x : Label} (t : triangle A.mask i b x) : x = a1 ∨ x = a2 := by
    rcases (all x).mp ((A.mask_sym ..).trans t.2.2.2.2.2) with h | h | h | h
    · subst h
      have : b ∈ (univ.filter fun k => triangle A.mask i x k) := mem_filter.mpr ⟨mem_univ _, triangle_swap A t⟩
      rw [thirds A hy cap f t1 t2 ne] at this
      simp only [mem_insert, mem_singleton] at this
      exact absurd this (by simp [b2.2.1, b2.2.2])
    · exact .inl h
    · exact .inr h
    · exact absurd h.symm t.2.1
  have tx : triangle A.mask i b x := (mem_filter.mp (set2 ▸ mem_insert_self x _)).2
  have ty : triangle A.mask i b y := (mem_filter.mp (set2 ▸ mem_insert_of_mem (mem_singleton_self y))).2
  have both : triangle A.mask i b a1 ∧ triangle A.mask i b a2 := by
    rcases pick tx with h | h <;> rcases pick ty with k | k <;> subst h <;> subst k
    · exact absurd rfl xy
    · exact ⟨tx, ty⟩
    · exact ⟨ty, tx⟩
    · exact absurd rfl xy
  refine ⟨b, both.1, both.2, b2.1, all, ?_⟩
  by_contra e
  have e : A.tab a1 a2 = true := by simpa using e
  have t12 : triangle A.mask i a1 a2 := ⟨t1.2.2.1.symm, ne, t2.2.2.1, ea t1, e, t2.2.2.2.2.2⟩
  have : a2 ∈ (univ.filter fun k => triangle A.mask i a1 k) := mem_filter.mpr ⟨mem_univ _, t12⟩
  rw [thirds A hy cap f (triangle_swap A t1) (triangle_swap A both.1) (Ne.symm b2.1)] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h
  · exact t2.2.1 h.symm
  · exact b2.2.2 h.symm

/-- The angle at `p` between `x` and `y`. -/
def th (Y : Config) (p x y : Label) : ℝ := angle (prod Y x y) (prod Y p x) (prod Y p y)
omit A hy cap f in
theorem th_comm (Y : Config) (p x y : Label) : th Y p x y = th Y p y x := by
  unfold th angle prod
  rw [real_inner_comm, mul_comm ⟪Y p, Y x⟫, mul_comm (1 - ⟪Y p, Y x⟫ ^ 2)]

theorem angles4 {i j a1 a2 b : Label} (t1 : triangle A.mask i j a1) (t2 : triangle A.mask i j a2) (ne : a1 ≠ a2)
    (s1 : triangle A.mask i b a1) (s2 : triangle A.mask i b a2) (bj : b ≠ j)
    (all : ∀ x, A.tab i x = true ↔ x = j ∨ x = a1 ∨ x = a2 ∨ x = b) :
    th Y i j a1 + th Y i j a2 + th Y i b a1 + th Y i b a2 = 2 * Real.pi := by
  have S := angle_sum2 A hy cap f i
  have inner {a x y : Label} (tx : triangle A.mask i a x) (ty : triangle A.mask i a y) (xy : x ≠ y) :
      ∑ c, (T3 A i a c : ℝ) * th Y i a c = th Y i a x + th Y i a y := by
    have e : ∀ c, (T3 A i a c : ℝ) * th Y i a c = if triangle A.mask i a c then th Y i a c else 0 := fun c => by
      unfold T3; split_ifs <;> simp
    simp_rw [e]
    rw [← sum_filter, thirds A hy cap f tx ty xy, sum_pair xy]
  have out : ∀ a, a ∉ ({j, a1, a2, b} : Finset Label) → ∑ c, (T3 A i a c : ℝ) * th Y i a c = 0 := by
    intro a ha
    refine sum_eq_zero fun c _ => ?_
    have : T3 A i a c = 0 := if_neg fun t => ha (by have := (all a).mp t.2.2.2.1; simpa using this)
    rw [this]; simp
  change (∑ a, ∑ c, (T3 A i a c : ℝ) * th Y i a c) = _ at S
  rw [← sum_subset (subset_univ {j, a1, a2, b}) (fun a _ ha => out a ha)] at S
  rw [sum_insert (by simp [t1.2.1, t2.2.1, bj.symm]), sum_insert (by simp [ne, s1.2.1.symm]), sum_insert (by simp [s2.2.1.symm]),
    sum_singleton, inner t1 t2 ne, inner (triangle_swap A t1) (triangle_swap A s1) bj.symm,
    inner (triangle_swap A t2) (triangle_swap A s2) bj.symm, inner s1 s2 ne, th_comm Y i a1 j, th_comm Y i a1 b,
    th_comm Y i a2 j, th_comm Y i a2 b] at S
  linarith
end

/-! ## The two kinds of faces -/
section
variable {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y 0.84) (f : faces A.mask ⊆ A.tiles)
  (sep : ∀ i j, i ≠ j → prod Y i j < 0.811)
  (one : ∀ i j k, Tri A i j k → 0.54 ≤ prod Y i j ∨ 0.54 ≤ prod Y i k)
include hy cap f sep one

theorem facts {p x y : Label} (t : triangle A.mask p x y) :
    (0.4112 < prod Y p x ∧ prod Y p x < 0.811) ∧ (0.4112 < prod Y p y ∧ prod Y p y < 0.811) ∧ (0.4112 < prod Y x y ∧ prod Y x y < 0.811) ∧
      (0.54 ≤ prod Y p x ∨ 0.54 ≤ prod Y p y) ∧ (0.54 ≤ prod Y p x ∨ 0.54 ≤ prod Y x y) ∧ (0.54 ≤ prod Y p y ∨ 0.54 ≤ prod Y x y) ∧
      -(1 / 2) ≤ (prod Y x y - prod Y p x * prod Y p y) / Real.sqrt ((1 - prod Y p x ^ 2) * (1 - prod Y p y ^ 2)) := by
  have sym (a b : Label) : prod Y a b = prod Y b a := real_inner_comm _ _
  refine ⟨⟨edge_low A hy cap t.2.2.2.1, sep _ _ t.1⟩, ⟨edge_low A hy cap ((A.mask_sym ..).trans t.2.2.2.2.2), sep _ _ t.2.2.1.symm⟩,
    ⟨edge_low A hy cap t.2.2.2.2.1, sep _ _ t.2.1⟩, one _ _ _ ((tri_iff A f ..).mpr t), ?_, ?_,
    corner_cos A hy cap sep ((tri_iff A f ..).mpr t)⟩
  · have := one x p y ((tri_iff A f x p y).mpr (triangle_swap A ⟨t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩))
    rwa [sym x p] at this
  · have := one y p x ((tri_iff A f y p x).mpr ⟨t.2.2.1, t.1, t.2.1, t.2.2.2.2.2, t.2.2.2.1, t.2.2.2.2.1⟩)
    rwa [sym y p, sym y x] at this

theorem face0 {i j a : Label} (t : triangle A.mask i j a) :
    (C0 : ℝ) / 2 ^ 20 < (1 / 2 * gk rows 0 1 (prod Y i a) + ev sp (prod Y i a) / 2 ^ 26) +
      (1 / 2 * gk rows 0 1 (prod Y j a) + ev sp (prod Y j a) / 2 ^ 26) + 1 / 2 * gk rows 0 0 (prod Y i j) +
      Fi / 2 ^ 16 * ((Real.pi / 2 - th Y i j a) + (Real.pi / 2 - th Y j i a)) := by
  have sym (a b : Label) : prod Y a b = prod Y b a := real_inner_comm _ _
  obtain ⟨p1, p2, p3, w1, w2, w3, c1⟩ := facts A hy cap f sep one (triangle_swap A t)
  have t' : triangle A.mask j a i := ⟨t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩
  obtain ⟨-, -, -, -, -, -, c2⟩ := facts A hy cap f sep one t'
  have := low0 p1.1 p1.2 (sym a j ▸ p3.1) (sym a j ▸ p3.2) p2.1 p2.2 (sym a j ▸ w2) w1 (sym a j ▸ w3.symm) (sym a j ▸ c1)
    (by rw [sym j i, sym a i] at c2; exact c2)
  rw [th_comm Y i j a, th_comm Y j i a, th, th, sym a j, sym a i, sym j i]
  exact this

theorem face1 {p a b : Label} (t : triangle A.mask p b a) :
    (C1 : ℝ) / 2 ^ 20 < (1 / 2 * gk rows 0 1 (prod Y p a) - ev sp (prod Y p a) / 2 ^ 26) + 1 / 2 * gk rows 0 2 (prod Y p b) +
      gk rows 1 2 (prod Y a b) + Fi / 2 ^ 16 * (Real.pi / 2 - th Y p b a) := by
  obtain ⟨p1, p2, p3, w1, w2, w3, c1⟩ := facts A hy cap f sep one (triangle_swap A t)
  have s := (supported A hy cap ((tri_iff A f p a b).mpr (triangle_swap A t))).2
  rw [th_comm Y p b a]
  refine low1 p1.1 p1.2 p2.1 p2.2 p3.1 p3.2 w1 w2 w3 c1 ?_
  unfold gram3 at s
  norm_num at s
  linarith
end

/-! ## The energy of six vertices and the other 18 -/

theorem six_sum {i j a1 a2 b1 b2 : Label} (F : Label → ℝ) (h : ({i, j, a1, a2, b1, b2} : Finset Label).card = 6) :
    ∑ x, F x = F i + F j + F a1 + F a2 + F b1 + F b2 + ∑ x ∈ univ \ {i, j, a1, a2, b1, b2}, F x := by
  have ins {x : Label} {s : Finset Label} {n : ℕ} (h : (insert x s).card = n + 1) (hs : s.card ≤ n) : x ∉ s ∧ s.card = n := by
    by_cases m : x ∈ s
    · rw [insert_eq_of_mem m] at h; omega
    · rw [card_insert_of_notMem m] at h; exact ⟨m, by omega⟩
  have c5 : ({j, a1, a2, b1, b2} : Finset Label).card ≤ 5 := card_le_five
  have c4 : ({a1, a2, b1, b2} : Finset Label).card ≤ 4 := card_le_four
  have c3 : ({a2, b1, b2} : Finset Label).card ≤ 3 := card_le_three
  have c2 : ({b1, b2} : Finset Label).card ≤ 2 := card_le_two
  obtain ⟨n1, h⟩ := ins h c5
  obtain ⟨n2, h⟩ := ins h c4
  obtain ⟨n3, h⟩ := ins h c3
  obtain ⟨n4, h⟩ := ins h c2
  obtain ⟨n5, h⟩ := ins h (by simp)
  rw [← sum_sdiff (subset_univ {i, j, a1, a2, b1, b2}), sum_insert n1, sum_insert n2, sum_insert n3, sum_insert n4, sum_insert n5,
    sum_singleton]
  ring

set_option maxHeartbeats 1600000 in
theorem no_twins {Y : Config} (hy : admissible Y) (en : energy Y < U) (cap : Cap Y 0.84)
    (sep : ∀ i j, i ≠ j → prod Y i j < 0.811) (A : Faceted Y) (f : faces A.mask ⊆ A.tiles)
    (strong : ∀ i j, i ≠ j → 0.54 ≤ prod Y i j → A.tab i j = true)
    (one : ∀ i j k, Tri A i j k → 0.54 ≤ prod Y i j ∨ 0.54 ≤ prod Y i k) {i j : Label} (e : A.tab i j = true)
    (di : deg A.tab i = 4) (dj : deg A.tab j = 4) : False := by
  have un := hy.2
  have sym (a b : Label) : prod Y a b = prod Y b a := real_inner_comm _ _
  have adjs (a b : Label) : A.tab a b = A.tab b a := A.mask_sym a b
  have low (a b : Label) : -1 ≤ prod Y a b := by
    have := (abs_le.mp (abs_real_inner_le_norm (Y a) (Y b))).1
    rwa [un, un, mul_one] at this
  have weak {a b : Label} (ab : a ≠ b) (e : A.tab a b = false) : prod Y a b < 0.54 := by
    by_contra! h; rw [strong a b ab h] at e; exact Bool.noConfusion e
  -- the six vertices
  have cnt := A.two_incident hy (by norm_num : (0:ℝ) ≤ 0.84) cap f i j e
  obtain ⟨a1, a2, ne, set2⟩ := card_eq_two.mp cnt
  have t1 : triangle A.mask i j a1 := (mem_filter.mp (set2 ▸ mem_insert_self a1 _)).2
  have t2 : triangle A.mask i j a2 := (mem_filter.mp (set2 ▸ mem_insert_of_mem (mem_singleton_self a2))).2
  have flip {k : Label} (t : triangle A.mask i j k) : triangle A.mask j i k :=
    triangle_swap A ⟨t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩
  obtain ⟨b1, p1, p2, b1j, alli, na⟩ := star4 A hy cap f di t1 t2 ne
  obtain ⟨b2, q1, q2, b2i, allj, -⟩ := star4 A hy cap f dj (flip t1) (flip t2) ne
  have ib2 : A.tab i b2 = false := by
    by_contra h
    have h : A.tab i b2 = true := by simpa using h
    have t : triangle A.mask i j b2 := ⟨t1.1, q1.1, b2i, e, q1.2.2.2.1, (A.mask_sym ..).trans h⟩
    have : b2 ∈ (univ.filter fun k => triangle A.mask i j k) := mem_filter.mpr ⟨mem_univ _, t⟩
    rw [set2] at this
    simp only [mem_insert, mem_singleton] at this
    exact absurd this (by simp [q1.2.1, q2.2.1])
  have jb1 : A.tab j b1 = false := by
    by_contra h
    have h : A.tab j b1 = true := by simpa using h
    have t : triangle A.mask i j b1 := ⟨t1.1, b1j.symm, p1.1.symm, e, h, (A.mask_sym ..).trans p1.2.2.2.1⟩
    have : b1 ∈ (univ.filter fun k => triangle A.mask i j k) := mem_filter.mpr ⟨mem_univ _, t⟩
    rw [set2] at this
    simp only [mem_insert, mem_singleton] at this
    exact absurd this (by simp [p1.2.1, p2.2.1])
  have bb : b1 ≠ b2 := by
    rintro rfl
    have : A.tab i b1 = true := p1.2.2.2.1
    rw [this] at ib2; exact Bool.noConfusion ib2
  have ij := t1.1
  have ja1 := t1.2.1; have ja2 := t2.2.1; have ia1 := t1.2.2.1.symm; have ia2 := t2.2.2.1.symm
  have ib1 := p1.1; have jb2 := q1.1; have b1a1 := p1.2.1; have b1a2 := p2.2.1; have b2a1 := q1.2.1; have b2a2 := q2.2.1
  have ib2' := b2i.symm; have jb1' := b1j.symm
  have six : ({i, j, a1, a2, b1, b2} : Finset Label).card = 6 := by
    rw [card_insert_of_notMem (by simp [ij, ia1, ia2, ib1, ib2']), card_insert_of_notMem (by simp [ja1, ja2, jb1', jb2]),
      card_insert_of_notMem (by simp [ne, b1a1.symm, b2a1.symm]), card_insert_of_notMem (by simp [b1a2.symm, b2a2.symm]),
      card_insert_of_notMem (by simp [bb]), card_singleton]
  set O : Finset Label := univ \ {i, j, a1, a2, b1, b2} with hO
  have O18 : O.card = 18 := by rw [hO, card_sdiff_of_subset (subset_univ _), six]; rfl
  have ho {x : Label} (h : x ∈ O) : x ≠ i ∧ x ≠ j ∧ x ≠ a1 ∧ x ≠ a2 ∧ x ≠ b1 ∧ x ≠ b2 := by
    have := (mem_sdiff.mp h).2
    simpa using this
  -- classes
  set c : Label → ℕ := fun x => if x = i ∨ x = j then 0 else if x = a1 ∨ x = a2 then 1 else if x = b1 ∨ x = b2 then 2 else 3 with hc
  have ci : c i = 0 := by simp [hc]
  have cj : c j = 0 := by simp [hc]
  have ca1 : c a1 = 1 := by simp [hc, ia1.symm, ja1.symm]
  have ca2 : c a2 = 1 := by simp [hc, ia2.symm, ja2.symm]
  have cb1 : c b1 = 2 := by simp [hc, ib1.symm, b1j, b1a1, b1a2]
  have cb2 : c b2 = 2 := by simp [hc, b2i, jb2.symm, b2a1, b2a2]
  have co {x : Label} (h : x ∈ O) : c x = 3 := by obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ho h; simp [hc, h1, h2, h3, h4, h5, h6]
  have E1 := class_energy un c rows
  set H : Label → Label → ℝ := fun a b => if a = b then 0 else gk rows (c a) (c b) (inner ℝ (Y a) (Y b)) with hH
  have Hs (a b : Label) : H a b = H b a := by
    simp only [hH]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), gk_comm, real_inner_comm]
  have Hv {a b : Label} (h : a ≠ b) : H a b = gk rows (c a) (c b) (prod Y a b) := if_neg h
  have H0 (a : Label) : H a a = 0 := if_pos rfl
  have oth {p x : Label} (hx : x ∈ O) (hp : p ∉ O) : x ≠ p := fun h => hp (h ▸ hx)
  have nadj {x : Label} (hx : x ∈ O) : A.tab i x = false ∧ A.tab j x = false := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ho hx
    constructor
    · by_contra h
      have := (alli x).mp (by simpa using h); tauto
    · by_contra h
      have := (allj x).mp (by simpa using h); tauto
  have oi {x : Label} (hx : x ∈ O) : (cPO : ℝ) / 2 ^ 24 ≤ H i x := by
    rw [Hv (ho hx).1.symm, ci, co hx]; exact (PO_lo (low _ _) (weak (ho hx).1.symm (nadj hx).1)).le
  have oj {x : Label} (hx : x ∈ O) : (cPO : ℝ) / 2 ^ 24 ≤ H j x := by
    rw [Hv (ho hx).2.1.symm, cj, co hx]; exact (PO_lo (low _ _) (weak (ho hx).2.1.symm (nadj hx).2)).le
  have oa1 {x : Label} (hx : x ∈ O) : (cAO : ℝ) / 2 ^ 24 ≤ H a1 x := by
    rw [Hv (ho hx).2.2.1.symm, ca1, co hx]; exact (AO_lo (low _ _) (sep _ _ (ho hx).2.2.1.symm)).le
  have oa2 {x : Label} (hx : x ∈ O) : (cAO : ℝ) / 2 ^ 24 ≤ H a2 x := by
    rw [Hv (ho hx).2.2.2.1.symm, ca2, co hx]; exact (AO_lo (low _ _) (sep _ _ (ho hx).2.2.2.1.symm)).le
  have ob1 {x : Label} (hx : x ∈ O) : (cBO : ℝ) / 2 ^ 24 ≤ H b1 x := by
    rw [Hv (ho hx).2.2.2.2.1.symm, cb1, co hx]; exact (BO_lo (low _ _) (sep _ _ (ho hx).2.2.2.2.1.symm)).le
  have ob2 {x : Label} (hx : x ∈ O) : (cBO : ℝ) / 2 ^ 24 ≤ H b2 x := by
    rw [Hv (ho hx).2.2.2.2.2.symm, cb2, co hx]; exact (BO_lo (low _ _) (sep _ _ (ho hx).2.2.2.2.2.symm)).le
  have rowO {p : Label} {k : ℝ} (h : ∀ x ∈ O, k ≤ H p x) : 18 * k ≤ ∑ x ∈ O, H p x := by
    have := card_nsmul_le_sum O (fun x => H p x) k h
    rwa [O18, nsmul_eq_mul] at this
  have rowOO {x : Label} (hx : x ∈ O) : 17 * ((cOO : ℝ) / 2 ^ 24) ≤ ∑ y ∈ O, H x y := by
    rw [← add_sum_erase _ _ hx, H0, zero_add]
    have := card_nsmul_le_sum (O.erase x) (fun y => H x y) ((cOO : ℝ) / 2 ^ 24) (fun y hy => by
      have h1 := mem_of_mem_erase hy
      have h2 := (ne_of_mem_erase hy).symm
      rw [Hv h2, co hx, co h1]; exact (OO_lo (low _ _) (sep _ _ h2)).le)
    rwa [card_erase_of_mem hx, O18, nsmul_eq_mul] at this
  have big : ∑ x ∈ O, (H x i + H x j + H x a1 + H x a2 + H x b1 + H x b2 + ∑ y ∈ O, H x y) ≥
      18 * (2 * ((cPO : ℝ) / 2 ^ 24) + 2 * (cAO / 2 ^ 24) + 2 * (cBO / 2 ^ 24) + 17 * (cOO / 2 ^ 24)) := by
    have := card_nsmul_le_sum O (fun x => H x i + H x j + H x a1 + H x a2 + H x b1 + H x b2 + ∑ y ∈ O, H x y)
      (2 * ((cPO : ℝ) / 2 ^ 24) + 2 * (cAO / 2 ^ 24) + 2 * (cBO / 2 ^ 24) + 17 * (cOO / 2 ^ 24)) (fun x hx => by
        have h1 := oi hx; have h2 := oj hx; have h3 := oa1 hx; have h4 := oa2 hx; have h5 := ob1 hx; have h6 := ob2 hx
        have h7 := rowOO hx
        change _ ≤ H x i + H x j + H x a1 + H x a2 + H x b1 + H x b2 + ∑ y ∈ O, H x y
        rw [Hs x i, Hs x j, Hs x a1, Hs x a2, Hs x b1, Hs x b2]
        linarith)
    rwa [O18, nsmul_eq_mul] at this
  have rows6 : (∑ a, ∑ b, H a b) = (∑ b, H i b) + (∑ b, H j b) + (∑ b, H a1 b) + (∑ b, H a2 b) + (∑ b, H b1 b) + (∑ b, H b2 b) +
      ∑ x ∈ O, (H x i + H x j + H x a1 + H x a2 + H x b1 + H x b2 + ∑ y ∈ O, H x y) := by
    rw [six_sum (fun a => ∑ b, H a b) six]
    congr 1
    exact sum_congr rfl fun x _ => six_sum (H x) six
  have ri := rowO (p := i) fun x hx => oi hx
  have rj := rowO (p := j) fun x hx => oj hx
  have ra1 := rowO (p := a1) fun x hx => oa1 hx
  have ra2 := rowO (p := a2) fun x hx => oa2 hx
  have rb1 := rowO (p := b1) fun x hx => ob1 hx
  have rb2 := rowO (p := b2) fun x hx => ob2 hx
  rw [rows6, six_sum (H i) six, six_sum (H j) six, six_sum (H a1) six, six_sum (H a2) six, six_sum (H b1) six, six_sum (H b2) six] at E1
  simp only [H0] at E1
  have d6 : (∑ a, ev (hp rows (c a) (c a)) 1 / 2 ^ 53) = (2 * 12581987252353024 + 2 * 15795933017649152 + 2 * 14944950363440128 + 18 * 16065728357880832) / 2 ^ 53 := by
    rw [six_sum (fun a => ev (hp rows (c a) (c a)) 1 / 2 ^ 53) six, sum_congr rfl (fun x hx => by rw [co hx]), sum_const, O18, ci, cj, ca1,
      ca2, cb1, cb2, ev_one, ev_one, ev_one, ev_one, z0, z1, z2, z3, nsmul_eq_mul]
    push_cast; ring
  rw [d6] at E1
  -- the special pairs
  have PB1 : (cPB : ℝ) / 2 ^ 24 ≤ H i b2 := by rw [Hv ib2', ci, cb2]; exact (PB_lo (low _ _) (weak ib2' ib2)).le
  have PB2 : (cPB : ℝ) / 2 ^ 24 ≤ H j b1 := by rw [Hv jb1', cj, cb1]; exact (PB_lo (low _ _) (weak jb1' jb1)).le
  have AA1 : (cAA : ℝ) / 2 ^ 24 ≤ H a1 a2 := by rw [Hv ne, ca1, ca2]; exact (AA_lo (low _ _) (weak ne na)).le
  have BB1 : (cBB : ℝ) / 2 ^ 24 ≤ H b1 b2 := by rw [Hv bb, cb1, cb2]; exact (BB_lo (low _ _) (sep _ _ bb)).le
  have v1 : H i j = gk rows 0 0 (prod Y i j) := by rw [Hv ij, ci, cj]
  have v2 : H i a1 = gk rows 0 1 (prod Y i a1) := by rw [Hv ia1, ci, ca1]
  have v3 : H i a2 = gk rows 0 1 (prod Y i a2) := by rw [Hv ia2, ci, ca2]
  have v4 : H j a1 = gk rows 0 1 (prod Y j a1) := by rw [Hv ja1, cj, ca1]
  have v5 : H j a2 = gk rows 0 1 (prod Y j a2) := by rw [Hv ja2, cj, ca2]
  have v6 : H i b1 = gk rows 0 2 (prod Y i b1) := by rw [Hv ib1, ci, cb1]
  have v7 : H j b2 = gk rows 0 2 (prod Y j b2) := by rw [Hv jb2, cj, cb2]
  have v8 : H a1 b1 = gk rows 1 2 (prod Y a1 b1) := by rw [Hv b1a1.symm, ca1, cb1]
  have v9 : H a2 b1 = gk rows 1 2 (prod Y a2 b1) := by rw [Hv b1a2.symm, ca2, cb1]
  have v10 : H a1 b2 = gk rows 1 2 (prod Y a1 b2) := by rw [Hv b2a1.symm, ca1, cb2]
  have v11 : H a2 b2 = gk rows 1 2 (prod Y a2 b2) := by rw [Hv b2a2.symm, ca2, cb2]
  rw [Hs j i, Hs a1 i, Hs a1 j, Hs a2 i, Hs a2 j, Hs a2 a1, Hs b1 i, Hs b1 j, Hs b1 a1, Hs b1 a2, Hs b2 i, Hs b2 j, Hs b2 a1, Hs b2 a2,
    Hs b2 b1] at E1
  -- the faces
  have F1 := face0 A hy cap f sep one t1
  have F2 := face0 A hy cap f sep one t2
  have F3 := face1 A hy cap f sep one p1
  have F4 := face1 A hy cap f sep one p2
  have F5 := face1 A hy cap f sep one q1
  have F6 := face1 A hy cap f sep one q2
  have S1 := angles4 A hy cap f t1 t2 ne p1 p2 b1j alli
  have S2 := angles4 A hy cap f (flip t1) (flip t2) ne q1 q2 b2i allj
  rw [← v1, ← v2, ← v4] at F1
  rw [← v1, ← v3, ← v5] at F2
  rw [← v2, ← v6, ← v8] at F3
  rw [← v3, ← v6, ← v9] at F4
  rw [← v4, ← v7, ← v10] at F5
  rw [← v5, ← v7, ← v11] at F6
  have zero : (Fi : ℝ) / 2 ^ 16 * ((Real.pi / 2 - th Y i j a1) + (Real.pi / 2 - th Y j i a1)) +
      Fi / 2 ^ 16 * ((Real.pi / 2 - th Y i j a2) + (Real.pi / 2 - th Y j i a2)) + Fi / 2 ^ 16 * (Real.pi / 2 - th Y i b1 a1) +
      Fi / 2 ^ 16 * (Real.pi / 2 - th Y i b1 a2) + Fi / 2 ^ 16 * (Real.pi / 2 - th Y j b2 a1) +
      Fi / 2 ^ 16 * (Real.pi / 2 - th Y j b2 a2) = 0 := by
    linear_combination (-(Fi : ℝ) / 2 ^ 16) * S1 + (-(Fi : ℝ) / 2 ^ 16) * S2
  have num : 2 * U + (2 * 12581987252353024 + 2 * 15795933017649152 + 2 * 14944950363440128 + 18 * 16065728357880832) / 2 ^ 53 < 2 * (2 * ((C0 : ℝ) / 2 ^ 20) + 4 * (C1 / 2 ^ 20)) +
      4 * (cPB / 2 ^ 24) + 2 * (cAA / 2 ^ 24) + 2 * (cBB / 2 ^ 24) + 72 * (cPO / 2 ^ 24 + cAO / 2 ^ 24 + cBO / 2 ^ 24) +
      306 * (cOO / 2 ^ 24) := by
    norm_num [U, C0, C1, cPB, cAA, cBB, cPO, cAO, cBO, cOO]
  linarith

theorem _root_.P24.Plan.s21 (h09 : S09) (h10 : S10) (h15 : S15) (h16 : S16) (h17 : S17) : S21 := fun Y low A i j e di dj =>
  no_twins low.1 low.2.2 (h10 Y low) (h09 Y low) A (h16 Y low A) (h15 Y low A) (h17 Y low A) e di dj

end
end P24.Plan.Twin
