import P24.PlanMesh
import P24.PlanStar
import P24.PriceSum
import P24.AreaTri

/-! # Counting faces, areas and hinges of a hull triangulation, without S13, S17, S20 to S22

All sums over triangles are sums over ordered triples (`T3s`): a face counts six times. In a triangle `i j k` the products are
`u = prod Y j k`, `v = prod Y k i`, `w = prod Y i j`. -/

namespace P24.Count
open Finset CaseGeometry Hull24 PriceCalc
noncomputable section

/-- 1 for a weak edge -/
def wk (t : ℝ) : ℕ := if t < 0.54 then 1 else 0
/-- number of the weak edges of a triangle -/
def wks (u v w : ℝ) : ℕ := wk u + wk v + wk w

/-- What the counting uses. -/
structure Ctx (Y : Config) (A : Faceted Y) : Prop where
  low : Low Y
  mesh : Mesh A.tab
  sum : ∑ i, deg A.tab i = 132
  tri : ∀ i j k, Tri A i j k ↔ (A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true)
  angles : ∀ i, (∑ j, ∑ k, if j < k ∧ {i, j, k} ∈ A.tiles ∧ i ≠ j ∧ i ≠ k then angle (prod Y j k) (prod Y i j) (prod Y i k) else 0) = 2 * Real.pi
  hinges : ∀ i j k l, k ≠ l → Tri A i j k → Tri A i j l → 0 ≤ hinge (prod Y i j) (prod Y i k) (prod Y j k) + hinge (prod Y i j) (prod Y i l) (prod Y j l)
  sup : ∀ i j k, Tri A i j k → Supported (prod Y j k) (prod Y i k) (prod Y i j)
  lo : ∀ i j, A.tab i j = true → 0.4112 < prod Y i j
  hi : ∀ i j, i ≠ j → prod Y i j < 0.811
  non : ∀ i j, i ≠ j → A.tab i j = false → prod Y i j < 0.54

theorem ctx (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) {Y : Config} (low : Low Y) (A : Faceted Y) : Ctx Y A := by
  obtain ⟨m, -, -, s⟩ := Plan.mesh_part A low.1 (h10 Y low) (h16 Y low A) (h11 Y low A).2
  refine ⟨low, m, s, fun i j k => ?_, (h12 Y low A).2.1, (h12 Y low A).2.2, (h12 Y low A).1, (h11 Y low A).1, h09 Y low, fun i j ne h => ?_⟩
  · rw [Plan.tri_iff A (h16 Y low A)]
    exact ⟨fun t => ⟨t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩, fun t => ⟨m.distinct t.1, m.distinct t.2.1, m.distinct t.2.2, t.1, t.2.1, t.2.2⟩⟩
  · by_contra! g
    rw [h15 Y low A i j ne g] at h; exact Bool.noConfusion h

/-- A supported triangle has an edge of product at least .54. -/
theorem three {u v w : ℝ} (s : Supported u v w) (u0 : 0.4112 < u) (v0 : 0.4112 < v) (w0 : 0.4112 < w) (u1 : u < 0.54) (v1 : v < 0.54) (w1 : w < 0.54) : False := by
  have g := s.2
  obtain ⟨a, rfl⟩ : ∃ a, u = 1 - a := ⟨1 - u, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = 1 - b := ⟨1 - v, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c, w = 1 - c := ⟨1 - w, by ring⟩
  have ha : 0.46 < a := by linarith
  have hb : 0.46 < b := by linarith
  have hc : 0.46 < c := by linarith
  have ab : 0 < a * b := by nlinarith
  have bc : 0 < b * c := by nlinarith
  have ca : 0 < c * a := by nlinarith
  have x1 := mul_pos ab (sub_pos.mpr hc)
  have x2 := mul_pos bc (sub_pos.mpr ha)
  have x3 := mul_pos ca (sub_pos.mpr hb)
  have p := mul_pos ab (show 0 < c by linarith)
  unfold gram3 at g
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

section
variable {Y : Config} {A : Faceted Y} (c : Ctx Y A)
include c

theorem Ctx.dom {i j k : Label} (h1 : A.tab i j = true) (h2 : A.tab j k = true) (h3 : A.tab k i = true) :
    (0.4112 < prod Y j k ∧ prod Y j k < 0.811) ∧ (0.4112 < prod Y k i ∧ prod Y k i < 0.811) ∧ (0.4112 < prod Y i j ∧ prod Y i j < 0.811) ∧
    Supported (prod Y j k) (prod Y k i) (prod Y i j) := by
  have t := (c.tri i j k).mpr ⟨h1, h2, h3⟩
  have s := c.sup _ _ _ t
  rw [pr_comm Y i k] at s
  exact ⟨⟨c.lo _ _ h2, c.hi _ _ t.2.1⟩, ⟨c.lo _ _ h3, c.hi _ _ t.2.2.1⟩, ⟨c.lo _ _ h1, c.hi _ _ t.1⟩, s⟩

/-! ### Numbers -/
/-- An edge is in two faces. -/
theorem Ctx.third {i j : Label} (e : A.tab i j = true) : (univ.filter fun k => A.tab j k = true ∧ A.tab k i = true).card = 2 := by
  rw [← c.mesh.adj i j e]
  refine congrArg card ?_
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_inter, hood_mem]
  rw [c.mesh.sym i k]; tauto

/-- 66 edges -/
theorem Ctx.pairs : T2s A.tab (fun _ _ => 1) = 132 := by
  have e : (∑ i, (deg A.tab i : ℝ)) = 132 := by exact_mod_cast c.sum
  rw [← e, T2s]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl

/-- 44 faces -/
theorem Ctx.count (x : ℝ) : T3s A.tab (fun _ _ _ => x) = 264 * x := by
  rw [T3s_vert c.mesh (fun _ => x), ← sum_mul]
  have e : (∑ i, (deg A.tab i : ℝ)) = 132 := by exact_mod_cast c.sum
  rw [e]; ring

/-- `a` for the triples of a face, `b` for the others, summed over the third point -/
theorem Ctx.third_sum (a b : Label → Label → ℝ) {i j : Label} (ij : i ≠ j) :
    (∑ k, if k ≠ i ∧ k ≠ j then (if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then a i j else b i j) else 0) =
      if A.tab i j = true then 2 * a i j + 20 * b i j else 22 * b i j := by
  have n : (univ.filter fun k : Label => k ≠ i ∧ k ≠ j).card = 22 := by
    have : (univ.filter fun k : Label => k ≠ i ∧ k ≠ j) = univ \ {i, j} := by ext k; simp
    rw [this, card_sdiff_of_subset (subset_univ _), card_pair ij]; rfl
  have m := c.mesh
  have e : ∀ k, (if k ≠ i ∧ k ≠ j then (if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then a i j else b i j) else 0) =
      (if k ≠ i ∧ k ≠ j then b i j else 0) + (if A.tab i j = true then (if A.tab j k = true ∧ A.tab k i = true then a i j - b i j else 0) else 0) := fun k => by
    by_cases h : A.tab i j = true <;> by_cases h' : A.tab j k = true ∧ A.tab k i = true
    · have h2 : k ≠ i ∧ k ≠ j := ⟨m.distinct h'.2, (m.distinct h'.1).symm⟩
      rw [if_pos h2, if_pos h2, if_pos ⟨h, h'⟩, if_pos h, if_pos h']; ring
    · rw [if_neg (show ¬(A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) from fun x => h' x.2), if_pos h, if_neg h', add_zero]
    · rw [if_neg (show ¬(A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) from fun x => h x.1), if_neg h, add_zero]
    · rw [if_neg (show ¬(A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) from fun x => h x.1), if_neg h, add_zero]
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, ← sum_filter, sum_const, n]
  split_ifs with h
  · rw [← sum_filter, sum_const, c.third h]; simp only [nsmul_eq_mul]; push_cast; ring
  · simp

/-- The faces have at most two weak edges, and their number is 44. -/
theorem Ctx.kinds : T3s A.tab (fun i j k => if wks (prod Y j k) (prod Y k i) (prod Y i j) = 0 then 1 else 0) +
    T3s A.tab (fun i j k => if wks (prod Y j k) (prod Y k i) (prod Y i j) = 1 then 1 else 0) +
    T3s A.tab (fun i j k => if wks (prod Y j k) (prod Y k i) (prod Y i j) = 2 then 1 else 0) = 264 := by
  rw [← T3s_add, ← T3s_add, ← mul_one (264:ℝ), ← c.count 1]
  refine le_antisymm (T3s_mono fun i j k h1 h2 h3 => ?_) (T3s_mono fun i j k h1 h2 h3 => ?_)
  all_goals
    obtain ⟨⟨a, -⟩, ⟨b, -⟩, ⟨d, -⟩, s⟩ := c.dom h1 h2 h3
    have t := three s a b d
    unfold wks wk
    split_ifs <;> first | (exfalso; exact t ‹_› ‹_› ‹_›) | (exfalso; omega) | norm_num

/-- A face with two weak edges counts six times. -/
theorem Ctx.six {i j k : Label} (t : Tri A i j k) (h1 : prod Y i j < 0.54) (h2 : prod Y i k < 0.54) :
    6 ≤ T3s A.tab (fun i j k => if wks (prod Y j k) (prod Y k i) (prod Y i j) = 2 then (1:ℝ) else 0) := by
  obtain ⟨n1, n2, n3, -⟩ := id t
  obtain ⟨e1, e2, e3⟩ := (c.tri i j k).mp t
  have m := c.mesh
  obtain ⟨⟨a, -⟩, ⟨b, -⟩, ⟨d, -⟩, s⟩ := c.dom e1 e2 e3
  have h2' : prod Y k i < 0.54 := pr_comm Y i k ▸ h2
  have h3 : ¬prod Y j k < 0.54 := fun h => three s a b d h h2' h1
  let P : Label × Label × Label → Prop := fun p => (A.tab p.1 p.2.1 = true ∧ A.tab p.2.1 p.2.2 = true ∧ A.tab p.2.2 p.1 = true) ∧
    wks (prod Y p.2.1 p.2.2) (prod Y p.2.2 p.1) (prod Y p.1 p.2.1) = 2
  classical
  have e : T3s A.tab (fun i j k => if wks (prod Y j k) (prod Y k i) (prod Y i j) = 2 then (1:ℝ) else 0) = ((univ.filter P).card : ℝ) := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [P]
    split_ifs <;> first | rfl | (exfalso; tauto)
  let S : Finset (Label × Label × Label) := {(i, j, k), (j, k, i), (k, i, j), (i, k, j), (k, j, i), (j, i, k)}
  have card : S.card = 6 := by
    simp only [S]
    repeat rw [card_insert_of_notMem (by simp [Prod.ext_iff, n1, n2, n3, n1.symm, n2.symm, n3.symm])]
    simp
  have sub : S ⊆ univ.filter P := by
    have w1 : wk (prod Y i j) = 1 := if_pos h1
    have w2 : wk (prod Y k i) = 1 := if_pos h2'
    have w3 : wk (prod Y j k) = 0 := if_neg h3
    have e1' := (m.sym j i).trans e1
    have e2' := (m.sym k j).trans e2
    have e3' := (m.sym i k).trans e3
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rw [mem_filter]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨mem_univ _, ⟨by assumption, by assumption, by assumption⟩, ?_⟩ <;>
      simp only [wks, pr_comm Y j i, pr_comm Y k j, pr_comm Y i k, w1, w2, w3]
  rw [e]
  have := card_le_card sub
  rw [card] at this
  exact_mod_cast this

/-! ### Angles and areas -/
/-- the angles at the vertices -/
theorem Ctx.angle_sum (v : Label → ℝ) : T3s A.tab (fun i j k => v i * angle (prod Y j k) (prod Y k i) (prod Y i j)) = 4 * Real.pi * ∑ i, v i := by
  have m := c.mesh
  rw [T3s, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  set F : Label → Label → ℝ := fun j k => if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then angle (prod Y j k) (prod Y k i) (prod Y i j) else 0 with hF
  have Fs (j k : Label) : F j k = F k j := by
    simp only [hF]
    rw [m.sym i j, m.sym j k, m.sym k i, pr_comm Y j k, pr_comm Y k i, pr_comm Y i j, angle_sw (prod Y k j)]
    exact if_congr (by tauto) rfl rfl
  have F0 (j : Label) : F j j = 0 := by simp only [hF]; rw [m.loop j]; simp
  have e : (∑ j, ∑ k, if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then v i * angle (prod Y j k) (prod Y k i) (prod Y i j) else 0) = v i * ∑ j, ∑ k, F j k := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hF]; split_ifs <;> simp
  have e2 : (∑ j, ∑ k, if j < k then F j k else 0) = 2 * Real.pi := by
    rw [← c.angles i]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hF]
    by_cases jk : j < k
    · rw [if_pos jk, pr_comm Y k i, angle_sw]
      refine if_congr ?_ rfl rfl
      rw [← c.tri i j k]
      exact ⟨fun t => ⟨jk, t.2.2.2, t.1, t.2.2.1.symm⟩, fun t => ⟨t.2.2.1, jk.ne, t.2.2.2.symm, t.2.1⟩⟩
    · rw [if_neg jk, if_neg fun t => jk t.1]
  rw [e, ← half_sum' F Fs F0, e2]; ring

/-- The areas of the faces have the sum `4 π`. -/
theorem Ctx.area_sum : T3s A.tab (fun i j k => Area.Om (prod Y j k) (prod Y k i) (prod Y i j)) = 24 * Real.pi := by
  have a := c.angle_sum fun _ => 1
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at a
  set F : Label → Label → Label → ℝ := fun i j k => angle (prod Y j k) (prod Y k i) (prod Y i j) with hF
  have r1 := T3s_rot A.tab F
  have r2 := (T3s_rot A.tab fun i j k => F j k i).trans r1
  have e : T3s A.tab (fun i j k => Area.Om (prod Y j k) (prod Y k i) (prod Y i j)) = T3s A.tab (fun i j k => (F i j k + F j k i + F k i j) + -Real.pi) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs with t
    · obtain ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, s⟩ := c.dom t.1 t.2.1 t.2.2
      beta_reduce
      rw [Area.girard s.1 (by nlinarith) (by nlinarith) (by nlinarith) (by linarith)]
      simp only [hF]
      rw [Area.angle_comm (prod Y k i) (prod Y j k)]; ring
    · rfl
  rw [e, T3s_add, T3s_add, T3s_add, c.count, r1, r2, a]; push_cast; ring

/-! ### Hinges -/
/-- the hinge terms of the edges, chord form -/
theorem Ctx.hinge_sum {h : Label → Label → ℝ} (h0 : ∀ i j, A.tab i j = true → 0 ≤ h i j) :
    0 ≤ T3s A.tab (fun i j k => h j k * ((1 + prod Y j k - prod Y k i - prod Y i j) * (Plan.cf (prod Y k i) * Plan.cf (prod Y i j)))) := by
  have m := c.mesh
  rw [T3s_rot A.tab (fun i j k => h i j * ((1 + prod Y i j - prod Y j k - prod Y k i) * (Plan.cf (prod Y j k) * Plan.cf (prod Y k i)))), T3s_edge m]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split_ifs with e
  · obtain ⟨k, l, kl, hk⟩ := card_eq_two.mp (m.adj i j e)
    rw [hk, sum_pair kl, ← mul_add]
    have mk : k ∈ hood A.tab i ∩ hood A.tab j := by rw [hk]; simp
    have ml : l ∈ hood A.tab i ∩ hood A.tab j := by rw [hk]; simp
    simp only [mem_inter, hood_mem] at mk ml
    refine mul_nonneg (h0 i j e) ?_
    have hki := (m.sym _ _).trans mk.1
    have hli := (m.sym _ _).trans ml.1
    have s := c.hinges i j k l kl ((c.tri i j k).mpr ⟨e, mk.2, hki⟩) ((c.tri i j l).mpr ⟨e, ml.2, hli⟩)
    rw [hinge_sw _ _ (prod Y j k), hinge_sw _ _ (prod Y j l), pr_comm Y i k, pr_comm Y i l] at s
    obtain ⟨⟨-, a1⟩, ⟨-, a2⟩, ⟨a3, -⟩, a4⟩ := c.dom e mk.2 hki
    obtain ⟨⟨-, b1⟩, ⟨-, b2⟩, -, b4⟩ := c.dom e ml.2 hli
    have a5 := a4.1; have b5 := b4.1
    rw [← gram_ro] at a5 b5
    exact Plan.hinge_chord (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) a5 b5 s
  · exact le_rfl
end
end
end P24.Count
