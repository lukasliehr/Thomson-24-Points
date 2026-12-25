import P24.PlanFaces
/-!
# Sums over the faces of a hull triangulation
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset CaseGeometry Hull24
theorem angle_sw (u v w : ℝ) : angle u v w = angle u w v := by unfold angle; rw [mul_comm v w, mul_comm (1 - v^2)]
theorem gram_sw (u v w : ℝ) : gram3 u v w = gram3 u w v := by unfold gram3; ring
theorem gram_ro (u v w : ℝ) : gram3 u v w = gram3 v w u := by unfold gram3; ring
theorem hinge_sw (u v w : ℝ) : hinge u v w = hinge u w v := by unfold hinge; rw [gram_sw u v w]; ring
theorem half_sum' (F : Label → Label → ℝ) (hs : ∀ j k, F j k = F k j) (h0 : ∀ j, F j j = 0) :
    2 * ∑ j, ∑ k, (if j < k then F j k else 0) = ∑ j, ∑ k, F j k := by
  have e : ∑ j, ∑ k, (if j < k then F j k else 0) = ∑ j, ∑ k, (if k < j then F j k else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hs]
  rw [two_mul]; nth_rewrite 2 [e]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j k with h | h | h
  · rw [if_pos h, if_neg (asymm h), add_zero]
  · subst h; simp [h0]
  · rw [if_neg (asymm h), if_pos h, zero_add]
/-- sum over the ordered triangles -/
def T3s (G : AdjTable) (f : Label → Label → Label → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, if G i j = true ∧ G j k = true ∧ G k i = true then f i j k else 0
theorem T3s_add (G : AdjTable) (f g : Label → Label → Label → ℝ) : T3s G (fun i j k => f i j k + g i j k) = T3s G f + T3s G g := by
  simp only [T3s, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
theorem T3s_smul (G : AdjTable) (c : ℝ) (f : Label → Label → Label → ℝ) : T3s G (fun i j k => c * f i j k) = c * T3s G f := by
  simp only [T3s, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
theorem T3s_sub (G : AdjTable) (f g : Label → Label → Label → ℝ) : T3s G (fun i j k => f i j k - g i j k) = T3s G f - T3s G g := by
  have := T3s_add G f (fun i j k => (-1) * g i j k)
  rw [T3s_smul] at this
  rw [sub_eq_add_neg, neg_eq_neg_one_mul, ← this]
  simp only [neg_one_mul, sub_eq_add_neg]
theorem T3s_mono {G : AdjTable} {f g : Label → Label → Label → ℝ} (h : ∀ i j k, G i j = true → G j k = true → G k i = true → f i j k ≤ g i j k) : T3s G f ≤ T3s G g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  split_ifs with t
  · exact h i j k t.1 t.2.1 t.2.2
  · exact le_rfl
theorem T3s_rot (G : AdjTable) (f : Label → Label → Label → ℝ) : T3s G (fun i j k => f j k i) = T3s G f := by
  have e : T3s G (fun i j k => f j k i) = ∑ i, ∑ j, ∑ k, (fun a b c => if G a b = true ∧ G b c = true ∧ G c a = true then f a b c else 0) j k i := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    tauto
  rw [e, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
theorem T3s_swap {G : AdjTable} (hs : ∀ i j, G i j = G j i) (f : Label → Label → Label → ℝ) : T3s G (fun i j k => f i k j) = T3s G f := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  rw [hs i k, hs k j, hs j i]; tauto
/-- sum over the ordered pairs of adjacent vertices -/
def T2s (G : AdjTable) (f : Label → Label → ℝ) : ℝ := ∑ i, ∑ j, if G i j = true then f i j else 0
theorem T3s_edge {G : AdjTable} (m : Mesh G) (f : Label → Label → Label → ℝ) :
    T3s G f = ∑ i, ∑ j, if G i j = true then ∑ k ∈ hood G i ∩ hood G j, f i j k else 0 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with e
  · rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_inter, hood_mem, e]
    rw [m.sym i k]; tauto
  · exact sum_eq_zero fun k _ => if_neg fun t => e t.1
theorem T3s_pair {G : AdjTable} (m : Mesh G) (f : Label → Label → ℝ) : T3s G (fun i j _ => f i j) = 2 * T2s G f := by
  rw [T3s_edge m, T2s, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with e
  · rw [sum_const, m.adj i j e]; simp
  · simp
theorem T3s_vert {G : AdjTable} (m : Mesh G) (v : Label → ℝ) : T3s G (fun i _ _ => v i) = 2 * ∑ i, deg G i * v i := by
  rw [T3s_pair m (fun i _ => v i), T2s]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
section
variable {Y : Config} {A : Faceted Y}
theorem pr_comm (Y : Config) (i j : Label) : prod Y i j = prod Y j i := by unfold prod; rw [real_inner_comm]
/-- what the counting uses -/
structure Ctx (Y : Config) (A : Faceted Y) : Prop where
  low : Low Y
  adm : Adm A.tab
  tri : ∀ i j k, Tri A i j k ↔ (A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true)
  angles : ∀ i, (∑ j, ∑ k, if j < k ∧ {i, j, k} ∈ A.tiles ∧ i ≠ j ∧ i ≠ k then angle (prod Y j k) (prod Y i j) (prod Y i k) else 0) = 2 * Real.pi
  hinges : ∀ i j k l, k ≠ l → Tri A i j k → Tri A i j l → 0 ≤ hinge (prod Y i j) (prod Y i k) (prod Y j k) + hinge (prod Y i j) (prod Y i l) (prod Y j l)
  sup : ∀ i j k, Tri A i j k → Supported (prod Y j k) (prod Y i k) (prod Y i j)
  lo : ∀ i j, A.tab i j = true → 0.4112 < prod Y i j
  hi : ∀ i j, i ≠ j → prod Y i j < 0.811
  strong : ∀ i j k, Tri A i j k → 0.54 ≤ prod Y i j ∨ 0.54 ≤ prod Y i k
theorem ctx (h09 : S09) (h11 : S11) (h12 : S12) (h16 : S16) (h17 : S17) (h22 : S22) (low : Low Y) (A : Faceted Y) : Ctx Y A := by
  have m := (h22 Y low A).mesh
  refine ⟨low, h22 Y low A, fun i j k => ?_, (h12 Y low A).2.1, (h12 Y low A).2.2, (h12 Y low A).1, (h11 Y low A).1, h09 Y low, h17 Y low A⟩
  rw [Plan.tri_iff A (h16 Y low A)]
  exact ⟨fun t => ⟨t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩, fun t => ⟨m.distinct t.1, m.distinct t.2.1, m.distinct t.2.2, t.1, t.2.1, t.2.2⟩⟩
variable (c : Ctx Y A)
include c
theorem Ctx.dom {i j k : Label} (h1 : A.tab i j = true) (h2 : A.tab j k = true) (h3 : A.tab k i = true) :
    FaceDom (prod Y j k) (prod Y k i) (prod Y i j) ∧ 0.4112 < prod Y j k ∧ 0.4112 < prod Y k i ∧ 0.4112 < prod Y i j ∧ Supported (prod Y j k) (prod Y k i) (prod Y i j) := by
  have m := c.adm.mesh
  have t := (c.tri i j k).mpr ⟨h1, h2, h3⟩
  have t2 := (c.tri j k i).mpr ⟨h2, h3, h1⟩
  have t3 := (c.tri k i j).mpr ⟨h3, h1, h2⟩
  have s1 := c.strong _ _ _ t; have s2 := c.strong _ _ _ t2; have s3 := c.strong _ _ _ t3
  have s := c.sup _ _ _ t
  rw [pr_comm Y i k] at s s1
  rw [pr_comm Y j i] at s2
  rw [pr_comm Y k j] at s3
  have l1 := c.lo _ _ h2; have l2 := c.lo _ _ h3; have l3 := c.lo _ _ h1
  exact ⟨⟨⟨l1.le, (c.hi _ _ t.2.1).le⟩, ⟨l2.le, (c.hi _ _ t.2.2.1).le⟩, ⟨l3.le, (c.hi _ _ t.1).le⟩, s3.symm, s2, s1.symm⟩, l1, l2, l3, s⟩
/-- the angles at the vertices -/
theorem Ctx.angle_sum (v : Label → ℝ) : T3s A.tab (fun i j k => v i * angle (prod Y j k) (prod Y k i) (prod Y i j)) = 4 * Real.pi * ∑ i, v i := by
  have m := c.adm.mesh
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
/-- the hinge terms at the edges -/
theorem Ctx.hinge_sum {h : Label → Label → ℝ} (h0 : ∀ i j, A.tab i j = true → 0 ≤ h i j) : 0 ≤ T3s A.tab (fun i j k => h j k * hinge (prod Y j k) (prod Y k i) (prod Y i j)) := by
  have m := c.adm.mesh
  rw [T3s_rot A.tab (fun i j k => h i j * hinge (prod Y i j) (prod Y j k) (prod Y k i)), T3s_edge m]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split_ifs with e
  · obtain ⟨k, l, kl, hk⟩ := card_eq_two.mp (m.adj i j e)
    rw [hk, sum_pair kl, ← mul_add]
    have mk : k ∈ hood A.tab i ∩ hood A.tab j := by rw [hk]; simp
    have ml : l ∈ hood A.tab i ∩ hood A.tab j := by rw [hk]; simp
    simp only [mem_inter, hood_mem] at mk ml
    refine mul_nonneg (h0 i j e) ?_
    have := c.hinges i j k l kl ((c.tri i j k).mpr ⟨e, mk.2, (m.sym _ _).trans mk.1⟩) ((c.tri i j l).mpr ⟨e, ml.2, (m.sym _ _).trans ml.1⟩)
    rwa [hinge_sw _ (prod Y j k), hinge_sw _ (prod Y j l), pr_comm Y k i, pr_comm Y l i]
  · exact le_rfl
/-- number of the ordered triangles -/
theorem Ctx.count (x : ℝ) : T3s A.tab (fun _ _ _ => x) = 264 * x := by
  rw [T3s_vert c.adm.mesh (fun _ => x), ← sum_mul]
  have := c.adm.sum
  have e : (∑ i, (deg A.tab i : ℝ)) = 132 := by exact_mod_cast this
  rw [e]; ring
end
end P24.PriceCalc
