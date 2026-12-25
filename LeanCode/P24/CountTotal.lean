import P24.CountFaces
import P24.SepSum

/-! # The total of the constants and of the face term in the global three-point program for S17 -/

namespace P24.Count
open Finset CaseGeometry Hull24 PriceCalc
noncomputable section

/-- The term of a face: area and hinges; its sum over the faces is at most zero. -/
def X (la : ℝ) (h : ℝ → ℝ) (u v w : ℝ) : ℝ :=
  la * (Area.Om u v w - Real.pi / 11) - (h u * ((1 + u - v - w) * (Plan.cf v * Plan.cf w)) +
    h v * ((1 + v - w - u) * (Plan.cf w * Plan.cf u)) + h w * ((1 + w - u - v) * (Plan.cf u * Plan.cf v)))

/-- the constant of a face with `m` weak edges -/
def Cw (C0 C1 C2 : ℝ) (m : ℕ) : ℝ := if m = 0 then C0 else if m = 1 then C1 else C2

/-- the constant of a triple -/
def Ct (G : AdjTable) (Y : Config) (la : ℝ) (h : ℝ → ℝ) (CO C0 C1 C2 : ℝ) (i j k : Label) : ℝ :=
  if G i j = true ∧ G j k = true ∧ G k i = true then
    Cw C0 C1 C2 (wks (prod Y j k) (prod Y k i) (prod Y i j)) - X la h (prod Y j k) (prod Y k i) (prod Y i j) else CO

theorem S3_const (c : ℝ) : Sep.S3 (fun _ _ _ : Label => c) = 12144 * c := by
  have t (i j : Label) (ij : i ≠ j) : Sep.T1 (fun _ => c) i j = 22 * c := by
    have : (univ.filter fun k : Label => k ≠ i ∧ k ≠ j) = univ \ {i, j} := by ext k; simp
    rw [Sep.T1, ← sum_filter, sum_const, this, card_sdiff_of_subset (subset_univ _), card_pair ij]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have s (i : Label) : (∑ j, if i ≠ j then Sep.T1 (fun _ => c) i j else 0) = 23 * (22 * c) := by
    have : (univ.filter fun j : Label => i ≠ j) = univ.erase i := by ext k; simp [eq_comm]
    rw [sum_congr rfl fun j _ => show (if i ≠ j then Sep.T1 (fun _ => c) i j else 0) = if i ≠ j then 22 * c else 0 by
      split_ifs with e; exacts [t i j e, rfl], ← sum_filter, sum_const, this, card_erase_of_mem (mem_univ _)]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [Sep.S3_pairs, Sep.S2, sum_congr rfl fun i _ => s i, sum_const]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

section
variable {Y : Config} {A : Faceted Y} (c : Ctx Y A)
include c

/-- The areas have the sum `4 π`, and the hinge terms of an edge are together nonnegative. -/
theorem Ctx.X_sum {la : ℝ} {h : ℝ → ℝ} (h0 : ∀ t, 0.4112 < t → t < 0.811 → 0 ≤ h t) :
    T3s A.tab (fun i j k => X la h (prod Y j k) (prod Y k i) (prod Y i j)) ≤ 0 := by
  set F : Label → Label → Label → ℝ := fun i j k =>
    h (prod Y j k) * ((1 + prod Y j k - prod Y k i - prod Y i j) * (Plan.cf (prod Y k i) * Plan.cf (prod Y i j))) with hF
  have n : 0 ≤ T3s A.tab F := c.hinge_sum (h := fun i j => h (prod Y i j)) fun i j e => h0 _ (c.lo i j e) (c.hi i j (c.mesh.distinct e))
  have r1 := T3s_rot A.tab F
  have r2 := (T3s_rot A.tab fun i j k => F j k i).trans r1
  have e : (fun i j k => X la h (prod Y j k) (prod Y k i) (prod Y i j)) = fun i j k =>
      ((la * Area.Om (prod Y j k) (prod Y k i) (prod Y i j) + -(la * (Real.pi / 11))) + (-1) * F i j k) + ((-1) * F j k i + (-1) * F k i j) := by
    funext i j k; simp only [X, hF]; ring
  rw [e, T3s_add, T3s_add, T3s_add, T3s_add, T3s_smul, T3s_smul, T3s_smul, T3s_smul, c.count, c.area_sum, r1, r2]
  linarith

theorem Ctx.distinct {i j k : Label} (t : A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) : i ≠ j ∧ j ≠ k ∧ k ≠ i :=
  ⟨c.mesh.distinct t.1, c.mesh.distinct t.2.1, c.mesh.distinct t.2.2⟩

/-- The sum of the constants, if there is a face with two weak edges. -/
theorem Ctx.total {la CO C0 C1 C2 B : ℝ} {h : ℝ → ℝ} (h0 : ∀ t, 0.4112 < t → t < 0.811 → 0 ≤ h t)
    (b0 : B ≤ 258 * C0 + 6 * C2) (b1 : B ≤ 258 * C1 + 6 * C2) (b2 : B ≤ 264 * C2)
    {i j k : Label} (t : Tri A i j k) (t1 : prod Y i j < 0.54) (t2 : prod Y i k < 0.54) :
    11880 * CO + B ≤ Sep.S3 (Ct A.tab Y la h CO C0 C1 C2) := by
  have x := c.X_sum (la := la) h0
  have six := c.six t t1 t2
  have kinds := c.kinds
  set f : ℕ → Label → Label → Label → ℝ := fun m i j k => if wks (prod Y j k) (prod Y k i) (prod Y i j) = m then (1:ℝ) else 0 with hf
  have nn (m : ℕ) : 0 ≤ T3s A.tab (f m) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => by simp only [hf]; split_ifs <;> norm_num
  have e : Sep.S3 (Ct A.tab Y la h CO C0 C1 C2) = 12144 * CO +
      T3s A.tab (fun i j k => ((Cw C0 C1 C2 (wks (prod Y j k) (prod Y k i) (prod Y i j)) + (-1) * X la h (prod Y j k) (prod Y k i) (prod Y i j)) + -CO)) := by
    rw [← S3_const, Sep.S3, Sep.S3, T3s, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold Ct
    by_cases q : A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true
    · rw [if_pos q, if_pos q, if_pos (c.distinct q), if_pos (c.distinct q)]; ring
    · rw [if_neg q, if_neg q, add_zero]
  have w : T3s A.tab (fun i j k => Cw C0 C1 C2 (wks (prod Y j k) (prod Y k i) (prod Y i j))) =
      C0 * T3s A.tab (f 0) + C1 * T3s A.tab (f 1) + C2 * T3s A.tab (f 2) := by
    rw [← T3s_smul, ← T3s_smul, ← T3s_smul, ← T3s_add, ← T3s_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs with q
    · obtain ⟨⟨a, -⟩, ⟨b, -⟩, ⟨d, -⟩, s⟩ := c.dom q.1 q.2.1 q.2.2
      have no := three s a b d
      simp only [hf, Cw]
      unfold wks wk
      split_ifs <;> first | (exfalso; exact no ‹_› ‹_› ‹_›) | (exfalso; omega) | ring
    · rfl
  rw [e, T3s_add, T3s_add, T3s_smul, c.count, w]
  have k0 := nn 0; have k1 := nn 1
  change 6 ≤ T3s A.tab (f 2) at six
  change T3s A.tab (f 0) + T3s A.tab (f 1) + T3s A.tab (f 2) = 264 at kinds
  generalize T3s A.tab (f 0) = n0 at *
  generalize T3s A.tab (f 1) = n1 at *
  generalize T3s A.tab (f 2) = n2 at *
  have q0 := mul_le_mul_of_nonneg_left b0 k0
  have q1 := mul_le_mul_of_nonneg_left b1 k1
  have q2 := mul_le_mul_of_nonneg_left b2 (sub_nonneg.mpr six)
  have : n0 = 264 - n1 - n2 := by linarith
  subst this
  nlinarith
end
end
end P24.Count
