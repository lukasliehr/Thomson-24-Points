import P24.PriceAreaS
import P24.PriceCalcHpos
/-!
# `S25`: the area correction (A25 with C14)
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset CaseGeometry Hull24
section
variable {Y : Config} {A : Faceted Y} (c : Ctx Y A)
include c
theorem Ctx.H0 {i j : Label} (h : A.tab i j = true) : 0 ≤ polyH (prod Y i j) := PriceH.polyH_nonneg (c.lo i j h).le (c.hi i j (c.adm.mesh.distinct h))
theorem Ctx.area : T2s A.tab (fun i j => polyF (prod Y i j)) < 0 := by
  have m := c.adm.mesh
  -- one face
  have key : ∀ i j k, A.tab i j = true → A.tab j k = true → A.tab k i = true → 12 * Real.pi / 11 < aG (prod Y j k) (prod Y k i) (prod Y i j) := fun i j k h1 h2 h3 => by
    obtain ⟨d, l1, l2, l3, s⟩ := c.dom h1 h2 h3
    exact area_ineq d l1 l2 l3 s
  set g : Label → Label → Label → ℝ := fun i j k => angle (prod Y j k) (prod Y k i) (prod Y i j) - polyF (prod Y j k) - polyH (prod Y j k) * hinge (prod Y j k) (prod Y k i) (prod Y i j) with hg
  have split : T3s A.tab (fun i j k => aG (prod Y j k) (prod Y k i) (prod Y i j)) = 3 * T3s A.tab g := by
    have r1 := T3s_rot A.tab g
    have r2 := T3s_rot A.tab (fun i j k => g j k i)
    have e : (fun i j k => aG (prod Y j k) (prod Y k i) (prod Y i j)) = fun i j k => (g i j k + g j k i) + g k i j := by
      funext i j k; simp only [hg, aG]; ring
    rw [e, T3s_add, T3s_add, r1]; rw [r2, r1]; ring
  have val : T3s A.tab g ≤ 96 * Real.pi - 2 * T2s A.tab (fun i j => polyF (prod Y i j)) := by
    have e : T3s A.tab g = T3s A.tab (fun i j k => 1 * angle (prod Y j k) (prod Y k i) (prod Y i j)) - T3s A.tab (fun i j k => polyF (prod Y j k)) -
        T3s A.tab (fun i j k => polyH (prod Y j k) * hinge (prod Y j k) (prod Y k i) (prod Y i j)) := by
      rw [← T3s_sub, ← T3s_sub]; simp only [one_mul, hg]
    rw [e, c.angle_sum (fun _ => 1), T3s_rot A.tab (fun i j k => polyF (prod Y i j)), T3s_pair m (fun i j => polyF (prod Y i j))]
    have := c.hinge_sum (h := fun i j => polyH (prod Y i j)) (fun i j h => c.H0 h)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at *
    push_cast
    linarith
  -- a strict sum
  have cnt := c.count (12 * Real.pi / 11)
  have lt : T3s A.tab (fun _ _ _ => 12 * Real.pi / 11) < T3s A.tab (fun i j k => aG (prod Y j k) (prod Y k i) (prod Y i j)) := by
    refine lt_of_le_of_ne (T3s_mono fun i j k h1 h2 h3 => (key i j k h1 h2 h3).le) fun e => ?_
    -- take the smallest excess
    have ex : ∃ i j k, A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true := by
      by_contra n; push Not at n
      have z : T3s A.tab (fun _ _ _ => (1:ℝ)) = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => if_neg fun t => n i j k t.1 t.2.1 t.2.2
      rw [c.count] at z; norm_num at z
    obtain ⟨i, j, k, h1, h2, h3⟩ := ex
    have d := T3s_sub A.tab (fun i j k => aG (prod Y j k) (prod Y k i) (prod Y i j)) (fun _ _ _ => 12 * Real.pi / 11)
    rw [← e, sub_self] at d
    have nn : ∀ a b c, 0 ≤ if A.tab a b = true ∧ A.tab b c = true ∧ A.tab c a = true then aG (prod Y b c) (prod Y c a) (prod Y a b) - 12 * Real.pi / 11 else 0 := fun a b c => by
      split_ifs with t
      · exact sub_nonneg.mpr (key a b c t.1 t.2.1 t.2.2).le
      · exact le_rfl
    have z1 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => nn a b c).mp d i (mem_univ _)
    have z2 := (sum_eq_zero_iff_of_nonneg fun b _ => sum_nonneg fun c _ => nn i b c).mp z1 j (mem_univ _)
    have z3 := (sum_eq_zero_iff_of_nonneg fun c _ => nn i j c).mp z2 k (mem_univ _)
    rw [if_pos ⟨h1, h2, h3⟩] at z3
    linarith [key i j k h1 h2 h3]
  rw [cnt, split] at lt
  linarith
end
/-- **A25** -/
theorem _root_.P24.Price.s25 (h09 : S09) (h11 : S11) (h12 : S12) (h16 : S16) (h17 : S17) (h22 : S22) : S25 := by
  intro Y low A
  have c := ctx h09 h11 h12 h16 h17 h22 low A
  have m := c.adm.mesh
  have h := half_sum' (fun i j => if A.tab i j = true then polyF (prod Y i j) else 0) (fun i j => by simp only [m.sym i j, pr_comm Y i j]) (fun i => by simp [m.loop i])
  have e : (∑ i, ∑ j, if i < j ∧ A.tab i j = true then polyF (prod Y i j) else 0) = ∑ i, ∑ j, if i < j then (if A.tab i j = true then polyF (prod Y i j) else 0) else 0 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp_all
  have a := c.area
  rw [T2s] at a
  rw [e]; linarith
end P24.PriceCalc
