import P24.PlanFaces
import P24.PlanLeg

/-! The faces at a vertex: sums over the pairs of neighbours, and the hinge inequality in the form used for the charges. -/

namespace P24.Plan
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem ev_one (p : Poly) : ev p 1 = (p.sum : ℤ) := by
  induction p with
  | nil => simp
  | cons a p ih => rw [ev_cons, ih, List.sum_cons]; push_cast; ring

/-- The hinge inequality with the chord form of the denominators. -/
theorem hinge_chord {u v w v' w' : ℝ} (u0 : -1 < u) (v1 : v < 1) (w1 : w < 1) (v1' : v' < 1) (w1' : w' < 1)
    (g : 0 < gram3 u v w) (g' : 0 < gram3 u v' w') (h : 0 ≤ hinge u v w + hinge u v' w') :
    0 ≤ (1 + u - v - w) * (cf v * cf w) + (1 + u - v' - w') * (cf v' * cf w') := by
  have form {v w : ℝ} (v1 : v < 1) (w1 : w < 1) (g : 0 < gram3 u v w) :
      (1 + u - v - w) * (cf v * cf w) = Real.sqrt ((1 + u) / 2) * Real.sin (Real.arctan (hinge u v w)) := by
    have K : 0 < (2 - 2 * v) * (2 - 2 * w) := mul_pos (by linarith) (by linarith)
    have e1 : cf v * cf w = 1 / Real.sqrt ((2 - 2 * v) * (2 - 2 * w)) := by
      unfold cf; rw [Real.sqrt_mul (by linarith), div_mul_div_comm, one_mul]
    have id : (1 + u - v - w) ^ 2 + gram3 u v w = (1 + u) / 2 * ((2 - 2 * v) * (2 - 2 * w)) := by unfold gram3; ring
    have e2 : 1 + hinge u v w ^ 2 = (1 + u) / 2 * ((2 - 2 * v) * (2 - 2 * w)) / gram3 u v w := by
      unfold hinge; rw [div_pow, Real.sq_sqrt g.le, ← id]; field_simp; ring
    have s1 := Real.sqrt_pos.mpr g
    have s2 := Real.sqrt_pos.mpr K
    have s3 := Real.sqrt_pos.mpr (show 0 < (1 + u) / 2 by linarith)
    rw [Real.sin_arctan, e2, e1, Real.sqrt_div (mul_nonneg (by linarith) K.le),
      Real.sqrt_mul (show 0 ≤ (1 + u) / 2 by linarith), hinge]
    generalize Real.sqrt (gram3 u v w) = x1 at *
    generalize Real.sqrt ((2 - 2 * v) * (2 - 2 * w)) = x2 at *
    generalize Real.sqrt ((1 + u) / 2) = x3 at *
    field_simp
  rw [form v1 w1 g, form v1' w1' g', ← mul_add]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have m : Real.arctan (-hinge u v w) ≤ Real.arctan (hinge u v' w') := Real.arctan_strictMono.monotone (by linarith)
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le m
  rw [Real.arctan_neg, Real.sin_neg] at this
  linarith

section
variable {Y : Config} (A : Faceted Y)

theorem triangle_swap {i j k : Label} (t : triangle A.mask i j k) : triangle A.mask i k j :=
  ⟨t.2.2.1.symm, t.2.1.symm, t.1.symm, (A.mask_sym ..).trans t.2.2.2.2.2, (A.mask_sym ..).trans t.2.2.2.2.1,
    (A.mask_sym ..).trans t.2.2.2.1⟩
theorem T3_swap (i j k : Label) : T3 A i j k = T3 A i k j := by
  unfold T3; exact if_congr ⟨triangle_swap A, triangle_swap A⟩ rfl rfl

theorem T3_two (hy : admissible Y) (cap : Cap Y 0.84) (f : faces A.mask ⊆ A.tiles) (i j : Label) :
    (∑ k, T3 A i j k) = if A.tab i j = true then 2 else 0 := by
  unfold T3
  rw [← card_filter]
  split_ifs with e
  · exact A.two_incident hy (by norm_num) cap f i j e
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun k _ t => e t.2.2.2.1

/-- A sum over ordered pairs of a symmetric function. -/
theorem sum_sym {g : Label → Label → ℝ} (h : ∀ a b, g a b = g b a) (d : ∀ a, g a a = 0) :
    (∑ a, ∑ b, g a b) = 2 * ∑ a, ∑ b, if a < b then g a b else 0 := by
  have h2 : (∑ a, ∑ b, if a < b then g a b else 0) = ∑ a, ∑ b, if b < a then g a b else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [h]
  rw [two_mul]; nth_rw 2 [h2]; rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with x | x | x
  · simp [x, x.not_gt]
  · simp [x, d]
  · simp [x, x.not_gt]

/-- The angles over ordered pairs. -/
theorem angle_sum2 (hy : admissible Y) (cap : Cap Y 0.84) (f : faces A.mask ⊆ A.tiles) (i : Label) :
    (∑ a, ∑ b, (T3 A i a b : ℝ) * angle (prod Y a b) (prod Y i a) (prod Y i b)) = 4 * Real.pi := by
  have h := A.angle_sum hy (by norm_num : (0:ℝ) ≤ 0.84) cap f i
  rw [sum_sym, show (4:ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, ← h]
  · congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold T3
    by_cases x : a < b <;> by_cases y : triangle A.mask i a b <;> simp [x, y] <;> rfl
  · intro a b
    rw [T3_swap]
    congr 1
    unfold angle prod
    rw [real_inner_comm, mul_comm ⟪Y i, Y a⟫, mul_comm (1 - ⟪Y i, Y a⟫ ^ 2)]
  · intro a
    have : T3 A i a a = 0 := if_neg fun t => t.2.1 rfl
    simp [this]

/-- The cosine of a corner is at least `-1/2`. -/
theorem corner_cos (hy : admissible Y) (cap : Cap Y 0.84) (sep : ∀ i j, i ≠ j → prod Y i j < 0.811) {i a b : Label}
    (t : Tri A i a b) : -(1 / 2) ≤ (prod Y a b - prod Y i a * prod Y i b) /
      Real.sqrt ((1 - prod Y i a ^ 2) * (1 - prod Y i b ^ 2)) := by
  have h := tile_sector A hy cap sep t.2.2.2
  have T := A.tile_triangle t.1 t.2.2.1.symm t.2.1 t.2.2.2
  have ea := edge_low A hy cap T.2.2.2.1
  have eb := edge_low A hy cap ((A.mask_sym ..).trans T.2.2.2.2.2)
  have sa := sep i a t.1
  have sb := sep i b t.2.2.1.symm
  change 0.4112 < prod Y i a at ea
  change 0.4112 < prod Y i b at eb
  have a1 : ⟪Y i, Y a⟫ ^ 2 < 1 := by change prod Y i a ^ 2 < 1; nlinarith
  have b1 : ⟪Y i, Y b⟫ ^ 2 < 1 := by change prod Y i b ^ 2 < 1; nlinarith
  have H := hat_inner (hy.2 i) (hy.2 a) (hy.2 b) a1 b1
  have p := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr a1)) (Real.sqrt_pos.mpr (sub_pos.mpr b1))
  rw [Real.sqrt_mul (by change 0 ≤ 1 - ⟪Y i, Y a⟫ ^ 2; linarith)]
  exact (le_div_iff₀ p).mpr ((mul_le_mul_of_nonneg_right h.le p.le).trans_eq H)
end

end
end P24.Plan
