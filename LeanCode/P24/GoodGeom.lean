import P24.Interface

/-! Geometry for the intervals of a labelled minimizer (A43): two sides at a common neighbour bound the third product
from below, and two points on different sides of an edge give crossing arcs. -/

namespace P24.Good
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem self_one {a : V} (ha : ‖a‖ = 1) : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num

theorem inner_low {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ⟪x, y⟫ := by
  have := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at this
  exact (abs_le.mp this).1

/-- One common neighbour. -/
theorem low_one {x y k : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hk : ‖k‖ = 1) {a b : ℝ} (s : 0 ≤ a + b)
    (ha : a ≤ ⟪x, k⟫) (hb : b ≤ ⟪y, k⟫) : (a + b) ^ 2 ≤ 2 * (1 + ⟪x, y⟫) := by
  have c := real_inner_mul_inner_self_le (x + y) k
  rw [self_one hk, inner_add_left, inner_add_left, inner_add_right, inner_add_right, self_one hx, self_one hy,
    real_inner_comm x y] at c
  have := mul_self_le_mul_self s (add_le_add ha hb)
  rw [sq]; linarith

/-- Two common neighbours. -/
theorem low_two {x y k l : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hk : ‖k‖ = 1) (hl : ‖l‖ = 1) {a b c d : ℝ}
    (s : 0 ≤ a + b + c + d) (ha : a ≤ ⟪x, k⟫) (hb : b ≤ ⟪y, k⟫) (hc : c ≤ ⟪x, l⟫) (hd : d ≤ ⟪y, l⟫)
    (kl : ⟪k, l⟫ ≤ 0.811) : (a + b + c + d) ^ 2 ≤ 7.244 * (1 + ⟪x, y⟫) := by
  have e := real_inner_mul_inner_self_le (x + y) (k + l)
  have n : ⟪x + y, x + y⟫ = 2 * (1 + ⟪x, y⟫) := by
    rw [inner_add_left, inner_add_right, inner_add_right, self_one hx, self_one hy, real_inner_comm x y]; ring
  have m : ⟪k + l, k + l⟫ = 2 * (1 + ⟪k, l⟫) := by
    rw [inner_add_left, inner_add_right, inner_add_right, self_one hk, self_one hl, real_inner_comm k l]; ring
  have p : a + b + c + d ≤ ⟪x + y, k + l⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right]; linarith
  have q := mul_self_le_mul_self s p
  rw [n, m] at e
  have t := inner_low hx hy
  have u : 2 * (1 + ⟪x, y⟫) * (2 * (1 + ⟪k, l⟫)) ≤ 2 * (1 + ⟪x, y⟫) * 3.622 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [sq]; linarith

/-- A point in the cone of three points with large products has a product above `.811` with one of them. -/
theorem no_cone {i j p q : V} (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {x y r s : ℝ} (x0 : 0 < x)
    (y0 : 0 < y) (r0 : 0 ≤ r) (e : s • q = x • i + y • j + r • p) (qi : 0 ≤ ⟪q, i⟫ ∧ ⟪q, i⟫ ≤ 0.811)
    (qj : 0 ≤ ⟪q, j⟫ ∧ ⟪q, j⟫ ≤ 0.811) (qp : 0 ≤ ⟪q, p⟫ ∧ ⟪q, p⟫ ≤ 0.811) (ij : 0.509 ≤ ⟪i, j⟫)
    (w : 0.4112 ≤ ⟪i, p⟫ ∧ 0.57 ≤ ⟪j, p⟫ ∨ 0.57 ≤ ⟪i, p⟫ ∧ 0.4112 ≤ ⟪j, p⟫) : False := by
  have s1 : s = x * ⟪q, i⟫ + y * ⟪q, j⟫ + r * ⟪q, p⟫ := by
    have := congrArg (fun v => ⟪q, v⟫) e
    simpa only [inner_add_right, real_inner_smul_right, self_one hq, mul_one] using this
  have s2 : s ^ 2 = x ^ 2 + y ^ 2 + r ^ 2 + 2 * (x * y) * ⟪i, j⟫ + 2 * (x * r) * ⟪i, p⟫ + 2 * (y * r) * ⟪j, p⟫ := by
    have := congrArg (fun v => ⟪v, v⟫) e
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, self_one hq, self_one hi,
      self_one hj, self_one hp, real_inner_comm i j, real_inner_comm i p, real_inner_comm j p] at this
    linear_combination this
  have lo : 0 ≤ s := s1 ▸ add_nonneg (add_nonneg (mul_nonneg x0.le qi.1) (mul_nonneg y0.le qj.1)) (mul_nonneg r0 qp.1)
  have hi' : s ≤ 0.811 * (x + y + r) := by
    have a := mul_le_mul_of_nonneg_left qi.2 x0.le
    have b := mul_le_mul_of_nonneg_left qj.2 y0.le
    have c := mul_le_mul_of_nonneg_left qp.2 r0
    linarith
  have sq := mul_self_le_mul_self lo hi'
  have a := mul_le_mul_of_nonneg_left ij (mul_pos x0 y0).le
  have y2 := mul_pos y0 y0
  have x2 := mul_pos x0 x0
  rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩
  · have b := mul_le_mul_of_nonneg_left w1 (mul_nonneg x0.le r0)
    have c := mul_le_mul_of_nonneg_left w2 (mul_nonneg y0.le r0)
    linarith [mul_self_nonneg (x - 0.4346 * y - 0.7203 * r), mul_self_nonneg (y - 0.7025 * r), mul_self_nonneg r, mul_pos x0 y0, mul_nonneg x0.le r0, mul_nonneg y0.le r0]
  · have b := mul_le_mul_of_nonneg_left w1 (mul_nonneg x0.le r0)
    have c := mul_le_mul_of_nonneg_left w2 (mul_nonneg y0.le r0)
    linarith [mul_self_nonneg (y - 0.4346 * x - 0.7203 * r), mul_self_nonneg (x - 0.7025 * r), mul_self_nonneg r, mul_pos x0 y0, mul_nonneg x0.le r0, mul_nonneg y0.le r0]

/-- The points `i,j` on different sides of the edge `p q`: the arcs `i j` and `p q` cross. -/
theorem cross {i j p q : V} (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (opp : sideMap p q i * sideMap p q j < 0) (qi : 0 ≤ ⟪q, i⟫ ∧ ⟪q, i⟫ ≤ 0.811)
    (qj : 0 ≤ ⟪q, j⟫ ∧ ⟪q, j⟫ ≤ 0.811) (pi : 0 ≤ ⟪p, i⟫ ∧ ⟪p, i⟫ ≤ 0.811) (pj : 0 ≤ ⟪p, j⟫ ∧ ⟪p, j⟫ ≤ 0.811)
    (pq : 0 ≤ ⟪p, q⟫ ∧ ⟪p, q⟫ ≤ 0.811) (ij : 0.509 ≤ ⟪i, j⟫)
    (wp : 0.4112 ≤ ⟪i, p⟫ ∧ 0.57 ≤ ⟪j, p⟫ ∨ 0.57 ≤ ⟪i, p⟫ ∧ 0.4112 ≤ ⟪j, p⟫)
    (wq : 0.4112 ≤ ⟪i, q⟫ ∧ 0.57 ≤ ⟪j, q⟫ ∨ 0.57 ≤ ⟪i, q⟫ ∧ 0.4112 ≤ ⟪j, q⟫) :
    ∃ x y r s : ℝ, 0 < x ∧ 0 < y ∧ 0 < r ∧ 0 < s ∧ x • i + y • j = r • p + s • q := by
  have nz : sideMap p q i ≠ 0 := fun h => by rw [h, zero_mul] at opp; exact lt_irrefl _ opp
  have e := basis_expand p q i j nz
  set r := sideMap j q i / sideMap p q i
  set s := sideMap p j i / sideMap p q i
  have xn : sideMap p q j / sideMap p q i < 0 := by
    rcases mul_neg_iff.mp opp with ⟨a, b⟩ | ⟨a, b⟩
    · exact div_neg_of_neg_of_pos b a
    · exact div_neg_of_pos_of_neg b a
  set z := sideMap p q j / sideMap p q i
  have x0 : 0 < -z := neg_pos.mpr xn
  have e1 : (-z) • i + (1:ℝ) • j = r • p + s • q := by rw [one_smul, neg_smul]; nth_rw 1 [e]; abel
  refine ⟨-z, 1, r, s, x0, one_pos, ?_, ?_, e1⟩
  · by_contra! h
    refine no_cone hi hj hp hq x0 one_pos (neg_nonneg.mpr h) (s := s) ?_ qi qj ⟨?_, ?_⟩ ij wp
    · rw [e1, neg_smul]; abel
    · rw [real_inner_comm]; exact pq.1
    · rw [real_inner_comm]; exact pq.2
  · by_contra! h
    refine no_cone hi hj hq hp x0 one_pos (neg_nonneg.mpr h) (s := r) ?_ pi pj pq ij wq
    rw [e1, neg_smul]; abel

end
end P24.Good
