import P24.HullMask
import P24.HullRadialProjection
import P24.Interface
import Mathlib.Order.CountableDenseLinearOrder

/-! A15: a pair with product at least `.54` is an edge of every hull triangulation. -/

namespace P24.Cross
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace
noncomputable section

theorem self_one {a : V} (ha : ‖a‖ = 1) : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num

/-- The square of the height of a point over the plane of the pair. -/
theorem height {T a b w : ℝ} (hT : 1.54 ≤ T) (hT' : T ≤ 1.622) (ha : a ≤ 0.811) (hb : b ≤ 0.811) (hs : T ≤ a + b)
    (h : (a + b) ^ 2 * (2 - T) + (a - b) ^ 2 * T + 2 * T * (2 - T) * w ^ 2 = 2 * T * (2 - T)) :
    T - 1.315442 ≤ T * w ^ 2 := by
  have d : (a - b) ^ 2 ≤ (1.622 - (a + b)) ^ 2 := by
    rw [← sub_nonneg]
    have : (1.622 - (a + b)) ^ 2 - (a - b) ^ 2 = 4 * ((0.811 - a) * (0.811 - b)) := by ring
    rw [this]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have e := mul_le_mul_of_nonneg_right d (show 0 ≤ T by linarith)
  have f : 0 ≤ (1.622 - (a + b)) * (3.244 + 2 * (a + b) - 3.244 * T) := mul_nonneg (by linarith) (by linarith)
  have g : 0 < 2 - T := by linarith
  have k : 0 ≤ (2 - T) * (2 * (T * w ^ 2) - 2 * (T - 1.315442)) := by linear_combination e + f - h
  have := nonneg_of_mul_nonneg_right k g
  linarith

/-- Two points over and under the plane of the pair which prevent a supporting plane have a large product. -/
theorem near {T e w e' w' p : ℝ} (hT : 1.54 ≤ T) (he : 0 ≤ e) (he' : T + e ≤ 1.622) (hw : 0 < w)
    (k : T - 1.315442 ≤ T * w ^ 2) (s : 0 ≤ e * -w' + e' * w)
    (g : (w * (T + e) - e * w + (w * (T + e') - e * w')) ^ 2 ≤ 2 * (1 + p) * (2 * T * w ^ 2 + e ^ 2)) : 0.516 ≤ p := by
  have hT' : T ≤ 1.622 := by linarith
  have a : 2 * T * w ≤ w * (T + e) - e * w + (w * (T + e') - e * w') := by linarith
  have b := mul_self_le_mul_self (show 0 ≤ 2 * T * w by positivity) a
  have c : e ^ 2 ≤ (1.622 - T) ^ 2 := pow_le_pow_left₀ he (by linarith) 2
  have w2 : 0 < w ^ 2 := by positivity
  have q : 1.516 * (1.622 - T) ^ 2 ≤ (2 * T - 3.032) * (T - 1.315442) := by nlinarith only [hT, hT']
  have r : (2 * T - 3.032) * (T - 1.315442) ≤ (2 * T - 3.032) * (T * w ^ 2) := mul_le_mul_of_nonneg_left k (by linarith)
  have m : 1.516 * (2 * T * w ^ 2 + e ^ 2) ≤ 2 * T ^ 2 * w ^ 2 := by linarith
  have x : 0 < 2 * T * w ^ 2 + e ^ 2 := by positivity
  by_contra lt
  have y : 2 * (1 + p) * (2 * T * w ^ 2 + e ^ 2) < 2 * 1.516 * (2 * T * w ^ 2 + e ^ 2) :=
    mul_lt_mul_of_pos_right (by linarith) x
  linarith

/-- The expansion with respect to three orthogonal unit vectors. -/
theorem expand {p q n : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hn : ‖n‖ = 1) (pq : ⟪p, q⟫ = 0) (np : ⟪n, p⟫ = 0) (nq : ⟪n, q⟫ = 0) (z : V) :
    z = ⟪p, z⟫ • p + ⟪q, z⟫ • q + ⟪n, z⟫ • n := by
  have o : Orthonormal ℝ ![p, q, n] := by
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j h => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | assumption | exact (real_inner_comm _ _).trans (by assumption)
  let b := (basisOfOrthonormalOfCardEqFinrank o (by simp)).toOrthonormalBasis (by simpa using o)
  have e := b.sum_repr z
  rw [Fin.sum_univ_three] at e
  simp only [b.repr_apply_apply] at e
  have b0 : b 0 = p := by simp [b]
  have b1 : b 1 = q := by simp [b]
  have b2 : b 2 = n := by simp [b]
  rw [b0, b1, b2] at e
  exact e.symm

/-- Two orthogonal unit vectors have a common normal. -/
theorem normal {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (pq : ⟪p, q⟫ = 0) : ∃ n : V, ‖n‖ = 1 ∧ ⟪n, p⟫ = 0 ∧ ⟪n, q⟫ = 0 := by
  have o : Orthonormal ℝ ((({0, 1} : Set (Fin 3))).domRestrict ![p, q, 0]) := by
    constructor
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl <;> assumption
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        first | exact absurd rfl h | exact pq | exact (real_inner_comm _ _).trans pq
  obtain ⟨b, hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 : b 0 = p := hb 0 (by simp)
  have b1 : b 1 = q := hb 1 (by simp)
  exact ⟨b 2, b.orthonormal.1 2, b0 ▸ b.orthonormal.2 (by decide), b1 ▸ b.orthonormal.2 (by decide)⟩

/-- Coordinates with respect to a pair and its normal. -/
theorem coords {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {T : ℝ} (hT : 1 + ⟪x, y⟫ = T) (T0 : 0 < T) (T2 : T < 2) :
    ∃ n : V, ‖n‖ = 1 ∧ ⟪n, x⟫ = 0 ∧ ⟪n, y⟫ = 0 ∧ ∀ z : V,
      z = ((⟪x, z⟫ + ⟪y, z⟫) / (2 * T)) • (x + y) + ((⟪x, z⟫ - ⟪y, z⟫) / (2 * (2 - T))) • (x - y) + ⟪n, z⟫ • n := by
  have xx := self_one hx; have yy := self_one hy
  have yx : ⟪y, x⟫ = ⟪x, y⟫ := real_inner_comm _ _
  have s : ‖x + y‖ ^ 2 = 2 * T := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, xx, yy, yx]; linarith
  have d : ‖x - y‖ ^ 2 = 2 * (2 - T) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, xx, yy, yx]; linarith
  have s0 : ‖x + y‖ ≠ 0 := fun e => by rw [e] at s; norm_num at s; linarith
  have d0 : ‖x - y‖ ≠ 0 := fun e => by rw [e] at d; norm_num at d; linarith
  have hp : ‖‖x + y‖⁻¹ • (x + y)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ s0]
  have hq : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ d0]
  have pq : ⟪‖x + y‖⁻¹ • (x + y), ‖x - y‖⁻¹ • (x - y)⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right, xx, yy, yx]; ring
  obtain ⟨n, hn, np, nq⟩ := normal hp hq pq
  rw [real_inner_smul_right] at np nq
  have np' := (mul_eq_zero.mp np).resolve_left (inv_ne_zero s0)
  have nq' := (mul_eq_zero.mp nq).resolve_left (inv_ne_zero d0)
  rw [inner_add_right] at np'; rw [inner_sub_right] at nq'
  refine ⟨n, hn, by linarith, by linarith, fun z => ?_⟩
  have e := expand hp hq hn pq (by rw [real_inner_smul_right, np]) (by rw [real_inner_smul_right, nq]) z
  rw [real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_sub_left, smul_smul, smul_smul] at e
  rw [show (⟪x, z⟫ + ⟪y, z⟫) / (2 * T) = ‖x + y‖⁻¹ * (⟪x, z⟫ + ⟪y, z⟫) * ‖x + y‖⁻¹ by rw [← s]; field_simp,
    show (⟪x, z⟫ - ⟪y, z⟫) / (2 * (2 - T)) = ‖x - y‖⁻¹ * (⟪x, z⟫ - ⟪y, z⟫) * ‖x - y‖⁻¹ by rw [← d]; field_simp]
  exact e

/-! ## The configuration -/
section
variable {Y : Config} (hy : admissible Y) {i j : Label} (up : ∀ i j, i ≠ j → prod Y i j < 0.811) (ij : i ≠ j) (big : 0.54 ≤ prod Y i j)
include hy up ij big

/-- The pair has a supporting plane which contains no other point, or its arc crosses an arc between two points with a large product. -/
theorem split : (∃ v : V, ∃ c : ℝ, 0 < c ∧ ⟪v, Y i⟫ = c ∧ ⟪v, Y j⟫ = c ∧ ∀ k, k ≠ i → k ≠ j → ⟪v, Y k⟫ < c) ∨
    ∃ k l, k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ Cross Y i j k l ∧ 0.516 ≤ prod Y k l := by
  have hij := up i j ij
  obtain ⟨T, hT⟩ : ∃ T, 1 + ⟪Y i, Y j⟫ = T := ⟨_, rfl⟩
  have T1 : 1.54 ≤ T := by unfold prod at big; linarith
  have T2 : T ≤ 1.811 := by unfold prod at hij; linarith
  have T0 : 0 < T := by linarith
  obtain ⟨n, hn, ni, nj, co⟩ := coords (hy.2 i) (hy.2 j) hT T0 (by linarith)
  let a : Label → ℝ := fun k => ⟪Y i, Y k⟫
  let b : Label → ℝ := fun k => ⟪Y j, Y k⟫
  let w : Label → ℝ := fun k => ⟪n, Y k⟫
  have ha : ∀ k, k ≠ i → a k < 0.811 := fun k h => up i k h.symm
  have hb : ∀ k, k ≠ j → b k < 0.811 := fun k h => up j k h.symm
  have ii := self_one (hy.2 i); have jj := self_one (hy.2 j)
  have ji : ⟪Y j, Y i⟫ = ⟪Y i, Y j⟫ := real_inner_comm _ _
  have nrm : ∀ k, (a k + b k) ^ 2 * (2 - T) + (a k - b k) ^ 2 * T + 2 * T * (2 - T) * w k ^ 2 = 2 * T * (2 - T) := fun k => by
    have e := congrArg (fun v => ⟪v, Y k⟫) (co (Y k))
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, self_one (hy.2 k)] at e
    change 1 = (a k + b k) / (2 * T) * (a k + b k) + (a k - b k) / (2 * (2 - T)) * (a k - b k) + w k * w k at e
    have d0 : 2 - T ≠ 0 := by linarith
    field_simp at e
    linarith
  -- the height of a point which is not below the line
  have ht : ∀ k, k ≠ i → k ≠ j → T ≤ a k + b k → T ≤ 1.622 ∧ T - 1.315442 ≤ T * w k ^ 2 := fun k h1 h2 h => by
    have t : T ≤ 1.622 := by linarith [ha k h1, hb k h2]
    exact ⟨t, height T1 t (ha k h1).le (hb k h2).le h (nrm k)⟩
  -- two bad points
  have bad : ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → 0 < w k → w l < 0 → 0 ≤ (a k + b k - T) * -w l + (a l + b l - T) * w k →
      Cross Y i j k l ∧ 0.516 ≤ prod Y k l := by
    intro k l ki kj li lj wk wl s
    constructor
    · -- the arcs cross
      have e : (-w l) • Y k + w k • Y l = ((-w l * (a k + b k) + w k * (a l + b l)) / (2 * T)) • (Y i + Y j) +
          ((-w l * (a k - b k) + w k * (a l - b l)) / (2 * (2 - T))) • (Y i - Y j) := by
        have ek := co (Y k); have el := co (Y l)
        change Y k = ((a k + b k) / (2 * T)) • (Y i + Y j) + ((a k - b k) / (2 * (2 - T))) • (Y i - Y j) + w k • n at ek
        change Y l = ((a l + b l) / (2 * T)) • (Y i + Y j) + ((a l - b l) / (2 * (2 - T))) • (Y i - Y j) + w l • n at el
        conv_lhs => rw [ek, el]
        module
      set A := -w l * (a k + b k) + w k * (a l + b l)
      set B := -w l * (a k - b k) + w k * (a l - b l)
      have hA : (w k - w l) * T ≤ A := by simp only [A]; linarith
      have g1 := mul_lt_mul_of_pos_left (ha k ki) (neg_pos.mpr wl)
      have g2 := mul_lt_mul_of_pos_left (hb k kj) (neg_pos.mpr wl)
      have g3 := mul_lt_mul_of_pos_left (ha l li) wk
      have g4 := mul_lt_mul_of_pos_left (hb l lj) wk
      have p1 : A + B < 1.622 * (w k - w l) := by simp only [A, B]; linarith
      have p2 : A - B < 1.622 * (w k - w l) := by simp only [A, B]; linarith
      have d0 : 0 < 2 - T := by linarith
      have r0 : 0 < w k - w l := by linarith
      have q0 : T ≤ 1.622 := by
        by_contra h
        have := mul_lt_mul_of_pos_left (not_le.mp h) r0
        linarith
      have q1 : (w k - w l) * T * (2 - T) ≤ A * (2 - T) := mul_le_mul_of_nonneg_right hA d0.le
      have q2 : 0 < (w k - w l) * (2 * T - 1.622) := mul_pos r0 (by linarith)
      have c1 : 0 < A * (2 - T) + B * T := by
        have := mul_lt_mul_of_pos_right p2 T0
        nlinarith only [this, hA, r0, T1, T0, q0]
      have c2 : 0 < A * (2 - T) - B * T := by
        have := mul_lt_mul_of_pos_right p1 T0
        nlinarith only [this, hA, r0, T1, T0, q0]
      have T' : T ≠ 0 := T0.ne'
      have d' : 2 - T ≠ 0 := d0.ne'
      refine ⟨(A * (2 - T) + B * T) / (2 * T * (2 - T)), (A * (2 - T) - B * T) / (2 * T * (2 - T)), -w l, w k,
        div_pos c1 (by positivity), div_pos c2 (by positivity), neg_pos.mpr wl, wk, ?_⟩
      rw [e, show (A * (2 - T) + B * T) / (2 * T * (2 - T)) = A / (2 * T) + B / (2 * (2 - T)) by field_simp,
        show (A * (2 - T) - B * T) / (2 * T * (2 - T)) = A / (2 * T) - B / (2 * (2 - T)) by field_simp]
      module
    · -- the product is large
      have key : ∀ (k l : Label) (m : V), k ≠ i → k ≠ j → ⟪m, m⟫ = 1 → ⟪m, Y i⟫ = 0 → ⟪m, Y j⟫ = 0 → ⟪m, Y k⟫ ^ 2 = w k ^ 2 → 0 < ⟪m, Y k⟫ →
          0 ≤ a k + b k - T → 0 ≤ (a k + b k - T) * -⟪m, Y l⟫ + (a l + b l - T) * ⟪m, Y k⟫ → 0.516 ≤ prod Y k l := by
        intro k l m ki kj mm mi mj mk m0 e0 s
        obtain ⟨t, h⟩ := ht k ki kj (by linarith)
        rw [← mk] at h
        refine near T1 e0 (by linarith [ha k ki, hb k kj]) m0 h s ?_
        have c := real_inner_mul_inner_self_le (⟪m, Y k⟫ • (Y i + Y j) - (a k + b k - T) • m) (Y k + Y l)
        have im : ⟪Y i, m⟫ = 0 := (real_inner_comm _ _).trans mi
        have jm : ⟪Y j, m⟫ = 0 := (real_inner_comm _ _).trans mj
        have lk : ⟪Y l, Y k⟫ = prod Y k l := real_inner_comm _ _
        have kl : ⟪Y k, Y l⟫ = prod Y k l := rfl
        simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, im, jm, mi, mj, mm,
          ii, jj, ji, lk, kl, self_one (hy.2 k), self_one (hy.2 l)] at c
        have e1 : ⟪Y i, Y k⟫ = a k := rfl
        have e2 : ⟪Y j, Y k⟫ = b k := rfl
        have e3 : ⟪Y i, Y l⟫ = a l := rfl
        have e4 : ⟪Y j, Y l⟫ = b l := rfl
        have e5 : ⟪Y i, Y j⟫ = T - 1 := by linarith
        rw [e1, e2, e3, e4, e5] at c
        linarith
      rcases le_total 0 (a k + b k - T) with h | h
      · exact key k l n ki kj (self_one hn) ni nj rfl wk h s
      · have h' : 0 ≤ a l + b l - T := by
          have := mul_nonneg (neg_nonneg.mpr h) (neg_nonneg.mpr wl.le)
          exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (a l + b l - T) * w k) wk
        have := key l k (-n) li lj (by rw [inner_neg_neg, self_one hn]) (by rw [inner_neg_left, ni, neg_zero]) (by rw [inner_neg_left, nj, neg_zero])
          (by rw [inner_neg_left, neg_sq]) (by rw [inner_neg_left]; exact neg_pos.mpr wl) h' (by
            rw [inner_neg_left, inner_neg_left]
            change 0 ≤ (a l + b l - T) * - -w k + (a k + b k - T) * -w l
            linarith)
        rwa [show prod Y l k = prod Y k l from real_inner_comm _ _] at this
  by_cases H : ∃ k l, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ 0 < w k ∧ w l < 0 ∧ 0 ≤ (a k + b k - T) * -w l + (a l + b l - T) * w k
  · obtain ⟨k, l, ki, kj, li, lj, wk, wl, s⟩ := H
    refine .inr ⟨k, l, ?_, ki.symm, li.symm, kj.symm, lj.symm, bad k l ki kj li lj wk wl s⟩
    rintro rfl; exact lt_asymm wk wl
  · left
    -- a number between the two sets of bounds
    obtain ⟨c, h1, h2⟩ := Order.exists_between_finsets
      ((univ.filter fun l : Label => l ≠ i ∧ l ≠ j ∧ w l < 0).image fun l => (a l + b l - T) / -w l)
      ((univ.filter fun k : Label => k ≠ i ∧ k ≠ j ∧ 0 < w k).image fun k => -(a k + b k - T) / w k) (by
        intro x hx y hy'
        simp only [mem_image, mem_filter, mem_univ, true_and] at hx hy'
        obtain ⟨l, ⟨li, lj, wl⟩, rfl⟩ := hx
        obtain ⟨k, ⟨ki, kj, wk⟩, rfl⟩ := hy'
        rw [div_lt_div_iff₀ (neg_pos.mpr wl) wk]
        by_contra h
        exact H ⟨k, l, ki, kj, li, lj, wk, wl, by linarith [not_lt.mp h]⟩)
    refine ⟨Y i + Y j + c • n, T, T0, ?_, ?_, fun k ki kj => ?_⟩
    · rw [inner_add_left, inner_add_left, real_inner_smul_left, ii, ji, ni]; linarith
    · rw [inner_add_left, inner_add_left, real_inner_smul_left, jj, nj]; linarith
    · rw [inner_add_left, inner_add_left, real_inner_smul_left]
      change a k + b k + c * w k < T
      rcases lt_trichotomy (w k) 0 with h | h | h
      · have := h1 _ (mem_image.mpr ⟨k, by simp [ki, kj, h], rfl⟩)
        rw [div_lt_iff₀ (neg_pos.mpr h)] at this
        linarith
      · rw [h, mul_zero, add_zero]
        by_contra g
        have := (ht k ki kj (not_lt.mp g)).2
        rw [h] at this; norm_num at this; linarith
      · have := h2 _ (mem_image.mpr ⟨k, by simp [ki, kj, h], rfl⟩)
        rw [lt_div_iff₀ h] at this
        linarith
end

/-- A pair with a supporting plane which contains no other point is an edge of every triangulation of the hull. -/
theorem edge_of_support {Y : Config} (hy : admissible Y) (A : Faceted Y) {h : ℝ} (hh : 0 ≤ h) (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫)
    {i j : Label} (ij : i ≠ j) {v : V} {c : ℝ} (hi : ⟪v, Y i⟫ = c) (hj : ⟪v, Y j⟫ = c) (c0 : 0 < c)
    (hk : ∀ k, k ≠ i → k ≠ j → ⟪v, Y k⟫ < c) : A.tab i j = true := by
  let q : V := (1 / 2 : ℝ) • Y i + (1 / 2 : ℝ) • Y j
  have hq : ⟪v, q⟫ = c := by simp only [q, inner_add_right, real_inner_smul_right, hi, hj]; ring
  have hk' : ∀ k, ⟪v, Y k⟫ ≤ c := fun k => by
    by_cases h1 : k = i
    · rw [h1, hi]
    · by_cases h2 : k = j
      · rw [h2, hj]
      · exact (hk k h1 h2).le
  have mq : q ∈ convexHull ℝ (Set.range Y) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self i)) (subset_convexHull ℝ _ (Set.mem_range_self j)) (by norm_num) (by norm_num) (by norm_num)
  have sub : convexHull ℝ (Set.range Y) ⊆ {x | ⟪v, x⟫ ≤ c} := by
    refine convexHull_min ?_ (convex_halfSpace_le (innerSL ℝ v).isLinear c)
    rintro _ ⟨k, rfl⟩; exact hk' k
  have v0 : v ≠ 0 := by rintro rfl; rw [inner_zero_left] at hi; linarith
  have fr : q ∈ frontier (convexHull ℝ (Set.range Y)) := by
    refine ⟨subset_closure mq, fun hin => ?_⟩
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hin)
    have n0 : 0 < ‖v‖ := norm_pos_iff.mpr v0
    have m : q + (ε / 2 / ‖v‖) • v ∈ Metric.ball q ε := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ n0.ne']
      linarith
    have k := sub (he m)
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right, hq, real_inner_self_eq_norm_sq] at k
    have : 0 < ε / 2 / ‖v‖ * ‖v‖ ^ 2 := by positivity
    linarith
  rw [A.boundary_tiles hy hh cap] at fr
  simp only [Set.mem_iUnion] at fr
  obtain ⟨t, ht, qt⟩ := fr
  have both : ∀ {i j : Label}, i ≠ j → ⟪v, Y i⟫ = c → ⟪v, Y j⟫ = c → (∀ k, k ≠ i → k ≠ j → ⟪v, Y k⟫ < c) →
      (1 / 2 : ℝ) • Y i + (1 / 2 : ℝ) • Y j ∈ geomCell Y t → i ∈ t := by
    intro i j ij hi hj hk qt
    by_contra no
    -- then the midpoint would be `Y j`
    have cut := cutFace Y t v c (fun k _ => by
      by_cases h1 : k = i
      · rw [h1, hi]
      · by_cases h2 : k = j
        · rw [h2, hj]
        · exact (hk k h1 h2).le)
    have m : (1 / 2 : ℝ) • Y i + (1 / 2 : ℝ) • Y j ∈ geomCell Y {j} := by
      have : (1 / 2 : ℝ) • Y i + (1 / 2 : ℝ) • Y j ∈ geomCell Y t ∩ {x | ⟪v, x⟫ = c} :=
        ⟨qt, by simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right, hi, hj]; ring⟩
      rw [← cut] at this
      refine convexHull_mono (Set.image_mono ?_) this
      intro k hk'
      have hk' := mem_filter.mp (mem_coe.mp hk')
      by_contra h2
      have h2 : k ≠ j := fun e => h2 (by simp [e])
      exact (hk k (fun e => no (e ▸ hk'.1)) h2).ne hk'.2
    rw [geomCell, coe_singleton, Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] at m
    refine ij (hy.1 ?_)
    have e : (1 / 2 : ℝ) • Y i = (1 / 2 : ℝ) • Y j := by
      have : (1 / 2 : ℝ) • Y i = Y j - (1 / 2 : ℝ) • Y j := eq_sub_of_add_eq m
      rw [this]; module
    exact smul_right_injective V (by norm_num : (1 / 2 : ℝ) ≠ 0) e
  have it := both ij hi hj hk qt
  have jt := both ij.symm hj hi (fun k a b => hk k b a) (by rw [add_comm]; exact qt)
  exact (adjacent_graphWord _ i j).trans ((tileEdge_true _ i j).mpr ⟨ij, t, ht, it, jt⟩)

theorem s15 (h09 : S09) (h10 : S10) (h14 : S14) : S15 := by
  intro Y low A i j ij big
  rcases split low.1 (h09 Y low) ij big with ⟨v, c, c0, hi, hj, hk⟩ | ⟨k, l, kl, ik, il, jk, jl, cr, p⟩
  · exact edge_of_support low.1 A (by norm_num : (0:ℝ) ≤ 0.84) (h10 Y low) ij hi hj c0 hk
  · exact absurd ⟨by linarith, p, by linarith⟩ (h14 Y low i j k l ij kl ik il jk jl cr).1

end
end P24.Cross
