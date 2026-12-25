import P24.PriceLow
/-!
# The Bernstein bound at a point
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC
/-- Bernstein polynomials of degree 2 on `[-1,1]` -/
def bB : ℕ → ℝ → ℝ
  | 0, x => (1 - x)^2 / 4
  | 1, x => (1 - x^2) / 2
  | _, x => (1 + x)^2 / 4
theorem bB_nonneg {x : ℝ} (h : |x| ≤ 1) (j : ℕ) : 0 ≤ bB j x := by
  have := (sq_le_one_iff_abs_le_one x).mpr h
  match j with
  | 0 => exact div_nonneg (sq_nonneg _) (by norm_num)
  | 1 => exact div_nonneg (by linarith) (by norm_num)
  | _ + 2 => exact div_nonneg (sq_nonneg _) (by norm_num)
theorem bB_sum (x : ℝ) : ∑ j ∈ range 3, bB j x = 1 := by simp only [sum_range_succ, sum_range_zero, bB]; ring
/-- `x^e`, and `x` for `e = 3` -/
def pq : ℕ → ℝ → ℝ
  | 3, x => x
  | e, x => x^e
theorem bB_d0 (x : ℝ) : ∀ e < 4, ∑ j ∈ range 3, bB j x * (d0 e j : ℝ) = pq e x := by
  intro e he
  interval_cases e <;> simp [sum_range_succ, bB, d0, pq] <;> ring
def J3 : Finset (ℕ × ℕ × ℕ) := range 3 ×ˢ range 3 ×ˢ range 3
/-- weights of the entries -/
def wB (x : Fin 3 → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := bB p.1 (x 0) * (bB p.2.1 (x 1) * bB p.2.2 (x 2))
theorem sum_J3 (f g h : ℕ → ℝ) : ∑ p ∈ J3, f p.1 * (g p.2.1 * h p.2.2) = (∑ j ∈ range 3, f j) * ((∑ j ∈ range 3, g j) * ∑ j ∈ range 3, h j) := by
  rw [J3, sum_product, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
theorem wB_sum (x : Fin 3 → ℝ) : ∑ p ∈ J3, wB x p = 1 := by
  simp only [wB]; rw [sum_J3 (fun j => bB j (x 0)) (fun j => bB j (x 1)) (fun j => bB j (x 2)), bB_sum, bB_sum, bB_sum]; norm_num
theorem wB_nonneg {x : Fin 3 → ℝ} (h : ∀ i, |x i| ≤ 1) (p : ℕ × ℕ × ℕ) : 0 ≤ wB x p := mul_nonneg (bB_nonneg (h 0) _) (mul_nonneg (bB_nonneg (h 1) _) (bB_nonneg (h 2) _))
theorem jt_img : ∀ k < 3, (range 27).image (jt k) = J3 ∧ ∀ a < 27, ∀ b < 27, jt k a = jt k b → a = b := by decide +kernel
theorem sum_jt {k : ℕ} (hk : k < 3) (f : ℕ × ℕ × ℕ → ℝ) : ∑ b ∈ range 27, f (jt k b) = ∑ p ∈ J3, f p := by
  obtain ⟨h1, h2⟩ := jt_img k hk
  rw [← h1, sum_image fun a ha b hb e => h2 a (mem_range.mp ha) b (mem_range.mp hb) e]
theorem wB_pt3 (x : Fin 3 → ℝ) {t : ℕ × ℕ × ℕ} (ht : t ∈ tri) : ∑ p ∈ J3, wB x p * (pt3 t p : ℝ) = fac t * (pq t.1 (x 0) * (pq t.2.1 (x 1) * pq t.2.2 (x 2))) := by
  simp only [tri, mem_filter, mem_product, mem_range] at ht
  rw [← bB_d0 _ _ ht.1.1, ← bB_d0 _ _ ht.1.2.1, ← bB_d0 _ _ ht.1.2.2, ← sum_J3 (fun j => bB j (x 0) * (d0 t.1 j : ℝ)) (fun j => bB j (x 1) * (d0 t.2.1 j : ℝ)) (fun j => bB j (x 2) * (d0 t.2.2 j : ℝ)), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [wB, pt3]; push_cast; ring
/-- the pure cubic terms -/
theorem cube_near {x : ℝ} (h : |x| ≤ 1) : |3 * x - 4 * x^3| ≤ 1 := by
  obtain ⟨a, b⟩ := abs_le.mp h
  rw [abs_le]; constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sq_nonneg (2*x + 1))]
  · nlinarith [mul_nonneg (show 0 ≤ 1 + x by linarith) (sq_nonneg (2*x - 1))]
theorem mono_near {x : Fin 3 → ℝ} (h : ∀ i, |x i| ≤ 1) {t : ℕ × ℕ × ℕ} (ht : t ∈ tri) (c : ℝ) :
    c * (fac t * (pq t.1 (x 0) * (pq t.2.1 (x 1) * pq t.2.2 (x 2)))) ≤ 4 * (c * mo x (tm t)) + if isC t then |c| else 0 := by
  have cu {y : ℝ} (hy : |y| ≤ 1) : c * (3 * y) ≤ 4 * (c * y^3) + |c| := by
    have := (le_abs_self _).trans ((abs_mul c (3*y - 4*y^3)).le.trans (mul_le_mul_of_nonneg_left (cube_near hy) (abs_nonneg c)))
    linarith
  have T : tri = tl.toFinset := by decide +kernel
  rw [T] at ht
  simp only [tl, List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at ht
  have m (a b d : ℕ) : mo x (tm (a, b, d)) = x 0^a * (x 1^b * x 2^d) := by simp [mo, mul_assoc]
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [m] <;> simp [fac, isC, pq]
  all_goals first
    | (have := cu (h 0); linarith)
    | (have := cu (h 1); linarith)
    | (have := cu (h 2); linarith)
/-- **the lanes of one block are Bernstein coefficients of a lower bound** -/
theorem low_pt {z k c0 : ℕ} {ℓ : ℕ → ℕ} (hl : ∀ β < 81, ℓ β < 2^24) (hc : c0 ≤ 2^60) (h : lowL z k c0 (ln 72 81 ℓ) = true) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) {j : ℕ} (hj : j < 3) :
    ∑ b ∈ range 27, wB x (jt j b) * ℓ (27 * j + b) ≤ c0 - k + at' x (Tp 26 z) := by
  have L := lowL_sound hl hc h
  set c : ℕ × ℕ × ℕ → ℝ := fun t => (zd 26 z (tw t) : ℝ) - 2^25 with hcdef
  have T : tri = tl.toFinset := by decide +kernel
  have nd : tl.Nodup := by decide +kernel
  have L' : ∀ b ∈ range 27, 4 * (ℓ (27 * j + b) : ℝ) + 4 * k + cub z ≤ 4 * c0 + ∑ t ∈ tri, c t * (pt3 t (jt j b) : ℝ) := by
    intro b hb
    have hb := mem_range.mp hb
    have q := L (27 * j + b) (by omega)
    rw [← List.sum_toFinset _ nd, ← T] at q
    have e : ∀ t, pte t (27 * j + b) = pt3 t (jt j b) := fun t => by rw [pte, show (27 * j + b) / 27 = j by omega, show (27 * j + b) % 27 = b by omega]
    simp only [e] at q
    have q' : ((4 * (ℓ (27 * j + b) : ℤ) + 4 * k + cub z : ℤ) : ℝ) ≤ ((4 * c0 + ∑ t ∈ tri, ((zd 26 z (tw t) : ℤ) - 2^25) * pt3 t (jt j b) : ℤ) : ℝ) := by exact_mod_cast q
    push_cast at q'; simp only [hcdef]; norm_num at q' ⊢; exact q'
  have s1 := sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (L' b hb) (wB_nonneg hx (jt j b))
  have w1 : ∑ b ∈ range 27, wB x (jt j b) = 1 := by rw [sum_jt hj]; exact wB_sum x
  have lhs : ∑ b ∈ range 27, wB x (jt j b) * (4 * (ℓ (27 * j + b) : ℝ) + 4 * k + cub z) = 4 * (∑ b ∈ range 27, wB x (jt j b) * ℓ (27 * j + b)) + (4 * k + cub z) := by
    rw [mul_sum]
    calc _ = ∑ b ∈ range 27, (4 * (wB x (jt j b) * (ℓ (27 * j + b) : ℝ)) + wB x (jt j b) * (4 * k + cub z)) := sum_congr rfl fun b _ => by ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, w1, one_mul]
  have rhs : ∑ b ∈ range 27, wB x (jt j b) * (4 * c0 + ∑ t ∈ tri, c t * (pt3 t (jt j b) : ℝ)) = 4 * c0 + ∑ t ∈ tri, c t * (fac t * (pq t.1 (x 0) * (pq t.2.1 (x 1) * pq t.2.2 (x 2)))) := by
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul, w1, one_mul]; congr 1
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [← wB_pt3 x ht, ← sum_jt hj, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [lhs, rhs] at s1
  have s2 := sum_le_sum fun t ht => mono_near hx ht (c t)
  have cb : ∑ t ∈ tri, (if isC t then |c t| else 0) = cub z := by
    rw [← sum_filter, show (tri.filter fun t => isC t = true) = {(3,0,0), (0,3,0), (0,0,3)} by decide +kernel,
      sum_insert (by decide), sum_insert (by decide), sum_singleton, cub]
    simp only [hcdef, tw]; push_cast; norm_num
  have at0 : at' x (Tp 26 z) = ∑ t ∈ tri, c t * mo x (tm t) := by
    rw [Tp, at_tri]; refine sum_congr rfl fun t _ => ?_
    simp only [hcdef]; push_cast; norm_num
  rw [sum_add_distrib, cb, ← mul_sum, ← at0] at s2
  linarith
end P24.PriceCalc
