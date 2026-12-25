import P24.TermKer
import P24.Harmonic
import P24.TermGood
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The rooted forms are positive

For every root the sum of the rooted form over all pairs of points is a sum over the columns of a Gram factor of the
kernels `Q k` with real weights at the points. -/

noncomputable section
namespace P24.Term
open Finset
open scoped RealInnerProductSpace

theorem north {p : V} (hp : ‖p‖ = 1) : ∃ R : V ≃ₗᵢ[ℝ] V, ∀ x : V, R x 2 = ⟪p, x⟫ := by
  let z : V := EuclideanSpace.single 2 1
  have hz : ‖p‖ = ‖z‖ := by simp [hp, z]
  let R := (Submodule.span ℝ ({p - z} : Set V))ᗮ.reflection
  have h : R p = z := Submodule.reflection_sub hz
  exact ⟨R, fun x => by
    calc R x 2 = ⟪z, R x⟫ := by simp [z, EuclideanSpace.inner_single_left]
      _ = ⟪p, x⟫ := by rw [← h, R.inner_map_map]⟩

/-- The kernels with real weights at a root `p`. -/
theorem kernel_nonneg {p : V} (hp : ‖p‖ = 1) {X : Label → V} (hx : ∀ i, ‖X i‖ = 1) (k : ℕ) (w : Label → ℝ) :
    0 ≤ ∑ j, ∑ h, w j * w h * Zonal.Q k ⟪p, X j⟫ ⟪p, X h⟫ ⟪X j, X h⟫ := by
  obtain ⟨R, hR⟩ := north hp
  have h := Zonal.Q_nonneg (Matrix.posSemidef_vecMulVec_self_star w) (X := fun i => R (X i))
    (fun i => (R.norm_map (X i)).trans (hx i)) k (fun _ => 1)
  simpa [Matrix.vecMulVec, hR, R.inner_map_map] using h

theorem gram_nonneg {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ - ⟪x, y⟫ ^ 2 - ⟪x, z⟫ ^ 2 - ⟪y, z⟫ ^ 2 := by
  obtain ⟨R, hR⟩ := north hx
  simpa only [hR, R.inner_map_map] using
    Zonal.det_nonneg ((R.norm_map y).trans hy) ((R.norm_map z).trans hz)

namespace Dat
variable (D : Dat)

/-- the positive part of the rooted form at the relative labels `a`, `b` -/
def R0 (a b : ℕ) (u v w : ℝ) : ℝ :=
  ∑ k ∈ range 6, Zonal.Q k u v w * ∑ q ∈ range (6 - k), ∑ p ∈ range (6 - k), D.g k a p b q * D.f a u ^ p * D.f b v ^ q

/-- The Gram matrices have real factors. -/
def Psd : Prop := ∀ k < 6, ∃ (r : ℕ) (y : ℕ → ℕ → ℝ), ∀ a < 24, ∀ b < 24, ∀ p < 6 - k, ∀ q < 6 - k,
  D.g k a p b q = ∑ c ∈ range r, y c (a * (6 - k) + p) * y c (b * (6 - k) + q)

theorem R0_nonneg {D : Dat} (hD : D.Psd) {X : Config} (hx : ∀ i, ‖X i‖ = 1) (i : Label) :
    0 ≤ ∑ j, ∑ h, D.R0 (mu (iv i) j) (mu (iv i) h) ⟪X i, X j⟫ ⟪X i, X h⟫ ⟪X j, X h⟫ := by
  unfold R0
  have e : ∑ j, ∑ h, ∑ k ∈ range 6, Zonal.Q k ⟪X i, X j⟫ ⟪X i, X h⟫ ⟪X j, X h⟫ * ∑ q ∈ range (6 - k), ∑ p ∈ range (6 - k),
      D.g k (mu (iv i) j) p (mu (iv i) h) q * D.f (mu (iv i) j) ⟪X i, X j⟫ ^ p * D.f (mu (iv i) h) ⟪X i, X h⟫ ^ q =
      ∑ k ∈ range 6, ∑ j, ∑ h, Zonal.Q k ⟪X i, X j⟫ ⟪X i, X h⟫ ⟪X j, X h⟫ * ∑ q ∈ range (6 - k), ∑ p ∈ range (6 - k),
      D.g k (mu (iv i) j) p (mu (iv i) h) q * D.f (mu (iv i) j) ⟪X i, X j⟫ ^ p * D.f (mu (iv i) h) ⟪X i, X h⟫ ^ q := by
    exact (sum_congr rfl fun j _ => sum_comm).trans sum_comm
  rw [e]
  refine sum_nonneg fun k hk => ?_
  obtain ⟨r, y, hy⟩ := hD k (mem_range.mp hk)
  let w : ℕ → Label → ℝ := fun c j =>
    ∑ p ∈ range (6 - k), y c ((mu (iv i) j : Label) * (6 - k) + p) * D.f (mu (iv i) j) ⟪X i, X j⟫ ^ p
  have e2 : ∀ j h : Label, ∑ q ∈ range (6 - k), ∑ p ∈ range (6 - k),
      D.g k (mu (iv i) j) p (mu (iv i) h) q * D.f (mu (iv i) j) ⟪X i, X j⟫ ^ p * D.f (mu (iv i) h) ⟪X i, X h⟫ ^ q
      = ∑ c ∈ range r, w c j * w c h := by
    intro j h
    have : ∀ c, w c j * w c h = ∑ q ∈ range (6 - k), ∑ p ∈ range (6 - k),
        y c ((mu (iv i) j : Label) * (6 - k) + p) * y c ((mu (iv i) h : Label) * (6 - k) + q) *
          D.f (mu (iv i) j) ⟪X i, X j⟫ ^ p * D.f (mu (iv i) h) ⟪X i, X h⟫ ^ q := by
      intro c
      simp only [w]
      rw [sum_mul_sum, sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
    rw [sum_congr (s₁ := range r) rfl fun c _ => this c]
    refine (sum_comm.trans (sum_congr rfl fun q hq => sum_comm.trans (sum_congr rfl fun p hp => ?_))).symm
    rw [hy _ (mu (iv i) j).isLt _ (mu (iv i) h).isLt p (mem_range.mp hp) q (mem_range.mp hq), sum_mul, sum_mul]
  have e3 : ∑ j, ∑ h, Zonal.Q k ⟪X i, X j⟫ ⟪X i, X h⟫ ⟪X j, X h⟫ * ∑ q ∈ range (6 - k), ∑ p ∈ range (6 - k),
      D.g k (mu (iv i) j) p (mu (iv i) h) q * D.f (mu (iv i) j) ⟪X i, X j⟫ ^ p * D.f (mu (iv i) h) ⟪X i, X h⟫ ^ q
      = ∑ c ∈ range r, ∑ j, ∑ h, w c j * w c h * Zonal.Q k ⟪X i, X j⟫ ⟪X i, X h⟫ ⟪X j, X h⟫ := by
    simp only [e2, mul_sum]
    refine ((sum_congr rfl fun j _ => sum_comm).trans sum_comm).trans ?_
    exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => by ring
  rw [e3]
  exact sum_nonneg fun c _ => kernel_nonneg (hx i) hx k (w c)

theorem R0_symm {D : Dat} (hD : D.Psd) {a b : ℕ} (ha : a < 24) (hb : b < 24) (u v w : ℝ) : D.R0 a b u v w = D.R0 b a v u w := by
  unfold R0
  refine sum_congr rfl fun k hk => ?_
  have hq : Zonal.Q k u v w = Zonal.Q k v u w := by
    have : ∀ k, Zonal.Q k u v w = Zonal.Q k v u w ∧ Zonal.Q (k + 1) u v w = Zonal.Q (k + 1) v u w := by
      intro k
      induction k with
      | zero => exact ⟨rfl, by show w - u * v = w - v * u; ring⟩
      | succ k ih => exact ⟨ih.2, by rw [Zonal.Q_step, Zonal.Q_step, ih.1, ih.2]; ring⟩
    exact (this k).1
  obtain ⟨r, y, hy⟩ := hD k (mem_range.mp hk)
  rw [hq, sum_comm]
  congr 1
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [hy a ha b hb p (mem_range.mp hp) q (mem_range.mp hq), hy b hb a ha q (mem_range.mp hq) p (mem_range.mp hp)]
  rw [sum_congr rfl fun c _ => mul_comm (y c (a * (6 - k) + p)) (y c (b * (6 - k) + q))]
  ring

/-- the approximate force at the label `a` -/
def pf (a : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range 9, Ex.digR D.wF (D.Fp a) i * D.f a u ^ i
/-- the conditional force at the label `a`, with the weight at the label 1 -/
def cf (a : ℕ) (u v : ℝ) : ℝ :=
  ((∑ i ∈ range 7, Ex.digR D.wQ (D.Cq a) (18 + i) * D.f a u ^ i) * D.f 1 v + ∑ i ∈ range 8, Ex.digR D.wQ (D.Cq a) (9 + i) * D.f a u ^ i) * D.f 1 v +
    ∑ i ∈ range 9, Ex.digR D.wQ (D.Cq a) i * D.f a u ^ i
/-- the rooted form with the tangential forces at the relative labels `a`, `b`; the last two terms are `cf` -/
def R (a b : ℕ) (u v w : ℝ) : ℝ := D.R0 a b u v w + (w - u * v) * (D.la b * D.pf a u + D.la a * D.pf b v +
  ((if b = 1 then ((∑ i ∈ range 7, Ex.digR D.wQ (D.Cq a) (18 + i) * D.f a u ^ i) * D.f 1 v +
      ∑ i ∈ range 8, Ex.digR D.wQ (D.Cq a) (9 + i) * D.f a u ^ i) * D.f 1 v + ∑ i ∈ range 9, Ex.digR D.wQ (D.Cq a) i * D.f a u ^ i else 0) +
    if a = 1 then ((∑ i ∈ range 7, Ex.digR D.wQ (D.Cq b) (18 + i) * D.f b v ^ i) * D.f 1 u +
      ∑ i ∈ range 8, Ex.digR D.wQ (D.Cq b) (9 + i) * D.f b v ^ i) * D.f 1 u + ∑ i ∈ range 9, Ex.digR D.wQ (D.Cq b) i * D.f b v ^ i else 0))
theorem R_eq (a b : ℕ) (u v w : ℝ) : D.R a b u v w = D.R0 a b u v w + (w - u * v) * (D.la b * D.pf a u + D.la a * D.pf b v +
    ((if b = 1 then D.cf a u v else 0) + if a = 1 then D.cf b v u else 0)) := rfl

theorem R_symm {D : Dat} (hD : D.Psd) {a b : ℕ} (ha : a < 24) (hb : b < 24) (u v w : ℝ) : D.R a b u v w = D.R b a v u w := by
  rw [R_eq, R_eq, R0_symm hD ha hb]; ring

open Ex
variable {φ : Ex → ℝ} (hv : IsVal φ)
include hv

/-- the shifts of the features are at most `m` -/
def ShOk : Prop := ∀ a, D.s a ≤ D.m

theorem val_F {D : Dat} (hs : D.ShOk) (a : ℕ) {U : Ex} {u : ℝ} (hU : φ U = 2 ^ D.m * u) :
    φ (D.F a U) = 2 ^ D.m * D.f a u := by
  unfold F f
  rw [hv.mul, hv.n, hv.sub, hv.add, hv.n, hv.n, hU]
  have : (2 : ℝ) ^ D.m = 2 ^ (D.m - D.s a) * 2 ^ D.s a := by rw [← pow_add]; congr 1; have := hs a; omega
  rw [show (Nat.pow 2 (Nat.sub D.m (D.s a)) : ℕ) = 2 ^ (D.m - D.s a) from rfl]
  push_cast
  rw [mul_div_assoc', eq_div_iff (by positivity)]
  rw [this]; ring

theorem val_M {D : Dat} (hs : D.ShOk) {k : ℕ} (hk : k < 6) (a b : ℕ) {U V' : Ex} {u v : ℝ}
    (hU : φ U = 2 ^ D.m * u) (hV : φ V' = 2 ^ D.m * v) :
    φ (D.M k a b U V') = (2 ^ D.m) ^ (2 * (5 - k)) *
      ∑ q ∈ range (6 - k), ∑ p ∈ range (6 - k), D.g k a p b q * D.f a u ^ p * D.f b v ^ q := by
  unfold M
  rw [val_hor_full hv _ _ _ _ (val_F hv hs b hV)]
  have h6 : Nat.sub 5 k + 1 = 6 - k := by show 5 - k + 1 = 6 - k; omega
  rw [h6, two_mul, pow_add, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [val_hor_full hv _ _ _ _ (val_F hv hs a hU), h6, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [val_dig hv]; rfl

theorem val_qa {U V' W : Ex} {u v w : ℝ} (hU : φ U = 2 ^ D.m * u) (hV : φ V' = 2 ^ D.m * v)
    (hW : φ W = 2 ^ D.m * w) : φ (D.qa U V' W) = (2 ^ D.m) ^ 2 * (w - u * v) := by
  unfold qa
  rw [hv.sub, hv.mul, hv.mul, hv.n, hU, hV, hW, show (Nat.pow 2 D.m : ℕ) = 2 ^ D.m from rfl]
  push_cast; ring

theorem val_qh {U : Ex} {u : ℝ} (hU : φ U = 2 ^ D.m * u) :
    φ (D.qh U) = (2 ^ D.m) ^ 2 * (1 - u ^ 2) := by
  unfold qh
  rw [hv.sub, hv.mul, hv.n, hU, show (Nat.pow 2 (Nat.mul 2 D.m) : ℕ) = 2 ^ (2 * D.m) from rfl, mul_comm 2 D.m, pow_mul]
  push_cast; ring

theorem val_q {A B : Ex} {t u v w : ℝ} (hA : φ A = t ^ 2 * (w - u * v))
    (hB : φ B = t ^ 4 * ((1 - u ^ 2) * (1 - v ^ 2))) :
    ∀ k < 6, φ (q A B k) = t ^ (2 * k) * Zonal.Q k u v w := by
  intro k hk
  interval_cases k <;> simp only [q, hv.n, hv.mul, hv.add, hv.sub, hA, hB, Zonal.Q] <;> push_cast <;> ring

omit hv in
theorem sum6 (G : ℕ → ℝ) : ∑ k ∈ range 6, G k = G 0 + G 1 + G 2 + G 3 + G 4 + G 5 := by
  simp [sum_range_succ]

theorem val_Kx0 {D : Dat} (hs : D.ShOk) (a b : ℕ) {U V' W : Ex} {u v w : ℝ}
    (hU : φ U = 2 ^ D.m * u) (hV : φ V' = 2 ^ D.m * v) (hW : φ W = 2 ^ D.m * w) :
    φ (D.Kx0 a b U V' W) = (2 ^ D.m) ^ 10 * D.R0 a b u v w := by
  have hA := val_qa D hv hU hV hW
  have hB : φ (D.qb U V') = (2 ^ D.m) ^ 4 * ((1 - u ^ 2) * (1 - v ^ 2)) := by
    unfold qb
    rw [hv.mul, val_qh D hv hU, val_qh D hv hV]; ring
  have hR : D.R0 a b u v w = _ := sum6 _
  rw [hR]
  unfold Kx0
  simp only [hv.add, hv.mul]
  rw [val_q hv hA hB 1 (by norm_num), val_q hv hA hB 2 (by norm_num), val_q hv hA hB 3 (by norm_num),
    val_q hv hA hB 4 (by norm_num), val_q hv hA hB 5 (by norm_num),
    val_M hv hs (by norm_num : 0 < 6) a b hU hV, val_M hv hs (by norm_num : 1 < 6) a b hU hV,
    val_M hv hs (by norm_num : 2 < 6) a b hU hV, val_M hv hs (by norm_num : 3 < 6) a b hU hV,
    val_M hv hs (by norm_num : 4 < 6) a b hU hV, val_M hv hs (by norm_num : 5 < 6) a b hU hV]
  have h0 : Zonal.Q 0 u v w = 1 := rfl
  rw [h0]
  ring

theorem val_Px {D : Dat} (hs : D.ShOk) (a : ℕ) {U : Ex} {u : ℝ} (hU : φ U = 2 ^ D.m * u) :
    φ (D.Px a U) = (2 ^ D.m) ^ 8 * D.pf a u := by
  unfold Px pf
  rw [val_hor_full hv _ _ _ _ (val_F hv hs a hU)]
  simp only [val_dig hv]

theorem val_Cx {D : Dat} (hs : D.ShOk) (a : ℕ) {U V' : Ex} {u v : ℝ} (hU : φ U = 2 ^ D.m * u) (hV : φ V' = 2 ^ D.m * v) :
    φ (D.Cx a U V') = (2 ^ D.m) ^ 8 * D.cf a u v := by
  unfold Cx cf
  rw [hv.add, hv.mul, hv.add, hv.mul, val_hor_full hv _ _ _ _ (val_F hv hs a hU), val_hor_full hv _ _ _ _ (val_F hv hs a hU),
    val_hor_full hv _ _ _ _ (val_F hv hs a hU), val_F hv hs 1 hV]
  simp only [val_dig hv]
  simp only [show ∀ i, Nat.add 18 i = 18 + i from fun _ => rfl, show ∀ i, Nat.add 9 i = 9 + i from fun _ => rfl]
  ring

theorem val_addIf (n k : ℕ) (A B : Ex) : φ (addIf (Nat.beq n k) A B) = φ A + if n = k then φ B else 0 := by
  unfold addIf
  by_cases h : n = k
  · rw [if_pos h, Nat.beq_eq.mpr h, cond_true, hv.add]
  · rw [if_neg h, show Nat.beq n k = false from Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e), cond_false, add_zero]

/-- **The value of the rooted expression.** -/
theorem val_Kx {D : Dat} (hs : D.ShOk) (a b : ℕ) {U V' W : Ex} {u v w : ℝ}
    (hU : φ U = 2 ^ D.m * u) (hV : φ V' = 2 ^ D.m * v) (hW : φ W = 2 ^ D.m * w) :
    φ (D.Kx a b U V' W) = (2 ^ D.m) ^ 10 * D.R a b u v w := by
  rw [Kx, R_eq, hv.add, hv.mul, val_addIf hv, val_addIf hv, hv.add, hv.mul, hv.mul, val_iz hv, val_iz hv, val_Kx0 hv hs a b hU hV hW,
    val_qa D hv hU hV hW, val_Px hv hs a hU, val_Px hv hs b hV, val_Cx hv hs a hU hV, val_Cx hv hs b hV hU]
  split_ifs <;> ring

/-- the share polynomial -/
def P (e a : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range 11, digR D.wS (D.S e) i * D.f a u ^ i

theorem val_Sx {D : Dat} (hs : D.ShOk) (e a : ℕ) {U : Ex} {u : ℝ} (hU : φ U = 2 ^ D.m * u) :
    φ (D.Sx e a U) = (2 ^ D.m) ^ 10 * D.P e a u := by
  unfold Sx P
  rw [val_hor_full hv _ _ _ _ (val_F hv hs a hU)]
  simp only [val_dig hv]

end Dat
end P24.Term
