import P24.RefPoint
import P24.RefCheck
import P24.Model
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Existence, uniqueness and enclosure of the critical point of the reference family, from the checks of
`P24/RefCheck.lean`. The energy is strongly convex on `Q₀`, and its gradient at the stored centre is tiny. -/

namespace P24.Ref
open Set Filter CAP CAP.Interval
open scoped Topology
set_option exponentiation.threshold 1000
noncomputable section

/-- The energy of the family with its derivatives of order at most two. -/
def E (a b : ℝ) : J ℝ := jenergy realO a b

def InQ (a b : ℝ) : Prop := a ∈ Icc (512 / 1000 : ℝ) (513 / 1000) ∧ b ∈ Icc (290 / 1000 : ℝ) (291 / 1000)

theorem wide_rel {a b : ℝ} (h : InQ a b) : FEnc pr bi wideB a ∧ FEnc pr bi wideC b := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num [wideB, bi, pr] <;> linarith
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num [wideC, bi, pr] <;> linarith

structure Wide (a b : ℝ) : Prop where
  smooth : Smooth E a b
  x : |(E a b).x| < 1000
  y : |(E a b).y| < 1000
  xx : 140 < (E a b).xx
  yy : 140 < (E a b).yy
  xy : |(E a b).xy| < 120

theorem wide {a b : ℝ} (h : InQ a b) : Wide a b := by
  have H : Has pr bi (benergy ops wideB wideC) E a b := has_energy (wide_rel h).1 (wide_rel h).2
  have c := wide_ok
  simp only [wideCheck, Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := c
  refine ⟨H.smooth c0, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using absQ_sound one_pos c1 H.rel.x
  · simpa using absQ_sound one_pos c2 H.rel.y
  · simpa using gtQ_sound one_pos c3 H.rel.xx
  · simpa using gtQ_sound one_pos c4 H.rel.yy
  · simpa using absQ_sound one_pos c5 H.rel.xy

/-! ## Along segments -/

private theorem mono_ray {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) 1, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) :
    MonotoneOn f (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht; obtain ⟨v,hv,_⟩ := hf t ht; exact hv.continuousAt.continuousWithinAt
  · intro t ht; obtain ⟨v,hv,_⟩ := hf t (interior_subset ht); exact hv.differentiableAt.differentiableWithinAt
  · intro t ht; obtain ⟨v,hv,hn⟩ := hf t (interior_subset ht); simpa only [hv.deriv] using hn

private theorem ray_estimate (f g H : ℝ → ℝ) (L : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (H t) t)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, L ≤ H t) : f 0 + g 0 + L/2 ≤ f 1 ∧ L ≤ g 1 - g 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have m : MonotoneOn (fun t => g t-t*L) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨H t-L, ?_, sub_nonneg.mpr (hL t ht)⟩
    exact ((hg t ht).fun_sub ((hasDerivAt_id' t).mul_const L)).congr_deriv (by ring)
  have b (t) (ht : t ∈ Icc (0:ℝ) 1) : g 0+t*L ≤ g t := by
    have e := m h0 ht ht.1
    change g 0-0*L ≤ g t-t*L at e
    linarith
  have n : MonotoneOn (fun t => f t-t*g 0-t^2*(L/2)) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨g t-g 0-t*L, ?_, by linarith [b t ht]⟩
    apply (HasDerivAt.fun_sub ((hf t ht).fun_sub ((hasDerivAt_id' t).mul_const (g 0))) (((hasDerivAt_id' t).pow 2).mul_const (L/2))).congr_deriv
    norm_num <;> ring
  have e := n h0 h1 zero_le_one
  change f 0-0*g 0-0^2*(L/2) ≤ f 1-1*g 0-1^2*(L/2) at e
  constructor <;> linarith [b 1 h1]

/-- The derivative of the energy in a direction. -/
def slope (a b d e : ℝ) : ℝ := (E a b).x * d + (E a b).y * e

theorem estimates {a b s t : ℝ} (h : InQ a b) (k : InQ s t) :
    (E a b).v + slope a b (s - a) (t - b) + 10 * ((s - a) ^ 2 + (t - b) ^ 2) ≤ (E s t).v ∧
    20 * ((s - a) ^ 2 + (t - b) ^ 2) ≤ slope s t (s - a) (t - b) - slope a b (s - a) (t - b) := by
  have q (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : InQ (a + u * (s - a)) (b + u * (t - b)) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := k
    obtain ⟨u1, u2⟩ := hu
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have line (c d u : ℝ) : HasDerivAt (fun u => c + u * d) d u :=
    (((hasDerivAt_id' u).mul_const d).const_add c).congr_deriv (one_mul d)
  have D (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :=
    (wide (q u hu)).smooth (fun u => a + u * (s - a)) (fun u => b + u * (t - b)) (s - a) (t - b) u rfl rfl
      (line _ _ _) (line _ _ _)
  have r := ray_estimate (fun u => (E (a + u * (s - a)) (b + u * (t - b))).v)
    (fun u => slope (a + u * (s - a)) (b + u * (t - b)) (s - a) (t - b)) _ (20 * ((s - a) ^ 2 + (t - b) ^ 2))
    (fun u hu => (D u hu).1)
    (fun u hu => ((D u hu).2.1.mul_const (s - a)).fun_add ((D u hu).2.2.mul_const (t - b)))
    (fun u hu => by
      have w := wide (q u hu)
      have c := abs_lt.mp w.xy
      have x1 := w.xx
      have x2 := w.yy
      generalize (E (a + u * (s - a)) (b + u * (t - b))).xx = X at *
      generalize (E (a + u * (s - a)) (b + u * (t - b))).yy = Y at *
      generalize (E (a + u * (s - a)) (b + u * (t - b))).xy = Z at *
      generalize s - a = d at *
      generalize t - b = e at *
      have m1 := mul_nonneg (sub_pos.mpr x1).le (sq_nonneg d)
      have m2 := mul_nonneg (sub_pos.mpr x2).le (sq_nonneg e)
      have m3 := mul_nonneg (by linarith : 0 ≤ 120 - Z) (sq_nonneg (d - e))
      have m4 := mul_nonneg (by linarith : 0 ≤ 120 + Z) (sq_nonneg (d + e))
      nlinarith only [m1, m2, m3, m4])
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel] at r
  exact ⟨by linarith [r.1], r.2⟩

theorem deriv_a {a b : ℝ} (h : InQ a b) : HasDerivAt (fun t => F t b) (E a b).x a := by
  have w := ((wide h).smooth (fun t => t) (fun _ => b) 1 0 a rfl rfl (hasDerivAt_id' a) (hasDerivAt_const a b)).1
  simp only [F_eq]
  exact w.congr_deriv (by ring)

theorem deriv_b {a b : ℝ} (h : InQ a b) : HasDerivAt (fun t => F a t) (E a b).y b := by
  have w := ((wide h).smooth (fun _ => a) (fun t => t) 0 1 b rfl rfl (hasDerivAt_const b a) (hasDerivAt_id' b)).1
  simp only [F_eq]
  exact w.congr_deriv (by ring)

theorem critical_iff {a b : ℝ} : Critical a b ↔ InQ a b ∧ (E a b).x = 0 ∧ (E a b).y = 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, (deriv_a ⟨h1, h2⟩).unique h3, (deriv_b ⟨h1, h2⟩).unique h4⟩
  · rintro ⟨h, h3, h4⟩
    exact ⟨h.1, h.2, h3 ▸ deriv_a h, h4 ▸ deriv_b h⟩

theorem critical_unique {a b s t : ℝ} (h : Critical a b) (k : Critical s t) : s = a ∧ t = b := by
  obtain ⟨h, h1, h2⟩ := critical_iff.mp h
  obtain ⟨k, k1, k2⟩ := critical_iff.mp k
  have e := (estimates h k).2
  simp only [slope, h1, h2, k1, k2, zero_mul, add_zero, sub_zero] at e
  have x1 : (s - a) ^ 2 = 0 := by nlinarith [sq_nonneg (s - a), sq_nonneg (t - b)]
  have x2 : (t - b) ^ 2 = 0 := by nlinarith [sq_nonneg (s - a), sq_nonneg (t - b)]
  exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp x1), sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp x2)⟩

/-! ## The centre -/


def sB : ℝ := seedB / 2 ^ pr
def sC : ℝ := seedC / 2 ^ pr

theorem seed_margin : 5121 / 10000 < sB ∧ sB < 5129 / 10000 ∧ 2901 / 10000 < sC ∧ sC < 2909 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [sB, sC, seedB, seedC, pr]

theorem mid_rel : FEnc pr bi midB sB ∧ FEnc pr bi midC sC := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
  · refine le_of_eq (abs_eq_zero.mpr ?_ |>.trans ?_)
    · simp only [midB, midC, sB, sC, Nat.add_eq]
      rw [div_mul_cancel₀ _ (by positivity)]
      push_cast; ring
    · exact Nat.cast_zero.symm

/-- `2 ^ (-144)`. -/
def ep : ℝ := 1 / 2 ^ 144

theorem mid_slope : |(E sB sC).x| < ep ∧ |(E sB sC).y| < ep := by
  have H : Has pr bi (benergy ops midB midC) E sB sC := has_energy mid_rel.1 mid_rel.2
  have c := mid_ok
  simp only [midCheck, Bool.and_eq_true] at c
  have e : ((1 : ℕ) : ℝ) / ((22300745198530623141535718272648361505980416 : ℕ) : ℝ) = ep := by
    norm_num [ep]
  exact ⟨e ▸ absQ_sound (by norm_num) c.1 H.rel.x, e ▸ absQ_sound (by norm_num) c.2 H.rel.y⟩

theorem exists_critical : ∃ a b, Critical a b ∧ |a - sB| ≤ ep ∧ |b - sC| ≤ ep := by
  obtain ⟨m1, m2, m3, m4⟩ := seed_margin
  have eps : 0 < ep := by unfold ep; positivity
  have epl : ep < 1 / 1000000 := by norm_num [ep]
  have hs : InQ sB sC := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let Q : Set (ℝ × ℝ) := Icc (512 / 1000, 290 / 1000) (513 / 1000, 291 / 1000)
  have mem (p : ℝ × ℝ) : p ∈ Q ↔ InQ p.1 p.2 :=
    ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  have half (p q : ℝ × ℝ) (hp : p ∈ Q) (hq : q ∈ Q) : (E p.1 p.2).v - (E q.1 q.2).v ≤ 2000 * dist p q := by
    have e := (estimates ((mem p).mp hp) ((mem q).mp hq)).1
    have w := wide ((mem p).mp hp)
    have d1 : |q.1 - p.1| ≤ dist p q := by
      rw [dist_comm, Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have d2 : |q.2 - p.2| ≤ dist p q := by
      rw [dist_comm, Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have a1 : |(E p.1 p.2).x * (q.1 - p.1)| ≤ 1000 * dist p q := by
      rw [abs_mul]; exact mul_le_mul w.x.le d1 (abs_nonneg _) (by norm_num)
    have a2 : |(E p.1 p.2).y * (q.2 - p.2)| ≤ 1000 * dist p q := by
      rw [abs_mul]; exact mul_le_mul w.y.le d2 (abs_nonneg _) (by norm_num)
    have := neg_abs_le ((E p.1 p.2).x * (q.1 - p.1))
    have := neg_abs_le ((E p.1 p.2).y * (q.2 - p.2))
    have := sq_nonneg (q.1 - p.1)
    have := sq_nonneg (q.2 - p.2)
    unfold slope at e
    linarith
  have cont : ContinuousOn (fun p : ℝ × ℝ => (E p.1 p.2).v) Q := by
    have l : LipschitzOnWith 2000 (fun p : ℝ × ℝ => (E p.1 p.2).v) Q := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      rw [Real.dist_eq]
      have h1 := half p q hp hq
      have h2 := half q p hq hp
      rw [dist_comm] at h2
      show |(E p.1 p.2).v - (E q.1 q.2).v| ≤ 2000 * dist p q
      exact abs_le.mpr ⟨by linarith, h1⟩
    exact l.continuousOn
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc : IsCompact Q).exists_isMinOn ⟨(sB, sC), (mem _).mpr hs⟩ cont
  have ip := (mem p).mp hp
  have low : (E p.1 p.2).v ≤ (E sB sC).v := isMinOn_iff.mp hmin (sB, sC) ((mem _).mpr hs)
  have e := (estimates hs ip).1
  have g := mid_slope
  have close : |p.1 - sB| ≤ ep ∧ |p.2 - sC| ≤ ep := by
    have a1 : -(ep * |p.1 - sB|) ≤ (E sB sC).x * (p.1 - sB) := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right g.1.le (abs_nonneg _)
    have a2 : -(ep * |p.2 - sC|) ≤ (E sB sC).y * (p.2 - sC) := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right g.2.le (abs_nonneg _)
    unfold slope at e
    rw [← sq_abs (p.1 - sB), ← sq_abs (p.2 - sC)] at e
    have n1 := abs_nonneg (p.1 - sB)
    have n2 := abs_nonneg (p.2 - sC)
    generalize |p.1 - sB| = x at *
    generalize |p.2 - sC| = y at *
    have key : 10 * (x ^ 2 + y ^ 2) ≤ ep * (x + y) := by linarith
    have s : 10 * (x + y) ^ 2 ≤ 2 * (ep * (x + y)) := by nlinarith [sq_nonneg (x - y)]
    have t : x + y ≤ ep := by
      by_contra! hn
      have h0 : 0 < x + y := eps.trans hn
      nlinarith [mul_pos h0 (sub_pos.mpr hn), mul_pos h0 h0]
    exact ⟨by linarith, by linarith⟩
  refine ⟨p.1, p.2, critical_iff.mpr ⟨ip, ?_, ?_⟩, close⟩
  · have dv := ((wide ip).smooth (fun t => t) (fun _ => p.2) 1 0 p.1 rfl rfl (hasDerivAt_id' _) (hasDerivAt_const _ _)).1
    have lm : IsLocalMin (fun t => (E t p.2).v) p.1 := by
      have c := abs_le.mp close.1
      have n : ∀ᶠ t in 𝓝 p.1, t ∈ Icc (512 / 1000 : ℝ) (513 / 1000) :=
        Icc_mem_nhds (by linarith [c.1]) (by linarith [c.2])
      exact n.mono fun t ht => isMinOn_iff.mp hmin (t, p.2) ((mem _).mpr ⟨ht, ip.2⟩)
    simpa using lm.hasDerivAt_eq_zero dv
  · have dv := ((wide ip).smooth (fun _ => p.1) (fun t => t) 0 1 p.2 rfl rfl (hasDerivAt_const _ _) (hasDerivAt_id' _)).1
    have lm : IsLocalMin (fun t => (E p.1 t).v) p.2 := by
      have c := abs_le.mp close.2
      have n : ∀ᶠ t in 𝓝 p.2, t ∈ Icc (290 / 1000 : ℝ) (291 / 1000) :=
        Icc_mem_nhds (by linarith [c.1]) (by linarith [c.2])
      exact n.mono fun t ht => isMinOn_iff.mp hmin (p.1, t) ((mem _).mpr ⟨ip.1, ht⟩)
    simpa using lm.hasDerivAt_eq_zero dv

/-! ## Digits -/

theorem near_rel {a b : ℝ} (h : Critical a b) : FEnc pr bi nearB a ∧ FEnc pr bi nearC b := by
  obtain ⟨s, t, k, h1, h2⟩ := exists_critical
  obtain ⟨rfl, rfl⟩ := critical_unique k h
  have key {x s : ℝ} {n : ℕ} (hs : s = n / 2 ^ pr) (h : |x - s| ≤ ep) :
      FEnc pr bi (Nat.add bi n, 1048576, true) x := by
    intro _
    show |x * 2 ^ pr - (((bi + n : ℕ) : ℝ) - bi)| ≤ ((1048576 : ℕ) : ℝ)
    have e : x * 2 ^ pr - (((bi + n : ℕ) : ℝ) - bi) = (x - s) * 2 ^ pr := by
      rw [hs, sub_mul, div_mul_cancel₀ _ (by positivity)]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ pr)]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    norm_num [ep, pr]
  exact ⟨key rfl h1, key rfl h2⟩

/-- The digits of the critical point and of its energy. -/
theorem digits {b c : ℝ} (h : Critical b c) : b0 < b ∧ b < b0 + 1 / 10 ^ 30 ∧ c0 < c ∧ c < c0 + 1 / 10 ^ 30 ∧
    e0 < F b c ∧ F b c < e0 + 1 / 10 ^ 30 := by
  have k := digit_ok
  simp only [digitCheck, Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := k
  have H : FEnc pr bi (benergy ops nearB nearC).v (E b c).v := (has_energy (near_rel h).1 (near_rel h).2).rel.v
  rw [E, ← F_eq] at H
  have pos : 0 < (1000000000000000000000000000000 : ℕ) := by norm_num
  have l1 := gtQ_sound pos c1 (near_rel h).1
  have l2 := ltQ_sound pos c2 (near_rel h).1
  have l3 := gtQ_sound pos c3 (near_rel h).2
  have l4 := ltQ_sound pos c4 (near_rel h).2
  have l5 := gtQ_sound pos c5 H
  have l6 := ltQ_sound pos c6 H
  refine ⟨lt_of_eq_of_lt ?_ l1, lt_of_lt_of_eq l2 ?_, lt_of_eq_of_lt ?_ l3, lt_of_lt_of_eq l4 ?_,
    lt_of_eq_of_lt ?_ l5, lt_of_lt_of_eq l6 ?_⟩ <;> norm_num [b0, c0, e0]

end
end P24.Ref
