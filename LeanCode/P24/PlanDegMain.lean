import P24.PlanStar
import P24.PlanDegLow

/-! S20 (A18): no vertex of the hull has degree 8 or more. -/

namespace P24.Plan.Deg
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
set_option maxRecDepth 10000

/-- The sum over all pairs, with weights that are indicators of the classes. -/
theorem class_sum {p n o G : Label → ℝ} {T g : Label → Label → ℝ} {B C D E d : ℝ} (hp : ∑ a, p a = 1) (hn : ∑ a, n a = d)
    (ho : ∑ a, o a = 23 - d) (hT : ∑ a, ∑ b, T a b = 2 * d) :
    (∑ a, ∑ b, ((p a * (n b * G b) + n a * G a * p b + T a b * (g a b - C) + n a * n b * C + (p a * o b + o a * p b) * B +
      (n a * o b + o a * n b) * D + o a * o b * E) - if a = b then n a * C + o a * E else 0)) =
      2 * (∑ a, n a * G a) + (∑ a, ∑ b, T a b * g a b) - 2 * d * C + d ^ 2 * C + 2 * (23 - d) * B + 2 * d * (23 - d) * D +
        (23 - d) ^ 2 * E - d * C - (23 - d) * E := by
  have t : ∀ a b, T a b * (g a b - C) = T a b * g a b - T a b * C := fun a b => by ring
  simp only [sum_sub_distrib, sum_add_distrib, add_mul, t, sum_ite_eq, mem_univ, if_true]
  simp only [← mul_sum, ← sum_mul, hp, hn, ho, hT]
  ring

theorem Ai_pos : (0:ℝ) < Fi / 2 ^ 16 := by norm_num [Fi]

theorem degree_bound {Y : Config} (hy : admissible Y) (en : energy Y < U) (cap : Cap Y 0.84)
    (sep : ∀ i j, i ≠ j → prod Y i j < 0.811) (A : Faceted Y) (f : faces A.mask ⊆ A.tiles)
    (strong : ∀ i j, i ≠ j → 0.54 ≤ prod Y i j → A.tab i j = true)
    (one : ∀ i j k, Tri A i j k → 0.54 ≤ prod Y i j ∨ 0.54 ≤ prod Y i k) (i : Label) : deg A.tab i ≤ 7 := by
  by_contra! big
  have un := hy.2
  have sym (a b : Label) : prod Y a b = prod Y b a := real_inner_comm _ _
  have adjs (a b : Label) : A.tab a b = A.tab b a := A.mask_sym a b
  have edge {a b : Label} (e : A.tab a b = true) : 0.4112 < prod Y a b := edge_low A hy cap e
  have weak {a b : Label} (ab : a ≠ b) (e : A.tab a b = false) : prod Y a b < 0.54 := by
    by_contra! h; rw [strong a b ab h] at e; exact Bool.noConfusion e
  have low (a b : Label) : -1 ≤ prod Y a b := by
    have := (abs_le.mp (abs_real_inner_le_norm (Y a) (Y b))).1
    rwa [un, un, mul_one] at this
  have loop : A.tab i i = false := A.mask_loop i
  set c : Label → ℕ := fun a => if a = i then 0 else if A.tab i a = true then 1 else 2 with hc
  set p : Label → ℝ := fun a => if a = i then 1 else 0 with ep
  set n : Label → ℝ := fun a => if A.tab i a = true then 1 else 0 with hn
  set o : Label → ℝ := fun a => 1 - p a - n a with ho
  set T : Label → Label → ℝ := fun a b => (T3 A i a b : ℝ) with hT
  set G : Label → ℝ := fun a => gk rows 0 1 (prod Y i a) with hG
  set g : Label → Label → ℝ := fun a b => gk rows 1 1 (prod Y a b) with hg
  set d : ℝ := (deg A.tab i : ℝ) with hd
  have sp : ∑ a, p a = 1 := by simp [ep]
  have sn : ∑ a, n a = d := by
    simp only [hn, hd]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
  have so : ∑ a, o a = 23 - d := by
    simp only [ho, sum_sub_distrib, sp, sn]; simp; ring
  have two (a : Label) : ∑ b, T a b = 2 * n a := by
    have := T3_two A hy cap f i a
    simp only [hT, hn, ← Nat.cast_sum, this]; split_ifs <;> simp
  have sT : ∑ a, ∑ b, T a b = 2 * d := by simp_rw [two, ← mul_sum, sn]
  have Tsym (a b : Label) : T a b = T b a := by simp only [hT]; rw [T3_swap]
  have T0 (a b : Label) : 0 ≤ T a b := Nat.cast_nonneg _
  have Tif (a b : Label) : T a b = if triangle A.mask i a b then 1 else 0 := by simp [hT, T3]
  -- the energy
  have E1 := class_energy un c rows
  have diag : (∑ a, ev (hp rows (c a) (c a)) 1 / 2 ^ 53) = (19099805213503488 + d * 14935271129420800 + (23 - d) * 16047420553211904) / 2 ^ 53 := by
    have pt : ∀ a, ev (hp rows (c a) (c a)) 1 / 2 ^ 53 =
        (p a * 19099805213503488 + n a * 14935271129420800 + o a * 16047420553211904) / 2 ^ 53 := by
      intro a
      congr 1
      rw [ev_one]
      by_cases h : a = i
      · subst h; simp only [hc, ep, hn, ho, if_pos, loop]; rw [z0]; norm_num
      · by_cases k : A.tab i a = true
        · simp only [hc, ep, hn, ho, if_neg h, if_pos k]; rw [z1]; norm_num
        · simp only [hc, ep, hn, ho, if_neg h, if_neg k]; rw [z2]; norm_num
    simp_rw [pt, ← sum_div, sum_add_distrib, ← sum_mul, sp, sn, so, one_mul]
  -- pointwise lower bounds
  have pt (a b : Label) : (p a * (n b * G b) + n a * G a * p b + T a b * (g a b - (cC : ℝ) / 2 ^ 24) + n a * n b * ((cC : ℝ) / 2 ^ 24) +
      (p a * o b + o a * p b) * ((cB : ℝ) / 2 ^ 24) + (n a * o b + o a * n b) * ((cD : ℝ) / 2 ^ 24) + o a * o b * ((cE : ℝ) / 2 ^ 24)) -
      (if a = b then n a * ((cC : ℝ) / 2 ^ 24) + o a * ((cE : ℝ) / 2 ^ 24) else 0) ≤
      if a = b then 0 else gk rows (c a) (c b) (inner ℝ (Y a) (Y b)) := by
    rw [Tif]
    by_cases ab : a = b
    · subst ab
      rw [if_pos rfl, if_pos rfl, if_neg (fun t => t.2.1 rfl)]
      by_cases h : a = i
      · subst h; simp [ep, hn, ho, loop]
      · by_cases k : A.tab i a = true <;> simp [ep, hn, ho, h, k]
    · rw [if_neg ab, if_neg ab, sub_zero]
      change _ ≤ gk rows (c a) (c b) (prod Y a b)
      by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := Ne.symm ab
        rw [if_neg (fun t => t.1 rfl)]
        by_cases k : A.tab a b = true
        · simp [hc, ep, hn, ho, hb, k, loop, hG]
        · have k' : A.tab a b = false := by simpa using k
          have := (B_lo (low a b) (weak ab k')).le
          simp [hc, ep, hn, ho, hb, k, loop]; exact this
      · by_cases hb : b = i
        · subst hb
          rw [if_neg (fun t => t.2.2.1 rfl)]
          by_cases k : A.tab b a = true
          · simp [hc, ep, hn, ho, ha, k, loop, hG]; rw [gk_comm, sym b a]
          · have k' : A.tab b a = false := by simpa using k
            have := (B_lo (low a b) (weak ab ((adjs a b).trans k'))).le
            simp [hc, ep, hn, ho, ha, k, loop]; rw [gk_comm]; exact this
        · by_cases ka : A.tab i a = true <;> by_cases kb : A.tab i b = true
          · by_cases t : A.tab a b = true
            · rw [if_pos ⟨Ne.symm ha, ab, hb, ka, t, (A.mask_sym ..).trans kb⟩]
              simp [hc, ep, hn, ho, ha, hb, ka, kb, hg]
            · rw [if_neg (fun x => t x.2.2.2.2.1)]
              have := (C_lo (low a b) (weak ab (by simpa using t))).le
              simp [hc, ep, hn, ho, ha, hb, ka, kb]; exact this
          · rw [if_neg (fun x => kb ((A.mask_sym ..).trans x.2.2.2.2.2))]
            have := (D_lo (low a b) (sep a b ab)).le
            simp [hc, ep, hn, ho, ha, hb, ka, kb]; exact this
          · rw [if_neg (fun x => ka x.2.2.2.1)]
            have := (D_lo (low a b) (sep a b ab)).le
            simp [hc, ep, hn, ho, ha, hb, ka, kb]; rw [gk_comm]; exact this
          · rw [if_neg (fun x => ka x.2.2.2.1)]
            have := (E_lo (low a b) (sep a b ab)).le
            simp [hc, ep, hn, ho, ha, hb, ka, kb]; exact this
  have S1 := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => pt a b
  rw [class_sum sp sn so sT] at S1
  -- the faces
  have face (a b : Label) : T a b * ((Ai : ℝ) / 2 ^ 20) ≤ T a b * (1 / 2 * G a + 1 / 2 * G b + g a b +
      Fi / 2 ^ 16 * angle (prod Y a b) (prod Y i a) (prod Y i b) +
      (chi (prod Y i a) (prod Y i b) (prod Y a b) + chi (prod Y i b) (prod Y i a) (prod Y a b))) := by
    rw [Tif]
    split_ifs with t
    · have tr := (tri_iff A f i a b).mpr t
      have eb : A.tab i b = true := (A.mask_sym ..).trans t.2.2.2.2.2
      have w1 := one i a b tr
      have w2 : 0.54 ≤ prod Y i a ∨ 0.54 ≤ prod Y a b := by
        have := one a i b ((tri_iff A f a i b).mpr (triangle_swap A ⟨t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩))
        rwa [sym a i] at this
      have w3 : 0.54 ≤ prod Y i b ∨ 0.54 ≤ prod Y a b := by
        have := one b i a ((tri_iff A f b i a).mpr ⟨t.2.2.1, t.1, t.2.1, t.2.2.2.2.2, t.2.2.2.1, t.2.2.2.2.1⟩)
        rwa [sym b i, sym b a] at this
      have := face_low (edge t.2.2.2.1) (sep _ _ t.1) (edge eb) (sep _ _ t.2.2.1.symm) (edge t.2.2.2.2.1) (sep _ _ t.2.1) w1 w2 w3
        (corner_cos A hy cap sep tr)
      rw [one_mul, one_mul]; exact this.le
    · simp
  have S2 := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => face a b
  -- the charges
  have charge (a : Label) : ∑ b, T a b * chi (prod Y i a) (prod Y i b) (prod Y a b) ≤ 0 := by
    by_cases w : prod Y i a < 0.54
    swap
    · refine (sum_eq_zero fun b _ => ?_).le
      rw [chi, if_neg w, mul_zero]
    by_cases e : A.tab i a = true
    swap
    · refine (sum_eq_zero fun b _ => ?_).le
      rw [Tif, if_neg (fun t => e t.2.2.2.1), zero_mul]
    have cnt := A.two_incident hy (by norm_num) cap f i a e
    obtain ⟨k, l, kl, set2⟩ := card_eq_two.mp cnt
    have tk : triangle A.mask i a k := (mem_filter.mp (set2 ▸ mem_insert_self k _)).2
    have tl : triangle A.mask i a l := (mem_filter.mp (set2 ▸ mem_insert_of_mem (mem_singleton_self l))).2
    have only : ∑ b, T a b * chi (prod Y i a) (prod Y i b) (prod Y a b) =
        chi (prod Y i a) (prod Y i k) (prod Y a k) + chi (prod Y i a) (prod Y i l) (prod Y a l) := by
      simp_rw [Tif, ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      have : (univ.filter fun b => triangle A.mask i a b) = {k, l} := set2
      rw [this, sum_pair kl]
    rw [only, chi, chi, if_pos w, if_pos w]
    have trk := (tri_iff A f i a k).mpr tk
    have trl := (tri_iff A f i a l).mpr tl
    have sm {x y : Label} (h : x ≠ y) : prod Y x y < 1 := (sep x y h).trans (by norm_num)
    have pg {b : Label} (t : Tri A i a b) : 0 < gram3 (prod Y i a) (prod Y i b) (prod Y a b) := by
      have := gram_pos A hy cap t
      unfold gram3 at *; linarith
    have h := hinge_chord (by linarith [edge e]) (sm trk.2.2.1.symm) (sm trk.2.1) (sm trl.2.2.1.symm) (sm trl.2.1) (pg trk) (pg trl)
      (hinges A hy cap kl trk trl)
    have ph := (phi_range (edge e) w).1
    have := mul_nonneg ph h
    linarith
  have S3 : ∑ a, ∑ b, T a b * chi (prod Y i a) (prod Y i b) (prod Y a b) ≤ 0 := sum_nonpos fun a _ => charge a
  have S4 : ∑ a, ∑ b, T a b * chi (prod Y i b) (prod Y i a) (prod Y a b) ≤ 0 := by
    rw [sum_comm]
    refine sum_nonpos fun b _ => ?_
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (charge b)
    rw [Tsym, sym a b]
  have S5 : ∑ a, ∑ b, T a b * angle (prod Y a b) (prod Y i a) (prod Y i b) = 4 * Real.pi := angle_sum2 A hy cap f i
  have S6 : ∑ a, ∑ b, T a b * G a = 2 * ∑ a, n a * G a := by
    simp_rw [← sum_mul, two, mul_assoc, ← mul_sum]
  have S7 : ∑ a, ∑ b, T a b * G b = 2 * ∑ a, n a * G a := by
    rw [sum_comm, ← S6]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [Tsym]
  have ex : ∀ a b, T a b * (1 / 2 * G a + 1 / 2 * G b + g a b + Fi / 2 ^ 16 * angle (prod Y a b) (prod Y i a) (prod Y i b) +
      (chi (prod Y i a) (prod Y i b) (prod Y a b) + chi (prod Y i b) (prod Y i a) (prod Y a b))) =
      1 / 2 * (T a b * G a) + 1 / 2 * (T a b * G b) + T a b * g a b +
      Fi / 2 ^ 16 * (T a b * angle (prod Y a b) (prod Y i a) (prod Y i b)) +
      (T a b * chi (prod Y i a) (prod Y i b) (prod Y a b) + T a b * chi (prod Y i b) (prod Y i a) (prod Y a b)) := fun a b => by ring
  simp_rw [ex, sum_add_distrib, ← mul_sum, S5, S6, S7, ← sum_mul, sT] at S2
  -- the numbers
  have total := S1.trans E1
  rw [diag] at total
  have pi := Real.pi_lt_d20
  have d23 : deg A.tab i ≤ 23 := by
    have h : 0 ≤ ∑ a, o a := sum_nonneg fun a _ => by
      simp only [ho, ep, hn]
      by_cases h : a = i
      · subst h; simp [loop]
      · by_cases k : A.tab i a = true <;> simp [h, k]
    rw [so] at h
    have : (deg A.tab i : ℝ) ≤ 23 := by linarith
    exact_mod_cast this
  have fin : 2 * d * ((Ai : ℝ) / 2 ^ 20) - Fi / 2 ^ 16 * (4 * Real.pi) - 2 * d * (cC / 2 ^ 24) + d ^ 2 * (cC / 2 ^ 24) +
      2 * (23 - d) * (cB / 2 ^ 24) + 2 * d * (23 - d) * (cD / 2 ^ 24) + (23 - d) ^ 2 * (cE / 2 ^ 24) - d * (cC / 2 ^ 24) -
      (23 - d) * (cE / 2 ^ 24) < 2 * U + (19099805213503488 + d * 14935271129420800 + (23 - d) * 16047420553211904) / 2 ^ 53 := by
    linarith
  have F0 := Ai_pos
  have F1 : Fi / 2 ^ 16 * (4 * Real.pi) ≤ (Fi : ℝ) / 2 ^ 16 * (4 * 3.14159266) := by
    apply mul_le_mul_of_nonneg_left _ F0.le; norm_num at pi ⊢; linarith
  rw [hd] at fin
  generalize deg A.tab i = N at *
  clear * - fin F1 big d23
  norm_num [Ai, Fi, cB, cC, cD, cE, U] at fin F1
  interval_cases N <;> norm_num at fin <;> linarith

theorem _root_.P24.Plan.s20 (h09 : S09) (h10 : S10) (h15 : S15) (h16 : S16) (h17 : S17) : S20 := fun Y low A =>
  degree_bound low.1 low.2.2 (h10 Y low) (h09 Y low) A (h16 Y low A) (h15 Y low A) (h17 Y low A)

end
end P24.Plan.Deg
