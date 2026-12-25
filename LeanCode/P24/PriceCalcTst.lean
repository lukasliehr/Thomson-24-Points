import P24.PriceCalcTest
/-!
# The positivity test: the polynomial of degree 3 is positive on the box
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
set_option exponentiation.threshold 2100 in
/-- a gradient that points into the box is moved to the diagonal -/
theorem mv {g d K l m : ℕ} {G D : ℤ} (hg : Rz g G (2^243)) (hd : Rz d D (2^243)) (hK : K ≤ 2^424) (hl : l ≤ 16) (hm : m ≤ 16) :
    ∃ D' G' : ℤ, Rz (sB (cnd (mvg g l m) (Nat.add d (cnd (nn g) g (sB 0 g))) d) K) D' (2^425) ∧ Rz (cnd (mvg g l m) 0 g) G' (2^243) ∧
      ∀ x : ℝ, -(l : ℝ) ≤ 16 * x → 16 * x ≤ m → (D' : ℝ) * x^2 + G' * x ≤ (D - K) * x^2 + G * x := by
  have s := hg.nn (by norm_num)
  have k : Rz K K (2^424) := Rz.nat hK
  have hl' : (l : ℝ) ≤ 16 := by exact_mod_cast hl
  have hm' : (m : ℝ) ≤ 16 := by exact_mod_cast hm
  rw [mvg]; simp only [r_cnd]
  by_cases p : nn g = true
  · have G0 : (0:ℝ) ≤ G := by exact_mod_cast s.mp p
    simp only [if_pos p, r_beq]
    by_cases l0 : l = 0
    · simp only [if_pos l0]
      refine ⟨D + G - K, 0, ((hd.add hg).sB k).mono (by norm_num), (Rz.nat (a := 0) (A := 0) le_rfl).mono (Nat.zero_le _), fun x h1 h2 => ?_⟩
      rw [l0] at h1; push_cast at h1 ⊢
      have x0 : 0 ≤ x := by linarith
      have : x^2 ≤ x := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this G0]
    · simp only [if_neg l0]
      exact ⟨D - K, G, (hd.sB k).mono (by norm_num), hg, fun x _ _ => by push_cast; exact le_rfl⟩
  · have G0 : (G:ℝ) ≤ 0 := by
      have : ¬ 0 ≤ G := fun h => p (s.mpr h)
      exact_mod_cast (not_le.mp this).le
    simp only [if_neg p, r_beq]
    by_cases m0 : m = 0
    · simp only [if_pos m0]
      refine ⟨D + (0 - G) - K, 0, ((hd.add ((Rz.nat (a := 0) (A := 0) le_rfl).sB hg)).sB k).mono (by norm_num), (Rz.nat (a := 0) (A := 0) le_rfl).mono (Nat.zero_le _), fun x h1 h2 => ?_⟩
      rw [m0] at h2; push_cast at h2 ⊢
      have x0 : x ≤ 0 := by linarith
      have : x^2 ≤ -x := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ -(G:ℝ) by linarith)]
    · simp only [if_neg m0]
      exact ⟨D - K, G, (hd.sB k).mono (by norm_num), hg, fun x _ _ => by push_cast; exact le_rfl⟩
/-- the last step: a completed square -/
theorem tst_alg {F E K k0 k1 k11 k121 k2 k22 k242 k12 k122 k132 k3 k13 k123 k23 k133 k243 k33 k143 k253 k363 D1 D2 D3 G1 G2 G3 x y z : ℝ} (hF : F = k0 - E) (fp : 0 < F)
    (xa : x^2 ≤ 1) (ya : y^2 ≤ 1) (za : z^2 ≤ 1) (j1 : D1 * x^2 + G1 * x ≤ (k2 - K) * x^2 + k1 * x) (j2 : D2 * y^2 + G2 * y ≤ (k22 - K) * y^2 + k11 * y)
    (j3 : D3 * z^2 + G3 * z ≤ (k242 - K) * z^2 + k121 * z)
    (main : 0 < (F * (96 * D1 + 24 * F) - 96 * (G1 * G1) + (16 * x) * (F * (6 * k3)) + (16 * y) * (F * (2 * k13)) + (16 * z) * (F * (2 * k123))) * x^2
      + (F * (96 * D2 + 24 * F) - 96 * (G2 * G2) + (16 * x) * (F * (2 * k23)) + (16 * y) * (F * (6 * k33)) + (16 * z) * (F * (2 * k143))) * y^2
      + (F * (96 * D3 + 24 * F) - 96 * (G3 * G3) + (16 * x) * (F * (2 * k243)) + (16 * y) * (F * (2 * k253)) + (16 * z) * (F * (6 * k363))) * z^2
      + 2 * (F * (48 * k12) - 96 * (G1 * G2) + (16 * x) * (F * (2 * k13)) + (16 * y) * (F * (2 * k23)) + (16 * z) * (F * k133)) * (x * y)
      + 2 * (F * (48 * k122) - 96 * (G1 * G3) + (16 * x) * (F * (2 * k123)) + (16 * y) * (F * k133) + (16 * z) * (F * (2 * k243))) * (x * z)
      + 2 * (F * (48 * k132) - 96 * (G2 * G3) + (16 * x) * (F * k133) + (16 * y) * (F * (2 * k143)) + (16 * z) * (F * (2 * k253))) * (y * z)) :
    0 < k0 + k1 * x + k11 * y + k121 * z + k2 * x^2 + k22 * y^2 + k242 * z^2 + k12 * (x * y) + k122 * (x * z) + k132 * (y * z)
      + k3 * x^3 + k13 * (x^2 * y) + k123 * (x^2 * z) + k23 * (x * y^2) + k133 * (x * y * z) + k243 * (x * z^2) + k33 * y^3 + k143 * (y^2 * z) + k253 * (y * z^2) + k363 * z^3
      - E - K * (x^2 + y^2 + z^2) := by
  have sq := sq_nonneg (F/2 + G1 * x + G2 * y + G3 * z)
  have e1 : 0 < 96 * F * (F/4 + (G1 * x + G2 * y + G3 * z) + (D1 * x^2 + D2 * y^2 + D3 * z^2) + F/4 * (x^2 + y^2 + z^2) + k12 * (x * y) + k122 * (x * z) + k132 * (y * z)
      + k3 * x^3 + k13 * (x^2 * y) + k123 * (x^2 * z) + k23 * (x * y^2) + k133 * (x * y * z) + k243 * (x * z^2) + k33 * y^3 + k143 * (y^2 * z) + k253 * (y * z^2) + k363 * z^3) := by
    refine lt_of_lt_of_le main ?_
    have : 0 ≤ 96 * (F/2 + G1 * x + G2 * y + G3 * z)^2 := by positivity
    refine le_of_sub_nonneg (this.trans (le_of_eq ?_))
    ring
  have e2 := (mul_pos_iff_of_pos_left (show (0:ℝ) < 96 * F by linarith)).mp e1
  have e3 : F/4 * (x^2 + y^2 + z^2) ≤ F/4 * 3 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  subst hF
  linarith
set_option exponentiation.threshold 2100 in
/-- `co e` is the coefficient in the lane `e` of `P` -/
theorem tst_sound {P E K l1 m1 l2 m2 l3 m3 : ℕ} {co : ℕ → ℤ} (hr : ∀ e ∈ SL, Rz (res P e) (co e) (2^243)) (hE : E ≤ 2^430) (hK : K ≤ 2^424)
    (b1 : l1 ≤ 16) (b1' : m1 ≤ 16) (b2 : l2 ≤ 16) (b2' : m2 ≤ 16) (b3 : l3 ≤ 16) (b3' : m3 ≤ 16) (h : tst P E K l1 m1 l2 m2 l3 m3 = true) {x y z : ℝ}
    (hx : -(l1 : ℝ) ≤ 16 * x ∧ 16 * x ≤ m1) (hy : -(l2 : ℝ) ≤ 16 * y ∧ 16 * y ≤ m2) (hz : -(l3 : ℝ) ≤ 16 * z ∧ 16 * z ≤ m3) :
    0 < co 0 + co 1 * x + co 11 * y + co 121 * z + co 2 * x^2 + co 22 * y^2 + co 242 * z^2 + co 12 * (x * y) + co 122 * (x * z) + co 132 * (y * z)
      + co 3 * x^3 + co 13 * (x^2 * y) + co 123 * (x^2 * z) + co 23 * (x * y^2) + co 133 * (x * y * z) + co 243 * (x * z^2) + co 33 * y^3 + co 143 * (y^2 * z) + co 253 * (y * z^2) + co 363 * z^3
      - E - K * (x^2 + y^2 + z^2) := by
  have r (e : ℕ) (he : e ∈ SL := by decide) := hr e he
  rw [tst] at h; beta_reduce at h
  rw [r_bt] at h
  obtain ⟨hp, hv⟩ := h
  have f0 := (r 0).sB (Rz.nat hE)
  have fp := f0.pos (by norm_num) hp
  have f1 : Rz (sB (res P 0) E) (co 0 - E) (2^243) := ⟨f0.c, by
    rw [abs_of_pos fp]; have := (le_abs_self _).trans (r 0).b; have : (0:ℤ) ≤ E := Int.natCast_nonneg _; linarith⟩
  obtain ⟨D1, G1, u1, w1, i1⟩ := mv (r 1) (r 2) hK b1 b1'
  obtain ⟨D2, G2, u2, w2, i2⟩ := mv (r 11) (r 22) hK b2 b2'
  obtain ⟨D3, G3, u3, w3, i3⟩ := mv (r 121) (r 242) hK b3 b3'
  have pd := @vtx_ends _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f1 u1 u2 u3 w1 w2 w3
    (r 12) (r 122) (r 132) (r 3) (r 13) (r 123) (r 23) (r 133) (r 243) (r 33) (r 143) (r 253) (r 363) b1 b1' b2 b2' b3 b3' hv
  have j1 := i1 x hx.1 hx.2; have j2 := i2 y hy.1 hy.2; have j3 := i3 z hz.1 hz.2
  have fR : (0:ℝ) < co 0 - E := by exact_mod_cast fp
  have xa : x^2 ≤ 1 := by
    have : (l1:ℝ) ≤ 16 := by exact_mod_cast b1
    have : (m1:ℝ) ≤ 16 := by exact_mod_cast b1'
    nlinarith [hx.1, hx.2]
  have ya : y^2 ≤ 1 := by
    have : (l2:ℝ) ≤ 16 := by exact_mod_cast b2
    have : (m2:ℝ) ≤ 16 := by exact_mod_cast b2'
    nlinarith [hy.1, hy.2]
  have za : z^2 ≤ 1 := by
    have : (l3:ℝ) ≤ 16 := by exact_mod_cast b3
    have : (m3:ℝ) ≤ 16 := by exact_mod_cast b3'
    nlinarith [hz.1, hz.2]
  by_cases n : x = 0 ∧ y = 0 ∧ z = 0
  · obtain ⟨rfl, rfl, rfl⟩ := n; norm_num; linarith
  set F : ℝ := co 0 - E with hF
  -- the form at the point, affine in the box variables
  let M : ℝ → ℝ → ℝ → ℝ := fun X Y Z => (F * (96 * D1 + 24 * F) - 96 * (G1 * G1) + X * (F * (6 * co 3)) + Y * (F * (2 * co 13)) + Z * (F * (2 * co 123))) * x^2
      + (F * (96 * D2 + 24 * F) - 96 * (G2 * G2) + X * (F * (2 * co 23)) + Y * (F * (6 * co 33)) + Z * (F * (2 * co 143))) * y^2
      + (F * (96 * D3 + 24 * F) - 96 * (G3 * G3) + X * (F * (2 * co 243)) + Y * (F * (2 * co 253)) + Z * (F * (6 * co 363))) * z^2
      + 2 * (F * (48 * co 12) - 96 * (G1 * G2) + X * (F * (2 * co 13)) + Y * (F * (2 * co 23)) + Z * (F * co 133)) * (x * y)
      + 2 * (F * (48 * co 122) - 96 * (G1 * G3) + X * (F * (2 * co 123)) + Y * (F * co 133) + Z * (F * (2 * co 243))) * (x * z)
      + 2 * (F * (48 * co 132) - 96 * (G2 * G3) + X * (F * co 133) + Y * (F * (2 * co 143)) + Z * (F * (2 * co 253))) * (y * z)
  have base : 0 < M (16 * x) (16 * y) (16 * z) := by
    generalize 16 * x = X at hx ⊢; generalize 16 * y = Y at hy ⊢; generalize 16 * z = Z at hz ⊢
    refine aff' (t := X) (Q := fun X => M X Y Z) (fun t => by simp only [M]; ring) (fun x' X' e1 => ?_) hx.1 hx.2
    refine aff' (t := Y) (Q := fun Y => M X' Y Z) (fun t => by simp only [M]; ring) (fun y' Y' e2 => ?_) hy.1 hy.2
    refine aff' (t := Z) (Q := fun Z => M X' Y' Z) (fun t => by simp only [M]; ring) (fun z' Z' e3 => ?_) hz.1 hz.2
    have := (pd e1 e2 e3).form n
    push_cast at this; rw [← hF] at this; exact this
  have main : 0 < (F * (96 * D1 + 24 * F) - 96 * (G1 * G1) + (16 * x) * (F * (6 * co 3)) + (16 * y) * (F * (2 * co 13)) + (16 * z) * (F * (2 * co 123))) * x^2
      + (F * (96 * D2 + 24 * F) - 96 * (G2 * G2) + (16 * x) * (F * (2 * co 23)) + (16 * y) * (F * (6 * co 33)) + (16 * z) * (F * (2 * co 143))) * y^2
      + (F * (96 * D3 + 24 * F) - 96 * (G3 * G3) + (16 * x) * (F * (2 * co 243)) + (16 * y) * (F * (2 * co 253)) + (16 * z) * (F * (6 * co 363))) * z^2
      + 2 * (F * (48 * co 12) - 96 * (G1 * G2) + (16 * x) * (F * (2 * co 13)) + (16 * y) * (F * (2 * co 23)) + (16 * z) * (F * co 133)) * (x * y)
      + 2 * (F * (48 * co 122) - 96 * (G1 * G3) + (16 * x) * (F * (2 * co 123)) + (16 * y) * (F * co 133) + (16 * z) * (F * (2 * co 243))) * (x * z)
      + 2 * (F * (48 * co 132) - 96 * (G2 * G3) + (16 * x) * (F * co 133) + (16 * y) * (F * (2 * co 143)) + (16 * z) * (F * (2 * co 253))) * (y * z) := by
    exact base
  exact tst_alg hF fR xa ya za j1 j2 j3 main
end P24.PriceCalc
