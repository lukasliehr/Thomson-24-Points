import P24.CurvDer
import P24.PlanTrig
import T24.Nodes

/-! # The values at the nodes are lower bounds of the angle and of `1/4 - E` -/
namespace P24.Curv
open Real P24.CaseGeometry
open T24.Nodes (angT angOK enOK ev od)

theorem ifz_eq {α : Type} (x : ℕ) (a b : α) : T24.Curv.ifz x a b = if x = 0 then a else b := by cases x <;> rfl
theorem nboth {a b : Bool} : T24.Curv.both a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

/-- `22! 2^858` -/
def N22 : ℕ := nat_lit 1124000727777607680000 * 2^858
/-- the two halves of the Taylor sum of degree 22 -/
noncomputable def Ce (t : ℝ) : ℝ := 1 + t^4/24 + t^8/40320 + t^12/479001600 + t^16/20922789888000 + t^20/2432902008176640000
noncomputable def Co (t : ℝ) : ℝ := t^2/2 + t^6/720 + t^10/3628800 + t^14/87178291200 + t^18/6402373705728000 + t^22/1124000727777607680000
set_option exponentiation.threshold 2000 in
theorem ev_eq (V : ℕ) : ((ev (Nat.mul (Nat.mul V V) (Nat.mul V V)) : ℕ) : ℝ) = N22 * Ce ((V:ℝ)/2^39) := by
  unfold ev N22 Ce
  simp only [show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl]
  push_cast; ring
set_option exponentiation.threshold 2000 in
theorem od_eq (V : ℕ) : ((od (Nat.mul V V) (Nat.mul (Nat.mul V V) (Nat.mul V V)) : ℕ) : ℝ) = N22 * Co ((V:ℝ)/2^39) := by
  unfold od N22 Co
  simp only [show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl]
  push_cast; ring
theorem N22_pos : (0:ℝ) < N22 := by unfold N22; positivity
theorem N22_lit : nat_lit 0xf3ba930acf836000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = N22 := by decide +kernel

theorem angT_sound {E O v0 v1 s : ℕ} {c : ℝ} (hc : N22 * c = (E:ℝ) - O) (hs : 0 < s) (h : angT E O v0 v1 s = true) : ((v0:ℝ) - v1) / √s ≤ c := by
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have r0 := sqrt_pos.mpr s0
  have rr := sq_sqrt s0.le
  unfold angT at h
  rw [N22_lit, ifz_eq] at h
  have N := N22_pos
  generalize N22 = M at *
  rw [div_le_iff₀ r0]
  split_ifs at h with g
  · have g' : v1 ≤ v0 := Nat.sub_eq_zero_iff_le.mp g
    obtain ⟨h1, h2⟩ := nboth.mp h
    have k1 : O ≤ E := Nat.le_of_ble_eq_true h1
    have k2 := Nat.le_of_ble_eq_true h2
    change ((v0 - v1) * M) * ((v0 - v1) * M) ≤ ((E - O) * (E - O)) * s at k2
    have k3 : (((v0:ℝ) - v1) * M) * (((v0:ℝ) - v1) * M) ≤ (((E:ℝ) - O) * ((E:ℝ) - O)) * s := by
      have t := (Nat.cast_le (α := ℝ)).mpr k2; simp only [Nat.cast_mul, Nat.cast_sub g', Nat.cast_sub k1] at t; exact t
    have p : 0 ≤ (E:ℝ) - O := by rw [← Nat.cast_sub k1]; positivity
    rw [← hc] at k3 p
    have q : ((v0:ℝ) - v1) * M ≤ (M * c) * √s := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg p r0.le) |>.2
      rw [mul_pow (M * c), rr]; nlinarith
    exact le_of_mul_le_mul_right (by linarith) N
  · have g' : v0 ≤ v1 := by change ¬(v1 - v0 = 0) at g; omega
    have k2 := Nat.le_of_ble_eq_true h
    change ((O - E) * (O - E)) * s ≤ ((v1 - v0) * M) * ((v1 - v0) * M) at k2
    rcases le_total O E with e|e
    · have c0 : 0 ≤ c := by
        have : 0 ≤ M * c := by rw [hc]; exact sub_nonneg.mpr (by exact_mod_cast e)
        exact nonneg_of_mul_nonneg_right this N
      have : (v0:ℝ) ≤ v1 := by exact_mod_cast g'
      have := mul_nonneg c0 r0.le
      linarith
    · have k3 : (((O:ℝ) - E) * ((O:ℝ) - E)) * s ≤ (((v1:ℝ) - v0) * M) * (((v1:ℝ) - v0) * M) := by
        have t := (Nat.cast_le (α := ℝ)).mpr k2; simp only [Nat.cast_mul, Nat.cast_sub g', Nat.cast_sub e] at t; exact t
      have p : 0 ≤ ((v1:ℝ) - v0) * M := by rw [← Nat.cast_sub g']; positivity
      have q : -(M * c) * √s ≤ ((v1:ℝ) - v0) * M := by
        refine abs_le_of_sq_le_sq' ?_ p |>.2
        rw [mul_pow, rr]
        have : (-(M * c)) = (O:ℝ) - E := by rw [hc]; ring
        rw [this]; nlinarith
      exact le_of_mul_le_mul_right (by linarith) N

theorem cos_ge (t : ℝ) (h : 0 ≤ t) : Ce t - Co t ≤ cos t := by
  have k := (P24.Plan.taylor 11).1 t h
  have e : P24.Plan.Cs 11 t = Ce t - Co t := by
    simp only [P24.Plan.Cs, P24.Plan.pw, Nat.factorial, Ce, Co]; norm_num; ring
  rw [e] at k
  have : ((-1:ℝ))^11 = -1 := by norm_num
  rw [this] at k; linarith
theorem angOK_sound {V v0 v1 s : ℕ} (hs : 0 < s) (h : angOK V v0 v1 s = true) : (V:ℝ)/2^39 ≤ arccos (((v0:ℝ) - v1) / √s) := by
  unfold angOK at h
  obtain ⟨h1, h2⟩ := nboth.mp h
  have k1 : V ≤ 1649267441664 := Nat.le_of_ble_eq_true h1
  have t3 : (V:ℝ)/2^39 ≤ 3 := by rw [div_le_iff₀ (by positivity)]; have : (V:ℝ) ≤ 1649267441664 := by exact_mod_cast k1
                                 linarith
  have t0 : 0 ≤ (V:ℝ)/2^39 := by positivity
  have k2 := angT_sound (c := Ce ((V:ℝ)/2^39) - Co ((V:ℝ)/2^39)) (by rw [mul_sub, ← ev_eq, ← od_eq]) hs h2
  have k3 := k2.trans (cos_ge _ t0)
  have := arccos_le_arccos k3
  rwa [arccos_cos t0 (t3.trans (by linarith [pi_gt_three]))] at this

/-- the function `E` with the bounds `l, h` of `2^60 H` -/
theorem enOK_sound {V l h n0 n1 d : ℕ} {H D : ℝ} (hd : 0 < d) (hD : (d:ℝ) = 10000^3 * D) (h1 : (l:ℝ) ≤ 2^60 * H) (h2 : 2^60 * H ≤ h) (g : enOK V l h n0 n1 d = true) :
    (V:ℝ)/2^39 ≤ 1/4 - H * (((n0:ℝ) - n1)/10000) / √D := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have D0 : 0 < D := by rw [hD] at d0; exact (mul_pos_iff_of_pos_left (by positivity)).mp d0
  have r0 := sqrt_pos.mpr D0
  have rr := sq_sqrt D0.le
  have H0 : 0 ≤ H := by have : (0:ℝ) ≤ l := by positivity
                        nlinarith
  unfold enOK at g
  rw [ifz_eq] at g
  suffices q : ((V:ℝ) - 2^37) * √D ≤ -(2^39 * H * (((n0:ℝ) - n1)/10000)) by
    have : ((V:ℝ) - 2^37) ≤ -(2^39 * H * (((n0:ℝ) - n1)/10000)) / √D := by rw [le_div_iff₀ r0]; exact q
    have e : (V:ℝ)/2^39 = ((V:ℝ) - 2^37)/2^39 + 1/4 := by ring
    rw [e]
    have := div_le_div_of_nonneg_right this (by positivity : (0:ℝ) ≤ 2^39)
    calc _ ≤ -(2^39 * H * (((n0:ℝ) - n1)/10000)) / √D / 2^39 + 1/4 := by linarith
      _ = _ := by field_simp; ring
  split_ifs at g with e
  · have e' : n1 ≤ n0 := Nat.sub_eq_zero_iff_le.mp e
    obtain ⟨g1, g2⟩ := nboth.mp g
    have k1 : V ≤ 137438953472 := Nat.le_of_ble_eq_true g1
    have k2 := Nat.le_of_ble_eq_true g2
    change ((h * (n0 - n1)) * (h * (n0 - n1))) * 10000 ≤ (((137438953472 - V) * (137438953472 - V)) * d) * 4398046511104 at k2
    have k3 : (((h:ℝ) * ((n0:ℝ) - n1)) * ((h:ℝ) * ((n0:ℝ) - n1))) * 10000 ≤ (((137438953472 - (V:ℝ)) * (137438953472 - (V:ℝ))) * d) * 4398046511104 := by
      have t : ((137438953472 - V : ℕ) : ℝ) = 137438953472 - (V:ℝ) := by rw [Nat.cast_sub k1]; norm_num
      have t2 := (Nat.cast_le (α := ℝ)).mpr k2; simp only [Nat.cast_mul, Nat.cast_sub e', t, Nat.cast_ofNat] at t2; exact t2
    have n0' : 0 ≤ (n0:ℝ) - n1 := by rw [← Nat.cast_sub e']; positivity
    have v0 : 0 ≤ 137438953472 - (V:ℝ) := by have : (V:ℝ) ≤ 137438953472 := by exact_mod_cast k1
                                             linarith
    have m : (h:ℝ) * ((n0:ℝ) - n1) ≤ (137438953472 - (V:ℝ)) * √D * (2^21 * 10000) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [show ((137438953472 - (V:ℝ)) * √D * (2^21 * 10000))^2 = (137438953472 - (V:ℝ))^2 * √D^2 * (2^21 * 10000)^2 by ring, rr]; rw [hD] at k3; linarith
    have m2 := mul_le_mul_of_nonneg_right h2 n0'
    nlinarith
  · have e' : n0 ≤ n1 := by change ¬(n1 - n0 = 0) at e; omega
    have k2 := Nat.le_of_ble_eq_true g
    change (((V - 137438953472) * (V - 137438953472)) * d) * 4398046511104 ≤ ((l * (n1 - n0)) * (l * (n1 - n0))) * 10000 at k2
    have n0' : 0 ≤ (n1:ℝ) - n0 := by rw [← Nat.cast_sub e']; positivity
    rcases le_total V 137438953472 with w|w
    · have : (V:ℝ) ≤ 137438953472 := by exact_mod_cast w
      have a1 : ((V:ℝ) - 2^37) * √D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) r0.le
      have a2 : 0 ≤ 2^39 * H * (((n1:ℝ) - n0)/10000) := by positivity
      linarith
    · have k3 : ((((V:ℝ) - 137438953472) * ((V:ℝ) - 137438953472)) * d) * 4398046511104 ≤ (((l:ℝ) * ((n1:ℝ) - n0)) * ((l:ℝ) * ((n1:ℝ) - n0))) * 10000 := by
        have t : ((V - 137438953472 : ℕ) : ℝ) = (V:ℝ) - 137438953472 := by rw [Nat.cast_sub w]; norm_num
        have t2 := (Nat.cast_le (α := ℝ)).mpr k2; simp only [Nat.cast_mul, Nat.cast_sub e', t, Nat.cast_ofNat] at t2; exact t2
      have m : ((V:ℝ) - 137438953472) * √D * (2^21 * 10000) ≤ (l:ℝ) * ((n1:ℝ) - n0) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [show (((V:ℝ) - 137438953472) * √D * (2^21 * 10000))^2 = ((V:ℝ) - 137438953472)^2 * √D^2 * (2^21 * 10000)^2 by ring, rr]; rw [hD] at k3; linarith
      have m2 := mul_le_mul_of_nonneg_right h1 n0'
      linarith [m.trans m2]
end P24.Curv
