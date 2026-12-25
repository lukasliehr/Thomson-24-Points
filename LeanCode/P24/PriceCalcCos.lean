import P24.PriceCalcUni
import P24.CurvDer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# Taylor bounds for the cosine, the check of an angle at one point, angles along a path

The Taylor bounds are taken from the proof for 27 points.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Real Finset P24.PC P24.Curv P24.CaseGeometry

def cosT (n : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range n, (-1) ^ i * t ^ (2 * i) / (2 * i).factorial
def sinT (n : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range n, (-1) ^ i * t ^ (2 * i + 1) / (2 * i + 1).factorial

theorem cosT_deriv (n : ℕ) (t : ℝ) : HasDerivAt (cosT (n + 1)) (-sinT n t) t := by
  have e : cosT (n + 1) = fun t : ℝ => ∑ i ∈ range n, (-1) ^ (i + 1) * t ^ (2 * (i + 1)) / (2 * (i + 1)).factorial + 1 := by
    funext s; rw [cosT, sum_range_succ']; simp
  rw [e, sinT, ← sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun i _ => ?_).add_const 1
  refine (((hasDerivAt_pow (2 * (i + 1)) t).const_mul ((-1) ^ (i + 1))).div_const _).congr_deriv ?_
  have f : ((2 * (i + 1)).factorial : ℝ) = (2 * i + 2) * (2 * i + 1).factorial := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have p : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  have q : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
  rw [f, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; push_cast
  field_simp; ring

theorem sinT_deriv (n : ℕ) (t : ℝ) : HasDerivAt (sinT n) (cosT n t) t := by
  unfold sinT cosT
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine (((hasDerivAt_pow (2 * i + 1) t).const_mul ((-1) ^ i)).div_const _).congr_deriv ?_
  have f : ((2 * i + 1).factorial : ℝ) = (2 * i + 1) * (2 * i).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have p : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
  have q : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  rw [f, Nat.add_sub_cancel]; push_cast
  field_simp

private theorem grow {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have m : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv]; rw [interior_Ici] at hs; exact hp s (le_of_lt hs)
  rw [← h0]; exact m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

theorem taylor (n : ℕ) : (∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (cos t - cosT (n + 1) t)) ∧
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (sin t - sinT (n + 1) t) := by
  have step : ∀ n, (∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (cos t - cosT (n + 1) t)) →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (sin t - sinT (n + 1) t) := fun n h t ht =>
    grow (f := fun t => (-1) ^ (n + 1) * (sin t - sinT (n + 1) t)) (by simp [sinT])
      (fun s => ((hasDerivAt_sin s).sub (sinT_deriv (n + 1) s)).const_mul _) h ht
  induction n with
  | zero =>
    have a : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (0 + 1) * (cos t - cosT (0 + 1) t) := fun t _ => by
      simp [cosT, cos_le_one]
    exact ⟨a, step 0 a⟩
  | succ n ih =>
    have a : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1 + 1) * (cos t - cosT (n + 1 + 1) t) := fun t ht =>
      grow (f := fun t => (-1) ^ (n + 1 + 1) * (cos t - cosT (n + 1 + 1) t))
        (by simp [cosT, sum_range_succ']) (fun s =>
          ((hasDerivAt_cos s).sub (cosT_deriv (n + 1) s)).const_mul _)
        (fun s hs => by have := ih.2 s hs; rw [pow_succ]; linarith) ht
    exact ⟨a, step (n + 1) a⟩

theorem cos_low {t : ℝ} (ht : 0 ≤ t) : cosT 12 t ≤ cos t := by
  have := (taylor 11).1 t ht; norm_num at this; linarith
theorem hr1_cons (a z : ℕ) (l : List ℕ) : hr1 (a :: l) z = a + z * hr1 l z := rfl
theorem hr1_nil (z : ℕ) : hr1 [] z = 0 := rfl
theorem COp_eq : COp = [1124000727777607680000 * (2^88)^11, 46833363657400320000 * (2^88)^9, 27877002177024000 * (2^88)^7, 2346549004800 * (2^88)^5, 53721360 * (2^88)^3, 462 * 2^88] := by decide +kernel
theorem COn_eq : COn = [562000363888803840000 * (2^88)^10, 1561112121913344000 * (2^88)^8, 309744468633600 * (2^88)^6, 12893126400 * (2^88)^4, 175560 * (2^88)^2, 1] := by decide +kernel
theorem C22_eq : C22 = 1124000727777607680000 * (2^88)^11 := by decide +kernel
/-- the two parts of the Taylor polynomial -/
theorem cos_val (f : ℕ) : cosT 12 ((f:ℝ) / 2^44) = (((hr1 COp (f * f * (f * f)) : ℕ) : ℝ) - ((f * f * hr1 COn (f * f * (f * f)) : ℕ) : ℝ)) / (C22 : ℕ) := by
  have e : ((f:ℝ)/2^44)^2 = (f:ℝ)^2 / 2^88 := by rw [div_pow]; norm_num
  have t : cosT 12 ((f:ℝ)/2^44) = ∑ i ∈ range 12, (-1)^i * ((f:ℝ)^2/2^88)^i / (2*i).factorial := by
    unfold cosT; exact sum_congr rfl fun i _ => by rw [pow_mul, e]
  have g : (2:ℝ)^88 ≠ 0 := by positivity
  have k : (f:ℝ)^2 = (f:ℝ)^2/2^88 * 2^88 := (div_mul_cancel₀ _ g).symm
  have ff : (f:ℝ) * f = (f:ℝ)^2 := by ring
  rw [t, COp_eq, COn_eq, C22_eq]
  have b : (2:ℝ)^88 = ((2^88 : ℕ) : ℝ) := by norm_num
  rw [b] at k g ⊢
  generalize 2^88 = B at *
  simp only [hr1_cons, hr1_nil, sum_range_succ, sum_range_zero]
  push_cast
  rw [ff]
  generalize (f:ℝ)^2/(B:ℝ) = X at *
  rw [k]
  generalize (B:ℝ) = Y at *
  rw [eq_div_iff (by positivity)]
  simp only [Nat.factorial]
  push_cast
  ring
/-- the check of an angle at one point -/
theorem ang_sound {f a b c : ℕ} (ha : a < 40000) (hb : b < 40000) (hc : c < 40000) (h : ang f a b c = true) : (f : ℝ) / 2^44 ≤ angle (a/40000) (b/40000) (c/40000) := by
  rw [ang, r_bt, r_ble] at h
  obtain ⟨h1, h⟩ := h
  have f3 : (f:ℝ)/2^44 ≤ π := by
    have : (f:ℝ) ≤ 52776558133248 := by exact_mod_cast h1
    have p := pi_gt_three
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have f0 : 0 ≤ (f:ℝ)/2^44 := by positivity
  rw [ang2, r_mul, r_mul f f, angC, QQ_eq] at h
  simp only [r_cnd, r_mul, r_sub, sqr, r_bt, r_ble] at h
  have cv := cos_val f
  rw [show f * f * (f * f) = f * f * (f * f) from rfl] at cv
  generalize hr1 COp (f * f * (f * f)) = A at *
  generalize f * f * hr1 COn (f * f * (f * f)) = B at *
  have C0 : (0:ℝ) < (C22 : ℕ) := by rw [C22_eq]; positivity
  have hcos : ((A:ℝ) - B) / (C22 : ℕ) ≤ cos ((f:ℝ)/2^44) := by rw [← cv]; exact cos_low f0
  generalize C22 = D at *
  have b2 : b * b < 1600000000 := by nlinarith
  have c2 : c * c < 1600000000 := by nlinarith
  set n : ℕ := (1600000000 - b * b) * (1600000000 - c * c) with hn
  have n0 : 0 < n := Nat.mul_pos (by omega) (by omega)
  have n0' : (0:ℝ) < n := by exact_mod_cast n0
  have nr : (n : ℝ) = (1 - ((b:ℝ)/40000)^2) * (1 - ((c:ℝ)/40000)^2) * 1600000000^2 := by
    rw [hn, Nat.cast_mul, Nat.cast_sub b2.le, Nat.cast_sub c2.le]; push_cast; ring
  have pp : 0 < (1 - ((b:ℝ)/40000)^2) * (1 - ((c:ℝ)/40000)^2) := by nlinarith
  have key : ((40000 * a : ℕ) - (b * c : ℕ) : ℝ) / √n ≤ ((A:ℝ) - B) / D := by
    have sn := sqrt_pos.mpr n0'
    have ss := sq_sqrt n0'.le
    rw [div_le_div_iff₀ sn C0]
    generalize hS : √(n:ℝ) = S at *
    split_ifs at h with g1 g2
    · have : ((40000 * a : ℕ) : ℝ) ≤ (b * c : ℕ) := by exact_mod_cast g2
      have g1' : (B:ℝ) ≤ A := by exact_mod_cast g1
      have x1 : ((40000 * a : ℕ) - (b * c : ℕ) : ℝ) * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) C0.le
      have x2 : 0 ≤ ((A:ℝ) - B) * S := mul_nonneg (by linarith) sn.le
      linarith
    · have g1' : (B:ℝ) ≤ A := by exact_mod_cast g1
      have g2' : b * c ≤ 40000 * a := by omega
      have x : ((((40000 * a - b * c) * D) * ((40000 * a - b * c) * D) : ℕ) : ℝ) ≤ (((A - B) * (A - B) * n : ℕ) : ℝ) := by exact_mod_cast r_ble.mp h
      have d1 : ((40000 * a - b * c : ℕ) : ℝ) = ((40000 * a : ℕ) : ℝ) - ((b * c : ℕ) : ℝ) := Nat.cast_sub g2'
      have d2 : ((A - B : ℕ) : ℝ) = (A:ℝ) - B := Nat.cast_sub g1
      rw [Nat.cast_mul _ ((40000 * a - b * c) * D), Nat.cast_mul (40000 * a - b * c) D, Nat.cast_mul _ n, Nat.cast_mul (A - B) (A - B), d1, d2, ← ss] at x
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (by linarith) sn.le))
      linarith
    · have g1' : A ≤ B := by omega
      rw [r_bt, r_ble, r_ble] at h
      have x : (((B - A) * (B - A) * n : ℕ) : ℝ) ≤ ((((b * c - 40000 * a) * D) * ((b * c - 40000 * a) * D) : ℕ) : ℝ) := by exact_mod_cast h.2
      have d1 : ((b * c - 40000 * a : ℕ) : ℝ) = ((b * c : ℕ) : ℝ) - ((40000 * a : ℕ) : ℝ) := Nat.cast_sub h.1
      have d2 : ((B - A : ℕ) : ℝ) = (B:ℝ) - A := Nat.cast_sub g1'
      rw [Nat.cast_mul _ ((b * c - 40000 * a) * D), Nat.cast_mul (b * c - 40000 * a) D, Nat.cast_mul _ n, Nat.cast_mul (B - A) (B - A), d1, d2, ← ss] at x
      have g3 : ((40000 * a : ℕ) : ℝ) ≤ (b * c : ℕ) := by exact_mod_cast h.1
      have y : ((B:ℝ) - A) * S ≤ (((b * c : ℕ) : ℝ) - (40000 * a : ℕ)) * D :=
        (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) (mul_nonneg (by linarith) C0.le))
      linarith
  unfold angle
  rw [← arccos_cos f0 f3]
  refine arccos_le_arccos (le_trans (le_of_eq ?_) (key.trans hcos))
  have e1 : √(n:ℝ) = √((1 - ((b:ℝ)/40000)^2) * (1 - ((c:ℝ)/40000)^2)) * 1600000000 := by
    rw [nr, sqrt_mul pp.le, sqrt_sq (by norm_num)]
  rw [e1]
  have := (sqrt_pos.mpr pp).ne'
  push_cast
  field_simp
  ring

/-- the angle along a path -/
theorem ang_path {u v w : ℝ → ℝ} {u' v' w' t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (v1 : 0 < 1 - v t^2) (w1 : 0 < 1 - w t^2) (h : 0 < Dl (u t) (v t) (w t)) :
    HasDerivAt (fun s => angle (u s) (v s) (w s))
      ((-u' + v' * ((w t - u t * v t) / (1 - v t^2)) + w' * ((v t - u t * w t) / (1 - w t^2))) / √(Dl (u t) (v t) (w t))) t := by
  obtain ⟨m, p⟩ := ne1 v1 w1 h
  have pp := mul_pos v1 w1
  have dP : HasDerivAt (fun s => (1 - v s^2) * (1 - w s^2)) (-(2 * v t * v') * (1 - w t^2) + (1 - v t^2) * -(2 * w t * w')) t := by
    refine (((hv.pow 2).const_sub 1).mul ((hw.pow 2).const_sub 1)).congr_deriv ?_
    simp
  have dR := dP.sqrt pp.ne'
  have dN := hu.sub (hv.mul hw)
  have s0 := (sqrt_pos.mpr h).ne'
  have r0 := (sqrt_pos.mpr pp).ne'
  have dG := dN.div dR r0
  have := (hasDerivAt_arccos m p).comp t dG
  refine this.congr_deriv ?_
  rw [root v1 w1]
  have e := sq_sqrt pp.le
  simp only [Pi.sub_apply, Pi.mul_apply]
  generalize √((1 - v t^2) * (1 - w t^2)) = P at *
  generalize √(Dl (u t) (v t) (w t)) = S at *
  have v0 := v1.ne'; have w0 := w1.ne'
  have hh : ((u' - (v' * w t + v t * w')) * P - (u t - v t * w t) * ((-(2 * v t * v') * (1 - w t^2) + (1 - v t^2) * -(2 * w t * w')) / (2 * P))) / P^2 =
      (u' - v' * ((w t - u t * v t) / (1 - v t^2)) - w' * ((v t - u t * w t) / (1 - w t^2))) / P := by
    have a1 : (-(2 * v t * v') * (1 - w t^2) + (1 - v t^2) * -(2 * w t * w')) / (2 * P) = -(v t * v' / (1 - v t^2) + w t * w' / (1 - w t^2)) * P := by
      rw [div_eq_iff (by positivity), show -(v t * v' / (1 - v t^2) + w t * w' / (1 - w t^2)) * P * (2 * P) = -(v t * v' / (1 - v t^2) + w t * w' / (1 - w t^2)) * 2 * P^2 by ring, e]
      field_simp; ring
    rw [a1, div_eq_div_iff (pow_ne_zero 2 r0) r0]
    field_simp; ring
  rw [hh]; field_simp; ring
end P24.PriceCalc
