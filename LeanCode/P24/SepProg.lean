import P24.SepPoly
import P24.SepSum

/-! From checked cells and pairs to a lower bound of the energy. -/
noncomputable section
namespace P24.Sep
open Finset
open scoped RealInnerProductSpace
open Plan (Poly ev hp cf)

variable {Y : Config}

theorem tt_lt (ha : admissible Y) {i j : Fin 24} (h : i ≠ j) : tt Y i j < 1 := by
  have h0 : 0 < ‖Y i - Y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (ha.1 e))
  have h1 := inner_eq_chord ha.2 i j
  simp only [tt]; rw [h1]; nlinarith

theorem ff_cf (ha : admissible Y) (i j : Fin 24) : ff Y i j = cf (tt Y i j) := Plan.inv_dist (ha.2 i) (ha.2 j)

theorem gram (ha : admissible Y) (i j k : Fin 24) :
    0 ≤ 1 + 2 * tt Y i j * tt Y j k * tt Y k i - tt Y i j ^ 2 - tt Y j k ^ 2 - tt Y k i ^ 2 := by
  have q := Q_pole (ι := Fin 2) (ha.2 j) (X := ![Y i, Y k]) (fun a => by fin_cases a <;> simp [ha.2]) 1 ![tt Y j k * (tt Y i k - tt Y j i * tt Y j k), 0]
  have a := abs_real_inner_le_norm (Y i - tt Y j i • Y j) (Y k - tt Y j k • Y j)
  have n : ∀ p : Fin 24, ‖Y p - tt Y j p • Y j‖ ^ 2 = 1 - tt Y j p ^ 2 := fun p => by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, ha.2, ha.2, real_inner_comm]; simp [tt]; ring
  have e : ⟪Y i - tt Y j i • Y j, Y k - tt Y j k • Y j⟫ = tt Y i k - tt Y j i * tt Y j k := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ha.2, tt, real_inner_comm (Y j) (Y i)]; ring
  rw [e] at a
  have b := mul_self_le_mul_self (abs_nonneg _) a
  rw [abs_mul_abs_self] at b
  have c : ‖Y i - tt Y j i • Y j‖ * ‖Y k - tt Y j k • Y j‖ * (‖Y i - tt Y j i • Y j‖ * ‖Y k - tt Y j k • Y j‖) = (1 - tt Y j i ^ 2) * (1 - tt Y j k ^ 2) := by
    rw [← n, ← n]; ring
  rw [c, tt_symm (Y := Y) i k, tt_symm (Y := Y) j i] at b
  nlinarith [b]

theorem small_sine (ha : admissible Y) (i j k : Fin 24) : |tt Y j k - tt Y i j * tt Y i k| ≤ 1 := by
  have g := gram ha j i k
  rw [tt_symm (Y := Y) j i, tt_symm (Y := Y) k j] at g
  rw [abs_le_one_iff_mul_self_le_one]
  have b1 : ∀ p q : Fin 24, tt Y p q ^ 2 ≤ 1 := fun p q => by
    have := abs_real_inner_le_norm (Y p) (Y q)
    rw [ha.2, ha.2, mul_one] at this
    exact (sq_le_one_iff_abs_le_one _).mpr this
  nlinarith [g, mul_nonneg (sq_nonneg (tt Y i j)) (sub_nonneg.mpr (b1 i k)), sq_nonneg (tt Y i k)]

/-- The inequality of the triple `i, j, k`. -/
def Cel (Y : Config) (K R : ℕ) (H : Fin 24 → Fin 24 → Half) (Al : Fin 24 → Fin 24 → Fin 24 → Poly) (C : Fin 24 → Fin 24 → Fin 24 → ℤ) (i j k : Fin 24) : Prop :=
  ((C i j k + (errR (H j i) (H j k) + errR (H k j) (H k i) + errR (H i k) (H i j)) : ℤ) : ℝ) / 2^60 ≤
    (ev (Al i j k) (loc (H i j) (tt Y i j)) + ev (Al j k i) (loc (H j k) (tt Y j k)) + ev (Al k i j) (loc (H k i) (tt Y k i))) / 2^60 +
    (rootR K R (H j i) (H j k) (tt Y i j) (tt Y j k) (tt Y k i) + rootR K R (H k j) (H k i) (tt Y j k) (tt Y k i) (tt Y i j) +
      rootR K R (H i k) (H i j) (tt Y k i) (tt Y i j) (tt Y j k))

theorem errR_symm (h k : Half) : errR h k = errR k h := by unfold errR; ring
theorem Q_swap (u v w : ℝ) : ∀ l, Zonal.Q l u v w = Zonal.Q l v u w
  | 0 => rfl
  | 1 => by simp only [Zonal.Q]; ring
  | l+2 => by rw [Zonal.Q_step, Zonal.Q_step, Q_swap u v w l, Q_swap u v w (l+1)]; ring
theorem rootR_symm (K R : ℕ) (h k : Half) (u v w : ℝ) : rootR K R h k u v w = rootR K R k h v u w := by
  unfold rootR
  congr 1
  · ring
  · exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by rw [Q_swap]; ring

section
variable {K R : ℕ} {H : Fin 24 → Fin 24 → Half} {Al : Fin 24 → Fin 24 → Fin 24 → Poly} {C : Fin 24 → Fin 24 → Fin 24 → ℤ}

theorem Cel.rot (hC : ∀ i j k, C j k i = C i j k) {i j k : Fin 24} (h : Cel Y K R H Al C i j k) : Cel Y K R H Al C j k i := by
  unfold Cel at h ⊢
  rw [hC i j k, show errR (H k j) (H k i) + errR (H i k) (H i j) + errR (H j i) (H j k) =
    errR (H j i) (H j k) + errR (H k j) (H k i) + errR (H i k) (H i j) by ring]
  linarith

theorem Cel.swap (hC : ∀ i j k, C j i k = C i j k) (hA : ∀ i j k, Al j i k = Al i j k)
    (hl : ∀ i j, i ≠ j → (H j i).l = (H i j).l ∧ (H j i).w = (H i j).w) {i j k : Fin 24} (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i)
    (h : Cel Y K R H Al C i j k) : Cel Y K R H Al C j i k := by
  have E : ∀ a b, a ≠ b → loc (H b a) (tt Y b a) = loc (H a b) (tt Y a b) := fun a b hab => by
    unfold loc; rw [(hl a b hab).1, (hl a b hab).2, tt_symm]
  unfold Cel at h ⊢
  rw [hC i j k, hA i j k, hA k i j, hA j k i, E i j h1, E k i h3, E j k h2, errR_symm (H i j), errR_symm (H k i), errR_symm (H j k),
    rootR_symm K R (H i j), rootR_symm K R (H k i), rootR_symm K R (H j k), tt_symm j i, tt_symm i k, tt_symm k j,
    show errR (H i k) (H i j) + errR (H k j) (H k i) + errR (H j i) (H j k) =
      errR (H j i) (H j k) + errR (H k j) (H k i) + errR (H i k) (H i j) by ring]
  linarith

theorem kern_root (Y : Config) (K R : ℕ) (H : Fin 24 → Fin 24 → Half) (i j k : Fin 24) :
    kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) i j k =
      ∑ l ∈ range (K+1), ∑ r ∈ range R, psi (H i j) l r (tt Y i j) * psi (H i k) l r (tt Y i k) * Zonal.Q l (tt Y i j) (tt Y i k) (tt Y j k) := rfl

theorem frc_err (ha : admissible Y) (hg : ∀ i j, i ≠ j → HalfGood K R (H i j)) (hb : ∀ i j, i ≠ j → InBand (H i j) (tt Y i j))
    {i j k : Fin 24} (h1 : j ≠ i) (h2 : k ≠ i) :
    (tt Y j k - tt Y i j * tt Y i k) * (Fv (H i j) (tt Y i j) * qv (H i k) (tt Y i k) + Fv (H i k) (tt Y i k) * qv (H i j) (tt Y i j)) -
      ((errR (H i j) (H i k) : ℤ) : ℝ) / 2^60 ≤ frc Y (fun a b => Fv (H a b) (tt Y a b)) i j k := by
  have s := small_sine ha i j k
  have key : ∀ (h k : Half) (t t' σ : ℝ), |σ| ≤ 1 → |Fv h t| ≤ h.M / 2^30 → |cf t' ^ 3 - qv k t'| ≤ k.ε / 2^30 →
      σ * (Fv h t * qv k t') - (h.M * k.ε : ℝ) / 2^60 ≤ σ * (Fv h t * cf t' ^ 3) := fun h k t t' σ a b c => by
    have m : |σ * (Fv h t * (cf t' ^ 3 - qv k t'))| ≤ 1 * ((h.M / 2^30) * (k.ε / 2^30)) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul a (mul_le_mul b c (abs_nonneg _) ((abs_nonneg _).trans b)) (by positivity) zero_le_one
    have := (abs_le.mp m).1
    have e : (h.M * k.ε : ℝ) / 2^60 = 1 * ((h.M / 2^30) * (k.ε / 2^30)) := by ring
    rw [e]; linarith [mul_sub σ (Fv h t * cf t' ^ 3) (Fv h t * qv k t'), mul_sub (Fv h t) (cf t' ^ 3) (qv k t')]
  have gj := hg i j h1.symm
  have gk := hg i k h2.symm
  have a := key (H i j) (H i k) (tt Y i j) (tt Y i k) _ s (gj.F _ (hb i j h1.symm)) (gk.q _ (tt_lt ha h2.symm) (hb i k h2.symm))
  have b := key (H i k) (H i j) (tt Y i k) (tt Y i j) _ s (gk.F _ (hb i k h2.symm)) (gj.q _ (tt_lt ha h1.symm) (hb i j h1.symm))
  unfold frc
  rw [ff_cf ha, ff_cf ha]
  unfold errR; push_cast
  linarith

theorem sum_ev_one : ∀ p : Poly, ev p 1 = ((p.sum : ℤ) : ℝ)
  | [] => by simp
  | a :: p => by rw [Plan.ev_cons, sum_ev_one p, List.sum_cons]; push_cast; ring

/-- The bound. `sh` is the part which is known to be nonnegative in the sum. -/
theorem prog (ha : admissible Y) (hs : stationary Y) (rows : List (List (List ℤ))) (cl : Fin 24 → ℕ) (sh : Fin 24 → Fin 24 → ℝ)
    (hg : ∀ i j, i ≠ j → HalfGood K R (H i j)) (hb : ∀ i j, i ≠ j → InBand (H i j) (tt Y i j))
    (hcell : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → Cel Y K R H Al C i j k)
    (hpair : ∀ i j, i ≠ j → T1 (fun k => ev (Al i j k) (loc (H i j) (tt Y i j)) / 2^60) i j + sh i j ≤
      cf (tt Y i j) + (1 + tt Y i j) * cf (tt Y i j) * (Fv (H i j) (tt Y i j) + Fv (H j i) (tt Y i j)) / 2 -
        (diagR K R (H i j) (tt Y i j) + diagR K R (H j i) (tt Y i j)) / 2 - ev (hp rows (cl i) (cl j)) (tt Y i j) / 2^60) :
    S3 (fun i j k => (C i j k : ℝ)) / 2^60 - 3 * (∑ i, ((hp rows (cl i) (cl i)).sum : ℝ)) / 2^60 + 3 * S2 sh ≤ 6 * energy Y := by
  have t := three_point ha hs (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) (fun a b => Fv (H a b) (tt Y a b))
    (fun i j => ev (hp rows (cl i) (cl j)) (tt Y i j) / 2^60) sh (fun i j k => ev (Al i j k) (loc (H i j) (tt Y i j)) / 2^60) (fun i j k => (C i j k : ℝ) / 2^60)
    (by
      have := Plan.lin_psd ha.2 cl rows Plan.leg 1 Plan.leg_eq
      simp only [← sum_div]
      exact div_nonneg this (by positivity))
    (fun i j k h1 h2 h3 => by
      have c := hcell i j k h1 h2 h3
      have a1 := frc_err ha hg hb (i := j) (j := i) (k := k) h1 h2.symm
      have a2 := frc_err ha hg hb (i := k) (j := j) (k := i) h2 h3.symm
      have a3 := frc_err ha hg hb (i := i) (j := k) (k := j) h3 h1.symm
      have sw : ∀ i j k, frc Y (fun a b => Fv (H a b) (tt Y a b)) i j k = frc Y (fun a b => Fv (H a b) (tt Y a b)) i k j := fun i j k => by
        unfold frc; rw [tt_symm k j]; ring
      have ks : ∀ i j k, kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) i j k = kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) i k j := fun i j k => by
        unfold kern
        exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by rw [Q_swap, tt_symm k j]; ring
      have r : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → rootR K R (H j i) (H j k) (tt Y i j) (tt Y j k) (tt Y k i) =
          (tt Y i k - tt Y j i * tt Y j k) * (Fv (H j i) (tt Y j i) * qv (H j k) (tt Y j k) + Fv (H j k) (tt Y j k) * qv (H j i) (tt Y j i)) -
            kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) j i k := fun i j k _ _ _ => by
        rw [kern_root, rootR, tt_symm (Y := Y) j i, tt_symm (Y := Y) k i]
      unfold Cel at c
      rw [r i j k h1 h2 h3, r j k i h2 h3 h1, r k i j h3 h1 h2] at c
      push_cast at c
      rw [ks i j k, ks j k i, ks k i j, sw i j k, sw j k i, sw k i j]
      have e : ∀ a b c d : ℝ, (a + (b + c + d)) / 2^60 = a / 2^60 + b / 2^60 + c / 2^60 + d / 2^60 := fun a b c d => by ring
      have e2 : ∀ a b c : ℝ, (a + b + c) / 2^60 = a / 2^60 + b / 2^60 + c / 2^60 := fun a b c => by ring
      rw [e, e2] at c
      linarith)
    (fun i j h => by
      have p := hpair i j h
      have d : ∀ a b, a ≠ b → kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) a b b = diagR K R (H a b) (tt Y a b) := fun a b _ => by
        have : tt Y b b = 1 := by simp [tt, ha.2]
        rw [kern_root, diagR]
        exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by rw [this, Zonal.Q_diag]; ring
      rw [d i j h, d j i h.symm, ff_cf ha, tt_symm j i]
      linarith)
  have z : ∀ i, tt Y i i = 1 := fun i => by simp [tt, ha.2]
  simp only [z, sum_ev_one, ← sum_div] at t
  have s : S3 (fun i j k => (C i j k : ℝ) / 2^60) = S3 (fun i j k => (C i j k : ℝ)) / 2^60 := by
    have := S3_mul (1 / 2^60) (fun i j k => (C i j k : ℝ))
    simp only [one_div_mul_eq_div] at this
    exact this
  rw [s] at t
  rw [mul_div_assoc]
  exact t

end
end P24.Sep
