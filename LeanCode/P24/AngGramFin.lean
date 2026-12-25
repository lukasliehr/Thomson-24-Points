import P24.AngGram

/-! # `GramSound`: the Gram matrices have no overflow and are positive semidefinite -/
namespace P24.Ang
open P24 P24.Walk CaseGeometry
open Finset P24.Curv
open scoped RealInnerProductSpace

theorem brec_spec (p : ℕ → Bool) : ∀ n, (Nat.rec (motive := fun _ => Bool) true (fun i ih => T24.Ang.both (p i) ih) n : Bool) = true → ∀ i < n, p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n+1, h, i, hi => by
    obtain ⟨h1, h2⟩ := both_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with k | rfl
    · exact brec_spec p n h2 i k
    · exact h1

theorem sqd_int (h f : ℕ) : ((sqd h f : ℕ) : ℤ) = ((f : ℤ) - h)^2 := by
  show (((f - h + (h - f)) * (f - h + (h - f)) : ℕ) : ℤ) = _
  rcases le_total f h with k | k
  · rw [Nat.sub_eq_zero_of_le k, zero_add]; push_cast [k]; ring
  · rw [Nat.sub_eq_zero_of_le k, add_zero]; push_cast [k]; ring

theorem colS_int (C h m : ℕ) (l : List ℕ) : ((colS C h m l : ℕ) : ℤ) = (l.map fun o => (((C >>> o &&& m : ℕ) : ℤ) - h)^2).sum := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← sqd_int, add_comm, ← Nat.cast_add]; rfl
theorem colL_int (C m : ℕ) (l : List ℕ) : ((colL C m l : ℕ) : ℤ) = (l.map fun o => (((C >>> o &&& m : ℕ) : ℤ) + 1)^2).sum := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, add_comm, sq, ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.cast_add]; rfl

theorem matOK_diag {B : ℕ} {r s : List ℕ} (h : matOK B r s = true) (i : Label) :
    (r.map fun o => ent 18 B o i ^ 2).sum + 16 * (s.map fun o => ent 12 B o i ^ 2).sum ≤ 2^34 := by
  obtain ⟨h1, h2⟩ := both_iff.mp h
  have key (sz o : ℕ) (t : ℤ) (hi : t = if i = 23 then 1 else -2^(sz-1)) : ((((B >>> (36 * (i : ℕ))) >>> o &&& (2^sz - 1) : ℕ) : ℤ) + t) = ent sz B o i := by
    unfold ent; rw [← Nat.shiftRight_add, Nat.and_two_pow_sub_one_eq_mod, add_comm (36 * (i : ℕ)) o, hi]
    split_ifs <;> ring
  by_cases e : i = 23
  · have h1 := Nat.le_of_ble_eq_true h1
    have h1 : colL (B >>> 828) 262143 r + 16 * colL (B >>> 828) 4095 s ≤ 17179869184 := h1
    have h1 := (Int.ofNat_le).mpr h1
    push_cast [colL_int] at h1
    have v : 36 * ((23 : Label) : ℕ) = 828 := rfl
    have k1 (o) := key 18 o 1 (by rw [if_pos e])
    have k2 (o) := key 12 o 1 (by rw [if_pos e])
    subst e
    rw [v] at k1 k2
    simp only [← k1, ← k2]
    exact h1
  · have lt : (i : ℕ) < 23 := by
      have : (i : ℕ) ≠ 23 := fun k => e (Fin.ext k)
      omega
    have h2 := Nat.le_of_ble_eq_true (brec_spec (colOK B r s) 23 h2 i lt)
    have h2 : colS (B >>> (36 * (i : ℕ))) 131072 262143 r + 16 * colS (B >>> (36 * (i : ℕ))) 2048 4095 s ≤ 17179869184 := h2
    have h2 := (Int.ofNat_le).mpr h2
    push_cast [colS_int] at h2
    have k1 (o) := key 18 o (-2^17) (by rw [if_neg e])
    have k2 (o) := key 12 o (-2^11) (by rw [if_neg e])
    simp only [← k1, ← k2, ← sub_eq_add_neg]
    exact h2

theorem SS_split (B l : ℕ) (i j : Label) : SS B l i j = ((rl l).map fun o => ent 18 B o i * ent 18 B o j).sum + 16 * ((sl l).map fun o => ent 12 B o i * ent 12 B o j).sum := by
  unfold SS vs
  rw [List.map_append, List.sum_append, List.map_map, List.map_map, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun o _ => ?_
  show 4 * ent 12 B o i * (4 * ent 12 B o j) = _; ring

theorem fit_diag {B : ℕ} (h : fitB B = true) (l : ℕ) (i : Label) : SS B l i i ≤ 2^34 := by
  have m : matOK B (rl l) (sl l) = true := by
    unfold fitB at h
    simp only [both_iff] at h
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h
    unfold rl sl; split_ifs
    exacts [m1, m2, m3, m4, m5, m6]
  have := matOK_diag m i
  rw [SS_split]; simpa only [sq] using this

theorem SS_abs (B l : ℕ) (i j : Label) : 2 * |SS B l i j| ≤ SS B l i i + SS B l j j := by
  unfold SS
  induction vs B l with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons]
    have a := abs_add_le (v i * v j) (L.map fun v => v i * v j).sum
    have b : 2 * |v i * v j| ≤ v i * v i + v j * v j := by
      rw [abs_mul]
      have := sq_nonneg (|v i| - |v j|)
      have c := abs_mul_abs_self (v i); have d := abs_mul_abs_self (v j)
      nlinarith
    linarith
theorem SS_comm (B l : ℕ) (i j : Label) : SS B l i j = SS B l j i := by
  unfold SS; congr 1; exact List.map_congr_left fun v _ => mul_comm _ _
theorem SS_nonneg (B l : ℕ) (i : Label) : 0 ≤ SS B l i i := by
  have := SS_abs B l i i; have := abs_nonneg (SS B l i i); linarith

variable {B : ℕ} (fit : fitB B = true)
include fit
theorem SS_lt (l : ℕ) (i j : Label) : |SS B l i j| ≤ 2^34 := by
  have := SS_abs B l i j; have := fit_diag fit l i; have := fit_diag fit l j; linarith
/-- the packed matrix in lanes -/
theorem gm_lanes (l : ℕ) : gm B l = pl 36 ep fun p => (2^34 + SS B l p.1 p.2).toNat := by
  have h := gm_int B l
  refine Int.ofNat_inj.mp (h.trans ?_)
  unfold pl; push_cast
  refine sum_congr rfl fun p _ => ?_
  have := abs_le.mp (SS_lt fit l p.1 p.2)
  rw [Int.toNat_of_nonneg (by linarith [this.1])]
theorem lane_lt (l : ℕ) (p : Label × Label) : (2^34 + SS B l p.1 p.2).toNat < 2^36 := by
  have := abs_le.mp (SS_lt fit l p.1 p.2); omega
theorem xg_nat (i j : Label) (l : ℕ) : xg (gm B) i j l = (2^34 + SS B l i j).toNat := by
  have := pl_lane ep_inj (lane_lt fit l) (i, j) (le_refl 36)
  unfold xg
  rw [gm_lanes fit l]
  exact this.trans (Nat.mod_eq_of_lt (lane_lt fit l (i, j)))
theorem xg_int (i j : Label) (l : ℕ) : ((xg (gm B) i j l : ℕ) : ℤ) = 2^34 + SS B l i j := by
  have := abs_le.mp (SS_lt fit l i j)
  rw [xg_nat fit, Int.toNat_of_nonneg (by linarith [this.1])]
theorem xg_comm (i j : Label) (l : ℕ) : xg (gm B) i j l = xg (gm B) j i l := by
  rw [xg_nat fit, xg_nat fit, SS_comm]
theorem gm_xg (l : ℕ) : gm B l = pl 36 ep fun p => xg (gm B) p.1 p.2 l := by
  rw [gm_lanes fit l]; exact congrArg _ (funext fun p => (xg_nat fit p.1 p.2 l).symm)
theorem al_eq (i j : Label) (l : ℕ) : al (xg (gm B) i j) l = -((SS B l i j : ℤ) : ℝ) / 2^34 := by
  have := congrArg (Int.cast (R := ℝ)) (xg_int fit i j l)
  push_cast at this
  unfold al; rw [this]; ring
omit fit

theorem SS_psd (B l n : ℕ) {Z : Config} (hz : ∀ i, ‖Z i‖ = 1) : 0 ≤ ∑ i, ∑ j, ((SS B l i j : ℤ) : ℝ) * Zonal.P n ⟪Z i, Z j⟫ := by
  unfold SS
  induction vs B l with
  | nil => simp
  | cons v L ih =>
    have := zonal_weights (fun i => ((v i : ℤ) : ℝ)) hz n
    simp only [List.map_cons, List.sum_cons]
    push_cast at ih ⊢
    simp only [add_mul, sum_add_distrib]
    exact add_nonneg this ih

theorem Lp_P {l : ℕ} (hl : l < 6) (u : ℝ) : Lp l u = Zonal.P (l+1) u := by
  rw [Term.P_expand]
  interval_cases l <;> simp [Lp, T24.One.P16, pe, sum_range_succ, Term.lb, Nat.choose] <;> ring

theorem pf_dist {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖⁻¹ = 2 * sf ⟪x, y⟫ := by
  rw [sf_pf]; unfold pf
  have : 2 - 2 * ⟪x, y⟫ = ‖x - y‖^2 := by rw [norm_sub_sq_real, hx, hy]; ring
  rw [this, Real.sqrt_sq (norm_nonneg _)]; ring

theorem gram_sound : GramSound := by
  intro B fit Z hz
  have e : gp B Z = fun i j => ‖Z i - Z j‖⁻¹ + ∑ l ∈ range 6, (-2 / 2^34) * (((SS B l i j : ℤ) : ℝ) * Zonal.P (l+1) ⟪Z i, Z j⟫) := by
    funext i j
    unfold gp gf
    rw [al_eq fit, al_eq fit, al_eq fit, al_eq fit, al_eq fit, al_eq fit, pf_dist (hz i) (hz j), Lp_P (by decide), Lp_P (by decide), Lp_P (by decide),
      Lp_P (by decide), Lp_P (by decide), Lp_P (by decide)]
    simp only [sum_range_succ, sum_range_zero]
    unfold prod; ring
  have t : trc B = ∑ l ∈ range 6, (∑ i : Label, ((SS B l i i : ℤ) : ℝ)) / 2^34 := by
    unfold trc
    refine sum_congr rfl fun l _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := congrArg (Int.cast (R := ℝ)) (xg_int fit i i l)
    push_cast at this
    rw [this]; ring
  rw [e, pairs_add, pairs_sum, energy_eq_pairs, t, add_sub_assoc, ← sum_sub_distrib]
  refine add_le_of_nonpos_right (sum_nonpos fun l _ => ?_)
  rw [pairs_mul]
  have h := SS_psd B l (l+1) hz
  rw [sum_eq_diag_pairs _ fun i j => by rw [SS_comm, real_inner_comm]] at h
  have d : ∑ i : Label, ((SS B l i i : ℤ) : ℝ) * Zonal.P (l+1) ⟪Z i, Z i⟫ = ∑ i : Label, ((SS B l i i : ℤ) : ℝ) := by
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_self_eq_norm_sq, hz i, one_pow, Zonal.P_one, mul_one]
  rw [d] at h
  rw [div_mul_eq_mul_div, div_sub_div_same]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
end P24.Ang
