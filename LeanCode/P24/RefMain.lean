import P24.RefRot
import P24.RefPair
import P24.Interface

/-! The statements `S02` and `S08`. -/

namespace P24.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {b c : ℝ}

theorem sR_range (h : Critical b c) {g : Fin 24} (hg : g ≠ 0) :
    sR b c g < 7424 / 10000 ∧ (sR b c g < 2364 / 10000 ∨ 409 / 1000 < sR b c g) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hg
  rw [← spr_eq]
  exact prod_bounds h k.2

theorem inner_quot (b c : ℝ) (i j : Fin 24) : ⟪conf b c i, conf b c j⟫ = sR b c (mul (inv i) j) := by
  rw [← inner_conf b c i, mul_quot]

theorem conf_admissible (h : Critical b c) : admissible (conf b c) := by
  refine ⟨fun i j e => ?_, conf_unit b c⟩
  by_contra n
  have t := (sR_range h (quot_ne n)).1
  rw [← inner_quot, e, real_inner_self_eq_norm_sq, conf_unit] at t
  norm_num at t

theorem s02 : S02 := by
  obtain ⟨b, c, h, -, -⟩ := exists_critical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := digits h
  exact ⟨b, c, h, fun s t k => critical_unique h k, h1, h2, h3, h4, h5, h6, conf_admissible h⟩

/-! ## Orthogonal maps -/

theorem stationary_map {Y : Config} (h : stationary Y) (Q : V ≃ₗᵢ[ℝ] V) : stationary (Q ∘ Y) := fun i => by
  have e := congrArg Q (h i)
  rw [map_sum, map_zero] at e
  rw [← e]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_smul, map_sub, Q.inner_map_map, ← Q.norm_map (Y i - Y j)]

theorem energy_map (Y : Config) (Q : V ≃ₗᵢ[ℝ] V) : energy (Q ∘ Y) = energy Y :=
  pairSum_congr fun i j _ => by simp only [Function.comp_apply, ← map_sub, Q.norm_map]

/-! ## The comparison -/

theorem inner_dot (x y : V) : ⟪x, y⟫ = dot x.ofLp y.ofLp := inner_sum3 x y

/-- An aligned stationary configuration near the reference configuration has more energy. -/
theorem compare (h : Critical b c) {Z : Config} (hz : admissible Z) (sz : stationary Z)
    (pr : ∀ i j, i ≠ j → ⟪Z i, Z j⟫ ≤ 0.811) (g : Gauge (conf b c) (Z - conf b c))
    (hm : mass (Z - conf b c) ≤ 16 / 117) :
    1 / 1024 * mass (Z - conf b c) ≤ 23 / 16 * (energy Z - F b c) := by
  have hx := conf_admissible h
  have sx := stationary_of_critical h hx
  set X := conf b c with hX
  set d : Config := Z - X with hd
  let y : Fin 24 → Fin 3 → ℝ := fun g => act (inv g) (d g)
  have yd (i : Fin 24) : act i (y i) = (d i).ofLp := by
    show act i (act (inv i) (d i)) = _
    rw [act_act, mul_inv', act_zero]
  have dd (i : Fin 24) : dot (y i) (y i) = ‖d i‖ ^ 2 := by
    rw [← dot_act i, yd, ← inner_dot, real_inner_self_eq_norm_sq]
  have msy : ms y = mass d := sum_congr rfl fun i _ => dd i
  have own (i : Fin 24) : dot (xv b c) (y i) = ⟪X i, d i⟫ := by
    rw [← dot_act i, yd, ← conf_ofLp, inner_dot]
  have hN (i : Fin 24) : dot (xv b c) (y i) = -(dot (y i) (y i)) / 2 := by
    rw [own, dd, radial_left hx.2 hz.2]; ring
  have P := star_positive h y (msy.trans_le hm)
  have S (σ : Fin 24) := star_eq (b := b) (c := c) (fun k => y (mul σ k)) fun k => hN _
  simp only [S, sum_add_distrib, mul_one'] at P
  rw [rot_zero d g, add_zero, msy] at P
  have I := force_identity hx.2 hz.2 sx sz (7 / 32)
  have e : ∑ σ, ∑ j : Fin 23, PA b c (j + 1) (y σ) (y (mul σ j.succ)) =
      pairSum (fun i j => PA b c (mul (inv i) j) (y i) (y j) + PA b c (inv (mul (inv i) j)) (y j) (y i)) :=
    (pair_rot fun h i j => PA b c h (y i) (y j)).symm
  rw [e] at P
  have K : pairSum (fun i j => PA b c (mul (inv i) j) (y i) (y j) + PA b c (inv (mul (inv i) j)) (y j) (y i)) ≤
      (1 + 2 * (7 / 32)) * (energy Z - energy X) := by
    rw [I]
    refine pairSum_le fun i j hij => ?_
    have n := quot_ne hij.ne
    obtain ⟨s1, s2⟩ := sR_range h n
    have two : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ 16 / 117 := by
      refine le_trans ?_ hm
      rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have T := pair_est (hx.2 i) (hx.2 j) (hz.2 i) (hz.2 j) (inner_quot b c i j) s1 s2 (pr i j hij.ne) two
    rw [PA_symm, zP, wP, rh, own, own, dd, dd]
    have ej : act i (act (mul (inv i) j) (xv b c)) = (X j).ofLp := by rw [act_act, mul_quot, ← conf_ofLp]
    have dj : act i (act (mul (inv i) j) (y j)) = (d j).ofLp := by rw [act_act, mul_quot, yd]
    have ei : act j (act (inv (mul (inv i) j)) (xv b c)) = (X i).ofLp := by
      rw [quot_inv, act_act, mul_quot, ← conf_ofLp]
    have q1 : dot (act (mul (inv i) j) (xv b c)) (y i) = ⟪X j, d i⟫ := by rw [← dot_act i, ej, yd, inner_dot]
    have q2 : dot (act (inv (mul (inv i) j)) (xv b c)) (y j) = ⟪X i, d j⟫ := by rw [← dot_act j, ei, yd, inner_dot]
    have q3 : dot (y i) (act (mul (inv i) j) (y j)) = ⟪d i, d j⟫ := by rw [← dot_act i, dj, yd, inner_dot]
    rw [q1, q2, q3]
    exact T
  have := P.trans K
  rw [F]
  linarith

theorem s08 : S08 := by
  intro b c h Y hy sy pr hg he
  obtain ⟨Q, g, m1, m2⟩ := align b c hy.2
  have hg' : gram (conf b c) Y ≤ 1.04 ^ 2 := hg
  have hz : admissible (Q ∘ Y) := ⟨Q.injective.comp hy.1, fun i => (Q.norm_map _).trans (hy.2 i)⟩
  set m := mass (Q ∘ Y - conf b c) with hm
  have m0 : 0 ≤ m := sum_nonneg fun i _ => sq_nonneg _
  have small : m ≤ 16 / 117 := by
    by_contra n
    rw [not_le] at n
    have m4 : m ≤ 4 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr n.le) (sub_nonneg.mpr m4)]
  have K := compare h hz (stationary_map sy Q) (fun i j n => by
    simp only [Function.comp_apply, Q.inner_map_map]; exact pr i j n) g small
  rw [energy_map, ← hm] at K
  have z : m = 0 := le_antisymm (by linarith) m0
  refine ⟨Q.symm, fun i => ?_⟩
  have e : ‖(Q ∘ Y - conf b c) i‖ ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp z i (mem_univ i)
  have e' : Q (Y i) - conf b c i = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e)
  rw [← sub_eq_zero.mp e', Q.symm_apply_apply]

end
end P24.Ref
