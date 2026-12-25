import P24.RefJet
import P24.RefGroup
import P24.Minimizer

/-! The points of the reference family are the images of one vector under the rotations of the cube; inner products
and energy. -/

namespace P24.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem ext3 {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

theorem inner_sum3 (x y : V) : ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem norm_sq3 (x : V) : ‖x‖ ^ 2 = ∑ k, x k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum3]
  exact sum_congr rfl fun k _ => (sq _).symm

/-! ## Rotations of coordinate vectors -/

def dot (A B : Fin 3 → ℝ) : ℝ := ∑ k, A k * B k
/-- `M_g A`. -/
def act (g : Fin 24) (A : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ k, (mat g i k : ℝ) * A k

theorem dot_comm (A B : Fin 3 → ℝ) : dot A B = dot B A := sum_congr rfl fun _ _ => mul_comm _ _

theorem act_act (g h : Fin 24) (A : Fin 3 → ℝ) : act g (act h A) = act (mul g h) A := by
  funext i
  simp only [act, mul_sum, ← mat_mul, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem act_zero (A : Fin 3 → ℝ) : act 0 A = A := by
  have h : ∀ i k : Fin 3, mat 0 i k = if k = i then 1 else 0 := by decide +kernel
  funext i
  simp [act, h]

theorem dot_act (g : Fin 24) (A B : Fin 3 → ℝ) : dot (act g A) (act g B) = dot A B := by
  have o (k l : Fin 3) : (∑ i, (mat g i k : ℝ) * mat g i l) = if k = l then 1 else 0 := by
    have := mat_orth g k l
    exact_mod_cast this
  have o00 := o 0 0; have o01 := o 0 1; have o02 := o 0 2; have o10 := o 1 0; have o11 := o 1 1
  have o12 := o 1 2; have o20 := o 2 0; have o21 := o 2 1; have o22 := o 2 2
  simp only [Fin.sum_univ_three, Fin.isValue, if_true, Fin.reduceEq, if_false] at o00 o01 o02 o10 o11 o12 o20 o21 o22
  simp only [dot, act, Fin.sum_univ_three]
  linear_combination (A 0 * B 0) * o00 + (A 0 * B 1) * o01 + (A 0 * B 2) * o02 + (A 1 * B 0) * o10 +
    (A 1 * B 1) * o11 + (A 1 * B 2) * o12 + (A 2 * B 0) * o20 + (A 2 * B 1) * o21 + (A 2 * B 2) * o22

theorem act_inv (g : Fin 24) (A B : Fin 3 → ℝ) : dot A (act g B) = dot (act (inv g) A) B := by
  rw [← dot_act (inv g) A (act g B), act_act, inv_mul', act_zero]

/-! ## The reference family -/

def scale (b c : ℝ) : ℝ := (Real.sqrt (1 + b ^ 2 + c ^ 2))⁻¹
/-- The first point. -/
def xv (b c : ℝ) : Fin 3 → ℝ := ![scale b c, b * scale b c, c * scale b c]

def matT : Fin 24 → Fin 3 → Fin 3 → ℤ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]], ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]]

theorem matT_eq : ∀ g a b, mat g a b = matT g a b := by decide +kernel

theorem conf_apply (b c : ℝ) (g : Fin 24) (a : Fin 3) : conf b c g a = act g (xv b c) a := by
  rw [act, Fin.sum_univ_three, matT_eq, matT_eq, matT_eq]
  fin_cases g <;> fin_cases a <;> simp [conf, matT, xv, scale]

theorem scale_pos (b c : ℝ) : 0 < scale b c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem scale_sq (b c : ℝ) : scale b c ^ 2 = (1 + b ^ 2 + c ^ 2)⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity)]

theorem xv_unit (b c : ℝ) : dot (xv b c) (xv b c) = 1 := by
  have h : scale b c ^ 2 * (1 + b ^ 2 + c ^ 2) = 1 := by
    rw [scale_sq]; exact inv_mul_cancel₀ (by positivity)
  simp only [dot, Fin.sum_univ_three, xv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h

/-- The inner product of the first point and point `h`. -/
def sR (b c : ℝ) (h : Fin 24) : ℝ := dot (xv b c) (act h (xv b c))

theorem inner_conf (b c : ℝ) (g h : Fin 24) : ⟪conf b c g, conf b c (mul g h)⟫ = sR b c h := by
  rw [inner_sum3]
  simp only [conf_apply]
  rw [← act_act]
  exact dot_act g _ _

theorem conf_unit (b c : ℝ) (g : Fin 24) : ‖conf b c g‖ = 1 := by
  have h : ‖conf b c g‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [← mul_one' g]
    rw [inner_conf, sR, act_zero, xv_unit]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem conf_chord (b c : ℝ) (g h : Fin 24) : ‖conf b c g - conf b c (mul g h)‖ = Real.sqrt (2 - 2 * sR b c h) := by
  have e : ‖conf b c g - conf b c (mul g h)‖ ^ 2 = 2 - 2 * sR b c h := by
    rw [← inner_conf b c g, norm_sub_sq_real, conf_unit, conf_unit]; ring
  rw [← e, Real.sqrt_sq (norm_nonneg _)]

theorem jsum_v (t : ℕ → J ℝ) (n : ℕ) : (jsum realO t n).v = ∑ k ∈ range n, (t k).v := by
  induction n with
  | zero => simp [jsum, jnat, jcst, realO]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- The direction `(1, b, c)`. -/
def dv (b c : ℝ) : Fin 3 → ℝ := ![1, b, c]

theorem jx_v (b c : ℝ) (k : Fin 3) : (jx realO b c k).v = dv b c k := by
  fin_cases k
  · simp [jx, jnat, jcst, realO, dv]
  · rfl
  · rfl

theorem jsgn_v (s : Bool) (u : J ℝ) : (jsgn realO s u).v = (if s then -1 else 1) * u.v := by
  cases s <;> simp [jsgn, jsub, jnat, jcst, realO]

theorem quad_term (b c : ℝ) (h : Fin 24) (a : Fin 3) :
    (jsgn realO (neg h a) (jmul realO (jx realO b c a) (jx realO b c (ix h a)))).v = dv b c a * act h (dv b c) a := by
  have i : (jx realO b c (ix h a)).v = dv b c ⟨ix h a, ix_lt h a⟩ := jx_v b c ⟨ix h a, ix_lt h a⟩
  have e : act h (dv b c) a = (if neg h a then -1 else 1) * dv b c ⟨ix h a, ix_lt h a⟩ := by
    rw [act, sum_eq_single ⟨ix h a, ix_lt h a⟩]
    · simp only [mat, if_true]; split <;> simp
    · intro k _ hk
      have : ix h a ≠ k := fun e => hk (Fin.ext e.symm)
      simp [mat, this]
    · intro n; exact absurd (mem_univ _) n
  rw [jsgn_v, e]
  show _ * ((jx realO b c a).v * (jx realO b c (ix h a)).v) = _
  rw [i, jx_v]; ring

theorem quad_v (b c : ℝ) (h : Fin 24) : (jquad realO b c h).v = dot (dv b c) (act h (dv b c)) := by
  rw [dot, Fin.sum_univ_three, ← quad_term, ← quad_term, ← quad_term, add_assoc]; rfl

theorem sR_eq (b c : ℝ) (h : Fin 24) : sR b c h = (jquad realO b c h).v * (jnorm realO b c).v⁻¹ := by
  have e : xv b c = fun k => scale b c * dv b c k := by
    funext k; fin_cases k <;> simp [xv, dv, mul_comm]
  have n : (jnorm realO b c).v = 1 + b ^ 2 + c ^ 2 := by
    simp [jnorm, jadd, jmul, jnat, jcst, jvarA, jvarB, realO]; ring
  rw [quad_v, n, ← scale_sq, sR, e]
  simp only [dot, act, mul_sum, sum_mul]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem term_v (b c : ℝ) (h : Fin 24) : (jterm realO b c h).v = (Real.sqrt (2 - 2 * sR b c h))⁻¹ := by
  rw [sR_eq]
  simp only [jterm, jinv, jinvAux, jsqrt, jsqrtAux, jsub, jmul, jnat, jcst, realO, Nat.cast_ofNat]

theorem F_eq (b c : ℝ) : F b c = (jenergy realO b c).v := by
  have two : 2 * F b c = 24 * ∑ h : Fin 24, (jterm realO b c h).v := by
    rw [F, twice_energy]
    have r (g : Fin 24) : ∑ j, ‖conf b c g - conf b c j‖⁻¹ = ∑ h : Fin 24, (jterm realO b c h).v := by
      rw [← Equiv.sum_comp (lperm g)]
      exact sum_congr rfl fun h _ => by rw [lperm_apply, conf_chord, term_v]
    simp only [r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have z : (jterm realO b c ((0 : Fin 24) : ℕ)).v = 0 := by
    rw [term_v, sR, act_zero, xv_unit]; norm_num
  have e : (jenergy realO b c).v = 12 * ∑ k ∈ range 23, (jterm realO b c (Nat.add k 1)).v := by
    rw [← jsum_v]
    simp [jenergy, jmul, jnat, jcst, realO]
  rw [Fin.sum_univ_eq_sum_range (fun h => (jterm realO b c h).v), sum_range_succ',
    show (jterm realO b c 0).v = 0 from z, add_zero] at two
  rw [e]
  have : ∑ k ∈ range 23, (jterm realO b c (Nat.add k 1)).v = ∑ k ∈ range 23, (jterm realO b c (k + 1)).v := rfl
  rw [this]; linarith

end
end P24.Ref
