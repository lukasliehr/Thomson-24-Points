import P24.RefPositive
import P24.RefStat
import P24.RefForce

/-! The rotation part of the star polynomials has sum zero for aligned displacements, and the sum over the pairs is a
sum over the rotations. -/

namespace P24.Ref
open Finset
noncomputable section

variable {b c : ℝ}

/-- The cross product. -/
def crs (A B : Fin 3 → ℝ) : Fin 3 → ℝ := ![A 1 * B 2 - A 2 * B 1, A 2 * B 0 - A 0 * B 2, A 0 * B 1 - A 1 * B 0]

theorem mat_minor : ∀ (g : Fin 24) (a d : Fin 3),
    (mat g 1 a * mat g 2 d - mat g 2 a * mat g 1 d = ∑ k, mat g 0 k * ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] k a d) ∧
    (mat g 2 a * mat g 0 d - mat g 0 a * mat g 2 d = ∑ k, mat g 1 k * ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] k a d) ∧
    (mat g 0 a * mat g 1 d - mat g 1 a * mat g 0 d = ∑ k, mat g 2 k * ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] k a d) := by
  decide +kernel

/-- Rotations respect the cross product. -/
theorem act_crs (g : Fin 24) (A B : Fin 3 → ℝ) : crs (act g A) (act g B) = act g (crs A B) := by
  have m (a d : Fin 3) := mat_minor g a d
  have key (i j l : Fin 3) (h : ∀ a d, mat g i a * mat g j d - mat g j a * mat g i d =
      ∑ k, mat g l k * ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] k a d) :
      act g A i * act g B j - act g A j * act g B i = act g (crs A B) l := by
    have h' (a d : Fin 3) : (mat g i a * mat g j d - mat g j a * mat g i d : ℝ) =
        ((∑ k, mat g l k * ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] k a d : ℤ) : ℝ) := by
      rw [← h a d]; push_cast; ring
    have h00 := h' 0 0; have h01 := h' 0 1; have h02 := h' 0 2; have h10 := h' 1 0; have h11 := h' 1 1
    have h12 := h' 1 2; have h20 := h' 2 0; have h21 := h' 2 1; have h22 := h' 2 2
    simp [Fin.sum_univ_three] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    simp only [act, crs, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (A 0 * B 0) * h00 + (A 0 * B 1) * h01 + (A 0 * B 2) * h02 + (A 1 * B 0) * h10 +
      (A 1 * B 1) * h11 + (A 1 * B 2) * h12 + (A 2 * B 0) * h20 + (A 2 * B 1) * h21 + (A 2 * B 2) * h22
  funext l
  fin_cases l
  · exact key 1 2 0 fun a d => (m a d).1
  · exact key 2 0 1 fun a d => (m a d).2.1
  · exact key 0 1 2 fun a d => (m a d).2.2

theorem cr_row (q : Fin 3 → ℝ) (i : ℕ) (hi : i < 3) : crs (xv b c) q ⟨i, hi⟩ =
    crO realO (XR b c) i 0 * q 0 + crO realO (XR b c) i 1 * q 1 + crO realO (XR b c) i 2 * q 2 := by
  have e0 : XR b c 0 = xv b c 0 := XR_eq 0
  have e1 : XR b c 1 = xv b c 1 := XR_eq 1
  have e2 : XR b c 2 = xv b c 2 := XR_eq 2
  have b10 : Nat.beq 1 0 = false := rfl
  have b20 : Nat.beq 2 0 = false := rfl
  have b21 : Nat.beq 2 1 = false := rfl
  interval_cases i <;> simp [crO, sel, realO, crs, e0, e1, e2, b10, b20, b21] <;> ring

theorem gau_eq (k : Fin 24) (p q : Fin 3 → ℝ) :
    gau b c k p q = dot (crs (xv b c) p) (act k (crs (xv b c) q)) := by
  have r (i : Fin 3) := cr_row (b := b) (c := c) p i i.2
  have t (i : Fin 3) := cr_row (b := b) (c := c) q (ix k i) (ix_lt k i)
  simp only [dot, act_ix, t]
  rw [Fin.sum_univ_three, show crs (xv b c) p 0 = _ from r 0, show crs (xv b c) p 1 = _ from r 1,
    show crs (xv b c) p 2 = _ from r 2]
  simp only [gau, con2, gkO, sg_eq, Fin.sum_univ_three]
  simp only [realO, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- The rotation part vanishes in the sum over the points. -/
theorem rot_zero (d : Config) (g : Gauge (conf b c) d) :
    ∑ σ, ∑ k : Fin 24, gau b c k (act (inv σ) (d σ)) (act (inv (mul σ k)) (d (mul σ k))) = 0 := by
  let e : Fin 24 → Fin 3 → ℝ := fun σ => crs (conf b c σ).ofLp (d σ).ofLp
  have he (σ : Fin 24) : act σ (crs (xv b c) (act (inv σ) (d σ))) = e σ := by
    rw [← act_crs, act_act, mul_inv', act_zero, ← conf_ofLp]
  have z (l : Fin 3) : ∑ σ, e σ l = 0 := by
    fin_cases l
    · show ∑ σ, (conf b c σ 1 * d σ 2 - conf b c σ 2 * d σ 1) = 0
      rw [sum_sub_distrib, sub_eq_zero]
      simpa only [mul_comm] using g 2 1
    · show ∑ σ, (conf b c σ 2 * d σ 0 - conf b c σ 0 * d σ 2) = 0
      rw [sum_sub_distrib, sub_eq_zero]
      simpa only [mul_comm] using g 0 2
    · show ∑ σ, (conf b c σ 0 * d σ 1 - conf b c σ 1 * d σ 0) = 0
      rw [sum_sub_distrib, sub_eq_zero]
      simpa only [mul_comm] using g 1 0
  refine sum_eq_zero fun σ _ => ?_
  have f (k : Fin 24) : gau b c k (act (inv σ) (d σ)) (act (inv (mul σ k)) (d (mul σ k))) = dot (e σ) (e (mul σ k)) := by
    rw [gau_eq, ← dot_act σ, act_act, he, he]
  simp only [f]
  rw [sum_left σ (fun k => dot (e σ) (e k))]
  simp only [dot]
  rw [sum_comm]
  exact sum_eq_zero fun l _ => by rw [← mul_sum, z, mul_zero]

/-! ## Pairs and rotations -/

theorem pairSum_sym (T : Fin 24 → Fin 24 → ℝ) :
    pairSum (fun i j => T i j + T j i) = ∑ i, ∑ j, if i ≠ j then T i j else 0 := by
  have a : pairSum (fun i j => T j i) = ∑ i, ∑ j, if j < i then T i j else 0 := by rw [pairSum, sum_comm]
  rw [pairSum_add, a, pairSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

theorem quot_inv : ∀ i j : Fin 24, inv (mul (inv i) j) = mul (inv j) i := by decide +kernel
theorem mul_quot (i j : Fin 24) : mul i (mul (inv i) j) = j := by rw [← mul_assoc', mul_inv', one_mul']
theorem quot_mul (i h : Fin 24) : mul (inv i) (mul i h) = h := by rw [← mul_assoc', inv_mul', one_mul']
theorem quot_ne {i j : Fin 24} (h : i ≠ j) : mul (inv i) j ≠ 0 := fun e => h (by rw [← mul_quot i j, e, mul_one'])

/-- The sum over the pairs as a sum over the points and the rotations. -/
theorem pair_rot (f : Fin 24 → Fin 24 → Fin 24 → ℝ) :
    pairSum (fun i j => f (mul (inv i) j) i j + f (inv (mul (inv i) j)) j i) =
      ∑ i, ∑ h : Fin 23, f h.succ i (mul i h.succ) := by
  simp only [quot_inv]
  rw [pairSum_sym fun i j => f (mul (inv i) j) i j]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_left i, Fin.sum_univ_succ, mul_one', if_neg (not_not.mpr rfl), zero_add]
  refine sum_congr rfl fun h _ => ?_
  rw [quot_mul, if_pos]
  intro e
  exact Fin.succ_ne_zero h (by rw [← quot_mul i h.succ, ← e, inv_mul'])

end
end P24.Ref
