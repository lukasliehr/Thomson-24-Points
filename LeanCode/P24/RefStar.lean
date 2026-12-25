import P24.RefTabSound
import P24.RefScalar

/-! The coefficients of the star tensors contracted with the coordinates of two points give the terms of the pair
polynomial. -/

namespace P24.Ref
open Finset
noncomputable section

theorem KR_eq : KR.th = 3 / 2 ∧ KR.hf = 1 / 2 ∧ KR.c3 = 75 / 32 ∧ KR.c5 = 125 / 64 ∧ KR.gh = 7 / 64 ∧ KR.k1 = 3 / 8 ∧
    KR.k2 = 197 / 64 ∧ KR.k3 = 5 / 4 ∧ KR.t3 = 1 / 3 ∧ KR.t6 = 1 / 6 ∧ KR.qt = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [KR, cst, quo, realO]

theorem dl_eq (a b : Fin 3) : dl realO a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp [dl, realO]
  · have : Nat.beq a b = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun e => h (Fin.ext e)
    simp [dl, realO, this, h]

section
variable (P : PD ℝ) (h : ℕ) (p q : Fin 3 → ℝ)
def lin (f : ℕ → ℝ) (p : Fin 3 → ℝ) : ℝ := ∑ a : Fin 3, f a * p a
def bl : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, mm realO P h a b * (p a * q b)

local macro "contract" : tactic => `(tactic| (
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := KR_eq
  simp only [t2h, t20, t3h, t30, t4h, t40, t4s, uu, ww, g3, dd, aad, dl_eq, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]
  simp only [realO, lin, bl, dot, Fin.sum_univ_three, Fin.isValue, if_true, Fin.reduceEq, if_false, Nat.cast_ofNat, mul_one,
    mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  ring))

theorem c2h : ∑ a : Fin 3, ∑ b : Fin 3, t2h realO KR P h a b * (p a * q b) =
    P.om * (3 / 2 * (lin P.al p * lin P.be q) + 1 / 2 * bl P h p q) := by contract
theorem c20 : ∑ a : Fin 3, ∑ b : Fin 3, t20 realO KR P a b * (p a * p b) =
    P.om * (3 / 2 * lin P.al p ^ 2 - P.e * dot p p) := by contract
theorem c3h : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, t3h realO KR P h a b c * (p a * p b * q c) =
    P.om * (75 / 32 * (lin P.al p * bl P h p q) + (7 / 64 - 75 / 32 * P.e) * (dot p p * lin P.be q) +
      375 / 64 * (lin P.al p ^ 2 * lin P.be q)) := by contract
theorem c30 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, t30 realO KR P a b c * (p a * p b * p c) =
    P.om * ((7 / 64 - 75 / 32 * P.e) * (dot p p * lin P.al p) + 125 / 64 * lin P.al p ^ 3) := by contract
theorem c4s : ∑ a : Fin 3, ∑ d : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, t4s realO KR P h a d b c * (p a * p d * (q b * q c)) =
    P.om * (3 / 8 * (1 / 2 * bl P h p q ^ 2 + P.e ^ 2 * (dot p p * dot q q)) +
      197 / 64 * (lin P.al p * lin P.be q * bl P h p q - P.e * (dot p p * lin P.be q ^ 2)) +
      15 / 4 * (lin P.al p ^ 2 * lin P.be q ^ 2) - 7 / 64 * P.e * (dot p p * dot q q)) := by contract
theorem c40 : ∑ a : Fin 3, ∑ d : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, t40 realO KR P a d b c * (p a * p d * (p b * p c)) =
    P.om * (P.e * (3 / 8 * P.e - 7 / 64) * dot p p ^ 2 - 197 / 64 * P.e * (lin P.al p ^ 2 * dot p p) +
      5 / 4 * lin P.al p ^ 4) := by contract
theorem c4h : ∑ a : Fin 3, ∑ d : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, t4h realO KR P h a d b c * (p a * p d * (p b * q c)) =
    P.om * ((7 / 64 - 3 / 4 * P.e) * (dot p p * bl P h p q) - 197 / 32 * P.e * (dot p p * lin P.al p * lin P.be q) +
      197 / 64 * (lin P.al p ^ 2 * bl P h p q) + 5 * (lin P.al p ^ 3 * lin P.be q)) := by contract
end

end
end P24.Ref
