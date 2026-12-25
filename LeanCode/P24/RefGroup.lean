import P24.RefKernel
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! The rotation group of the cube on the labels `0, …, 23` of `conf`. -/

namespace P24.Ref
open Finset

theorem mulN_lt : ∀ g h : Fin 24, mulN g h < 24 := by decide +kernel
theorem invN_lt : ∀ g : Fin 24, invN g < 24 := by decide +kernel
theorem ix_lt : ∀ (g : Fin 24) (a : Fin 3), ix g a < 3 := by decide +kernel

def mul (g h : Fin 24) : Fin 24 := ⟨mulN g h, mulN_lt g h⟩
def inv (g : Fin 24) : Fin 24 := ⟨invN g, invN_lt g⟩

/-- The rotation matrix with label `g`. -/
def mat (g : Fin 24) (a b : Fin 3) : ℤ := if ix g a = b then (if neg g a then -1 else 1) else 0

theorem mul_assoc' : ∀ g h k, mul (mul g h) k = mul g (mul h k) := by decide +kernel
theorem one_mul' : ∀ g, mul 0 g = g := by decide +kernel
theorem mul_one' : ∀ g, mul g 0 = g := by decide +kernel
theorem inv_mul' : ∀ g, mul (inv g) g = 0 := by decide +kernel
theorem mul_inv' : ∀ g, mul g (inv g) = 0 := by decide +kernel
theorem inv_inv' : ∀ g, inv (inv g) = g := by decide +kernel
theorem inv_zero' : inv 0 = 0 := by decide +kernel
theorem inv_ne : ∀ g, g ≠ 0 → inv g ≠ 0 := by decide +kernel

theorem mat_mul : ∀ g h a b, ∑ k, mat g a k * mat h k b = mat (mul g h) a b := by decide +kernel
theorem mat_inv : ∀ g a b, mat (inv g) a b = mat g b a := by decide +kernel
theorem mat_orth : ∀ g a b, ∑ k, mat g k a * mat g k b = if a = b then 1 else 0 := by decide +kernel

/-- Multiplication from the left and from the right as permutations. -/
def lperm (g : Fin 24) : Equiv.Perm (Fin 24) :=
  ⟨fun h => mul g h, fun h => mul (inv g) h, fun h => by beta_reduce; rw [← mul_assoc', inv_mul', one_mul'],
    fun h => by beta_reduce; rw [← mul_assoc', mul_inv', one_mul']⟩
def rperm (h : Fin 24) : Equiv.Perm (Fin 24) :=
  ⟨fun g => mul g h, fun g => mul g (inv h), fun g => by beta_reduce; rw [mul_assoc', mul_inv', mul_one'],
    fun g => by beta_reduce; rw [mul_assoc', inv_mul', mul_one']⟩
def iperm : Equiv.Perm (Fin 24) := ⟨inv, inv, inv_inv', inv_inv'⟩

theorem lperm_apply (g h : Fin 24) : lperm g h = mul g h := rfl
theorem rperm_apply (g h : Fin 24) : rperm h g = mul g h := rfl

end P24.Ref
