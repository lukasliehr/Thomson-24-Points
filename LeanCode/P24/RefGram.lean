import P24.RefGramCheck
import P24.RefTabSound
import CAP.PSD.GramSound

/-! The Gram matrix: positivity, and its entries in the form that the comparison uses. -/

namespace P24.Ref
open Finset CAP CAP.PSD
noncomputable section

/-- The entries of the Gram matrix. -/
def Gz (i j : Fin 288) : ℝ := ((CAP.PSD.gram gramP gramRows i j : ℤ) : ℝ)

theorem Gz_symm (i j : Fin 288) : Gz i j = Gz j i := congrArg (Int.cast : ℤ → ℝ) (gram_symm gramP gramRows i j)

theorem Gz_form {ι : Type} [Fintype ι] (e : ι → Fin 288) (y : ι → ℝ) :
    0 ≤ ∑ p, ∑ q, Gz (e p) (e q) * (y p * y q) := by
  classical
  let x : Fin 288 → ℝ := fun i => ∑ p, if e p = i then y p else 0
  have h : 0 ≤ ∑ i : Fin 288, ∑ j : Fin 288, x i * Gz i j * x j :=
    quad_nonneg _ (check_sound gramP gramRows gramCols gram_ok) x
  have t (f : Fin 288 → ℝ) : ∑ i, x i * f i = ∑ p, y p * f (e p) := by
    simp only [x, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  have k : ∑ i : Fin 288, ∑ j : Fin 288, x i * Gz i j * x j = ∑ p, ∑ q, Gz (e p) (e q) * (y p * y q) := by
    have inner (i : Fin 288) : ∑ j, x i * Gz i j * x j = x i * ∑ q, y q * Gz i (e q) := by
      rw [← t (Gz i), mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [inner]
    rw [t fun i => ∑ q, y q * Gz i (e q)]
    simp only [mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rwa [k] at h

theorem triOff_two (n : ℕ) : ∀ i ≤ n, 2 * triOff n i = i * (2 * n + 1 - i) := by
  intro i
  induction i with
  | zero => intro _; simp [triOff_zero]
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    rw [triOff_succ, mul_add, h]
    obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
    rw [show 2 * (i + 1 + m) + 1 - i = i + 3 + 2 * m by omega, show i + 1 + m - i = 1 + m by omega,
      show 2 * (i + 1 + m) + 1 - (i + 1) = i + 2 + 2 * m by omega]
    ring

theorem mask57 : mask 57 = 144115188075855871 := by decide +kernel

theorem sl57_rowG (T : ℕ) {i s : ℕ} (hi : i < 288) (hs : s < 288 - i) :
    sl57 (rowG T i) s = triEnt 57 288 T i s := by
  have o : Nat.div (Nat.mul i (Nat.sub 577 i)) 2 = triOff 288 i := by
    have h := triOff_two 288 i hi.le
    show i * (577 - i) / 2 = _
    rw [show 577 - i = 2 * 288 + 1 - i by omega, ← h]; omega
  have r : rowG T i = T / 2 ^ (57 * triOff 288 i) % 2 ^ (57 * (288 - i)) := by
    rw [rowG, o, mask_eq, raw_land, raw_shiftRight, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have e : sl57 (rowG T i) s = slot 57 (rowG T i) s := by rw [sl57, ← mask57]; rfl
  rw [e, r, slot_mod _ _ _ _ hs, slot_div, triEnt]

theorem upG_eq {i j : Fin 288} (h : i ≤ j) : (upG gramRows i j : ℝ) = Gz i j + 2 ^ 22 := by
  have hi := i.isLt
  have hj := j.isLt
  rcases eq_or_lt_of_le h with rfl | h
  · have e : upG gramRows i i = 2 * triEnt 57 288 gramRows i 0 := by
      rw [upG, Nat.beq_refl, cond_true, sl57_rowG _ hi (by omega)]; rfl
    have g : CAP.PSD.gram gramP gramRows i i = 2 * ((triEnt 57 288 gramRows i 0 : ℤ) - 2 ^ 21) := by
      show (if (i : Fin gramP.n) = i then 2 * dataEntry gramP gramRows i i else _) = _
      rw [if_pos rfl, dataEntry, Nat.sub_self]; rfl
    rw [e, Gz, g]; push_cast; ring
  · have hl : (i : ℕ) < j := h
    have b : Nat.beq i j = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hl.ne
    have e : upG gramRows i j = triEnt 57 288 gramRows i (j - i) + 2097152 := by
      rw [upG, b, cond_false, sl57_rowG _ hi (by show (j:ℕ) - i < 288 - i; omega)]; rfl
    have g : CAP.PSD.gram gramP gramRows i j = (triEnt 57 288 gramRows i (j - i) : ℤ) - 2 ^ 21 := by
      have n : (i : Fin gramP.n) ≠ j := h.ne
      have l : (i : Fin gramP.n) < j := h
      show (if (i : Fin gramP.n) = j then _ else if (i : Fin gramP.n) < j then dataEntry gramP gramRows i j else _) = _
      rw [if_neg n, if_pos l]; rfl
    rw [e, Gz, g]; push_cast; ring

theorem entG_eq (i j : Fin 288) : (entG gramRows i j : ℝ) = Gz i j + 2 ^ 22 := by
  rw [entG]
  rcases le_total i j with h | h
  · rw [show Nat.ble i j = true from Nat.ble_eq.mpr h, cond_true, upG_eq h]
  · rcases eq_or_lt_of_le h with rfl | h'
    · rw [show Nat.ble j j = true from Nat.ble_eq.mpr le_rfl, cond_true, upG_eq le_rfl]
    · have b : Nat.ble i j = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; exact not_le.mpr h'
      rw [b, cond_false, upG_eq h, Gz_symm]

/-- The index of the variable `c_(g,b)`. -/
def iv (g : Fin 24) (b : Fin 3) : Fin 288 := ⟨3 * g + b, by omega⟩
/-- The index of the product `c_(0,a) c_(g,b)`. -/
def iq (a : Fin 3) (g : Fin 24) (b : Fin 3) : Fin 288 := ⟨72 + 72 * a + (3 * g + b), by omega⟩

theorem ent_vv (g h : Fin 24) (b c : Fin 3) : (entG gramRows (vr g b) (vr h c) : ℝ) = Gz (iv g b) (iv h c) + 2 ^ 22 :=
  entG_eq (iv g b) (iv h c)
theorem ent_vq (g h : Fin 24) (a b c : Fin 3) :
    (entG gramRows (vr g b) (qr a (vr h c)) : ℝ) = Gz (iv g b) (iq a h c) + 2 ^ 22 := entG_eq (iv g b) (iq a h c)
theorem ent_qq (g h : Fin 24) (a d b c : Fin 3) :
    (entG gramRows (qr a (vr g b)) (qr d (vr h c)) : ℝ) = Gz (iq a g b) (iq d h c) + 2 ^ 22 :=
  entG_eq (iq a g b) (iq d h c)

theorem nearN_sound {x y d : ℕ} (h : nearN x y d = true) : |(x : ℝ) - y| ≤ d := by
  simp only [nearN, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  have h1 : (x : ℝ) ≤ y + d := by exact_mod_cast h.1
  have h2 : (y : ℝ) ≤ x + d := by exact_mod_cast h.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    show (frcN (sumN n f) fun s => Nat.add s (f n)) = _
    rw [frcN_eq]; rfl

end
end P24.Ref
