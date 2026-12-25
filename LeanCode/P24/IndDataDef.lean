import P24.IndStat

/-! # The stored blocks of the individual certificates, with the number of their matrices -/
set_option linter.style.longLine false
namespace P24.Ind
open T24

/-- the chunks `a ≤ c < b` pass with format 1, and no matrix is missing -/
def Blk (a b : ℕ) : Prop := ∀ c, a ≤ c → c < b → ∃ Ds, Ind.pass1 (chunkAt c) Ds (skipAt c) = true ∧ (chunkAt c).length ≤ Ds.length
/-- the batches `a ≤ c < b` pass with format 2, and no matrix is missing -/
def Fin2 (a b : ℕ) : Prop := ∀ c, a ≤ c → c < b → ∃ Ds, Ind.pass2 ((fineAt c).map keyAt) Ds (restAt c) = true ∧ (fineAt c).length ≤ Ds.length
theorem blk (c : ℕ) (Ds : List ℕ) (h : Ind.pass1 (chunkAt c) Ds (skipAt c) = true) (l : Nat.ble (chunkAt c).length Ds.length = true) : Blk c (c+1) := fun i h1 h2 => by
  have : i = c := by omega
  exact this ▸ ⟨Ds, h, Nat.le_of_ble_eq_true l⟩
theorem fin2 (c : ℕ) (Ds : List ℕ) (h : Ind.pass2 ((fineAt c).map keyAt) Ds (restAt c) = true) (l : Nat.ble (fineAt c).length Ds.length = true) : Fin2 c (c+1) := fun i h1 h2 => by
  have : i = c := by omega
  exact this ▸ ⟨Ds, h, Nat.le_of_ble_eq_true l⟩
theorem Blk.trans {a b c : ℕ} (h : Blk a b) (k : Blk b c) : Blk a c := fun i h1 h2 => if e : i < b then h i h1 e else k i (by omega) h2
theorem Fin2.trans {a b c : ℕ} (h : Fin2 a b) (k : Fin2 b c) : Fin2 a c := fun i h1 h2 => if e : i < b then h i h1 e else k i (by omega) h2
end P24.Ind
