import P24.AngPairDef
import P24.AngPairMin

/-! # Pairs that are not edges: statements about the slots and about sums of fields

Slot `s = 12 r + k` holds the lanes `(r, 2 k)` and `(r, 2 k + 1)` of a 24 x 24 matrix with lanes of 36 bits; one of them is used, the diagonal is not. -/
namespace P24.Ang
open P24 CaseGeometry Finset
noncomputable section

/-- row and column of the used lane of a slot -/
def slr (s : Fin 288) : Label := ⟨s / 12, by omega⟩
def slc (s : Fin 288) : Label := ⟨2 * (s % 12) + (if (s / 12) % 2 = 1 ↔ 2 * ((s : ℕ) % 12) < s / 12 then 0 else 1), by split_ifs <;> omega⟩
/-- the lane number of a slot -/
def sln (s : Fin 288) : ℕ := 24 * (slr s : ℕ) + slc s

/-- the selection `sel` -/
def SelLanes : Prop := ∀ X : ℕ, T24.Ang.sel X = ps fun s => if slr s ≠ slc s then lan X (sln s) else 0
/-- the slots that are used -/
def UsedSlots : Prop := T24.Ang.SA + T24.Ang.SB = ps fun s => if slr s ≠ slc s then 1 else 0
/-- every pair has one slot -/
def SlotPairs : Prop := ∀ F : Label → Label → ℝ, (∀ i j, F i j = F j i) → (∑ s : Fin 288, if slr s ≠ slc s then F (slr s) (slc s) else 0) = pairs F
/-- the test of the size of the entries -/
def SmallSpec : Prop := ∀ X c : ℕ, c ≤ 64 → T24.Ang.small (T24.Ang.sel X) c = true → ∀ s, slr s ≠ slc s → 2^34 ≤ lan X (sln s) + c * 2^28 ∧ lan X (sln s) ≤ 2^34 + c * 2^28

/-- the sums of the fields of the parameters -/
def TotalSum : Prop := ∀ P : ℕ, T24.Ang.total (P &&& T24.Ang.ones 408) 17 24 = ∑ v ∈ range 24, (P >>> (17 * v)) % 2^17 ∧
  T24.Ang.total ((P >>> 1596) &&& T24.Ang.ones 1760) 40 44 = ∑ f ∈ range 44, wf P f
/-- the sum of the diagonal entries of six matrices -/
def TraceSum : Prop := ∀ X : ℕ → ℕ, ((X 0 &&& T24.Ang.DG) + (X 1 &&& T24.Ang.DG) + (X 2 &&& T24.Ang.DG) + (X 3 &&& T24.Ang.DG) + (X 4 &&& T24.Ang.DG) + (X 5 &&& T24.Ang.DG)) %
  T24.Ang.ones 900 = ∑ l ∈ range 6, ∑ i : Label, lan (X l) (24 * i + i)
end
end P24.Ang
