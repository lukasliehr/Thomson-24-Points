import P24.AngParts
import P24.AngTwo

/-! # Pairs that are not edges: the lanes of the packed 24 x 24 matrices, and the statement about the marked pairs -/
namespace P24.Ang
open P24 CaseGeometry
noncomputable section

/-- lane `n` of width 36 -/
def lan (X n : ℕ) : ℕ := (X >>> (36 * n)) % 2^36
/-- off the diagonal the lanes are 0 or 1, and a marked pair has the property `T` -/
def Marks (X : ℕ) (T : Label → Label → Prop) : Prop :=
  ∀ i j : Label, i ≠ j → lan X (24 * i + j) ≤ 1 ∧ (lan X (24 * i + j) ≠ 0 → T i j)

/-- the pairs of a list of codes `32 x + y` -/
def ListMarks : Prop := ∀ (l : List ℕ) (T : Label → Label → Prop), (∀ i j, T i j → T j i) → (∀ p ∈ l, p / 32 < 24 ∧ p % 32 < 24 ∧ T (vx (p / 32)) (vx (p % 32))) →
  Marks (T24.Ang.pairsL l) T
/-- the pairs opposite across an edge below .54 whose faces have four other sides of at least .54 -/
def RaisedMarks : Prop := ∀ (F M E LO HI : ℕ) (rs : List ℕ), T24.Ang.edgesOK E = true → T24.Ang.facesOK F E M = true → edgOK M E = true →
  ∀ Y, Low Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Num A M σ → Rge E (fun i => Y (σ i)) LO HI →
  Marks (T24.Ang.raised F LO HI rs) fun i j => -0.243 < prod (fun i => Y (σ i)) i j
/-- the packed adjacency matrix and the packed numbers of common neighbours -/
def AdjLanes : Prop := ∀ M : ℕ, (∀ i j : Label, tabOf M i j = tabOf M j i) → (∀ i : Label, tabOf M i i = false) → ∀ i j : Label,
  lan (T24.Ang.adjL M) (24 * i + j) = (if tabOf M i j = true then 1 else 0) ∧ lan (T24.Ang.cntL M) (24 * i + j) = (com (tabOf M) i j).card
end
end P24.Ang
