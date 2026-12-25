import P24.AngFaces
import P24.AngOneC
import P24.AngTree

/-! # The parts of the soundness of one certificate

`GramSound`: the harmonic sums.  `PairSound`: the pairs that are not edges and the final inequality.  The 44 faces are in `P24/AngLeaf.lean`. -/

namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Root)
noncomputable section

/-- the packed matrix of degree `l + 1` -/
def gm (B : ℕ) (l : ℕ) : ℕ := if l = 0 then T24.Ang.g1 B else if l = 1 then T24.Ang.g2 B else if l = 2 then T24.Ang.g3 B else
  if l = 3 then T24.Ang.g4 B else if l = 4 then T24.Ang.g5 B else T24.Ang.g6 B
/-- the contribution of the pair `i, j` -/
def gp (B : ℕ) (Z : Config) (i j : Label) : ℝ := 2 * gf (xg (gm B) i j) (prod Z i j)
/-- the sum of the traces -/
def trc (B : ℕ) : ℝ := ∑ l ∈ range 6, ∑ i : Label, ((xg (gm B) i i l : ℝ) / 2^34 - 1)

/-- The entries off the diagonal are moved to the pairs, the diagonal stays. -/
def GramSound : Prop := ∀ B, fitB B = true → ∀ Z : Config, (∀ i, ‖Z i‖ = 1) → pairs (gp B Z) - trc B ≤ energy Z

/-- What the final inequality of a certificate says about the pairs that are not edges; the matrix entries off the diagonal are small. -/
def PairSound : Prop := ∀ (R : Root) (E LO HI P B : ℕ) (rs : List ℕ), T24.Ang.leafOK R LO HI P B rs = true → fitB B = true →
  T24.Ang.edgesOK E = true → T24.Ang.facesOK R.F E R.A = true → edgOK R.A E = true → codesOK R = true → ∀ Y, Low Y → ∀ A : Faceted Y,
  ∀ σ : Equiv.Perm Label, Num A R.A σ → Rge E (fun i => Y (σ i)) LO HI →
  (∀ p ∈ R.hi10, 0.10 ≤ pr (fun i => Y (σ i)) p) → (∀ p ∈ R.lo10, pr (fun i => Y (σ i)) p ≤ 0.10) →
  (∀ i j : Label, i < j → Gam (xg (gm B) i j)) ∧
  U + 352 + 2 * Real.pi / 2^16 * ∑ v ∈ range 24, (((P >>> (17 * v)) % 2^17 : ℕ) : ℝ) + (R.fix : ℝ) / 2^58 + trc B ≤
    pairs (fun i j => if tabOf R.A i j = true then 0 else gp B (fun i => Y (σ i)) i j) + (∑ f ∈ range 44, (wf P f : ℝ)) / 2^36
end
end P24.Ang
