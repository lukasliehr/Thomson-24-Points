import P24.IndRow
import P24.IndMins
import P24.IndGram
import T24.All

/-! # Two parts of S35 that do not depend on the packed arithmetic -/
set_option linter.style.longLine false
namespace P24.Ind
open Finset T24.Rows Hull24 CaseGeometry

/-- 1 for an edge -/
def xE (M : AdjTable) (i j : Label) : ℕ := if M i j = true then 1 else 0
/-- the last two binary digits of the number of common neighbours -/
def d0 (M : AdjTable) (i j : Label) : ℕ := (com M i j).card % 2
def d1 (M : AdjTable) (i j : Label) : ℕ := (com M i j).card / 2 % 2

/-- **A35 for one certificate in integers** (units `2^-46`; the matrices `GS (V l)` in units `2^-22`).
`w i j` is at most every coefficient of every piece of the groups in use, and the sum exceeds the traces: no low configuration has this triangulation. -/
def RealCert : Prop := ∀ (ps : List Piece), Tab ps → ∀ (V : ℕ → List (Label → ℤ)) (M : AdjTable) (w : Label → Label → ℤ),
  (∀ i j, i < j → ∀ p ∈ ps, inh (1 - (d0 M i j ||| d1 M i j)) (d0 M i j) (d1 M i j) (xE M i j) p.g = 0 → ∀ h < 7,
    w i j ≤ ((nth 0 p.c h : ℕ) : ℤ) + xE M i j * fr h p.a p.b + ∑ l ∈ range 6, GS (V l) i j * qr (l+1) h p.a p.b) →
  15716653116794966 + 16777222 * ∑ l ∈ range 6, ∑ i : Label, GS (V l) i i ≤ ∑ i : Label, ∑ j : Label, (if i < j then w i j else 0) →
  ∀ Y, Low Y → ∀ A : Faceted Y, ¬Same A.tab M

/-- **The stored blocks**: every listed graph outside `angular` has a place in a block that passes; the blocks have at most 32 graphs. -/
def DataCert : Prop := ∀ i < 33530, i ∉ T24.angular → ∃ (As Ds skip : List ℕ) (k : ℕ),
  (T24.Ind.pass1 As Ds skip = true ∨ T24.Ind.pass2 As Ds skip = true) ∧ k < 32 ∧ k < Ds.length ∧ k ∉ skip ∧ skip.Nodup ∧ As.length ≤ 32 ∧ (∀ A ∈ As, A < 2^768) ∧ As.getD k 0 = T24.keyAt i
end P24.Ind
