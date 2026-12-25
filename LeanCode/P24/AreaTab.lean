import P24.GoodRel

/-! Tables for the faces at a point, in relative labels. -/
namespace P24.Area
open Finset P24.Term P24.Good

/-- the ordered pairs of relative labels that form a face with the point; `x`: its diagonal is present -/
def L1 : Finset (Label × Label) := {(4, 12), (12, 4), (12, 16), (16, 12), (16, 8), (8, 16), (8, 5), (5, 8), (1, 4), (4, 1), (1, 5), (5, 1)}
def L0 : Finset (Label × Label) := {(4, 12), (12, 4), (12, 16), (16, 12), (16, 8), (8, 16), (8, 5), (5, 8), (4, 5), (5, 4)}

private theorem c1 : ∀ p : Label × Label, ∀ y, (p.1 = 4 ∨ p.1 = 5 → y = false) → (p.1 = 1 → y = true) →
    ((E true p.1 && E y (mu (iv p.1) p.2) && E true p.2) = true ↔ p ∈ L1) := by decide +kernel
private theorem c0 : ∀ p : Label × Label, ∀ y, (p.1 = 4 ∨ p.1 = 5 → y = true) →
    ((E false p.1 && E y (mu (iv p.1) p.2) && E false p.2) = true ↔ p ∈ L0) := by decide +kernel
theorem tab1 (p : Label × Label) (y : Bool) (h : p.1 = 4 ∨ p.1 = 5 → y = false) (h' : p.1 = 1 → y = true) :
    (E true p.1 && E y (mu (iv p.1) p.2) && E true p.2) = true ↔ p ∈ L1 := c1 p y h h'
theorem tab0 (p : Label × Label) (y : Bool) (h : p.1 = 4 ∨ p.1 = 5 → y = true) :
    (E false p.1 && E y (mu (iv p.1) p.2) && E false p.2) = true ↔ p ∈ L0 := c0 p y h

theorem m44 : ∀ g, mu (mu g 4) 4 = mu g 1 := by decide +kernel
theorem m45 : ∀ g, mu (mu g 4) 5 = g := by decide +kernel
theorem m54 : ∀ g, mu (mu g 5) 4 = g := by decide +kernel
theorem m55 : ∀ g, mu (mu g 5) 5 = mu g 1 := by decide +kernel
theorem m14 : ∀ g, mu (mu g 1) 4 = mu g 5 := by decide +kernel
theorem m15 : ∀ g, mu (mu g 1) 5 = mu g 4 := by decide +kernel
theorem m48 : ∀ g, mu (mu g 4) 8 = mu g 12 := by decide +kernel
theorem m1216 : ∀ g, mu (mu g 12) 16 = g := by decide +kernel
theorem m128 : ∀ g, mu (mu g 12) 8 = mu g 4 := by decide +kernel
theorem m1212 : ∀ g, mu (mu g 12) 12 = mu g 16 := by decide +kernel
theorem m1612 : ∀ g, mu (mu g 16) 12 = g := by decide +kernel
theorem m1616 : ∀ g, mu (mu g 16) 16 = mu g 12 := by decide +kernel
/-- the only common neighbours at a present diagonal -/
theorem two_only : ∀ c, E true c = true → E true (mu (iv 1) c) = true → c = 4 ∨ c = 5 := by decide +kernel
end P24.Area
