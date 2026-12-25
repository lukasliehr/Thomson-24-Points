import P24.Model
import P24.Stationary

/-! # The labelled configurations of the final comparison

`mu` is the multiplication of the 24 rotations of the cube on the labels, `mu g 0 = g`.  For a configuration `Z` the
point `Z (mu g a)` is the point with the relative label `a` seen from the point `g`.  `Good Z` collects the facts about
the products which the certificate uses.  It has to be derived for `Z i = Y (σ i)` from `Labelled A σ`. -/

namespace P24.Term
open Finset
open scoped RealInnerProductSpace

/-- the multiplication table, five bits for each entry, 24 entries for each row -/
def muTab : ℕ := 0x4434254b214c784653635cfa56d7188205a92831c8594e116b1eead2f610c014a16a398a48c2727b9acb5e950806252d09290e69ca3073d8dbdab431c856b1ee10c01a56d74a16a84653290e673d8d00443b5e954254b8c272214c7635cf08062ad2f652d0994e11398a47b9ac18820bdab45a9289ca3052d090806294e11214c7ad2f6635cf4a16a10c018465331c85a56d76b1ee4254b004438c272290e6b5e9573d8d5a928188209ca30398a4bdab47b9ac635cf214c7a56d700443846534254b7b9ac398a4b5e9510c018c2724a16a73d8d290e6bdab4080629ca3052d096b1ee31c85ad2f61882094e115a92884653a56d74254b635cf00443214c79ca30bdab452d0973d8d08062290e694e11ad2f65a9286b1ee1882031c858c272b5e954a16a7b9ac10c01398a4b5e958c27273d8d4254b290e600443ad2f694e11635cf52d09214c708062a56d7846536b1ee4a16a31c8510c01bdab49ca307b9ac5a928398a418820
def muN (g a : ℕ) : ℕ := (muTab >>> (120 * g + 5 * a)) &&& 31
def mu (g a : Label) : Label := Fin.ofNat 24 (muN g.val a.val)
/-- the inverse element -/
def iv (g : Label) : Label := ![0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11, 16, 19, 17, 18, 12, 14, 15, 13, 22, 21, 20, 23] g

/-- lower and upper bounds for the products of two points, in units of `1/10000`, by the relative label -/
def loT (a : Label) : ℤ := ![0, -2049, -10000, -10000, 6000, 6000, -10000, -10000, 5700, -3156, -3156, -10000, 5700, -10000,
  -3156, -10000, 5700, -3156, -10000, -10000, -2634, -2442, -2634, -10000] a
def hiT (a : Label) : ℤ := ![0, 8110, 2510, 2510, 8110, 8110, 2510, 2510, 8110, 5160, 5160, 2510, 8110, 4860,
  5160, 2510, 8110, 5160, 2510, 4860, 5160, 5160, 5160, 2510] a

/-- the products of the two diagonals of a quadrilateral, the smaller one first -/
def Scen (x y : ℝ) : Prop :=
  (x ≤ 0.509 ∧ 0.54 ≤ y) ∨ (x ≤ 0.516 ∧ 0.54 ≤ y ∧ y ≤ 0.542) ∨ (x ≤ 0.521 ∧ 0.4112 ≤ y ∧ y ≤ 0.54)

/-- The facts used by the final certificate. -/
structure Good (Z : Config) : Prop where
  adm : admissible Z
  stat : stationary Z
  low : ∀ g a, a ≠ 0 → (loT a : ℝ) / 10000 ≤ ⟪Z g, Z (mu g a)⟫
  high : ∀ g a, a ≠ 0 → ⟪Z g, Z (mu g a)⟫ ≤ (hiT a : ℝ) / 10000
  diag : ∀ g, Scen ⟪Z g, Z (mu g 1)⟫ ⟪Z (mu g 4), Z (mu g 5)⟫ ∨ Scen ⟪Z (mu g 4), Z (mu g 5)⟫ ⟪Z g, Z (mu g 1)⟫
  /-- twelve pairs of the orbit of `{0,13}` have no common neighbour, the others have one -/
  far : ∃ s : Finset Label, s.card = 12 ∧ (∀ g ∈ s, ⟪Z g, Z (mu g 13)⟫ ≤ 0.251) ∧ ∀ g ∉ s, -0.546 ≤ ⟪Z g, Z (mu g 13)⟫
  /-- twelve pairs of the orbits of `{0,9}` and `{0,14}` have one common neighbour -/
  mid9 : ∃ s : Finset Label, s.card = 12 ∧ ∀ g ∈ s, ⟪Z g, Z (mu g 9)⟫ ≤ 0.486
  mid14 : ∃ s : Finset Label, s.card = 12 ∧ ∀ g ∈ s, ⟪Z g, Z (mu g 14)⟫ ≤ 0.486

theorem mu_zero : ∀ g, mu g 0 = g := by decide +kernel
theorem zero_mu : ∀ g, mu 0 g = g := by decide +kernel
theorem mu_iv : ∀ g, mu g (iv g) = 0 := by decide +kernel
theorem mu_assoc : ∀ a b c, mu (mu a b) c = mu a (mu b c) := by decide +kernel
theorem mu_left_inj : ∀ g a b, mu g a = mu g b → a = b := by decide +kernel
theorem mu_right_inj : ∀ g h a, mu g a = mu h a → g = h := by decide +kernel

end P24.Term
