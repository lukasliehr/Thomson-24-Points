import P24.AngLane
import P24.AngFitDef

/-! # The sums of the rows of a certificate.  The definitions `g1` ... `g6` with variables instead of the packed numbers: the kernel must not evaluate them -/
set_option linter.style.longLine false
namespace P24.Ang
section
local infixl:65 " +' " => Nat.add
local infixl:75 " <<' " => Nat.shiftLeft
def h1 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 0 +' a 18 +' a 864 +' a 882 +' a 1728 +' a 1746 +' a 2592 +' a 2610 +' a 3456 +' a 3474 +' a 4320 +' a 4338 +' a 5184 +' a 5202 +' a 6048 +' a 6066 +' ((b 18144 +' b 18156 +' b 18168 +' b 19008 +' b 19020) <<' 4)
def h2 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 6912 +' a 6930 +' a 7776 +' a 7794 +' a 8640 +' a 8658 +' ((b 19032 +' b 19872 +' b 19884 +' b 19896 +' b 20736 +' b 20748 +' b 20760 +' b 21600 +' b 21612 +' b 21624) <<' 4)
def h3 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 9504 +' a 9522 +' a 10368 +' a 10386 +' a 11232 +' a 11250 +' ((b 22464 +' b 22476 +' b 22488 +' b 23328 +' b 23340 +' b 23352) <<' 4)
def h4 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 12096 +' a 12114 +' a 12960 +' a 12978 +' a 13824 +' a 13842 +' a 14688 +' ((b 24192 +' b 24204 +' b 24216 +' b 25056 +' b 25068) <<' 4)
def h5 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 14706 +' a 15552 +' a 15570 +' a 16416 +' a 16434 +' a 17280 +' ((b 25080 +' b 25920 +' b 25932 +' b 25944) <<' 4)
def h6 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 17298 +' ((b 26784 +' b 26796 +' b 26808 +' b 27648 +' b 27660 +' b 27672) <<' 4)
end
theorem g1_eq (B : ℕ) : T24.Ang.g1 B = h1 T24.Ang.GAM (T24.Ang.a18 B) (T24.Ang.a12 B) := rfl
theorem h1_eq (G : ℕ) (a b : ℕ → ℕ) : h1 G a b = G + (r1.map a).sum + (s1.map b).sum * 2^4 := by
  simp only [h1, r1, s1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g2_eq (B : ℕ) : T24.Ang.g2 B = h2 T24.Ang.GAM (T24.Ang.a18 B) (T24.Ang.a12 B) := rfl
theorem h2_eq (G : ℕ) (a b : ℕ → ℕ) : h2 G a b = G + (r2.map a).sum + (s2.map b).sum * 2^4 := by
  simp only [h2, r2, s2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g3_eq (B : ℕ) : T24.Ang.g3 B = h3 T24.Ang.GAM (T24.Ang.a18 B) (T24.Ang.a12 B) := rfl
theorem h3_eq (G : ℕ) (a b : ℕ → ℕ) : h3 G a b = G + (r3.map a).sum + (s3.map b).sum * 2^4 := by
  simp only [h3, r3, s3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g4_eq (B : ℕ) : T24.Ang.g4 B = h4 T24.Ang.GAM (T24.Ang.a18 B) (T24.Ang.a12 B) := rfl
theorem h4_eq (G : ℕ) (a b : ℕ → ℕ) : h4 G a b = G + (r4.map a).sum + (s4.map b).sum * 2^4 := by
  simp only [h4, r4, s4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g5_eq (B : ℕ) : T24.Ang.g5 B = h5 T24.Ang.GAM (T24.Ang.a18 B) (T24.Ang.a12 B) := rfl
theorem h5_eq (G : ℕ) (a b : ℕ → ℕ) : h5 G a b = G + (r5.map a).sum + (s5.map b).sum * 2^4 := by
  simp only [h5, r5, s5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g6_eq (B : ℕ) : T24.Ang.g6 B = h6 T24.Ang.GAM (T24.Ang.a18 B) (T24.Ang.a12 B) := rfl
theorem h6_eq (G : ℕ) (a b : ℕ → ℕ) : h6 G a b = G + (r6.map a).sum + (s6.map b).sum * 2^4 := by
  simp only [h6, r6, s6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
end P24.Ang
