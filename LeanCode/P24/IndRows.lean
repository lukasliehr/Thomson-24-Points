import P24.IndSlot

/-! # The sums of the rows of a certificate, with variables instead of the packed numbers: the kernel must not evaluate them -/
set_option linter.style.longLine false
namespace P24.Ind
section
local infixl:65 " +' " => Nat.add
local infixl:75 " <<' " => Nat.shiftLeft
def h11 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 0 +' ((b 1728 +' b 1737 +' b 1746 +' b 1755 +' b 2592 +' b 2601 +' b 2610 +' b 2619 +' b 3456 +' b 3465) <<' 4)
def h12 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 12 +' ((b 3474 +' b 3483 +' b 4320 +' b 4329 +' b 4338) <<' 4)
def h13 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 24 +' ((b 4347 +' b 5184 +' b 5193) <<' 4)
def h14 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 864 +' ((b 5202 +' b 5211 +' b 6048) <<' 4)
def h15 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 876 +' ((b 6057 +' b 6066) <<' 4)
def h16 (G : Nat) (a b : Nat → Nat) : Nat := G +' a 888 +' ((b 6075) <<' 4)
def h21 (G : Nat) (a : Nat → Nat) : Nat := G +' a 0 +' a 12 +' a 24 +' a 864 +' a 876 +' a 888 +' a 1728 +' a 1740 +' a 1752 +' a 2592 +' a 2604 +' a 2616 +' a 3456
def h22 (G : Nat) (a : Nat → Nat) : Nat := G +' a 3468 +' a 3480 +' a 4320 +' a 4332 +' a 4344 +' a 5184 +' a 5196
def h23 (G : Nat) (a : Nat → Nat) : Nat := G +' a 5208 +' a 6048 +' a 6060 +' a 6072 +' a 6912 +' a 6924
def h24 (G : Nat) (a : Nat → Nat) : Nat := G +' a 6936 +' a 7776 +' a 7788 +' a 7800 +' a 8640
def h25 (G : Nat) (a : Nat → Nat) : Nat := G +' a 8652 +' a 8664 +' a 9504 +' a 9516
def h26 (G : Nat) (a : Nat → Nat) : Nat := G +' a 9528 +' a 10368 +' a 10380 +' a 10392
end
def o1 (l : ℕ) : ℕ := match l with | 0 => 0 | 1 => 12 | 2 => 24 | 3 => 864 | 4 => 876 | _ => 888
def O1 (l : ℕ) : List ℕ := match l with
  | 0 => [1728, 1737, 1746, 1755, 2592, 2601, 2610, 2619, 3456, 3465] | 1 => [3474, 3483, 4320, 4329, 4338] | 2 => [4347, 5184, 5193]
  | 3 => [5202, 5211, 6048] | 4 => [6057, 6066] | _ => [6075]
def O2 (l : ℕ) : List ℕ := match l with
  | 0 => [0, 12, 24, 864, 876, 888, 1728, 1740, 1752, 2592, 2604, 2616, 3456] | 1 => [3468, 3480, 4320, 4332, 4344, 5184, 5196]
  | 2 => [5208, 6048, 6060, 6072, 6912, 6924] | 3 => [6936, 7776, 7788, 7800, 8640] | 4 => [8652, 8664, 9504, 9516] | _ => [9528, 10368, 10380, 10392]
def G1 (l : ℕ) : ℕ → ℕ := match l with | 0 => T24.Ind.g11 | 1 => T24.Ind.g12 | 2 => T24.Ind.g13 | 3 => T24.Ind.g14 | 4 => T24.Ind.g15 | _ => T24.Ind.g16
def G2 (l : ℕ) : ℕ → ℕ := match l with | 0 => T24.Ind.g21 | 1 => T24.Ind.g22 | 2 => T24.Ind.g23 | 3 => T24.Ind.g24 | 4 => T24.Ind.g25 | _ => T24.Ind.g26
theorem g11_eq (D : ℕ) : T24.Ind.g11 D = h11 T24.Ind.GAM (T24.Ind.a12 D) (T24.Ind.a9 D) := rfl
theorem h11_eq (G : ℕ) (a b : ℕ → ℕ) : h11 G a b = G + a (o1 0) + ((O1 0).map b).sum * 2^4 := by
  simp only [h11, o1, O1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g12_eq (D : ℕ) : T24.Ind.g12 D = h12 T24.Ind.GAM (T24.Ind.a12 D) (T24.Ind.a9 D) := rfl
theorem h12_eq (G : ℕ) (a b : ℕ → ℕ) : h12 G a b = G + a (o1 1) + ((O1 1).map b).sum * 2^4 := by
  simp only [h12, o1, O1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g13_eq (D : ℕ) : T24.Ind.g13 D = h13 T24.Ind.GAM (T24.Ind.a12 D) (T24.Ind.a9 D) := rfl
theorem h13_eq (G : ℕ) (a b : ℕ → ℕ) : h13 G a b = G + a (o1 2) + ((O1 2).map b).sum * 2^4 := by
  simp only [h13, o1, O1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g14_eq (D : ℕ) : T24.Ind.g14 D = h14 T24.Ind.GAM (T24.Ind.a12 D) (T24.Ind.a9 D) := rfl
theorem h14_eq (G : ℕ) (a b : ℕ → ℕ) : h14 G a b = G + a (o1 3) + ((O1 3).map b).sum * 2^4 := by
  simp only [h14, o1, O1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g15_eq (D : ℕ) : T24.Ind.g15 D = h15 T24.Ind.GAM (T24.Ind.a12 D) (T24.Ind.a9 D) := rfl
theorem h15_eq (G : ℕ) (a b : ℕ → ℕ) : h15 G a b = G + a (o1 4) + ((O1 4).map b).sum * 2^4 := by
  simp only [h15, o1, O1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g16_eq (D : ℕ) : T24.Ind.g16 D = h16 T24.Ind.GAM (T24.Ind.a12 D) (T24.Ind.a9 D) := rfl
theorem h16_eq (G : ℕ) (a b : ℕ → ℕ) : h16 G a b = G + a (o1 5) + ((O1 5).map b).sum * 2^4 := by
  simp only [h16, o1, O1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa, ol, Nat.shiftLeft_eq]; ring
theorem g21_eq (D : ℕ) : T24.Ind.g21 D = h21 T24.Ind.GAM (T24.Ind.a12 D) := rfl
theorem h21_eq (G : ℕ) (a : ℕ → ℕ) : h21 G a = G + ((O2 0).map a).sum := by
  simp only [h21, O2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa]; ring
theorem g22_eq (D : ℕ) : T24.Ind.g22 D = h22 T24.Ind.GAM (T24.Ind.a12 D) := rfl
theorem h22_eq (G : ℕ) (a : ℕ → ℕ) : h22 G a = G + ((O2 1).map a).sum := by
  simp only [h22, O2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa]; ring
theorem g23_eq (D : ℕ) : T24.Ind.g23 D = h23 T24.Ind.GAM (T24.Ind.a12 D) := rfl
theorem h23_eq (G : ℕ) (a : ℕ → ℕ) : h23 G a = G + ((O2 2).map a).sum := by
  simp only [h23, O2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa]; ring
theorem g24_eq (D : ℕ) : T24.Ind.g24 D = h24 T24.Ind.GAM (T24.Ind.a12 D) := rfl
theorem h24_eq (G : ℕ) (a : ℕ → ℕ) : h24 G a = G + ((O2 3).map a).sum := by
  simp only [h24, O2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa]; ring
theorem g25_eq (D : ℕ) : T24.Ind.g25 D = h25 T24.Ind.GAM (T24.Ind.a12 D) := rfl
theorem h25_eq (G : ℕ) (a : ℕ → ℕ) : h25 G a = G + ((O2 4).map a).sum := by
  simp only [h25, O2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa]; ring
theorem g26_eq (D : ℕ) : T24.Ind.g26 D = h26 T24.Ind.GAM (T24.Ind.a12 D) := rfl
theorem h26_eq (G : ℕ) (a : ℕ → ℕ) : h26 G a = G + ((O2 5).map a).sum := by
  simp only [h26, O2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oa]; ring
theorem G1_sum (D : ℕ) (l : ℕ) (hl : l < 6) : G1 l D = T24.Ind.GAM + T24.Ind.a12 D (o1 l) + ((O1 l).map (T24.Ind.a9 D)).sum * 2^4 := by
  match l, hl with
  | 0, _ => exact (g11_eq D).trans (h11_eq _ _ _)
  | 1, _ => exact (g12_eq D).trans (h12_eq _ _ _)
  | 2, _ => exact (g13_eq D).trans (h13_eq _ _ _)
  | 3, _ => exact (g14_eq D).trans (h14_eq _ _ _)
  | 4, _ => exact (g15_eq D).trans (h15_eq _ _ _)
  | 5, _ => exact (g16_eq D).trans (h16_eq _ _ _)
theorem G2_sum (D : ℕ) (l : ℕ) (hl : l < 6) : G2 l D = T24.Ind.GAM + ((O2 l).map (T24.Ind.a12 D)).sum := by
  match l, hl with
  | 0, _ => exact (g21_eq D).trans (h21_eq _ _)
  | 1, _ => exact (g22_eq D).trans (h22_eq _ _)
  | 2, _ => exact (g23_eq D).trans (h23_eq _ _)
  | 3, _ => exact (g24_eq D).trans (h24_eq _ _)
  | 4, _ => exact (g25_eq D).trans (h25_eq _ _)
  | 5, _ => exact (g26_eq D).trans (h26_eq _ _)
end P24.Ind
