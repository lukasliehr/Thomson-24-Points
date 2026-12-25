import P24.CurvPoly

/-! # Bernstein bounds for the lists of coefficients -/
namespace P24.Curv
open T24.Curv.Sup (mat lc ch ent)

/-- rows of the change of basis; `K t^a = Σ_j β_j M_j[a]` with weights `β` -/
structure Wts (n X Y : ℕ) (t : ℝ) where
  β : List ℝ
  len : β.length = (mat n X Y).length
  pos : ∀ b ∈ β, 0 ≤ b
  one : β.sum = 1

def dotR : List ℕ → List ℝ → ℝ
  | r :: rs, v :: vs => (r : ℝ) * v + dotR rs vs
  | _, _ => 0
def avg : List ℝ → List ℝ → ℝ
  | b :: bs, v :: vs => b * v + avg bs vs
  | _, _ => 0
theorem avg_le {B : ℝ} : ∀ (β v : List ℝ), (∀ b ∈ β, 0 ≤ b) → (∀ a ∈ v, a ≤ B) → β.length = v.length → avg β v ≤ β.sum * B
  | [], [], _, _, _ => by simp [avg]
  | b :: bs, a :: v, h, g, l => by
    have i := avg_le bs v (fun b hb => h b (List.mem_cons_of_mem _ hb)) (fun a ha => g a (List.mem_cons_of_mem _ ha)) (by simpa using l)
    have m := mul_le_mul_of_nonneg_left (g a List.mem_cons_self) (h b List.mem_cons_self)
    simp only [avg, List.sum_cons]; linarith
  | [], _ :: _, _, _, l => by simp at l
  | _ :: _, [], _, _, l => by simp at l

/-- the property of the change of basis for one degree and one interval -/
def Basis (n X Y : ℕ) (K : ℝ) (t : ℝ) : Prop :=
  ∃ β : List ℝ, β.length = (mat n X Y).length ∧ (∀ b ∈ β, 0 ≤ b) ∧ β.sum = 1 ∧ ∀ c : List ℝ, c.length = n + 1 → K * pe c t = avg β ((mat n X Y).map fun m => dotR m c)

def lK (n : ℕ) : ℕ := lc n * 100^n

theorem basis0 (X Y : ℕ) (t : ℝ) : Basis 0 X Y (lK 0) t := by
  refine ⟨[1], by simp [mat], by simp, by simp, fun c hc => ?_⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hc
  simp [mat, ent, lc, ch, lK, avg, dotR, pe]

theorem pe_smul (k : ℝ) (l : List ℝ) (t : ℝ) : pe (l.map (k * ·)) t = k * pe l t := pe_mul k l t
def addl : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addl l m
theorem e1_add (l m : List ℤ) (z : ℝ) : e1 (addl l m) z = e1 l z + e1 m z := by
  induction l generalizing m with
  | nil => simp [addl, e1, pe]
  | cons a l ih =>
    cases m with
    | nil => simp [addl, e1, pe]
    | cons b m => have := ih m; simp only [addl, e1, List.map_cons, pe] at *; rw [this]; push_cast; ring
def lin1 : List ℕ → List (List ℤ) → List ℤ
  | r :: rs, v :: vs => addl (T24.Curv.Sup.m1 r v) (lin1 rs vs)
  | _, _ => []
theorem e1_lin (m : List ℕ) (r : List (List ℤ)) (z : ℝ) : e1 (lin1 m r) z = dotR m (r.map fun v => e1 v z) := by
  induction m generalizing r with
  | nil => simp [lin1, dotR, e1, pe]
  | cons a m ih =>
    cases r with
    | nil => simp [lin1, dotR, e1, pe]
    | cons v r => simp only [lin1, List.map_cons, dotR, e1_add, e1_m1, ih]; push_cast; ring
def addm : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => addl a b :: addm l m
theorem e2_add (l m : List (List ℤ)) (y z : ℝ) : e2 (addm l m) y z = e2 l y z + e2 m y z := by
  induction l generalizing m with
  | nil => simp [addm, e2, pe]
  | cons a l ih =>
    cases m with
    | nil => simp [addm, e2, pe]
    | cons b m => have := ih m; simp only [addm, e2, List.map_cons, pe, e1_add] at *; rw [this]; ring
def lin2 : List ℕ → List (List (List ℤ)) → List (List ℤ)
  | r :: rs, v :: vs => addm (T24.Curv.Sup.m2 r v) (lin2 rs vs)
  | _, _ => []
theorem e2_lin (m : List ℕ) (r : List (List (List ℤ))) (y z : ℝ) : e2 (lin2 m r) y z = dotR m (r.map fun v => e2 v y z) := by
  induction m generalizing r with
  | nil => simp [lin2, dotR, e2, pe]
  | cons a m ih =>
    cases r with
    | nil => simp [lin2, dotR, e2, pe]
    | cons v r => simp only [lin2, List.map_cons, dotR, e2_add, e2_m2, ih]; push_cast; ring
theorem dot_cast (m : List ℕ) (v : List ℤ) : ((T24.Curv.Sup.dot m v : ℤ) : ℝ) = dotR m (v.map fun i : ℤ => (i:ℝ)) := by
  induction m generalizing v with
  | nil => simp [T24.Curv.Sup.dot, dotR]
  | cons a m ih => cases v with
    | nil => simp [T24.Curv.Sup.dot, dotR]
    | cons c v => simp only [T24.Curv.Sup.dot, List.map_cons, dotR, ← ih]; push_cast; ring

theorem basis_le {n X Y : ℕ} {K t B : ℝ} (h : Basis n X Y K t) (hK : 0 < K) (c : List ℝ) (hc : c.length = n + 1) (g : ∀ m ∈ mat n X Y, dotR m c ≤ K * B) : pe c t ≤ B := by
  obtain ⟨β, l, p, o, e⟩ := h
  have := avg_le (B := K * B) β ((mat n X Y).map fun m => dotR m c) p (by
    intro a ha; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha; exact g m hm) (by simpa using l)
  rw [← e c hc, o, one_mul] at this
  exact le_of_mul_le_mul_left this hK

/-- `10 p ≤ b` on a box -/
def bchk (n1 n2 n3 : ℕ) (p : List (List (List ℤ))) (X Y Z : ℕ × ℕ) (b : ℤ) : Bool :=
  Nat.beq p.length (n1+1) && (mat n1 X.1 X.2).all fun m1 => (fun r => Nat.beq r.length (n2+1) && (mat n2 Y.1 Y.2).all fun m2 =>
    (fun v => Nat.beq v.length (n3+1) && (mat n3 Z.1 Z.2).all fun m3 => decide (10 * T24.Curv.Sup.dot m3 v ≤ (lK n3 * (lK n2 * lK n1) : ℕ) * b)) (lin1 m2 r)) (lin2 m1 p)
theorem lK_pos (n : ℕ) (h : lK n ≠ 0) : (0:ℝ) < lK n := by exact_mod_cast Nat.pos_of_ne_zero h
theorem bchk_sound {n1 n2 n3 : ℕ} {p : List (List (List ℤ))} {X Y Z : ℕ × ℕ} {b : ℤ} {x y z : ℝ} (h : bchk n1 n2 n3 p X Y Z b = true)
    (hx : Basis n1 X.1 X.2 (lK n1) x) (hy : Basis n2 Y.1 Y.2 (lK n2) y) (hz : Basis n3 Z.1 Z.2 (lK n3) z)
    (k1 : lK n1 ≠ 0) (k2 : lK n2 ≠ 0) (k3 : lK n3 ≠ 0) : e3 p x y z ≤ (b:ℝ) / 10 := by
  unfold bchk at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨l1, h⟩ := h
  refine basis_le hx (lK_pos _ k1) _ (by simpa using l1) fun m1 hm1 => ?_
  obtain ⟨l2, h⟩ := h m1 hm1
  rw [← e2_lin]
  refine basis_le hy (lK_pos _ k2) _ (by simpa using l2) fun m2 hm2 => ?_
  obtain ⟨l3, h⟩ := h m2 hm2
  rw [← e1_lin]
  refine basis_le hz (lK_pos _ k3) _ (by simpa using l3) fun m3 hm3 => ?_
  have := h m3 hm3
  rw [decide_eq_true_eq] at this
  have t : (10:ℝ) * ((T24.Curv.Sup.dot m3 (lin1 m2 (lin2 m1 p)) : ℤ) : ℝ) ≤ ((lK n3 * (lK n2 * lK n1) : ℕ) : ℝ) * (b:ℝ) := by exact_mod_cast this
  rw [dot_cast] at t
  push_cast at t ⊢
  linarith
end P24.Curv
