import P24.SepOps

/-! The checker of one cell and its meaning for real numbers. -/
namespace P24.Sep
open CAP CAP.Bernstein

structure Siz where
  n : ℕ
  V : ℕ
  aH : ℕ
  A : ℕ
  B : ℕ
  m : ℤ

def coX (V : ℕ) : ℤ := Int.ofNat (Nat.shiftLeft 1 V)
def coY (V m : ℕ) : ℤ := Int.ofNat (Nat.shiftLeft 1 (Nat.mul V m))
def coZ (V m : ℕ) : ℤ := Int.ofNat (Nat.shiftLeft 1 (Nat.mul V (Nat.mul m m)))

def slack (n V : ℕ) (c : Cell3) : ℤ := cellV oZ (coX V) (coY V (Nat.succ n)) (coZ V (Nat.succ n)) c
def ndet (V : ℕ) (m : ℤ) (c : Cell3) : ℤ := ndetV oZ m (coX V) (coY V 3) (coZ V 3) c

noncomputable def cellOk (z : Siz) (s t : Bool) (c : Cell3) (T : Tri) : Bool :=
  fitB (unit z.n z.V z.aH z.A) (cellV oB ⟨1,1,0,0⟩ ⟨1,0,1,0⟩ ⟨1,0,0,1⟩ c) &&
  fitB (dp (unit z.n z.V z.aH z.A) z.B) (ndetV oB z.m ⟨1,1,0,0⟩ ⟨1,0,1,0⟩ ⟨1,0,0,1⟩ c) &&
  box (unit z.n z.V z.aH z.A) z.B s t T (num (unit z.n z.V z.aH z.A) (slack z.n z.V c))
    (num (dp (unit z.n z.V z.aH z.A) z.B) (ndet z.V z.m c))

open MvPolynomial in
theorem inB_X (a : Fin 3) (B : Bnd) (h : 1 ≤ B.b) (h0 : (if (0 : Fin 3) = a then 1 else 0) ≤ B.d0)
    (h1 : (if (1 : Fin 3) = a then 1 else 0) ≤ B.d1) (h2 : (if (2 : Fin 3) = a then 1 else 0) ≤ B.d2) : InB (X a) B :=
  ⟨X a, Wsos.Maj.X a, by simpa [Wsos.csum] using h, by rw [degreeOf_X]; exact h0, by rw [degreeOf_X]; exact h1, by rw [degreeOf_X]; exact h2⟩

open MvPolynomial in
theorem var_num (V n : ℕ) : coX V = eval (fun a : Fin 3 => (2:ℤ) ^ (V * stride (n+1) a)) (X 0) ∧
    coY V (Nat.succ n) = eval (fun a : Fin 3 => (2:ℤ) ^ (V * stride (n+1) a)) (X 1) ∧
    coZ V (Nat.succ n) = eval (fun a : Fin 3 => (2:ℤ) ^ (V * stride (n+1) a)) (X 2) := by
  refine ⟨?_, ?_, ?_⟩
  · show ((1 <<< V : ℕ) : ℤ) = _
    simp [Nat.one_shiftLeft, stride]
  · show ((1 <<< (V * (n+1)) : ℕ) : ℤ) = _
    simp [Nat.one_shiftLeft, stride]
  · show ((1 <<< (V * ((n+1)*(n+1))) : ℕ) : ℤ) = _
    simp [Nat.one_shiftLeft, stride]

open MvPolynomial in
theorem cellOk_sound (z : Siz) (s t : Bool) (c : Cell3) (T : Tri) (h : cellOk z s t c T = true) (x y w : ℝ)
    (h1 : 0 ≤ x ∧ x ≤ 1) (h2 : 0 ≤ y ∧ y ≤ 1) (h3 : 0 ≤ w ∧ w ≤ 1) (o1 : s = true → x ≤ y) (o2 : t = true → y ≤ w)
    (hd : ndetV oR z.m x y w c ≤ 0) : 0 ≤ cellV oR x y w c := by
  unfold cellOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨f1, f2⟩, hb⟩ := h
  have b0 : InB (X 0) ⟨1,1,0,0⟩ := inB_X 0 _ (by simp) (by simp) (by simp) (by simp)
  have b1 : InB (X 1) ⟨1,0,1,0⟩ := inB_X 1 _ (by simp) (by simp) (by simp) (by simp)
  have b2 : InB (X 2) ⟨1,0,0,1⟩ := inB_X 2 _ (by simp) (by simp) (by simp) (by simp)
  have r0 : x = eval₂ (Int.castRingHom ℝ) (pt3 x y w) (X 0 : Pol) := by rw [eval₂_X]; rfl
  have r1 : y = eval₂ (Int.castRingHom ℝ) (pt3 x y w) (X 1 : Pol) := by rw [eval₂_X]; rfl
  have r2 : w = eval₂ (Int.castRingHom ℝ) (pt3 x y w) (X 2 : Pol) := by rw [eval₂_X]; rfl
  obtain ⟨n0, n1, n2⟩ := var_num z.V z.n
  obtain ⟨m0, m1, m2⟩ := var_num z.V 2
  have e1 := num_eval (unit z.n z.V z.aH z.A) _ _ _ (cell_rel (evalZ z.V (z.n+1)) n0 n1 n2 c) (cell_rel evalB b0 b1 b2 c) f1 x y w
  have e2 := num_eval (dp (unit z.n z.V z.aH z.A) z.B) _ _ _ (ndet_rel (evalZ z.V 3) z.m m0 m1 m2 c) (ndet_rel evalB z.m b0 b1 b2 c) f2 x y w
  rw [← ndet_rel (evalR x y w) z.m r0 r1 r2 c] at e2
  rw [← cell_rel (evalR x y w) r0 r1 r2 c] at e1
  have k := box_sound _ _ _ _ _ s t T _ _ hb x y w h1 h2 h3 o1 o2 (by
    have : pEval (dp (unit z.n z.V z.aH z.A) z.B) (num (dp (unit z.n z.V z.aH z.A) z.B) (ndet z.V z.m c)) x y w = _ := e2
    rw [this]; exact hd)
  have e1' : pEval (unit z.n z.V z.aH z.A) (num (unit z.n z.V z.aH z.A) (slack z.n z.V c)) x y w = _ := e1
  rwa [e1'] at k

end P24.Sep
