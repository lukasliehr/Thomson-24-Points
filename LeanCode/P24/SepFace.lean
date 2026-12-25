import P24.SepTyped

/-! Checks for three products in a box with a second polynomial which is nonpositive on the domain: the cell of a face and the
polynomials for `1/|x - y|`. The meaning is proved in `CountProg`. -/
namespace P24.Sep
open CAP CAP.Bernstein
open Plan (Poly)

/-- A polynomial in three variables, given for all arithmetics. -/
abbrev Fam := ∀ α : Type, Ops α → α → α → α → α
def Par (F : Fam) : Prop := ∀ (α β : Type) (R : α → β → Prop) (o : Ops α) (o' : Ops β), RelOps R o o' → ∀ x x' y y' z z',
  R x x' → R y y' → R z z' → R (F α o x y z) (F β o' x' y' z')

/-- `0 ≤ F` on the unit cube where `G ≤ 0`; `G` has degree at most two in each variable. -/
noncomputable def chk (z : Siz) (s t : Bool) (F G : Fam) (T : Tri) : Bool :=
  fitB (unit z.n z.V z.aH z.A) (F _ oB ⟨1,1,0,0⟩ ⟨1,0,1,0⟩ ⟨1,0,0,1⟩) &&
  fitB (dp (unit z.n z.V z.aH z.A) z.B) (G _ oB ⟨1,1,0,0⟩ ⟨1,0,1,0⟩ ⟨1,0,0,1⟩) &&
  box (unit z.n z.V z.aH z.A) z.B s t T (num (unit z.n z.V z.aH z.A) (F _ oZ (coX z.V) (coY z.V (Nat.succ z.n)) (coZ z.V (Nat.succ z.n))))
    (num (dp (unit z.n z.V z.aH z.A) z.B) (G _ oZ (coX z.V) (coY z.V 3) (coZ z.V 3)))

open MvPolynomial in
theorem chk_sound {z : Siz} {s t : Bool} {F G : Fam} {T : Tri} (pF : Par F) (pG : Par G) (h : chk z s t F G T = true) {x y w : ℝ}
    (h1 : 0 ≤ x ∧ x ≤ 1) (h2 : 0 ≤ y ∧ y ≤ 1) (h3 : 0 ≤ w ∧ w ≤ 1) (o1 : s = true → x ≤ y) (o2 : t = true → y ≤ w)
    (hd : G ℝ oR x y w ≤ 0) : 0 ≤ F ℝ oR x y w := by
  unfold chk at h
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
  have e1 := num_eval (unit z.n z.V z.aH z.A) _ _ _ (pF _ _ _ _ _ (evalZ z.V (z.n+1)) _ _ _ _ _ _ n0 n1 n2) (pF _ _ _ _ _ evalB _ _ _ _ _ _ b0 b1 b2) f1 x y w
  have e2 := num_eval (dp (unit z.n z.V z.aH z.A) z.B) _ _ _ (pG _ _ _ _ _ (evalZ z.V 3) _ _ _ _ _ _ m0 m1 m2) (pG _ _ _ _ _ evalB _ _ _ _ _ _ b0 b1 b2) f2 x y w
  have g2 : G ℝ oR x y w = _ := pG _ _ _ _ _ (evalR x y w) _ _ _ _ _ _ r0 r1 r2
  have g1 : F ℝ oR x y w = _ := pF _ _ _ _ _ (evalR x y w) _ _ _ _ _ _ r0 r1 r2
  rw [← g2] at e2
  rw [← g1] at e1
  have k := box_sound _ _ _ _ _ s t T _ _ hb x y w h1 h2 h3 o1 o2 (by
    have : pEval (dp (unit z.n z.V z.aH z.A) z.B) (num (dp (unit z.n z.V z.aH z.A) z.B) (G _ oZ (coX z.V) (coY z.V 3) (coZ z.V 3))) x y w = _ := e2
    rw [this]; exact hd)
  have e1' : pEval (unit z.n z.V z.aH z.A) (num (unit z.n z.V z.aH z.A) (F _ oZ (coX z.V) (coY z.V (Nat.succ z.n)) (coZ z.V (Nat.succ z.n)))) x y w = _ := e1
  rwa [e1'] at k

section
variable {α : Type} (o : Ops α)

/-- Horner's rule with coefficients of any kind. -/
def horG (x : α) (l : List α) : α :=
  List.rec (motive := fun _ => α) (o.con 0) (fun c t ih => List.casesOn (motive := fun _ => α) t c fun _ _ => o.add c (o.mul x ih)) l
/-- The coefficient of `x^i y^j z^k` is entry `k` of entry `j` of entry `i`. -/
def hor3 (x y z : α) (L : List (List (List ℤ))) : α := horG o x (L.map fun l => horG o y (l.map (hor o z)))

/-- `1000³ m` times `441 (1-u)(1-v)(1-w) - 92 gram3`. -/
def supV (m : ℤ) (h1 h2 h3 : Half) (x y z : α) : α :=
  let X := affV o h1.l h1.w x
  let Y := affV o h2.l h2.w y
  let Z := affV o h3.l h3.w z
  let D := o.con 1000
  o.mul (o.con m) (o.add (o.mul (o.con 441) (o.mul (o.add D (o.neg X)) (o.mul (o.add D (o.neg Y)) (o.add D (o.neg Z)))))
    (o.mul (o.con 92) (o.add (o.add (o.mul D (o.add (o.mul X X) (o.add (o.mul Y Y) (o.mul Z Z)))) (o.con (-(1000*1000*1000))))
      (o.neg (o.mul (o.con 2) (o.mul X (o.mul Y Z)))))))

/-- `g(x) * 1000 (1+u-v-w) * p(y) q(z)` -/
def hinV (X Y Z x y z : α) (g p q : List ℤ) : α :=
  o.mul (hor o x g) (o.mul (o.add (o.add (o.con 1000) X) (o.neg (o.add Y Z))) (o.mul (hor o y p) (hor o z q)))

/-- The extra data of the cell of a face: the polynomial `L` (scale `2^60`), which is multiplied by the Gram determinant, the weights
of the edges (`2^16`), the polynomials for `1/|x-y|` (`2^22`). -/
structure Face where
  L : List (List (List ℤ))
  g1 : List ℤ
  g2 : List ℤ
  g3 : List ℤ
  p1 : List ℤ
  p2 : List ℤ
  p3 : List ℤ

def faceV (s r : ℤ) (h1 h2 h3 : Half) (f : Face) (c : Cell3) (x y z : α) : α :=
  let X := affV o h1.l h1.w x
  let Y := affV o h2.l h2.w y
  let Z := affV o h3.l h3.w z
  let gr := o.add (o.add (o.con (1000*1000*1000)) (o.neg (o.mul (o.con 1000) (o.add (o.mul X X) (o.add (o.mul Y Y) (o.mul Z Z)))))) (o.mul (o.con 2) (o.mul X (o.mul Y Z)))
  o.add (o.add (cellV o x y z c) (o.mul (o.mul (o.con r) gr) (hor3 o x y z f.L)))
    (o.neg (o.mul (o.con s) (o.add (hinV o X Y Z x y z f.g1 f.p2 f.p3) (o.add (hinV o Y Z X y z x f.g2 f.p3 f.p1) (hinV o Z X Y z x y f.g3 f.p1 f.p2)))))
end

section
variable {α β : Type} {R : α → β → Prop} {o : Ops α} {o' : Ops β} (h : RelOps R o o')
include h
theorem horG_rel {γ : Type} (f : γ → α) (f' : γ → β) (hf : ∀ c, R (f c) (f' c)) {x x'} (hx : R x x') (l : List γ) :
    R (horG o x (l.map f)) (horG o' x' (l.map f')) := by
  induction l with
  | nil => exact h.con 0
  | cons c l ih =>
    cases l with
    | nil => exact hf c
    | cons d l => exact h.add (hf c) (h.mul hx ih)
theorem hor3_rel {x x' y y' z z'} (hx : R x x') (hy : R y y') (hz : R z z') (L) : R (hor3 o x y z L) (hor3 o' x' y' z' L) :=
  horG_rel h _ _ (fun l => horG_rel h _ _ (fun c => hor_rel h hz c) hy l) hx L
theorem hin_rel {X X' Y Y' Z Z' x x' y y' z z'} (hX : R X X') (hY : R Y Y') (hZ : R Z Z') (hx : R x x') (hy : R y y') (hz : R z z') (g p q) :
    R (hinV o X Y Z x y z g p q) (hinV o' X' Y' Z' x' y' z' g p q) :=
  h.mul (hor_rel h hx _) (h.mul (h.add (h.add (h.con _) hX) (h.neg (h.add hY hZ))) (h.mul (hor_rel h hy _) (hor_rel h hz _)))
end

theorem sup_par (m : ℤ) (h1 h2 h3 : Half) : Par fun _ o x y z => supV o m h1 h2 h3 x y z := fun _ _ _ _ _ h _ _ _ _ _ _ hx hy hz => by
  have hX := aff_rel h h1.l h1.w hx
  have hY := aff_rel h h2.l h2.w hy
  have hZ := aff_rel h h3.l h3.w hz
  have hD := h.con 1000
  exact h.mul (h.con m) (h.add (h.mul (h.con _) (h.mul (h.add hD (h.neg hX)) (h.mul (h.add hD (h.neg hY)) (h.add hD (h.neg hZ)))))
    (h.mul (h.con _) (h.add (h.add (h.mul hD (h.add (h.mul hX hX) (h.add (h.mul hY hY) (h.mul hZ hZ)))) (h.con _)) (h.neg (h.mul (h.con 2) (h.mul hX (h.mul hY hZ)))))))
theorem face_par (s r : ℤ) (h1 h2 h3 : Half) (f : Face) (c : Cell3) : Par fun _ o x y z => faceV o s r h1 h2 h3 f c x y z := fun _ _ _ _ _ h _ _ _ _ _ _ hx hy hz => by
  have hX := aff_rel h h1.l h1.w hx
  have hY := aff_rel h h2.l h2.w hy
  have hZ := aff_rel h h3.l h3.w hz
  have hG := h.add (h.add (h.con (1000*1000*1000)) (h.neg (h.mul (h.con 1000) (h.add (h.mul hX hX) (h.add (h.mul hY hY) (h.mul hZ hZ)))))) (h.mul (h.con 2) (h.mul hX (h.mul hY hZ)))
  exact h.add (h.add (cell_rel h hx hy hz c) (h.mul (h.mul (h.con _) hG) (hor3_rel h hx hy hz _)))
    (h.neg (h.mul (h.con _) (h.add (hin_rel h hX hY hZ hx hy hz _ _ _) (h.add (hin_rel h hY hZ hX hy hz hx _ _ _) (hin_rel h hZ hX hY hz hx hy _ _ _)))))

/-! ### The checks -/
/-- `b0 (1-x)² + 2 b1 x (1-x) + b2 x²` -/
def quad (b : ℕ × ℕ × ℕ) : List ℤ := [Int.ofNat b.1, 2 * (Int.ofNat b.2.1 - Int.ofNat b.1), Int.ofNat b.1 - 2 * Int.ofNat b.2.1 + Int.ofNat b.2.2]

/-- The data which all faces have in common: weights and polynomials for `1/|x-y|` by the state of the edge. -/
structure Hin where
  b : ℕ → ℕ × ℕ × ℕ
  p : ℕ → List ℤ
  /-- error of `p`, scale `2^22` -/
  ε : ℕ
def bsum (b : ℕ × ℕ × ℕ) : ℕ := b.1 + b.2.1 + b.2.2
def mkFace (J : Hin) (s1 s2 s3 : ℕ) (L : List (List (List ℤ))) : Face := ⟨L, quad (J.b s1), quad (J.b s2), quad (J.b s3), J.p s1, J.p s2, J.p s3⟩
/-- The loss by the polynomials for `1/|x-y|`. -/
def hinE (J : Hin) (s1 s2 s3 : ℕ) : ℤ := Int.ofNat (5 * 2^22 * J.ε * (bsum (J.b s1) + bsum (J.b s2) + bsum (J.b s3)))

def faceBand (h : Half) : Bool := decide (411 ≤ h.l) && decide (h.l + h.w ≤ 811)

/-- The cell of the faces with the states `s1 ≤ s2 ≤ s3`; the shares are those of kind 0. -/
noncomputable def faceB (T : Table) (J : Hin) (s1 s2 s3 : ℕ) (L : List (List (List ℤ))) (C : ℤ) (z : Siz) (tr : Tri) : Bool :=
  decide (0 ≤ z.m) && Nat.ble 2 T.K && (shapeOk T.K T.R (T.hf s1 0) && shapeOk T.K T.R (T.hf s2 0) && shapeOk T.K T.R (T.hf s3 0)) &&
  (faceBand (T.hf s1 0) && faceBand (T.hf s2 0) && faceBand (T.hf s3 0)) &&
  chk z (Nat.beq s1 s2) (Nat.beq s2 s3)
    (fun _ o x y w => faceV o (1000^(2*T.K-1)) (1000^(2*T.K-3)) (T.hf s1 0) (T.hf s2 0) (T.hf s3 0) (mkFace J s1 s2 s3 L)
      (mkCell T.K (T.hf s1 0) (T.hf s1 0) (T.hf s2 0) (T.hf s2 0) (T.hf s3 0) (T.hf s3 0) (T.al s1 0) (T.al s2 0) (T.al s3 0) (C + hinE J s1 s2 s3)) x y w)
    (fun _ o x y w => supV o z.m (T.hf s1 0) (T.hf s2 0) (T.hf s3 0) x y w) tr

/-- `|p/2^22 - 1/|x-y|| ≤ ε/2^22` in the band of `h`. -/
def cfOk (h : Half) (p : List ℤ) (ε : ℤ) (d : ℤ) (c1 c2 c3 : List ℤ) : Bool :=
  pos01 (Plan.sub p [ε]) d c1 &&
  pos01 (Plan.sub (Plan.mul (Plan.mul (Plan.add [ε] p) (Plan.add [ε] p)) [2 * (1000 - h.l), -2 * h.w]) [1000 * 2^44]) d c2 &&
  pos01 (Plan.sub [1000 * 2^44] (Plan.mul (Plan.mul (Plan.sub p [ε]) (Plan.sub p [ε])) [2 * (1000 - h.l), -2 * h.w])) d c3

end P24.Sep
