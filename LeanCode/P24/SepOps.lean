import P24.SepTree
import CAP.Wsos.Rep

/-! One recursion for the polynomial of a cell, evaluated in four ways: as a packed number, as a
polynomial, as a real number and as a bound for degrees and coefficients. -/
namespace P24.Sep
open CAP Finset

structure Ops (α : Type) where
  add : α → α → α
  mul : α → α → α
  neg : α → α
  con : ℤ → α

section
variable {α : Type} (o : Ops α)

/-- Horner's rule. -/
def hor (x : α) (l : List ℤ) : α :=
  List.rec (motive := fun _ => α) (o.con 0) (fun c t ih => List.casesOn (motive := fun _ => α) t (o.con c) fun _ _ => o.add (o.con c) (o.mul x ih)) l

/-- `∑ p.1(x) p.2(y)` -/
def arms (x y : α) (l : List (List ℤ × List ℤ)) : α :=
  List.rec (motive := fun _ => α) (o.con 0) (fun p _ ih => o.add (o.mul (hor o x p.1) (hor o y p.2)) ih) l

/-- One step of the backward recursion for `∑ₖ Qₖ Sₖ`. -/
def clenS (σ π d s : α) (r : α × α × α) : α × α × α :=
  (o.add (o.mul r.2.2 s) (o.neg (o.mul π r.2.1)), o.add r.1 (o.mul (o.add σ σ) r.2.1), o.mul d r.2.2)
def clen (σ π d x y : α) (l : List (List (List ℤ × List ℤ))) : α × α × α :=
  List.rec (motive := fun _ => α × α × α) (o.con 0, o.con 0, o.con 1) (fun a _ ih => clenS o σ π d (arms o x y a) ih) l

/-- The data of a root with the arms `x, y`: rows of the kernel and the force functions `F₁ g₂ + F₂ g₁`. -/
structure Root where
  ker : List (List (List ℤ × List ℤ))
  f1 : List ℤ
  g2 : List ℤ
  f2 : List ℤ
  g1 : List ℤ

/-- `X, Y, Z` are the products times `D`, `x, y` the coordinates in the box; `e = D^(2K-2)`. -/
def rootV (D : ℤ) (e X Y Z x y : α) (r : Root) : α :=
  let σ := o.add (o.mul (o.con D) Z) (o.neg (o.mul X Y))
  let dd := o.con (D * D)
  let π := o.mul (o.add dd (o.neg (o.mul X X))) (o.add dd (o.neg (o.mul Y Y)))
  let c := clen o σ π dd x y r.ker
  o.add (o.mul (o.mul e σ) (o.add (o.mul (hor o x r.f1) (hor o y r.g2)) (o.mul (hor o y r.f2) (hor o x r.g1))))
    (o.neg (o.add c.1 (o.mul σ c.2.1)))

structure Cell3 where
  D : ℤ
  l1 : ℤ
  w1 : ℤ
  l2 : ℤ
  w2 : ℤ
  l3 : ℤ
  w3 : ℤ
  /-- `D^(2K)` and `D^(2K-2)` -/
  s : ℤ
  e : ℤ
  a1 : List ℤ
  a2 : List ℤ
  a3 : List ℤ
  r12 : Root
  r23 : Root
  r31 : Root

def affV (l w : ℤ) (x : α) : α := o.add (o.con l) (o.mul (o.con w) x)

def cellV (x y z : α) (c : Cell3) : α :=
  let X := affV o c.l1 c.w1 x
  let Y := affV o c.l2 c.w2 y
  let Z := affV o c.l3 c.w3 z
  o.add (o.mul (o.con c.s) (o.add (hor o x c.a1) (o.add (hor o y c.a2) (hor o z c.a3))))
    (o.add (rootV o c.D (o.con c.e) X Y Z x y c.r12) (o.add (rootV o c.D (o.con c.e) Y Z X y z c.r23) (rootV o c.D (o.con c.e) Z X Y z x c.r31)))

/-- `-D³` times the Gram determinant, times `m`. -/
def ndetV (m : ℤ) (x y z : α) (c : Cell3) : α :=
  let X := affV o c.l1 c.w1 x
  let Y := affV o c.l2 c.w2 y
  let Z := affV o c.l3 c.w3 z
  o.mul (o.con m) (o.add (o.add (o.mul (o.con c.D) (o.add (o.mul X X) (o.add (o.mul Y Y) (o.mul Z Z)))) (o.con (-(c.D*c.D*c.D))))
    (o.neg (o.mul (o.con 2) (o.mul X (o.mul Y Z)))))
end

/-! ### Parametricity -/
structure RelOps {α β : Type} (R : α → β → Prop) (o : Ops α) (o' : Ops β) : Prop where
  add : ∀ {a b a' b'}, R a a' → R b b' → R (o.add a b) (o'.add a' b')
  mul : ∀ {a b a' b'}, R a a' → R b b' → R (o.mul a b) (o'.mul a' b')
  neg : ∀ {a a'}, R a a' → R (o.neg a) (o'.neg a')
  con : ∀ c, R (o.con c) (o'.con c)

section
variable {α β : Type} {R : α → β → Prop} {o : Ops α} {o' : Ops β} (h : RelOps R o o')
include h

theorem hor_rel {x x'} (hx : R x x') (l) : R (hor o x l) (hor o' x' l) := by
  induction l with
  | nil => exact h.con 0
  | cons c l ih =>
    cases l with
    | nil => exact h.con c
    | cons d l => exact h.add (h.con c) (h.mul hx ih)

theorem arms_rel {x x' y y'} (hx : R x x') (hy : R y y') (l) : R (arms o x y l) (arms o' x' y' l) := by
  induction l with
  | nil => exact h.con 0
  | cons c l ih => exact h.add (h.mul (hor_rel h hx _) (hor_rel h hy _)) ih

theorem clen_rel {σ σ' π π' d d' x x' y y'} (hs : R σ σ') (hp : R π π') (hd : R d d') (hx : R x x') (hy : R y y') (l) :
    R (clen o σ π d x y l).1 (clen o' σ' π' d' x' y' l).1 ∧ R (clen o σ π d x y l).2.1 (clen o' σ' π' d' x' y' l).2.1 ∧
      R (clen o σ π d x y l).2.2 (clen o' σ' π' d' x' y' l).2.2 := by
  induction l with
  | nil => exact ⟨h.con 0, h.con 0, h.con 1⟩
  | cons a l ih =>
    exact ⟨h.add (h.mul ih.2.2 (arms_rel h hx hy a)) (h.neg (h.mul hp ih.2.1)), h.add ih.1 (h.mul (h.add hs hs) ih.2.1),
      h.mul hd ih.2.2⟩

theorem root_rel (D : ℤ) {e e' X X' Y Y' Z Z' x x' y y'} (he : R e e') (hX : R X X') (hY : R Y Y') (hZ : R Z Z') (hx : R x x') (hy : R y y') (r) :
    R (rootV o D e X Y Z x y r) (rootV o' D e' X' Y' Z' x' y' r) := by
  have hs := h.add (h.mul (h.con D) hZ) (h.neg (h.mul hX hY))
  have hd := h.con (D * D)
  have hp := h.mul (h.add hd (h.neg (h.mul hX hX))) (h.add hd (h.neg (h.mul hY hY)))
  have hc := clen_rel h hs hp hd hx hy r.ker
  exact h.add (h.mul (h.mul he hs) (h.add (h.mul (hor_rel h hx _) (hor_rel h hy _)) (h.mul (hor_rel h hy _) (hor_rel h hx _))))
    (h.neg (h.add hc.1 (h.mul hs hc.2.1)))

theorem aff_rel (l w : ℤ) {x x'} (hx : R x x') : R (affV o l w x) (affV o' l w x') := h.add (h.con l) (h.mul (h.con w) hx)

theorem cell_rel {x x' y y' z z'} (hx : R x x') (hy : R y y') (hz : R z z') (c) : R (cellV o x y z c) (cellV o' x' y' z' c) := by
  have hX := aff_rel h c.l1 c.w1 hx
  have hY := aff_rel h c.l2 c.w2 hy
  have hZ := aff_rel h c.l3 c.w3 hz
  have he := h.con c.e
  exact h.add (h.mul (h.con _) (h.add (hor_rel h hx _) (h.add (hor_rel h hy _) (hor_rel h hz _))))
    (h.add (root_rel h c.D he hX hY hZ hx hy _) (h.add (root_rel h c.D he hY hZ hX hy hz _) (root_rel h c.D he hZ hX hY hz hx _)))

theorem ndet_rel (m : ℤ) {x x' y y' z z'} (hx : R x x') (hy : R y y') (hz : R z z') (c) : R (ndetV o m x y z c) (ndetV o' m x' y' z' c) := by
  have hX := aff_rel h c.l1 c.w1 hx
  have hY := aff_rel h c.l2 c.w2 hy
  have hZ := aff_rel h c.l3 c.w3 hz
  exact h.mul (h.con m) (h.add (h.add (h.mul (h.con _) (h.add (h.mul hX hX) (h.add (h.mul hY hY) (h.mul hZ hZ)))) (h.con _))
    (h.neg (h.mul (h.con 2) (h.mul hX (h.mul hY hZ)))))
end

/-! ### The four evaluations -/
def oZ : Ops ℤ := ⟨Int.add, Int.mul, Int.neg, fun c => c⟩
noncomputable def oR : Ops ℝ := ⟨(· + ·), (· * ·), fun a => -a, fun c => (c : ℝ)⟩
abbrev Pol := MvPolynomial (Fin 3) ℤ
noncomputable def oP : Ops Pol := ⟨(· + ·), (· * ·), fun a => -a, fun c => MvPolynomial.C c⟩

structure Bnd where
  b : ℕ
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ

def mx (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)
theorem mx_eq (a b : ℕ) : mx a b = max a b := by show a + (b - a) = _; omega
def oB : Ops Bnd :=
  ⟨fun a b => ⟨Nat.add a.b b.b, mx a.d0 b.d0, mx a.d1 b.d1, mx a.d2 b.d2⟩,
   fun a b => ⟨Nat.mul a.b b.b, Nat.add a.d0 b.d0, Nat.add a.d1 b.d1, Nat.add a.d2 b.d2⟩, fun a => a, fun c => ⟨Int.natAbs c, 0, 0, 0⟩⟩

open MvPolynomial in
theorem evalZ (V m : ℕ) : RelOps (fun (n : ℤ) (F : Pol) => n = eval (fun a : Fin 3 => (2:ℤ) ^ (V * CAP.Bernstein.stride m a)) F) oZ oP where
  add := by rintro a b a' b' rfl rfl; exact (map_add _ _ _).symm
  mul := by rintro a b a' b' rfl rfl; exact (map_mul _ _ _).symm
  neg := by rintro a a' rfl; exact (map_neg _ _).symm
  con := fun c => (eval_C c).symm

noncomputable def pt3 (x y z : ℝ) : Fin 3 → ℝ := fun a => if a = 0 then x else if a = 1 then y else z

open MvPolynomial in
theorem evalR (x y z : ℝ) : RelOps (fun (r : ℝ) (F : Pol) => r = eval₂ (Int.castRingHom ℝ) (pt3 x y z) F) oR oP where
  add := by rintro a b a' b' rfl rfl; exact (eval₂_add _ _).symm
  mul := by rintro a b a' b' rfl rfl; exact (eval₂_mul _ _).symm
  neg := by rintro a a' rfl; exact (map_neg (eval₂Hom (Int.castRingHom ℝ) (pt3 x y z)) _).symm
  con := fun c => by show (c:ℝ) = eval₂ _ _ (C c); rw [eval₂_C]; rfl

open MvPolynomial in
def InB (F : Pol) (B : Bnd) : Prop := ∃ G : MvPolynomial (Fin 3) ℕ, Wsos.Maj F G ∧ Wsos.csum G ≤ B.b ∧
  degreeOf 0 G ≤ B.d0 ∧ degreeOf 1 G ≤ B.d1 ∧ degreeOf 2 G ≤ B.d2

open MvPolynomial in
theorem evalB : RelOps InB oP oB where
  add := by
    rintro F F' B B' ⟨G, h1, h2, h3, h4, h5⟩ ⟨G', k1, k2, k3, k4, k5⟩
    refine ⟨G + G', h1.add k1, by rw [map_add]; exact add_le_add h2 k2, ?_, ?_, ?_⟩
    all_goals
      refine (degreeOf_add_le _ _ _).trans ?_
      simp only [oB, mx_eq]
      exact max_le_max ‹_› ‹_›
  mul := by
    rintro F F' B B' ⟨G, h1, h2, h3, h4, h5⟩ ⟨G', k1, k2, k3, k4, k5⟩
    refine ⟨G * G', h1.mul k1, by rw [map_mul]; exact Nat.mul_le_mul h2 k2, ?_, ?_, ?_⟩
    all_goals
      refine (degreeOf_mul_le _ _ _).trans ?_
      exact Nat.add_le_add ‹_› ‹_›
  neg := by
    rintro F B ⟨G, h1, h2⟩
    exact ⟨G, h1.neg, h2⟩
  con := fun c => ⟨C c.natAbs, Wsos.Maj.C (by simp), by simp [Wsos.csum, oB], by rw [degreeOf_C]; exact Nat.zero_le _, by rw [degreeOf_C]; exact Nat.zero_le _, by rw [degreeOf_C]; exact Nat.zero_le _⟩

/-! ### From the number to the polynomial -/
def num (P : CAP.Bernstein.Params) (v : ℤ) : ℕ :=
  Int.toNat (Int.add (Int.ofNat (Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones P.V (CAP.Bernstein.cube P.n)))) v)

def fitB (P : CAP.Bernstein.Params) (B : Bnd) : Bool :=
  Nat.blt B.b (Nat.shiftLeft 1 (Nat.sub P.aH 1)) && Nat.ble B.d0 P.n && Nat.ble B.d1 P.n && Nat.ble B.d2 P.n && Nat.ble 1 P.aH && Nat.ble P.aH P.V

open MvPolynomial CAP.Bernstein in
theorem num_eval (P : Params) (F : Pol) (v : ℤ) (B : Bnd)
    (hv : v = eval (fun a : Fin 3 => (2:ℤ) ^ (P.V * stride (P.n+1) a)) F) (hF : InB F B) (hB : fitB P B = true) (x y z : ℝ) :
    pEval P (num P v) x y z = eval₂ (Int.castRingHom ℝ) (pt3 x y z) F := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := hF
  have hB' : (Nat.blt B.b (1 <<< (P.aH - 1)) && Nat.ble B.d0 P.n && Nat.ble B.d1 P.n && Nat.ble B.d2 P.n && Nat.ble 1 P.aH && Nat.ble P.aH P.V) = true := hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.one_shiftLeft] at hB'
  obtain ⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hB'
  let mo : ℕ → (Fin 3 →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm (dig (P.n+1) e)
  have hm : ∀ e a, mo e a = dig (P.n+1) e a := fun e a => rfl
  have inj : ∀ e e', mo e = mo e' → e = e' := fun e e' h => by
    have k : ∀ a, dig (P.n+1) e a = dig (P.n+1) e' a := fun a => by rw [← hm, ← hm, h]
    rw [← dig_inj (m := P.n+1) (Nat.succ_pos _) (e := e), ← dig_inj (m := P.n+1) (Nat.succ_pos _) (e := e'), k 0, k 1, k 2]
  have cb : ∀ s, |coeff s F| < 2 ^ (P.aH - 1) := fun s => by
    have := (h1.coeff_le s).trans (by exact_mod_cast h2 : (Wsos.csum G : ℤ) ≤ B.b)
    exact lt_of_le_of_lt this (by exact_mod_cast b0)
  have supp : F.support ⊆ (range ((P.n+1)*(P.n+1)*(P.n+1))).image mo := fun s hs => by
    have hs' := h1.support_subset s hs
    have l0 : s 0 < P.n + 1 := Nat.lt_succ_of_le ((monomial_le_degreeOf 0 hs').trans (h3.trans b1))
    have l1 : s 1 < P.n + 1 := Nat.lt_succ_of_le ((monomial_le_degreeOf 1 hs').trans (h4.trans b2))
    have l2 : s 2 < P.n + 1 := Nat.lt_succ_of_le ((monomial_le_degreeOf 2 hs').trans (h5.trans b3))
    refine mem_image.mpr ⟨s 0 + (P.n+1) * (s 1 + (P.n+1) * s 2), mem_range.mpr (addr_lt l0 l1 l2), ?_⟩
    obtain ⟨d0, d1, d2⟩ := dig_addr (c := s 2) l0 l1
    ext a
    rw [hm]
    fin_cases a
    · exact d0
    · exact d1
    · exact d2
  let f : ℕ → ℕ := fun e => (2 ^ (P.aH - 1) + coeff (mo e) F).toNat
  have hf : ∀ e, ((f e : ℕ) : ℤ) = 2 ^ (P.aH - 1) + coeff (mo e) F := fun e =>
    Int.toNat_of_nonneg (by have := (abs_lt.mp (cb (mo e))).1; omega)
  have hfV : ∀ e, f e < 2 ^ P.V := fun e => by
    have h' := (abs_lt.mp (cb (mo e))).2
    have : ((f e : ℕ) : ℤ) < ((2 ^ P.aH : ℕ) : ℤ) := by
      rw [hf]; push_cast
      have : (2:ℤ) ^ P.aH = 2 * 2 ^ (P.aH - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    exact (by exact_mod_cast this : f e < 2 ^ P.aH).trans_le (Nat.pow_le_pow_right (by norm_num) b5)
  have key : ∀ {R : Type} [CommRing R] (φ : ℤ →+* R) (g : ℕ → R) (w : (Fin 3 →₀ ℕ) → R),
      (∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → w (mo e) = g e) →
      ∑ s ∈ F.support, φ (coeff s F) * w s = ∑ e ∈ range ((P.n+1)*(P.n+1)*(P.n+1)), φ (coeff (mo e) F) * g e := by
    intro R _ φ g w hw
    rw [sum_subset supp (fun s _ hs => by rw [notMem_support_iff.mp hs]; simp), sum_image (fun a _ b _ hab => inj _ _ hab)]
    exact sum_congr rfl fun e he => by rw [hw e (mem_range.mp he)]
  have hw1 : ∀ e, ∏ a : Fin 3, ((2:ℤ) ^ (P.V * stride (P.n+1) a)) ^ (mo e a) = 2 ^ (P.V * e) := fun e => by
    simp only [Fin.prod_univ_three, hm, ← pow_mul, ← pow_add]
    congr 1
    conv_rhs => rw [← dig_inj (m := P.n+1) (Nat.succ_pos _) (e := e)]
    simp [stride]
    ring
  have hN : num P v = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) f := by
    have : (((packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) f : ℕ)) : ℤ) =
        ((2 ^ (P.aH-1) * ones P.V ((P.n+1)*(P.n+1)*(P.n+1)) : ℕ) : ℤ) + v := by
      rw [hv, eval_eq']
      have k := key (RingHom.id ℤ) (fun e => 2 ^ (P.V * e)) (fun s => ∏ a : Fin 3, ((2:ℤ) ^ (P.V * stride (P.n+1) a)) ^ (s a)) (fun e _ => hw1 e)
      simp only [RingHom.id_apply] at k
      rw [k, ones_eq _ _ (by omega)]
      simp only [packSum]
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by rw [hf]; ring
    show Int.toNat (((((1 <<< (P.aH-1)) * ones P.V ((P.n+1)*(P.n+1)*(P.n+1)) : ℕ)) : ℤ) + v) = _
    rw [Nat.one_shiftLeft, ← this]
    exact Int.toNat_natCast _
  have hc : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → coef P (num P v) e = coeff (mo e) F := fun e he => by
    unfold coef
    rw [hN, slot_packSum _ _ _ (fun j _ => hfV j) e he, hf]; ring
  rw [eval₂_eq']
  rw [key (Int.castRingHom ℝ) (fun e => x ^ (dig (P.n+1) e 0) * y ^ (dig (P.n+1) e 1) * z ^ (dig (P.n+1) e 2)) (fun s => ∏ a, pt3 x y z a ^ s a)
    (fun e _ => by simp [Fin.prod_univ_three, hm, pt3])]
  rw [sum_cube]
  unfold pEval
  refine sum_congr rfl fun c hc3 => sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  have la := mem_range.mp ha
  have lb := mem_range.mp hb
  have lc := mem_range.mp hc3
  obtain ⟨d0, d1, d2⟩ := dig_addr (c := c) la lb
  rw [hc _ (addr_lt la lb lc), d0, d1, d2]
  simp only [Int.coe_castRingHom]
  ring

end P24.Sep
