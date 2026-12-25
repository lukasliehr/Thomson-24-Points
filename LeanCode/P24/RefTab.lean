module

public import P24.RefKernel

/-! Kernel part of the local certificate (`Init` only): the coefficients of the polynomial of one star as formulas that are
generic in the arithmetic, the test of their integer tables in balls, and the comparison with the Gram matrix.

Site `k` and coordinate `b` stand for the variable `c_(k,b)`, `k = 0, …, 23`, `b = 0, 1, 2`. -/

@[expose] public section
namespace P24.Ref
open CAP CAP.Interval

/-- The data of the pair of the points `0` and `h`. -/
structure PD (α : Type) where
  rho : α
  e : α
  om : α
  a0 : α
  a1 : α
  a2 : α
  b0 : α
  b1 : α
  b2 : α

/-- The rational constants. -/
structure Cst (α : Type) where
  th : α
  hf : α
  c3 : α
  c5 : α
  gh : α
  k1 : α
  k2 : α
  k3 : α
  t3 : α
  t6 : α
  qt : α

section
variable {α : Type} (O : Ops α)
def sel (x y z : α) (k : Nat) : α := cond (Nat.beq k 0) x (cond (Nat.beq k 1) y z)
def quo (n d : Nat) : α := O.mul (O.nat n) (O.inv (O.nat d))
def cst : Cst α :=
  ⟨quo O 3 2, quo O 1 2, quo O 75 32, quo O 125 64, quo O 7 64, quo O 3 8, quo O 197 64, quo O 5 4, quo O 1 3, quo O 1 6, quo O 1 4⟩
def sg (s : Bool) (x : α) : α := cond s (O.sub (O.nat 0) x) x
/-- The first point. -/
def scl (b c : α) : α := O.inv (O.sqrt (O.add (O.nat 1) (O.add (O.mul b b) (O.mul c c))))
def vec (b c : α) (k : Nat) : α := sel (scl O b c) (O.mul b (scl O b c)) (O.mul c (scl O b c)) k
variable (x : Nat → α)
/-- `(M_h x)_a`. -/
def rw3 (h a : Nat) : α := sg O (neg h a) (x (ix h a))
def spr (h : Nat) : α := O.add (O.mul (x 0) (rw3 O x h 0)) (O.add (O.mul (x 1) (rw3 O x h 1)) (O.mul (x 2) (rw3 O x h 2)))
def rhoO (h : Nat) : α := O.inv (O.sub (O.nat 2) (O.mul (O.nat 2) (spr O x h)))
def alO (h a : Nat) : α := O.mul (rhoO O x h) (O.sub (rw3 O x h a) (O.mul (spr O x h) (x a)))
def beO (h a : Nat) : α := O.mul (rhoO O x h) (O.sub (rw3 O x (invN h) a) (O.mul (spr O x h) (x a)))
def pdO (h : Nat) : PD α :=
  ⟨rhoO O x h, O.mul (O.mul (rhoO O x h) (spr O x h)) (O.inv (O.nat 2)),
    O.inv (O.sqrt (O.sub (O.nat 2) (O.mul (O.nat 2) (spr O x h)))),
    alO O x h 0, alO O x h 1, alO O x h 2, beO O x h 0, beO O x h 1, beO O x h 2⟩
end

section
variable {α : Type} (O : Ops α) (C : Cst α) (P : PD α)
def PD.al (P : PD α) (a : Nat) : α := sel P.a0 P.a1 P.a2 a
def PD.be (P : PD α) (a : Nat) : α := sel P.b0 P.b1 P.b2 a
def dl (a b : Nat) : α := cond (Nat.beq a b) (O.nat 1) (O.nat 0)
def mm (h a b : Nat) : α := cond (Nat.beq (ix h a) b) (sg O (neg h a) P.rho) (O.nat 0)
def g3 : α := O.sub C.gh (O.mul C.c3 P.e)
/-- Coefficients of `c_(0,a) c_(h,b)` and of `c_(0,a) c_(0,b)`. -/
def t2h (h a b : Nat) : α := O.mul P.om (O.add (O.mul C.th (O.mul (P.al a) (P.be b))) (O.mul C.hf (mm O P h a b)))
def t20 (a b : Nat) : α := O.mul P.om (O.sub (O.mul C.th (O.mul (P.al a) (P.al b))) (O.mul P.e (dl O a b)))
/-- Coefficients of `c_(0,a) c_(0,b) c_(h,c)` and of `c_(0,a) c_(0,b) c_(0,c)`. -/
def t3h (h a b c : Nat) : α :=
  O.mul P.om (O.add (O.mul C.c3 (O.mul (P.al a) (mm O P h b c))) (O.add (O.mul (g3 O C P) (O.mul (dl O a b) (P.be c)))
    (O.mul (O.nat 3) (O.mul C.c5 (O.mul (P.al a) (O.mul (P.al b) (P.be c)))))))
def t30 (a b c : Nat) : α :=
  O.mul P.om (O.add (O.mul (g3 O C P) (O.mul (dl O a b) (P.al c))) (O.mul C.c5 (O.mul (P.al a) (O.mul (P.al b) (P.al c)))))
/-- Coefficients of `c_(0,a) c_(0,p) c_(0,b) c_(h,c)`, symmetric in `a, p, b`. -/
def uu (h b c : Nat) : α :=
  O.sub (O.mul (O.sub C.gh (O.mul (O.nat 2) (O.mul C.k1 P.e))) (mm O P h b c))
    (O.mul (O.nat 2) (O.mul (O.mul C.k2 P.e) (O.mul (P.al b) (P.be c))))
def ww (h b c : Nat) : α :=
  O.add (O.mul C.k2 (mm O P h b c)) (O.mul (O.nat 4) (O.mul C.k3 (O.mul (P.al b) (P.be c))))
def t4h (h a p b c : Nat) : α :=
  O.mul (O.mul P.om C.t3) (O.add
    (O.add (O.mul (dl O a p) (uu O C P h b c)) (O.add (O.mul (dl O a b) (uu O C P h p c)) (O.mul (dl O p b) (uu O C P h a c))))
    (O.add (O.mul (O.mul (P.al a) (P.al p)) (ww O C P h b c)) (O.add (O.mul (O.mul (P.al a) (P.al b)) (ww O C P h p c))
      (O.mul (O.mul (P.al p) (P.al b)) (ww O C P h a c)))))
/-- `(δ_ap δ_bc + δ_ab δ_pc + δ_ac δ_pb) / 3`. -/
def dd (a p b c : Nat) : α :=
  O.mul C.t3 (O.add (O.mul (dl O a p) (dl O b c)) (O.add (O.mul (dl O a b) (dl O p c)) (O.mul (dl O a c) (dl O p b))))
def aad (a p b c : Nat) : α :=
  O.mul C.t6 (O.add (O.add (O.mul (dl O a p) (O.mul (P.al b) (P.al c))) (O.add (O.mul (dl O b c) (O.mul (P.al a) (P.al p)))
      (O.mul (dl O a b) (O.mul (P.al p) (P.al c)))))
    (O.add (O.mul (dl O p c) (O.mul (P.al a) (P.al b))) (O.add (O.mul (dl O a c) (O.mul (P.al p) (P.al b)))
      (O.mul (dl O p b) (O.mul (P.al a) (P.al c))))))
def t40 (a p b c : Nat) : α :=
  O.mul P.om (O.add (O.sub (O.mul (O.mul P.e (O.sub (O.mul C.k1 P.e) C.gh)) (dd O C a p b c))
      (O.mul (O.mul C.k2 P.e) (aad O C P a p b c)))
    (O.mul C.k3 (O.mul (O.mul (P.al a) (P.al p)) (O.mul (P.al b) (P.al c)))))
/-- Coefficients of `c_(0,a) c_(0,p) c_(h,b) c_(h,c)`. -/
def t4s (h a p b c : Nat) : α :=
  O.mul P.om (O.add
    (O.add (O.mul C.k1 (O.add (O.mul C.hf (O.mul (mm O P h a b) (mm O P h p c))) (O.mul (O.mul P.e P.e) (O.mul (dl O a p) (dl O b c)))))
      (O.mul C.k2 (O.sub (O.mul (P.al a) (O.mul (mm O P h p c) (P.be b))) (O.mul P.e (O.mul (dl O a p) (O.mul (P.be b) (P.be c)))))))
    (O.sub (O.mul (O.nat 3) (O.mul C.k3 (O.mul (O.mul (P.al a) (P.al p)) (O.mul (P.be b) (P.be c)))))
      (O.mul (O.mul C.gh P.e) (O.mul (dl O a p) (dl O b c)))))
end

/-! ## Multipliers -/

/-- Slot `i` of a table of integers with offset `2 ^ 19`, slots of 20 bits, scale `2 ^ 12`. -/
def sl20 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 20 i)) 1048575
section
variable {α : Type} (O : Ops α) (LT ET : Nat)
def rd (t : Nat) : α := O.mul (O.sub (O.nat t) (O.nat 524288)) (O.inv (O.nat 4096))
def elO (k b : Nat) : α := rd O (sl20 LT (Nat.add (Nat.mul 3 k) b))
def etO (k : Nat) : α := rd O (sl20 ET k)
variable (x : Nat → α)
/-- Row `i` of the matrix of `c ↦ x × c`. -/
def crO (i b : Nat) : α :=
  sel (sel (O.nat 0) (O.sub (O.nat 0) (x 2)) (x 1) b) (sel (x 2) (O.nat 0) (O.sub (O.nat 0) (x 0)) b)
    (sel (O.sub (O.nat 0) (x 1)) (x 0) (O.nat 0) b) i
def gkO (k a b : Nat) : α :=
  O.add (O.mul (crO O x 0 a) (sg O (neg k 0) (crO O x (ix k 0) b)))
    (O.add (O.mul (crO O x 1 a) (sg O (neg k 1) (crO O x (ix k 1) b))) (O.mul (crO O x 2 a) (sg O (neg k 2) (crO O x (ix k 2) b))))
def m2 (k a b : Nat) : α :=
  O.sub (gkO O x k a b) (O.mul (x a) (O.add (O.mul (O.nat 2) (elO O LT k b)) (O.mul (etO O ET k) (x b))))
def m3 (k a b c : Nat) : α := O.mul (dl O a b) (elO O LT k c)
end

/-! ## Balls -/

noncomputable def forceP {β : Type} (P : PD Ball) (F : PD Ball → β) : β :=
  frcB P.rho fun r => frcB P.e fun e => frcB P.om fun o => frcB P.a0 fun a0 => frcB P.a1 fun a1 => frcB P.a2 fun a2 =>
    frcB P.b0 fun b0 => frcB P.b1 fun b1 => frcB P.b2 fun b2 => F ⟨r, e, o, a0, a1, a2, b0, b1, b2⟩
noncomputable def forceC {β : Type} (C : Cst Ball) (F : Cst Ball → β) : β :=
  frcB C.th fun a => frcB C.hf fun b => frcB C.c3 fun c => frcB C.c5 fun d => frcB C.gh fun e => frcB C.k1 fun f =>
    frcB C.k2 fun g => frcB C.k3 fun h => frcB C.t3 fun i => frcB C.t6 fun j => frcB C.qt fun k => F ⟨a, b, c, d, e, f, g, h, i, j, k⟩
noncomputable def forceX {β : Type} (x : Nat → Ball) (F : (Nat → Ball) → β) : β :=
  frcB (x 0) fun a => frcB (x 1) fun b => frcB (x 2) fun c => F (sel a b c)

/-- The ball `x` lies within `2 ^ (-40)` of the table entry `t`, offset `2 ^ 55`. -/
def inT (p B : Nat) (x : Ball) (t : Nat) : Bool :=
  x.2.2 && (Nat.ble (Nat.add (Nat.add x.1 x.2.1) (Nat.shiftLeft 36028797018963968 (Nat.sub p 40)))
      (Nat.add B (Nat.shiftLeft (Nat.add t 1) (Nat.sub p 40))) &&
    Nat.ble (Nat.add (Nat.add B (Nat.shiftLeft t (Nat.sub p 40))) x.2.1)
      (Nat.add x.1 (Nat.shiftLeft 36028797018963969 (Nat.sub p 40))))
/-- Slot `i` of a table with slots of 56 bits. -/
def sl56 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 56 i)) 72057594037927935

section
variable (O : Ops Ball)
/-- The sum of `f P` over a list. -/
noncomputable def sumL (f : PD Ball → Ball) (l : List (PD Ball)) : Ball :=
  List.rec (motive := fun _ => Ball) (O.nat 0) (fun P _ ih => frcB ih fun s => O.add s (f P)) l
/-- The pairs `n, …, 1`, evaluated. -/
noncomputable def withP (x : Nat → Ball) (n : Nat) : (List (PD Ball) → Bool) → Bool :=
  Nat.rec (motive := fun _ => (List (PD Ball) → Bool) → Bool) (fun F => F [])
    (fun k ih F => forceP (pdO O x (Nat.add k 1)) fun P => ih fun l => F (P :: l)) n

structure Tabs where
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  l : Nat
  e : Nat

variable (p B : Nat) (C : Cst Ball) (D : Tabs) (x : Nat → Ball)
/-- The entries that belong to site `0`. -/
noncomputable def tabs0 (l : List (PD Ball)) : Bool :=
  allB 3 fun a => allB 3 fun b =>
    inT p B (O.add (sumL O (fun P => t20 O C P a b) l) (m2 O D.l D.e x 0 a b)) (sl56 D.t2 (Nat.add (Nat.mul 3 a) b)) &&
    allB 3 fun c =>
      inT p B (O.sub (sumL O (fun P => t30 O C P a b c) l) (m3 O D.l 0 a b c)) (sl56 D.t3 (Nat.add (Nat.mul 9 a) (Nat.add (Nat.mul 3 b) c))) &&
      allB 3 fun q =>
        inT p B (O.add (sumL O (fun P => t40 O C P a q b c) l) (O.mul (O.mul C.qt (etO O D.e 0)) (dd O C a q b c)))
          (sl56 D.t4 (Nat.add (Nat.mul 27 a) (Nat.add (Nat.mul 9 q) (Nat.add (Nat.mul 3 b) c))))
/-- The entries of site `h`. -/
noncomputable def tabsH (h : Nat) (P : PD Ball) : Bool :=
  allB 3 fun a => allB 3 fun b =>
    inT p B (O.add (t2h O C P h a b) (m2 O D.l D.e x h a b)) (sl56 D.t2 (Nat.add (Nat.mul 9 h) (Nat.add (Nat.mul 3 a) b))) &&
    allB 3 fun c =>
      inT p B (O.sub (t3h O C P h a b c) (m3 O D.l h a b c))
        (sl56 D.t3 (Nat.add (Nat.mul 27 h) (Nat.add (Nat.mul 9 a) (Nat.add (Nat.mul 3 b) c)))) &&
      allB 3 fun q =>
        inT p B (t4h O C P h a q b c)
          (sl56 D.t4 (Nat.add (Nat.mul 81 h) (Nat.add (Nat.mul 27 a) (Nat.add (Nat.mul 9 q) (Nat.add (Nat.mul 3 b) c))))) &&
        inT p B (O.add (t4s O C P h a q b c) (O.mul (O.mul C.qt (etO O D.e h)) (O.mul (dl O a q) (dl O b c))))
          (sl56 D.t5 (Nat.add (Nat.mul 81 h) (Nat.add (Nat.mul 27 a) (Nat.add (Nat.mul 9 q) (Nat.add (Nat.mul 3 b) c)))))
end

/-- The entries of site `0`, for the parameters `(b, c)` in balls. -/
noncomputable def check0 (p B : Nat) (D : Tabs) (b c : Ball) : Bool :=
  forceC (cst (ballO p B)) fun C => forceX (vec (ballO p B) b c) fun x =>
    withP (ballO p B) x 23 fun l => tabs0 (ballO p B) p B C D x l
/-- The entries of the sites `lo + 1, …, lo + n`. -/
noncomputable def checkH (p B : Nat) (D : Tabs) (b c : Ball) (lo n : Nat) : Bool :=
  forceC (cst (ballO p B)) fun C => forceX (vec (ballO p B) b c) fun x =>
    allB n fun k => frcN (Nat.add (Nat.add lo k) 1) fun h => forceP (pdO (ballO p B) x h) fun P =>
      tabsH (ballO p B) p B C D x h P
/-- The products of the points: `s ≤ 0.7424` and `s ≤ 0.2364` or `0.409 ≤ s`. -/
noncomputable def checkS (p B : Nat) (b c : Ball) : Bool :=
  forceX (vec (ballO p B) b c) fun x => allB 23 fun k => frcB (spr (ballO p B) x (Nat.add k 1)) fun s =>
    ltQ p B s 7424 10000 && (ltQ p B s 2364 10000 || gtQ p B s 409 1000)

end P24.Ref
