module

public import CAP.Interval.Kernel
public import CAP.Core.Force

/-! Kernel part for the reference configuration (`Init` only): jets of order two in the parameters `(b, c)`,
evaluated in balls. The jet formulas are generic in the arithmetic, so that the same definition is read over the
real numbers in `P24/RefJet.lean`. -/

@[expose] public section
namespace P24.Ref
open CAP CAP.Interval

/-- An arithmetic. -/
structure Ops (α : Type) where
  nat : Nat → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  inv : α → α
  sqrt : α → α

/-- Value, first and second derivatives. -/
structure J (α : Type) where
  v : α
  x : α
  y : α
  xx : α
  xy : α
  yy : α

section
variable {α : Type} (O : Ops α)
/-- A constant. -/
def jcst (c : α) : J α := ⟨c, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0⟩
def jnat (n : Nat) : J α := jcst O (O.nat n)
def jvarA (a : α) : J α := ⟨a, O.nat 1, O.nat 0, O.nat 0, O.nat 0, O.nat 0⟩
def jvarB (b : α) : J α := ⟨b, O.nat 0, O.nat 1, O.nat 0, O.nat 0, O.nat 0⟩
def jadd (u w : J α) : J α :=
  ⟨O.add u.v w.v, O.add u.x w.x, O.add u.y w.y, O.add u.xx w.xx, O.add u.xy w.xy, O.add u.yy w.yy⟩
def jsub (u w : J α) : J α :=
  ⟨O.sub u.v w.v, O.sub u.x w.x, O.sub u.y w.y, O.sub u.xx w.xx, O.sub u.xy w.xy, O.sub u.yy w.yy⟩
def jmul (u w : J α) : J α :=
  ⟨O.mul u.v w.v,
   O.add (O.mul u.x w.v) (O.mul u.v w.x),
   O.add (O.mul u.y w.v) (O.mul u.v w.y),
   O.add (O.add (O.mul u.xx w.v) (O.mul (O.nat 2) (O.mul u.x w.x))) (O.mul u.v w.xx),
   O.add (O.add (O.mul u.xy w.v) (O.add (O.mul u.x w.y) (O.mul u.y w.x))) (O.mul u.v w.xy),
   O.add (O.add (O.mul u.yy w.v) (O.mul (O.nat 2) (O.mul u.y w.y))) (O.mul u.v w.yy)⟩
/-- The reciprocal, with `w = 1 / u` and `s = w ^ 2`. -/
def jinvAux (u : J α) (w s : α) : J α :=
  ⟨w, O.sub (O.nat 0) (O.mul u.x s), O.sub (O.nat 0) (O.mul u.y s),
   O.sub (O.mul (O.nat 2) (O.mul (O.mul u.x u.x) (O.mul s w))) (O.mul u.xx s),
   O.sub (O.mul (O.nat 2) (O.mul (O.mul u.x u.y) (O.mul s w))) (O.mul u.xy s),
   O.sub (O.mul (O.nat 2) (O.mul (O.mul u.y u.y) (O.mul s w))) (O.mul u.yy s)⟩
def jinv (u : J α) : J α := jinvAux O u (O.inv u.v) (O.mul (O.inv u.v) (O.inv u.v))
/-- The square root `s`, with `w = 1 / (2 s)` and `z = 2 w ^ 2`. -/
def jsqrtAux (u : J α) (s w z : α) : J α :=
  ⟨s, O.mul u.x w, O.mul u.y w,
   O.sub (O.mul u.xx w) (O.mul z (O.mul u.x (O.mul u.x w))),
   O.sub (O.mul u.xy w) (O.mul z (O.mul u.x (O.mul u.y w))),
   O.sub (O.mul u.yy w) (O.mul z (O.mul u.y (O.mul u.y w)))⟩
def jsqrt (u : J α) : J α :=
  jsqrtAux O u (O.sqrt u.v) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))
    (O.mul (O.nat 2) (O.mul (O.inv (O.mul (O.nat 2) (O.sqrt u.v))) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))))
end

/-! ## The 24 rotations of the cube -/

/-- Entry `a` of row `g` of `conf`: the index of the coordinate, plus 4 for the sign. Slots of three bits. -/
def cdT : Nat := 0x97428540eb119a8c428acc46a11d2a850b81ba152a070566335088
def cd (g a : Nat) : Nat := Nat.land (Nat.shiftRight cdT (Nat.mul 3 (Nat.add (Nat.mul 3 g) a))) 7
/-- Index and sign. -/
def ix (g a : Nat) : Nat := Nat.land (cd g a) 3
def neg (g a : Nat) : Bool := Nat.ble 4 (cd g a)
/-- Products and inverses, slots of five bits. -/
def mulT : Nat := 0x4434254b214c784653635cfa56d7188205a92831c8594e116b1eead2f610c014a16a398a48c2727b9acb5e950806252d09290e69ca3073d8dbdab431c856b1ee10c01a56d74a16a84653290e673d8d00443b5e954254b8c272214c7635cf08062ad2f652d0994e11398a47b9ac18820bdab45a9289ca3052d090806294e11214c7ad2f6635cf4a16a10c018465331c85a56d76b1ee4254b004438c272290e6b5e9573d8d5a928188209ca30398a4bdab47b9ac635cf214c7a56d700443846534254b7b9ac398a4b5e9510c018c2724a16a73d8d290e6bdab4080629ca3052d096b1ee31c85ad2f61882094e115a92884653a56d74254b635cf00443214c79ca30bdab452d0973d8d08062290e694e11ad2f65a9286b1ee1882031c858c272b5e954a16a7b9ac10c01398a4b5e958c27273d8d4254b290e600443ad2f694e11635cf52d09214c708062a56d7846536b1ee4a16a31c8510c01bdab49ca307b9ac5a928398a418820
def invT : Nat := 0xbd2b66bdcc946705a5483988518820
def mulN (g h : Nat) : Nat := Nat.land (Nat.shiftRight mulT (Nat.mul 5 (Nat.add (Nat.mul 24 g) h))) 31
def invN (g : Nat) : Nat := Nat.land (Nat.shiftRight invT (Nat.mul 5 g)) 31

section
variable {α : Type} (O : Ops α) (b c : α)
/-- The direction `(1, b, c)`. -/
def jx (a : Nat) : J α := cond (Nat.beq a 0) (jnat O 1) (cond (Nat.beq a 1) (jvarA O b) (jvarB O c))
/-- `1 + b² + c²`. -/
def jnorm : J α := jadd O (jnat O 1) (jadd O (jmul O (jvarA O b) (jvarA O b)) (jmul O (jvarB O c) (jvarB O c)))
def jsgn (s : Bool) (u : J α) : J α := cond s (jsub O (jnat O 0) u) u
/-- `⟨(1, b, c), M_h (1, b, c)⟩`. -/
def jquad (h : Nat) : J α :=
  jadd O (jsgn O (neg h 0) (jmul O (jx O b c 0) (jx O b c (ix h 0))))
    (jadd O (jsgn O (neg h 1) (jmul O (jx O b c 1) (jx O b c (ix h 1))))
      (jsgn O (neg h 2) (jmul O (jx O b c 2) (jx O b c (ix h 2)))))
/-- The reciprocal of the chord between `x` and `M_h x`. -/
def jterm (h : Nat) : J α :=
  jinv O (jsqrt O (jsub O (jnat O 2) (jmul O (jnat O 2) (jmul O (jquad O b c h) (jinv O (jnorm O b c))))))
/-- A sum. -/
noncomputable def jsum (t : Nat → J α) : Nat → J α :=
  Nat.rec (motive := fun _ => J α) (jnat O 0) (fun k ih => jadd O ih (t k))
/-- The energy: 12 times the sum over the 23 rotations different from the identity. -/
noncomputable def jenergy : J α := jmul O (jnat O 12) (jsum O (fun k => jterm O b c (Nat.add k 1)) 23)
end

/-! ## Balls -/

abbrev Ball := Nat × Nat × Bool

/-- Newton iteration for the witness of a square root. Its quality is tested by `sqrtB`. -/
noncomputable def root (n t : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) t (fun _ ih => frcN ih (fun s => Nat.div (Nat.add s (Nat.div n s)) 2))

/-- Precision `p`, bias `2 ^ (p + 20)`. -/
noncomputable def ballO (p B : Nat) : Ops Ball where
  nat n := (Nat.add B (Nat.shiftLeft n p), 0, true)
  add := fadd B
  sub := fsub B
  mul := fmul p B
  inv := finv p B
  sqrt x := fsqrt p B x (root (Nat.shiftLeft (Nat.sub x.1 B) p) (Nat.shiftLeft 1 (Nat.add p 1)) 14)

/-- `F x`, with `x` as numerals. -/
noncomputable def frcB {β : Type} (x : Ball) (F : Ball → β) : β :=
  frcN x.1 (fun b => frcN x.2.1 (fun r => Bool.rec (motive := fun _ => β) (F (b, r, false)) (F (b, r, true)) x.2.2))
/-- The jet with numerals. -/
noncomputable def jforce (u : J Ball) : J Ball :=
  frcB u.v fun v => frcB u.x fun x => frcB u.y fun y => frcB u.xx fun xx => frcB u.xy fun xy =>
    frcB u.yy fun yy => ⟨v, x, y, xx, xy, yy⟩

section
variable (O : Ops Ball) (b c : Ball)
/-- The factors with numerals. -/
noncomputable def bquad (h : Nat) : J Ball :=
  jforce (jadd O (jforce (jsgn O (neg h 0) (jmul O (jx O b c 0) (jx O b c (ix h 0)))))
    (jforce (jadd O (jforce (jsgn O (neg h 1) (jmul O (jx O b c 1) (jx O b c (ix h 1)))))
      (jforce (jsgn O (neg h 2) (jmul O (jx O b c 2) (jx O b c (ix h 2))))))))
noncomputable def bterm (w : J Ball) (h : Nat) : J Ball :=
  jforce (jinv O (jforce (jsqrt O (jforce (jsub O (jnat O 2) (jforce (jmul O (jnat O 2) (jforce (jmul O (bquad O b c h) w)))))))))
noncomputable def bsum (t : Nat → J Ball) : Nat → J Ball :=
  Nat.rec (motive := fun _ => J Ball) (jnat O 0) (fun k ih => jforce (jadd O ih (t k)))
/-- The reciprocal of the norm. -/
noncomputable def binv : J Ball := jforce (jinv O (jforce (jnorm O b c)))
noncomputable def benergy : J Ball :=
  jforce (jmul O (jnat O 12) (bsum O (fun k => bterm O b c (binv O b c) (Nat.add k 1)) 23))
end


/-- `x < n / d`. -/
def ltQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.mul d (Nat.add x.1 x.2.1)) (Nat.add (Nat.mul d B) (Nat.shiftLeft n p))
/-- `n / d < x`. -/
def gtQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.add (Nat.add (Nat.mul d B) (Nat.shiftLeft n p)) (Nat.mul d x.2.1)) (Nat.mul d x.1)
/-- `|x| < n / d`. -/
def absQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  ltQ p B x n d && ltQ p B (fsub B (Nat.add B 0, 0, true) x) n d

/-- A test for all `k < n`. -/
noncomputable def allB (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => ih && f k) n

end P24.Ref
