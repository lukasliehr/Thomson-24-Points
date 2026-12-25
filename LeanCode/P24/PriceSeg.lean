import P24.PriceCheck
/-!
# Collecting the checks of a list

`Seg a b P`: `P k` for `a ≤ k < b`.
-/
set_option linter.unusedVariables false
namespace P24.PC
noncomputable section
def Seg (a b : Nat) (P : Nat → Prop) : Prop := ∀ k, a ≤ k → k < b → P k
theorem Seg.trans {a b c : Nat} {P : Nat → Prop} (h : Seg a b P) (g : Seg b c P) : Seg a c P := fun k l u =>
  if q : k < b then h k l q else g k (Nat.le_of_not_lt q) u
theorem Seg.one {a : Nat} {P : Nat → Prop} (h : P a) : Seg a (a + 1) P := fun k l u => Nat.le_antisymm l (Nat.le_of_lt_succ u) ▸ h
theorem bt_and {a b : Bool} (h : bt a b = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp [bt] at h ⊢
def f0 : T24.Price.Fc := ⟨0, 0, 0, 0, [], [], [], []⟩
def n0 : T24.Price.Ne := ⟨0, 0, 0, 0, 0, 0, [], [], [], []⟩
/-- the face number `k` has a certificate -/
def FaceC (T : T24.Price.Tb) (C Y : List Nat) (k : Nat) : Prop := ∃ g, faceOK T C Y (nthL f0 T.fcs k) g = true
def PairC (T : T24.Price.Tb) (k : Nat) : Prop := ∃ g : Nb, pairOK T (nthL n0 T.non k) g.l0 g.l1 g.l2 g.l3 = true
theorem segF {T : T24.Price.Tb} {C Y : List Nat} : ∀ {l : List (List Rg)} {k b : Nat}, facesOK T C Y l k = true → k + l.length = b → Seg k b (FaceC T C Y)
  | [], k, b, _, e => fun j l u => absurd u (Nat.not_lt.mpr (e ▸ l))
  | g :: l, k, b, h, e => by
    have h := bt_and h
    exact (Seg.one (P := FaceC T C Y) ⟨g, h.1⟩).trans (segF (l := l) h.2 (by rw [← e, List.length_cons]; omega))
theorem segP {T : T24.Price.Tb} : ∀ {l : List Nb} {k b : Nat}, pairsOK T l k = true → k + l.length = b → Seg k b (PairC T)
  | [], k, b, _, e => fun j l u => absurd u (Nat.not_lt.mpr (e ▸ l))
  | g :: l, k, b, h, e => by
    have h := bt_and h
    exact (Seg.one (P := PairC T) ⟨g, h.1⟩).trans (segP (l := l) h.2 (by rw [← e, List.length_cons]; omega))
/-- the row number `j` of the cells has a certificate -/
def RowC (X Y : List (List (List Nat))) (j : Nat) : Prop := ∃ r, rowOK X Y (j % 15) (j / 15) r 0 = true
theorem rowC {X Y : List (List (List Nat))} {i2 i3 : Nat} {r : List Ce} (j : Nat) (h : rowOK X Y i2 i3 r 0 = true) (e : j % 15 = i2) (g : j / 15 = i3) : RowC X Y j := ⟨r, e ▸ g ▸ h⟩
end
end P24.PC
