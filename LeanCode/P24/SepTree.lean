import P24.SepLeaf

/-! The subdivision tree for a slack and a Gram determinant, on an ordered chamber. -/
namespace P24.Sep
open CAP CAP.Bernstein

inductive Tri where
  | pos
  | skip (i : ℕ)
  | mul (p q0 q1 q2 q3 q4 q5 q6 q7 : ℕ)
  | split (a : ℕ) (l r : Tri)

def sepOk (s t : Sides) : Bool :=
  Nat.blt (Nat.mul t.a s.d) (Nat.mul s.a t.d) && Nat.blt (Nat.mul t.a s.d) (Nat.mul s.b t.d) &&
  Nat.blt (Nat.mul t.b s.d) (Nat.mul s.a t.d) && Nat.blt (Nat.mul t.b s.d) (Nat.mul s.b t.d)

theorem sepOk_sound {s t : Sides} (h : sepOk s t = true) : Separated s t := by
  have h' : (Nat.blt (t.a * s.d) (s.a * t.d) && Nat.blt (t.a * s.d) (s.b * t.d) &&
    Nat.blt (t.b * s.d) (s.a * t.d) && Nat.blt (t.b * s.d) (s.b * t.d)) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  unfold Separated
  rcases max_cases t.a t.b with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases min_cases s.a s.b with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e']
  exacts [h'.1.1.1, h'.1.1.2, h'.1.2, h'.2]

/-- The three positions, kept as data. -/
def pick (f : Sides × Sides × Sides) (i : ℕ) : Sides :=
  Nat.rec (motive := fun _ => Sides) f.1 (fun k _ => Nat.rec (motive := fun _ => Sides) f.2.1 (fun k _ => Nat.rec (motive := fun _ => Sides) f.2.2 (fun _ _ => ⟨0,1,1⟩) k) k) i

def nxt (f : Sides × Sides × Sides) (a side : ℕ) : Sides × Sides × Sides :=
  let g : Sides → Sides := Nat.rec (motive := fun _ => Sides → Sides) Sides.up (fun _ _ => Sides.down) side
  Nat.rec (motive := fun _ => Sides × Sides × Sides) (g f.1, f.2.1, f.2.2)
    (fun k _ => Nat.rec (motive := fun _ => Sides × Sides × Sides) (f.1, g f.2.1, f.2.2)
      (fun _ _ => (f.1, f.2.1, g f.2.2)) k) a

theorem pick_nxt (f) (a side : ℕ) (hs : side = 0 ∨ side = 1) : pick (nxt f a side) = next (pick f) a side := by
  funext i
  unfold next
  rcases hs with rfl | rfl <;> rcases a with _ | _ | a <;> rcases i with _ | _ | _ | i <;> simp [pick, nxt]

noncomputable def tree (P : Params) (B : ℕ) (s t : Bool) : Tri → Sides × Sides × Sides → ℕ → ℕ → Bool :=
  Tri.rec (motive := fun _ => Sides × Sides × Sides → ℕ → ℕ → Bool)
    (fun _ X _ => posOk P X)
    (fun i f _ _ => Nat.rec (motive := fun _ => Bool) (s && sepOk (pick f 0) (pick f 1)) (fun _ _ => t && sepOk (pick f 1) (pick f 2)) i)
    (fun p q0 q1 q2 q3 q4 q5 q6 q7 _ X Y => mulOk P B p q0 q1 q2 q3 q4 q5 q6 q7 X Y)
    (fun a _ _ il ir f X Y =>
      il (nxt f a 0) (child P a 0 X) (child (dp P B) a 0 Y) && ir (nxt f a 1) (child P a 1 X) (child (dp P B) a 1 Y))

def Sorted2 (s t : Bool) (x : ℕ → ℝ) := (s = true → x 0 ≤ x 1) ∧ (t = true → x 1 ≤ x 2)

def OSafe (s t : Bool) (f : Cell) (P : Params) (B X Y : ℕ) : Prop :=
  ∀ x u v, Sorted2 s t x → Inside f x u v → (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
    Bad P X u v true → Bad (dp P B) Y u v false → False

theorem tree_sound (P : Params) (B : ℕ) (hp : Pre P) (hq : Pre (dp P B)) (s t : Bool) : ∀ T f X Y, tree P B s t T f X Y = true →
    OSafe s t (pick f) P B X Y := by
  intro T
  induction T with
  | pos => exact fun f X Y h x u v _ _ hu hv => pos_sound P hp B X Y h u v hu hv
  | skip i =>
    intro f X Y h x u v ho hi hu hv _ _
    rcases i with _ | i
    · have h' : (s && sepOk (pick f 0) (pick f 1)) = true := h
      rw [Bool.and_eq_true] at h'
      exact (ho.1 h'.1).not_gt (separated hi hu hv (sepOk_sound h'.2))
    · have h' : (t && sepOk (pick f 1) (pick f 2)) = true := h
      rw [Bool.and_eq_true] at h'
      exact (ho.2 h'.1).not_gt (separated hi hu hv (sepOk_sound h'.2))
  | mul p q0 q1 q2 q3 q4 q5 q6 q7 =>
    exact fun f X Y h x u v _ _ hu hv => mul_sound P hp B hq p q0 q1 q2 q3 q4 q5 q6 q7 X Y h u v hu hv
  | split a l r il ir =>
    intro f X Y h x u v ho hi hu hv hx hy
    have h' : (tree P B s t l (nxt f a 0) (child P a 0 X) (child (dp P B) a 0 Y) &&
      tree P B s t r (nxt f a 1) (child P a 1 X) (child (dp P B) a 1 Y)) = true := h
    rw [Bool.and_eq_true] at h'
    have kl := il _ _ _ h'.1
    have kr := ir _ _ _ h'.2
    rw [pick_nxt f a 0 (.inl rfl)] at kl
    rw [pick_nxt f a 1 (.inr rfl)] at kr
    have hx' := descend P hp a _ hu hv hx
    have hy' := descend (dp P B) hq a _ hu hv hy
    by_cases he : u (min a 2) ≤ v (min a 2)
    · have l := (if_pos he).mp hx'
      exact kl _ _ _ ho (hi.up a) hu l.1 l.2 ((if_pos he).mp hy').2
    · have r := (if_neg he).mp hx'
      exact kr _ _ _ ho (hi.down a) r.1 r.2.1 r.2.2 ((if_neg he).mp hy').2.2

def start : Sides × Sides × Sides := (⟨0,1,1⟩, ⟨0,1,1⟩, ⟨0,1,1⟩)

theorem pick_start : pick start = whole := by
  funext i
  rcases i with _ | _ | _ | i <;> rfl

def unit (n V aH A : ℕ) : Params := ⟨n, V, aH, 0, A, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1⟩

/-- The checker of the slack `X` and of the negative determinant `Y`, both given by coefficients. -/
noncomputable def box (P : Params) (B : ℕ) (s t : Bool) (T : Tri) (X Y : ℕ) : Bool :=
  rootOk P X && rootOk (dp P B) Y && tree P B s t T start (rootX P X) (rootX (dp P B) Y)

theorem box_sound (n V aH A B : ℕ) (s t : Bool) (T : Tri) (X Y : ℕ) (h : box (unit n V aH A) B s t T X Y = true)
    (x y z : ℝ) (h1 : 0 ≤ x ∧ x ≤ 1) (h2 : 0 ≤ y ∧ y ≤ 1) (h3 : 0 ≤ z ∧ z ≤ 1)
    (o1 : s = true → x ≤ y) (o2 : t = true → y ≤ z)
    (hd : pEval (dp (unit n V aH A) B) Y x y z ≤ 0) : 0 ≤ pEval (unit n V aH A) X x y z := by
  unfold box at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, ht⟩ := h
  have hp := (rootOk_eq _ X hx).1
  have hq := (rootOk_eq _ Y hy).1
  have k := tree_sound _ B hp hq s t T start _ _ ht
  rw [pick_start] at k
  let w := fun i : ℕ => if i = 0 then x else if i = 1 then y else z
  have hv : ∀ i, 0 ≤ w i := fun i => by simp only [w]; split_ifs <;> linarith [h1.1,h2.1,h3.1]
  have hu : ∀ i, 0 ≤ 1 - w i := fun i => by simp only [w]; split_ifs <;> linarith [h1.2,h2.2,h3.2]
  have hi : Inside whole w (fun i => 1 - w i) w := fun i => by norm_num [Sides.contains,whole]
  by_contra he
  push Not at he
  refine k w (fun i => 1 - w i) w ⟨o1, o2⟩ hi hu hv ?_ ?_
  · exact root_bad _ X hx x y z x y z (by simp [unit]) (by simp [unit]) (by simp [unit]) true he.le (fun _ => he)
  · exact root_bad _ Y hy x y z x y z (by simp [unit, dp]) (by simp [unit, dp]) (by simp [unit, dp]) false hd (fun e => by contradiction)

end P24.Sep
