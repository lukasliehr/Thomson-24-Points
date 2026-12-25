import P24.PlanPoly

/-! # Integer polynomials in three variables as nested coefficient lists

`P2` is a polynomial in `u`, `v` (outer list: powers of `v`), `P3` one in `u`, `v`, `w` (outer list: powers of `w`).  The kernel
multiplies the lists; `agree3` compares the result with the packed data of the checker `CAP.Bernstein.check`. -/

namespace P24.Area
open Finset P24.Plan

abbrev P2 := List Poly
abbrev P3 := List P2

def add2 : P2 → P2 → P2
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add a b :: add2 p q
def mul2 : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => add2 (q.map (mul a)) ([] :: mul2 p q)
def add3 : P3 → P3 → P3
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add2 a b :: add3 p q
def mul3 : P3 → P3 → P3
  | [], _ => []
  | a :: p, q => add3 (q.map (mul2 a)) ([] :: mul3 p q)
def smul3 (c : ℤ) (p : P3) : P3 := p.map fun q => q.map (smul c)
def mono (c : ℤ) (i j k : ℕ) : P3 := List.replicate k [] ++ [List.replicate j [] ++ [List.replicate i 0 ++ [c]]]
def toP3 : List (ℤ × ℕ × ℕ × ℕ) → P3
  | [] => []
  | q :: l => add3 (mono q.1 q.2.1 q.2.2.1 q.2.2.2) (toP3 l)

noncomputable section

/-- the value of a list of terms -/
def polR (l : List (ℤ × ℕ × ℕ × ℕ)) (u v w : ℝ) : ℝ := (l.map fun q => (q.1 : ℝ) * u ^ q.2.1 * v ^ q.2.2.1 * w ^ q.2.2.2).sum

def ev2 : P2 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: p, u, v => ev a u + v * ev2 p u v
def ev3 : P3 → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | a :: p, u, v, w => ev2 a u v + w * ev3 p u v w

variable (u v w : ℝ)

theorem ev2_add : ∀ p q : P2, ev2 (add2 p q) u v = ev2 p u v + ev2 q u v
  | [], q => by simp [add2, ev2]
  | a :: p, [] => by simp [add2, ev2]
  | a :: p, b :: q => by simp only [add2, ev2, ev_add, ev2_add p q]; ring
theorem ev2_map (a : Poly) : ∀ q : P2, ev2 (q.map (mul a)) u v = ev a u * ev2 q u v
  | [] => by simp [ev2]
  | b :: q => by simp only [List.map_cons, ev2, ev_mul, ev2_map a q]; ring
theorem ev2_mul : ∀ p q : P2, ev2 (mul2 p q) u v = ev2 p u v * ev2 q u v
  | [], q => by simp [mul2, ev2]
  | a :: p, q => by simp only [mul2, ev2_add, ev2_map, ev2, ev2_mul p q, ev_nil]; ring
theorem ev3_add : ∀ p q : P3, ev3 (add3 p q) u v w = ev3 p u v w + ev3 q u v w
  | [], q => by simp [add3, ev3]
  | a :: p, [] => by simp [add3, ev3]
  | a :: p, b :: q => by simp only [add3, ev3, ev2_add, ev3_add p q]; ring
theorem ev3_map (a : P2) : ∀ q : P3, ev3 (q.map (mul2 a)) u v w = ev2 a u v * ev3 q u v w
  | [] => by simp [ev3]
  | b :: q => by simp only [List.map_cons, ev3, ev2_mul, ev3_map a q]; ring
theorem ev3_mul : ∀ p q : P3, ev3 (mul3 p q) u v w = ev3 p u v w * ev3 q u v w
  | [], q => by simp [mul3, ev3]
  | a :: p, q => by simp only [mul3, ev3_add, ev3_map, ev3, ev3_mul p q, ev2]; ring
theorem ev2_smul (c : ℤ) : ∀ p : P2, ev2 (p.map (smul c)) u v = c * ev2 p u v
  | [] => by simp [ev2]
  | a :: p => by simp only [List.map_cons, ev2, ev_smul, ev2_smul c p]; ring
theorem ev3_smul (c : ℤ) : ∀ p : P3, ev3 (smul3 c p) u v w = c * ev3 p u v w
  | [] => by simp [smul3, ev3]
  | a :: p => by
    have ih := ev3_smul c p
    unfold smul3 at ih ⊢
    simp only [List.map_cons, ev3, ev2_smul, ih]; ring
theorem ev_mono (c : ℤ) : ∀ i : ℕ, ev (List.replicate i 0 ++ [c]) u = c * u ^ i
  | 0 => by simp
  | i + 1 => by rw [List.replicate_succ, List.cons_append, ev_cons, ev_mono c i, pow_succ]; push_cast; ring
theorem ev2_mono (a : Poly) : ∀ j : ℕ, ev2 (List.replicate j [] ++ [a]) u v = ev a u * v ^ j
  | 0 => by simp [ev2]
  | j + 1 => by rw [List.replicate_succ, List.cons_append, ev2, ev2_mono a j, pow_succ, ev_nil]; ring
theorem ev3_mono (a : P2) : ∀ k : ℕ, ev3 (List.replicate k [] ++ [a]) u v w = ev2 a u v * w ^ k
  | 0 => by simp [ev3]
  | k + 1 => by rw [List.replicate_succ, List.cons_append, ev3, ev3_mono a k, pow_succ, ev2]; ring
theorem ev3_toP3 : ∀ l, ev3 (toP3 l) u v w = polR l u v w
  | [] => by simp [toP3, ev3, polR]
  | q :: l => by
    have ih := ev3_toP3 l
    unfold polR at ih ⊢
    rw [toP3, ev3_add, ih, mono, ev3_mono, ev2_mono, ev_mono, List.map_cons, List.sum_cons]

/-! ## Comparison with the packed data -/

end

def nthL {α : Type} : List (List α) → ℕ → List α
  | [], _ => []
  | a :: _, 0 => a
  | _ :: p, n + 1 => nthL p n
def short3 (N : ℕ) (p : P3) : Bool := Nat.ble p.length N && p.all fun q => Nat.ble q.length N
def agree3 (P : CAP.Bernstein.Params) (Pp : ℕ) (p : P3) : Bool :=
  short3 (P.n + 1) p && allLt (fun e3 => allLt (fun e2 =>
    rowOk P Pp (P.n + 1) ((P.n + 1) * (e2 + (P.n + 1) * e3)) (nthL (nthL p e3) e2)) (P.n + 1)) (P.n + 1)
/-- Compiled code only: the packed data. -/
def pack3 (P : CAP.Bernstein.Params) (p : P3) : ℕ := Id.run do
  let N := P.n + 1
  let mut b := ByteArray.empty
  for e3 in [0:N] do
    for e2 in [0:N] do
      let l := (nthL (nthL p e3) e2).toArray
      for e1 in [0:N] do
        let mut x := (l.getD e1 0 + 2 ^ (P.aH - 1)).toNat
        for _ in [0:P.V / 8] do
          b := b.push (UInt8.ofNat (x % 256)); x := x / 256
  let rec go (fuel lo hi : ℕ) : ℕ :=
    match fuel with
    | 0 => 0
    | f + 1 => if hi ≤ lo + 1 then (if lo < hi then (b.get! lo).toNat else 0) else
      let m := (lo + hi) / 2
      go f lo m + (go f m hi) <<< (8 * (m - lo))
  return go 64 0 b.size

theorem ev2_nth (u v : ℝ) : ∀ (p : P2) (n : ℕ), p.length ≤ n → ∑ e ∈ range n, ev (nthL p e) u * v ^ e = ev2 p u v
  | [], n, _ => by simp [nthL, ev2]
  | a :: p, 0, h => by simp at h
  | a :: p, n + 1, h => by
    have ih := ev2_nth u v p n (by simpa using h)
    rw [sum_range_succ', ev2, ← ih, mul_sum]
    simp only [nthL, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun e _ => by ring

theorem ev3_nth (u v w : ℝ) : ∀ (p : P3) (n : ℕ), p.length ≤ n → ∑ e ∈ range n, ev2 (nthL p e) u v * w ^ e = ev3 p u v w
  | [], n, _ => by simp [nthL, ev2, ev3]
  | a :: p, 0, h => by simp at h
  | a :: p, n + 1, h => by
    have ih := ev3_nth u v w p n (by simpa using h)
    rw [sum_range_succ', ev3, ← ih, mul_sum]
    simp only [nthL, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun e _ => by ring

theorem nth_len {N : ℕ} : ∀ (p : P3), (p.all fun q => Nat.ble q.length N) = true → ∀ e, (nthL p e).length ≤ N
  | [], _, e => by simp [nthL]
  | a :: p, h, 0 => by simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h; exact h.1
  | a :: p, h, e + 1 => by simp only [List.all_cons, Bool.and_eq_true] at h; exact nth_len p h.2 e

open CAP.Bernstein in
theorem agree3_sound (u v w : ℝ) {P : Params} {Pp : ℕ} {p : P3} (h : agree3 P Pp p = true) : pEval P Pp u v w = ev3 p u v w := by
  simp only [agree3, short3, Bool.and_eq_true, Nat.ble_eq] at h
  rw [← ev3_nth u v w p (P.n + 1) h.1.1, pEval]
  refine sum_congr rfl fun e3 h3 => ?_
  rw [← ev2_nth u v _ (P.n + 1) (nth_len p h.1.2 e3), sum_mul]
  refine sum_congr rfl fun e2 h2 => ?_
  rw [← rowOk_sound P Pp u _ _ _ (allLt_sound (allLt_sound h.2 e3 (mem_range.mp h3)) e2 (mem_range.mp h2)), sum_mul, sum_mul]

open CAP.Bernstein in
/-- Positivity of a polynomial on a box. -/
theorem box3 {P : Params} {Pp : ℕ} {T : Tree} {p : P3} (ck : check P Pp T = true) (ag : agree3 P Pp p = true)
    (th : P.th = 1) {u v w : ℝ} (h1 : ((P.c1 : ℝ) - P.o1) / P.q1 ≤ u) (h1' : u ≤ ((P.c1 : ℝ) + P.w1 - P.o1) / P.q1)
    (h2 : ((P.c2 : ℝ) - P.o2) / P.q2 ≤ v) (h2' : v ≤ ((P.c2 : ℝ) + P.w2 - P.o2) / P.q2)
    (h3 : ((P.c3 : ℝ) - P.o3) / P.q3 ≤ w) (h3' : w ≤ ((P.c3 : ℝ) + P.w3 - P.o3) / P.q3) : 0 < ev3 p u v w :=
  agree3_sound u v w ag ▸ (check_sound P Pp T ck u v w h1 h1' h2 h2' h3 h3').2 th

end P24.Area
