import CAP.Subdivision.BernSound
import CAP.UniPos.PolySound
import P24.Harmonic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Integer polynomials as coefficient lists: positivity on an interval, lower bounds for the potential, sums of
products in three variables, Legendre polynomials (adapted from the 27-point project). -/

namespace P24.Plan
open Finset

abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q
def smul (c : Int) : Poly → Poly
  | [] => []
  | a :: p => c * a :: smul c p
def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)
def der : Poly → Poly
  | [] => []
  | _ :: p =>
    match p with
    | [] => []
    | _ :: _ => add p (0 :: der p)
def sub (p q : Poly) : Poly := add p (smul (-1) q)
/-- `(∑ p_k A^k B^(L-k), B^L)` for a list of length `L`. -/
def hom (A B : Poly) : Poly → Poly × Poly
  | [] => ([], [1])
  | c :: l =>
    match hom A B l with
    | (h, w) =>
      match mul B w with
      | w' => (add (smul c w') (mul A h), w')
def isZero (p : Poly) : Bool := p.all fun c => c == 0
def lin : List Int → List Poly → Poly
  | c :: cs, p :: ps => add (smul c p) (lin cs ps)
  | _, _ => []
noncomputable section

def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * ev p x

@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (a : ℤ) (p : Poly) (x : ℝ) : ev (a :: p) x = a + x * ev p x := rfl

theorem ev_add (p q : Poly) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih, Int.cast_add]; ring

theorem ev_smul (c : ℤ) (p : Poly) (x : ℝ) : ev (smul c p) x = c * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp only [smul, ev_cons, ih, Int.cast_mul]; ring

theorem ev_mul (p q : Poly) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih, Int.cast_zero]; ring

theorem ev_sub (p q : Poly) (x : ℝ) : ev (sub p q) x = ev p x - ev q x := by
  simp only [sub, ev_add, ev_smul]; push_cast; ring

theorem ev_zero {p : Poly} (h : isZero p = true) (x : ℝ) : ev p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev_cons, h.1, ih h.2]; simp

theorem hom_snd (A B p : Poly) (x : ℝ) : ev (hom A B p).2 x = ev B x ^ p.length := by
  induction p with
  | nil => simp [hom]
  | cons c l ih => simp only [hom, ev_mul, ih, List.length_cons]; ring

theorem hom_fst (A B p : Poly) (x : ℝ) {y : ℝ} (h : ev A x = ev B x * y) :
    ev (hom A B p).1 x = ev B x ^ p.length * ev p y := by
  induction p with
  | nil => simp [hom]
  | cons c l ih =>
    simp only [hom, ev_add, ev_smul, ev_mul, ih, hom_snd, List.length_cons, ev_cons, h]; ring

end

/-! ## Positivity on an interval: the packed checker of Lean4CAP -/

open CAP.UniPos in
def slotsOk (P : PParams) (Pp : Nat) : Nat → Nat → Poly → Bool
  | 0, _, p => isZero p
  | k + 1, s, [] => decide (coefZG P Pp s = 0) && slotsOk P Pp k (s + 1) []
  | k + 1, s, a :: p => decide (coefZG P Pp s = a) && slotsOk P Pp k (s + 1) p
open CAP.UniPos in
/-- `p > 0` on `[(c0 - off) / 2^s, (last cut - off) / 2^s]`; `Pp` are the packed coefficients of `p`. -/
noncomputable def uniOk (P : PParams) (Pp c0 : Nat) (cuts : List Nat) (p : Poly) : Bool :=
  checkPoly P Pp c0 cuts && (decide (P.st = 1) && slotsOk P Pp (P.n + 1) 0 p)
/-- Compiled code only: the packed coefficients. -/
def packU (W aH : Nat) (p : Poly) : Nat :=
  p.foldr (fun c r => (r <<< W) + (c + 2 ^ (aH - 1)).toNat) 0

noncomputable section

open CAP.UniPos in
theorem slotsOk_sound (P : PParams) (Pp : ℕ) (x : ℝ) : ∀ (k s : ℕ) (p : Poly), slotsOk P Pp k s p = true →
    ∑ e ∈ range k, (coefZG P Pp (e + s) : ℝ) * x ^ e = ev p x
  | 0, s, p, h => by rw [range_zero, sum_empty, ev_zero h]
  | k + 1, s, [], h => by
    simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := slotsOk_sound P Pp x k (s + 1) [] h.2
    rw [sum_range_succ', zero_add, h.1]
    have : ∀ e, (coefZG P Pp (e + 1 + s) : ℝ) * x ^ (e + 1) = x * (coefZG P Pp (e + (s + 1)) * x ^ e) := fun e => by
      rw [show e + 1 + s = e + (s + 1) by ring]; ring
    simp_rw [this]
    rw [← mul_sum, ih]; simp
  | k + 1, s, a :: p, h => by
    simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := slotsOk_sound P Pp x k (s + 1) p h.2
    rw [sum_range_succ', zero_add, h.1]
    have : ∀ e, (coefZG P Pp (e + 1 + s) : ℝ) * x ^ (e + 1) = x * (coefZG P Pp (e + (s + 1)) * x ^ e) := fun e => by
      rw [show e + 1 + s = e + (s + 1) by ring]; ring
    simp_rw [this]
    rw [← mul_sum, ih, ev_cons]; ring

open CAP.UniPos in
theorem uni_sound {P : PParams} {Pp c0 : ℕ} {cuts : List ℕ} {p : Poly} (h : uniOk P Pp c0 cuts p = true) {t : ℝ}
    (h1 : ((c0 : ℝ) - P.off) / 2 ^ P.s ≤ t) (h2 : t ≤ ((lastCut c0 cuts : ℝ) - P.off) / 2 ^ P.s) : 0 < ev p t := by
  simp only [uniOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have k := (checkPoly_sound P Pp c0 cuts h.1 t h1 h2).2 h.2.1
  have e := slotsOk_sound P Pp t _ _ _ h.2.2
  simp only [add_zero] at e
  rwa [pEvalG, e] at k

/-! ## The potential -/

/-- The potential as a function of the product. -/
def cf (t : ℝ) : ℝ := 1 / Real.sqrt (2 - 2 * t)

theorem cf_pos {t : ℝ} (h : t < 1) : 0 < cf t := by
  unfold cf; have := Real.sqrt_pos.mpr (show (0:ℝ) < 2 - 2 * t by linarith); positivity

theorem cf_sq {t : ℝ} (h : t < 1) : cf t ^ 2 * (2 - 2 * t) = 1 := by
  unfold cf; rw [div_pow, Real.sq_sqrt (by linarith), one_pow, one_div, inv_mul_cancel₀ (by linarith)]

/-- Positive when `H / D < cf`. -/
def belowP (H : Poly) (D : Int) : Poly := sub [D * D] (mul [2, -2] (mul H H))

theorem below_sound {H : Poly} {D : ℤ} {t : ℝ} (D0 : 0 < D) (t1 : t < 1) (k : 0 < ev (belowP H D) t) : ev H t / D < cf t := by
  simp only [belowP, ev_sub, ev_mul, ev_cons, ev_nil] at k
  push_cast at k
  have D0 : (0:ℝ) < D := Int.cast_pos.mpr D0
  have c0 := cf_pos t1
  have c1 := cf_sq t1
  rw [div_lt_iff₀ D0]
  by_contra! bad
  have : (cf t * D) ^ 2 ≤ ev H t ^ 2 := by gcongr
  have p : 0 < 2 - 2 * t := by linarith
  nlinarith [mul_le_mul_of_nonneg_right this p.le]

/-! ## Sums of products in three variables -/

abbrev Terms := List (Poly × Poly × Poly)

def tEval : Terms → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (a, b, c) :: ts, u, v, w => ev a u * ev b v * ev c w + tEval ts u v w

end

def nth : Poly → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, n + 1 => nth p n
def row : Terms → Nat → Nat → Poly
  | [], _, _ => []
  | (a, b, c) :: ts, e2, e3 => add (smul (nth b e2 * nth c e3) a) (row ts e2 e3)
def short (N : Nat) : Terms → Bool
  | [] => true
  | (_, b, c) :: ts => Nat.ble b.length N && (Nat.ble c.length N && short N ts)

open CAP.Bernstein in
def rowOk (P : Params) (Pp : Nat) : Nat → Nat → Poly → Bool
  | 0, _, p => isZero p
  | k + 1, s, [] => decide (coef P Pp s = 0) && rowOk P Pp k (s + 1) []
  | k + 1, s, a :: p => decide (coef P Pp s = a) && rowOk P Pp k (s + 1) p
def allLt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allLt f k
open CAP.Bernstein in
/-- The data `Pp` are the coefficients of the sum of products. -/
def agree (P : Params) (Pp : Nat) (ts : Terms) : Bool :=
  short (P.n + 1) ts && allLt (fun e3 => allLt (fun e2 =>
    rowOk P Pp (P.n + 1) ((P.n + 1) * (e2 + (P.n + 1) * e3)) (row ts e2 e3)) (P.n + 1)) (P.n + 1)

/-- Compiled code only: the data for a sum of products. -/
def pack (n V aH : Nat) (ts : Terms) : Nat := Id.run do
  let mut r := 0
  for e3 in [0:n+1] do
    for e2 in [0:n+1] do
      let l := (row ts e2 e3).toArray
      for e1 in [0:n+1] do
        r := r + ((l.getD e1 0 + 2 ^ (aH - 1)).toNat <<< (V * (e1 + (n + 1) * (e2 + (n + 1) * e3))))
  return r

noncomputable section

theorem allLt_sound {f : ℕ → Bool} : ∀ {n : ℕ}, allLt f n = true → ∀ k < n, f k = true
  | n + 1, h, k, hk => by
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with g | rfl
    · exact allLt_sound h.2 k g
    · exact h.1

open CAP.Bernstein in
theorem rowOk_sound (P : Params) (Pp : ℕ) (x : ℝ) : ∀ (k s : ℕ) (p : Poly), rowOk P Pp k s p = true →
    ∑ e ∈ range k, (coef P Pp (e + s) : ℝ) * x ^ e = ev p x
  | 0, s, p, h => by rw [range_zero, sum_empty, ev_zero h]
  | k + 1, s, [], h => by
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := rowOk_sound P Pp x k (s + 1) [] h.2
    rw [sum_range_succ', zero_add, h.1]
    have : ∀ e, (coef P Pp (e + 1 + s) : ℝ) * x ^ (e + 1) = x * (coef P Pp (e + (s + 1)) * x ^ e) := fun e => by
      rw [show e + 1 + s = e + (s + 1) by ring]; ring
    simp_rw [this]
    rw [← mul_sum, ih]; simp
  | k + 1, s, a :: p, h => by
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := rowOk_sound P Pp x k (s + 1) p h.2
    rw [sum_range_succ', zero_add, h.1]
    have : ∀ e, (coef P Pp (e + 1 + s) : ℝ) * x ^ (e + 1) = x * (coef P Pp (e + (s + 1)) * x ^ e) := fun e => by
      rw [show e + 1 + s = e + (s + 1) by ring]; ring
    simp_rw [this]
    rw [← mul_sum, ih, ev_cons]; ring

theorem ev_nth (x : ℝ) : ∀ (p : Poly) (n : ℕ), p.length ≤ n → ∑ e ∈ range n, (nth p e : ℝ) * x ^ e = ev p x
  | [], n, _ => by simp [nth]
  | a :: p, 0, h => by simp at h
  | a :: p, n + 1, h => by
    have ih := ev_nth x p n (by simpa using h)
    rw [sum_range_succ', ev_cons, ← ih, mul_sum]
    simp only [nth, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun e _ => by ring

theorem tEval_rows (N : ℕ) (u v w : ℝ) : ∀ ts : Terms, short N ts = true →
    ∑ e3 ∈ range N, ∑ e2 ∈ range N, ev (row ts e2 e3) u * v ^ e2 * w ^ e3 = tEval ts u v w
  | [], _ => by simp [row, tEval]
  | (a, b, c) :: ts, h => by
    simp only [short, Bool.and_eq_true, Nat.ble_eq] at h
    rw [tEval, ← tEval_rows N u v w ts h.2.2, ← ev_nth v b N h.1, ← ev_nth w c N h.2.1]
    simp only [row, ev_add, ev_smul, add_mul, sum_add_distrib]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun e3 _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun e2 _ => ?_
    push_cast; ring

open CAP.Bernstein in
theorem agree_sound {P : Params} {Pp : ℕ} {ts : Terms} (h : agree P Pp ts = true) (u v w : ℝ) :
    pEval P Pp u v w = tEval ts u v w := by
  simp only [agree, Bool.and_eq_true] at h
  rw [← tEval_rows (P.n + 1) u v w ts h.1, pEval]
  refine sum_congr rfl fun e3 h3 => sum_congr rfl fun e2 h2 => ?_
  rw [← rowOk_sound P Pp u _ _ _ (allLt_sound (allLt_sound h.2 e3 (mem_range.mp h3)) e2 (mem_range.mp h2)), sum_mul, sum_mul]

open CAP.Bernstein in
/-- Positivity of a sum of products on a box. -/
theorem box_pos {P : Params} {Pp : ℕ} {T : Tree} {ts : Terms} (ck : check P Pp T = true) (ag : agree P Pp ts = true)
    (th : P.th = 1) {u v w : ℝ} (h1 : ((P.c1 : ℝ) - P.o1) / P.q1 ≤ u) (h1' : u ≤ ((P.c1 : ℝ) + P.w1 - P.o1) / P.q1)
    (h2 : ((P.c2 : ℝ) - P.o2) / P.q2 ≤ v) (h2' : v ≤ ((P.c2 : ℝ) + P.w2 - P.o2) / P.q2)
    (h3 : ((P.c3 : ℝ) - P.o3) / P.q3 ≤ w) (h3' : w ≤ ((P.c3 : ℝ) + P.w3 - P.o3) / P.q3) : 0 < tEval ts u v w :=
  agree_sound ag u v w ▸ (check_sound P Pp T ck u v w h1 h1' h2 h2' h3 h3').2 th

end

open Lean Elab Term in
/-- The value of a closed term, as a literal. -/
elab "lit% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let n ← unsafe Meta.evalExpr Nat (mkConst ``Nat) e
  return mkRawNatLit n

end P24.Plan
