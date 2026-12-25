import P24.TermEx

/-! # The rooted forms and the shares as polynomial expressions

`Dat` holds the numbers of the certificate.  All products of points occur as `2 ^ m u`; the features of the label `a`
are the powers of `(2 ^ m u - c a) / 2 ^ s a`. -/

namespace P24.Term
open CAP Finset

/-- numbers of the certificate -/
structure Dat where
  /-- products are multiplied by `2 ^ m` -/
  m : ℕ
  /-- width of an entry of the Gram matrices, and their packed values for `k = 0, …, 5` -/
  wG : ℕ
  G : ℕ → ℕ
  /-- width of a coefficient of the shares, the shares of the edge number `e` -/
  wS : ℕ
  S : ℕ → ℕ
  /-- the features: centre `cp - cn` and factor `2 ^ s` for the label `a` -/
  cp : ℕ → ℕ
  cn : ℕ → ℕ
  s : ℕ → ℕ
  /-- the approximate forces: width of a coefficient, packed coefficients for the label `a`; weights of the labels -/
  wF : ℕ
  Fp : ℕ → ℕ
  la : ℕ → ℤ
  /-- the areas: the multiplier and the lower polynomials, `(c, i, j, k)` stands for `c u ^ i v ^ j w ^ k` -/
  lA : ℕ
  aL : ℕ → List (ℤ × ℕ × ℕ × ℕ)
  /-- the conditional forces: width of a coefficient, packed coefficients for the label `a`; the slot `9 j + i` with `j ≤ 2`, `i ≤ 8 - j` belongs to
  `f 1 v ^ j * f a u ^ i` -/
  wQ : ℕ := 1
  Cq : ℕ → ℕ := fun _ => 0x7ffffff

namespace Ex

/-- a slot of width `w` of `N`, minus `2 ^ (w - 1)` -/
def dig (w N i : ℕ) : Ex := sub (n (Nat.land (Nat.shiftRight N (Nat.mul w i)) (mask w))) (n (Nat.pow 2 (Nat.sub w 1)))
noncomputable def digR (w N i : ℕ) : ℝ := ((N >>> (w * i) &&& mask w : ℕ) : ℝ) - 2 ^ (w - 1)

/-- `∑ i ≤ j, c (N - i) (2 ^ m) ^ i F ^ (j - i)` -/
def hor (c : ℕ → Ex) (m : ℕ) (F : Ex) (N : ℕ) : ℕ → Ex
  | 0 => c N
  | j + 1 => add (mul (hor c m F N j) F) (mul (n (Nat.pow 2 (Nat.mul m (Nat.succ j)))) (c (Nat.sub N (Nat.succ j))))

/-- an integer -/
def iz (c : ℤ) : Ex := sub (n c.toNat) (n (-c).toNat)

/-- powers, and a polynomial in three variables, multiplied by `(2 ^ m) ^ 10` -/
def pw (X : Ex) : ℕ → Ex
  | 0 => n 1
  | i + 1 => mul (pw X i) X
def pol (m : ℕ) (U V' W : Ex) : List (ℤ × ℕ × ℕ × ℕ) → Ex
  | [] => n 0
  | q :: l => add (mul (mul (iz q.1) (n (Nat.pow 2 (Nat.mul m (Nat.sub 10 (Nat.add q.2.1 (Nat.add q.2.2.1 q.2.2.2)))))))
      (mul (pw U q.2.1) (mul (pw V' q.2.2.1) (pw W q.2.2.2)))) (pol m U V' W l)
noncomputable def polR (l : List (ℤ × ℕ × ℕ × ℕ)) (u v w : ℝ) : ℝ := (l.map fun q => (q.1 : ℝ) * u ^ q.2.1 * v ^ q.2.2.1 * w ^ q.2.2.2).sum

variable {φ : Ex → ℝ} (hv : IsVal φ)
include hv

theorem val_pw (X : Ex) : ∀ i, φ (pw X i) = φ X ^ i
  | 0 => by rw [pw, hv.n]; simp
  | i + 1 => by rw [pw, hv.mul, val_pw X i, pow_succ]

theorem val_iz (c : ℤ) : φ (iz c) = c := by
  unfold iz
  rw [hv.sub, hv.n, hv.n]
  have := Int.toNat_sub_toNat_neg c
  exact_mod_cast congrArg (fun i : ℤ => (i : ℝ)) this

theorem val_pol (m : ℕ) {U V' W : Ex} {u v w : ℝ} (hU : φ U = 2 ^ m * u) (hV : φ V' = 2 ^ m * v) (hW : φ W = 2 ^ m * w) :
    ∀ l : List (ℤ × ℕ × ℕ × ℕ), (l.all fun q => Nat.ble (q.2.1 + (q.2.2.1 + q.2.2.2)) 10) = true →
      φ (pol m U V' W l) = (2 ^ m) ^ 10 * polR l u v w
  | [], _ => by simp [pol, polR, hv.n]
  | q :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 := Nat.le_of_ble_eq_true h.1
    have ih := val_pol m hU hV hW l h.2
    have e : ((Nat.pow 2 (Nat.mul m (Nat.sub 10 (Nat.add q.2.1 (Nat.add q.2.2.1 q.2.2.2)))) : ℕ) : ℝ) * ((2 ^ m) ^ q.2.1 * ((2 ^ m) ^ q.2.2.1 * (2 ^ m) ^ q.2.2.2)) = (2 ^ m) ^ 10 := by
      rw [show (Nat.pow 2 (Nat.mul m (Nat.sub 10 (Nat.add q.2.1 (Nat.add q.2.2.1 q.2.2.2)))) : ℕ) =
        2 ^ (m * (10 - (q.2.1 + (q.2.2.1 + q.2.2.2)))) from rfl]
      push_cast
      rw [pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    rw [pol, hv.add, hv.mul, hv.mul, hv.mul, hv.mul, hv.n, val_iz hv, val_pw hv, val_pw hv, val_pw hv, ih, hU, hV, hW, mul_pow, mul_pow,
      mul_pow]
    unfold polR
    rw [List.map_cons, List.sum_cons, mul_add, ← e]
    ring

theorem val_dig (w N i : ℕ) : φ (dig w N i) = digR w N i := by
  unfold dig digR
  rw [hv.sub, hv.n, hv.n]
  congr 1
  exact Nat.cast_pow 2 (w - 1)

theorem val_hor (c : ℕ → Ex) (m : ℕ) (F : Ex) (N : ℕ) : ∀ j, φ (hor c m F N j) =
    ∑ i ∈ range (j + 1), φ (c (N - i)) * (2 ^ m) ^ i * φ F ^ (j - i)
  | 0 => by simp [hor]
  | j + 1 => by
    rw [hor, hv.add, hv.mul, hv.mul, val_hor c m F N j, sum_range_succ _ (j + 1), sum_mul, hv.n]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have : j + 1 - i = j - i + 1 := by have := mem_range.mp hi; omega
      rw [this, pow_succ]; ring
    · rw [show (Nat.pow 2 (Nat.mul m (Nat.succ j)) : ℕ) = 2 ^ (m * (j + 1)) from rfl, Nat.sub_self, pow_zero, mul_one,
        mul_comm, show Nat.sub N (Nat.succ j) = N - (j + 1) from rfl, ← pow_mul]
      push_cast
      rfl

/-- all coefficients: `F = 2 ^ m f` -/
theorem val_hor_full (c : ℕ → Ex) (m : ℕ) (F : Ex) (N : ℕ) {f : ℝ} (hF : φ F = 2 ^ m * f) :
    φ (hor c m F N N) = (2 ^ m) ^ N * ∑ i ∈ range (N + 1), φ (c i) * f ^ i := by
  rw [val_hor hv, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := by have := mem_range.mp hi; omega
  have e1 : N - (N + 1 - 1 - i) = i := by omega
  have e2 : N + 1 - 1 - i = N - i := by omega
  rw [e1, e2, hF, mul_pow]
  have : (2 ^ m : ℝ) ^ N = (2 ^ m) ^ (N - i) * (2 ^ m) ^ i := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

end Ex

namespace Dat
open Ex
variable (D : Dat)

/-- the feature coordinate of the label `a` at the product `u`, times `2 ^ m` -/
def F (a : ℕ) (U : Ex) : Ex := mul (n (Nat.pow 2 (Nat.sub D.m (D.s a)))) (sub (add U (n (D.cn a))) (n (D.cp a)))
noncomputable def f (a : ℕ) (u : ℝ) : ℝ := (2 ^ D.m * u + D.cn a - D.cp a) / 2 ^ D.s a

/-- the entry `((a, p), (b, q))` of the Gram matrix `k`, `p, q ≤ 5 - k` -/
def ix (k a p b q : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul a (Nat.sub 6 k)) p) (Nat.mul (Nat.mul 24 (Nat.sub 6 k)) (Nat.add (Nat.mul b (Nat.sub 6 k)) q))
noncomputable def g (k a p b q : ℕ) : ℝ := digR D.wG (D.G k) (ix k a p b q)

def M (k a b : ℕ) (U V : Ex) : Ex :=
  hor (fun q => hor (fun p => dig D.wG (D.G k) (ix k a p b q)) D.m (D.F a U) (Nat.sub 5 k) (Nat.sub 5 k)) D.m (D.F b V)
    (Nat.sub 5 k) (Nat.sub 5 k)

/-- `2 ^ (2 m) (w - u v)` and `2 ^ (4 m) (1 - u ^ 2) (1 - v ^ 2)` -/
def qa (U V W : Ex) : Ex := sub (mul (n (Nat.pow 2 D.m)) W) (mul U V)
def qh (U : Ex) : Ex := sub (n (Nat.pow 2 (Nat.mul 2 D.m))) (mul U U)
def qb (U V : Ex) : Ex := mul (D.qh U) (D.qh V)

/-- the kernels, times `2 ^ (2 m k)` -/
def q (A B : Ex) : ℕ → Ex
  | 0 => n 1
  | 1 => A
  | 2 => sub (mul (n 2) (mul A A)) B
  | 3 => mul A (sub (mul (n 4) (mul A A)) (mul (n 3) B))
  | 4 => add (mul (mul (n 8) (mul A A)) (sub (mul A A) B)) (mul B B)
  | _ => mul A (add (mul (mul (n 4) (mul A A)) (sub (mul (n 4) (mul A A)) (mul (n 5) B))) (mul (n 5) (mul B B)))

/-- the positive part of the rooted form at the labels `a`, `b`, times `2 ^ (10 m)` -/
def Kx0 (a b : ℕ) (U V W : Ex) : Ex :=
  let A := D.qa U V W
  let B := D.qb U V
  add (add (add (add (add (D.M 0 a b U V) (mul (q A B 1) (D.M 1 a b U V))) (mul (q A B 2) (D.M 2 a b U V)))
    (mul (q A B 3) (D.M 3 a b U V))) (mul (q A B 4) (D.M 4 a b U V))) (mul (q A B 5) (D.M 5 a b U V))

/-- the approximate force at the label `a`, times `2 ^ (8 m)` -/
def Px (a : ℕ) (U : Ex) : Ex := hor (fun i => dig D.wF (D.Fp a) i) D.m (D.F a U) 8 8
/-- the conditional force at the label `a` with the weight at the label 1, times `2 ^ (8 m)` -/
def Cx (a : ℕ) (U V : Ex) : Ex :=
  add (mul (add (mul (hor (fun i => dig D.wQ (D.Cq a) (Nat.add 18 i)) D.m (D.F a U) 6 6) (D.F 1 V))
    (hor (fun i => dig D.wQ (D.Cq a) (Nat.add 9 i)) D.m (D.F a U) 7 7)) (D.F 1 V)) (hor (fun i => dig D.wQ (D.Cq a) i) D.m (D.F a U) 8 8)
/-- `A + B` if `c` holds, else `A` -/
def addIf (c : Bool) (A B : Ex) : Ex := cond c (add A B) A
/-- the rooted form with the tangential forces -/
def Kx (a b : ℕ) (U V W : Ex) : Ex :=
  add (D.Kx0 a b U V W) (mul (D.qa U V W) (addIf (Nat.beq a 1) (addIf (Nat.beq b 1)
    (add (mul (iz (D.la b)) (D.Px a U)) (mul (iz (D.la a)) (D.Px b V))) (D.Cx a U V)) (D.Cx b V U)))

/-- the share number `e` at a product with the label `a`, times `2 ^ (10 m)` -/
def Sx (e a : ℕ) (U : Ex) : Ex :=
  hor (fun i => dig D.wS (D.S e) i) D.m (D.F a U) 10 10

end Dat

end P24.Term
