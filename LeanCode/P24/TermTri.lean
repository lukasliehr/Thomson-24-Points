import P24.TermRoot

/-! # The inequality of a triple of labels

`triEx` is the difference of the shares, the rooted forms and the weighted squares; if all its coefficients are small,
the inequality of the triple follows on the box (`tri_sound`). -/

noncomputable section
namespace P24.Term
open Finset Ex
open scoped RealInnerProductSpace

/-- The interval `[(cp - cn - r) / 2 ^ m, (cp - cn + r) / 2 ^ m]`. -/
structure Bx where
  r : ℕ
  cp : ℕ
  cn : ℕ

def Bx.mem (b : Bx) (m : ℕ) (u : ℝ) : Prop := (b.cp : ℝ) - b.cn - b.r ≤ 2 ^ m * u ∧ 2 ^ m * u ≤ (b.cp : ℝ) - b.cn + b.r
/-- `r X + cp - cn` -/
def Bx.ex (b : Bx) (X : Ex) : Ex := sub (add (mul (n b.r) X) (n b.cp)) (n b.cn)

theorem Bx.ex_val {φ : Ex → ℝ} (hv : IsVal φ) (b : Bx) (X : Ex) : φ (b.ex X) = b.r * φ X + b.cp - b.cn := by
  unfold Bx.ex; rw [hv.sub, hv.add, hv.mul, hv.n, hv.n, hv.n]

theorem Bx.coord {b : Bx} {m : ℕ} (hr : 0 < b.r) {u : ℝ} (h : b.mem m u) :
    ∃ x : ℝ, |x| ≤ 1 ∧ (b.r : ℝ) * x + b.cp - b.cn = 2 ^ m * u := by
  have hr' : (0 : ℝ) < b.r := by exact_mod_cast hr
  refine ⟨(2 ^ m * u - b.cp + b.cn) / b.r, ?_, by field_simp; ring⟩
  rw [abs_le, le_div_iff₀ hr', div_le_iff₀ hr']
  constructor <;> linarith [h.1, h.2]

/-- The data of a triple `(0, a, b)`: boxes, numbers of the shares, factors and columns of the squares. -/
structure Tri where
  a : ℕ
  b : ℕ
  /-- the labels `a⁻¹`, `a⁻¹ b`, `b⁻¹`, `b⁻¹ a` -/
  a' : ℕ
  ab : ℕ
  b' : ℕ
  ba : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  bu : Bx
  bv : Bx
  bt : Bx
  f0 : ℕ
  c0 : ℕ → ℕ
  f1 : ℕ
  c1 : ℕ → ℕ
  f2 : ℕ
  c2 : ℕ → ℕ
  f3 : ℕ
  c3 : ℕ → ℕ
  f4 : ℕ
  c4 : ℕ → ℕ
  /-- number of the area polynomial, kind of the angle inequality and its squares -/
  ar : ℕ
  wt : ℕ
  f5 : ℕ
  c5 : ℕ → ℕ

namespace Tri
variable (D : Dat) (T : Tri)

def main (U V' W : Ex) : Ex :=
  sub (add (mul (n D.lA) (pol D.m V' W U (D.aL T.ar))) (add (add (D.Sx T.e1 T.a U) (D.Sx T.e2 T.b V')) (D.Sx T.e3 T.ab W)))
    (mul (n 2) (add (add (D.Kx T.a T.b U V' W) (D.Kx T.a' T.ab U W V')) (D.Kx T.b' T.ba V' W U)))
/-- `1 - X ^ 2` -/
def cap (X : Ex) : Ex := sub (n 1) (mul X X)
/-- `2 ^ (3 m)` times the Gram determinant -/
def det (U V' W : Ex) : Ex :=
  sub (add (n (Nat.pow 2 (Nat.mul 3 D.m))) (mul (n 2) (mul U (mul V' W))))
    (mul (n (Nat.pow 2 D.m)) (add (add (mul U U) (mul V' V')) (mul W W)))
/-- the angle inequalities, times `40 (2 ^ m) ^ 2` and `400 (2 ^ m) ^ 2` -/
def spoke (P Q O : Ex) : Ex :=
  sub (mul (n 3) (sub (n (Nat.pow 2 (Nat.succ (Nat.mul 2 D.m)))) (add (mul P P) (mul Q Q))))
    (mul (n 40) (sub (mul (n (Nat.pow 2 D.m)) O) (mul P Q)))
def ray (P Q O : Ex) : Ex :=
  sub (mul (n 181) (sub (n (Nat.pow 2 (Nat.succ (Nat.mul 2 D.m)))) (add (mul P P) (mul Q Q))))
    (mul (n 400) (sub (mul P Q) (mul (n (Nat.pow 2 D.m)) O)))
def wex (U V' W : Ex) : Ex := match T.wt with
  | 1 => spoke D U V' W
  | 2 => spoke D U W V'
  | 3 => ray D V' W U
  | _ => n 0
def WOk (u v w : ℝ) : Prop := match T.wt with
  | 1 => w - u * v ≤ 0.15 / 2 * (2 - u ^ 2 - v ^ 2)
  | 2 => v - u * w ≤ 0.15 / 2 * (2 - u ^ 2 - w ^ 2)
  | 3 => v * w - u ≤ 0.905 / 2 * (2 - v ^ 2 - w ^ 2)
  | _ => True
def squares (U V' W : Ex) : Ex :=
  add (mul (mul (n T.f5) (T.wex D U V' W)) (sq 4 35 T.c5)) (add (add (add (add (mul (n T.f0) (sq 5 56 T.c0)) (mul (mul (n T.f1) (cap x)) (sq 4 35 T.c1)))
    (mul (mul (n T.f2) (cap y)) (sq 4 35 T.c2))) (mul (mul (n T.f3) (cap z)) (sq 4 35 T.c3)))
    (mul (mul (n T.f4) (det D U V' W)) (sq 3 20 T.c4)))
def ex (L : Lay) (w : ℕ) : Ex :=
  sub (sub (T.main D (T.bu.ex x) (T.bv.ex y) (T.bt.ex z)) (T.squares D (T.bu.ex x) (T.bv.ex y) (T.bt.ex z)))
    (n (Nat.mul (CAP.Wsos.nmon L.D) (Nat.pow 2 (Nat.sub w 1))))
def ok (L : Lay) (w : ℕ) : Bool :=
  Nat.blt 0 T.bu.r && Nat.blt 0 T.bv.r && Nat.blt 0 T.bt.r && ((D.aL T.ar).all fun q => Nat.ble (q.2.1 + (q.2.2.1 + q.2.2.2)) 10) && check L w (T.ex D L w)

/-- the inequality of the triple -/
def Holds (u v w : ℝ) : Prop :=
  2 * (D.R T.a T.b u v w + D.R T.a' T.ab u w v + D.R T.b' T.ba v w u) ≤
    D.lA * polR (D.aL T.ar) v w u + (D.P T.e1 T.a u + D.P T.e2 T.b v + D.P T.e3 T.ab w)

variable {D T}

theorem val_cap {φ : Ex → ℝ} (hv : IsVal φ) (X : Ex) (h : |φ X| ≤ 1) : 0 ≤ φ (cap X) := by
  unfold cap
  rw [hv.sub, hv.mul, hv.n]
  have := abs_le.mp h
  push_cast
  nlinarith

theorem val_wex {φ : Ex → ℝ} (hv : IsVal φ) {U V' W : Ex} {u v w : ℝ} (hU : φ U = 2 ^ D.m * u) (hV : φ V' = 2 ^ D.m * v)
    (hW : φ W = 2 ^ D.m * w) (h : T.WOk u v w) : 0 ≤ φ (T.wex D U V' W) := by
  have p : (0 : ℝ) ≤ (2 ^ D.m) ^ 2 := by positivity
  have e : ((Nat.pow 2 (Nat.succ (Nat.mul 2 D.m)) : ℕ) : ℝ) = 2 * (2 ^ D.m) ^ 2 := by
    rw [show (Nat.pow 2 (Nat.succ (Nat.mul 2 D.m)) : ℕ) = 2 ^ (2 * D.m + 1) from rfl]
    push_cast; ring
  have e' : ((Nat.pow 2 D.m : ℕ) : ℝ) = 2 ^ D.m := by
    rw [show (Nat.pow 2 D.m : ℕ) = 2 ^ D.m from rfl]; push_cast; rfl
  unfold WOk at h
  unfold wex
  split at h
  · simp only [spoke, hv.sub, hv.add, hv.mul, hv.n, hU, hV, hW, e, e']
    have := mul_nonneg p (sub_nonneg.mpr h)
    push_cast; linarith
  · simp only [spoke, hv.sub, hv.add, hv.mul, hv.n, hU, hV, hW, e, e']
    have := mul_nonneg p (sub_nonneg.mpr h)
    push_cast; linarith
  · simp only [ray, hv.sub, hv.add, hv.mul, hv.n, hU, hV, hW, e, e']
    have := mul_nonneg p (sub_nonneg.mpr h)
    push_cast; linarith
  · rw [hv.n]; simp

theorem sound (hs : D.ShOk) {L : Lay} {w : ℕ} (hi : CAP.Wsos.LayoutInj L.D L.k1 L.k2) (h : T.ok D L w = true)
    {u v t : ℝ} (hu : T.bu.mem D.m u) (hvm : T.bv.mem D.m v) (ht : T.bt.mem D.m t)
    (hg : 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) (hw : T.WOk u v t) : T.Holds D u v t := by
  obtain ⟨h0, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h0, h5⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h0, h3⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨x, hx, ex⟩ := Bx.coord (Nat.blt_eq.mp h1) hu
  obtain ⟨y, hy, ey⟩ := Bx.coord (Nat.blt_eq.mp h2) hvm
  obtain ⟨z, hz, ez⟩ := Bx.coord (Nat.blt_eq.mp h3) ht
  obtain ⟨φ, hv, vx, vy, vz, vc⟩ : ∃ φ : Ex → ℝ, IsVal φ ∧ φ Ex.x = x ∧ φ Ex.y = y ∧ φ Ex.z = z ∧
      |φ (T.ex D L w)| ≤ (CAP.Wsos.nmon L.D : ℝ) * 2 ^ (w - 1) :=
    ⟨fun e => val L e x y z, isVal L x y z, val_x L x y z, val_y L x y z, val_z L x y z, check_sound hi h4 hx hy hz⟩
  have hU : φ (T.bu.ex Ex.x) = 2 ^ D.m * u := by rw [Bx.ex_val hv, vx, ex]
  have hV : φ (T.bv.ex Ex.y) = 2 ^ D.m * v := by rw [Bx.ex_val hv, vy, ey]
  have hW : φ (T.bt.ex Ex.z) = 2 ^ D.m * t := by rw [Bx.ex_val hv, vz, ez]
  have hc := (abs_le.mp vc).1
  unfold Tri.ex at hc
  rw [hv.sub, hv.sub, hv.n, show (Nat.mul (CAP.Wsos.nmon L.D) (Nat.pow 2 (Nat.sub w 1)) : ℕ) =
    CAP.Wsos.nmon L.D * 2 ^ (w - 1) from rfl] at hc
  push_cast at hc
  have hsq : 0 ≤ φ (T.squares D (T.bu.ex Ex.x) (T.bv.ex Ex.y) (T.bt.ex Ex.z)) := by
    unfold squares
    simp only [hv.add, hv.mul, hv.n]
    have e0 := hv.sq 5 56 T.c0
    have e1 := hv.sq 4 35 T.c1
    have e2 := hv.sq 4 35 T.c2
    have e3 := hv.sq 4 35 T.c3
    have e4 := hv.sq 3 20 T.c4
    have e5 := hv.sq 4 35 T.c5
    have g5 := val_wex hv hU hV hW hw
    have g1 := val_cap hv Ex.x (by rw [vx]; exact hx)
    have g2 := val_cap hv Ex.y (by rw [vy]; exact hy)
    have g3 := val_cap hv Ex.z (by rw [vz]; exact hz)
    have g4 : 0 ≤ φ (det D (T.bu.ex Ex.x) (T.bv.ex Ex.y) (T.bt.ex Ex.z)) := by
      unfold det
      simp only [hv.add, hv.sub, hv.mul, hv.n, hU, hV, hW]
      have : (0 : ℝ) ≤ (2 ^ D.m) ^ 3 * (1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) := by positivity
      refine this.trans_eq ?_
      rw [show (Nat.pow 2 (Nat.mul 3 D.m) : ℕ) = 2 ^ (3 * D.m) from rfl, show (Nat.pow 2 D.m : ℕ) = 2 ^ D.m from rfl,
        mul_comm 3 D.m, pow_mul]
      push_cast; ring
    positivity
  have hm : 0 ≤ φ (T.main D (T.bu.ex Ex.x) (T.bv.ex Ex.y) (T.bt.ex Ex.z)) := by linarith
  unfold main at hm
  rw [hv.sub, hv.add, hv.mul, hv.n, val_pol hv D.m hV hW hU _ h5, hv.add, hv.add, hv.mul, hv.add, hv.add, hv.n, Dat.val_Sx hv hs _ _ hU, Dat.val_Sx hv hs _ _ hV,
    Dat.val_Sx hv hs _ _ hW, Dat.val_Kx hv hs _ _ hU hV hW, Dat.val_Kx hv hs _ _ hU hW hV,
    Dat.val_Kx hv hs _ _ hV hW hU] at hm
  have hp : (0 : ℝ) < (2 ^ D.m) ^ 10 := by positivity
  unfold Holds
  by_contra hn
  have := mul_lt_mul_of_pos_left (not_le.mp hn) hp
  push_cast at hm
  linarith

end Tri
end P24.Term
