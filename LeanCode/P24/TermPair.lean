import P24.TermTri
import P24.TermUni

/-! # The inequality of a pair of labels

The variable is the distance `s`, hence the product is `1 - s ^ 2 / 2`.  `pairEx` is the difference of `κ`, of `s` times
the pair function and of two weighted sums of squares. -/

noncomputable section
namespace P24.Term
open Finset Ex

/-- The same data for the factor `2 ^ (m + h)` of the products. -/
def Dat.up (D : Dat) (h : ℕ) : Dat :=
  { D with m := D.m + h, cp := fun a => Nat.mul (D.cp a) (Nat.pow 2 h), cn := fun a => Nat.mul (D.cn a) (Nat.pow 2 h),
           s := fun a => D.s a + h }

theorem Dat.up_f (D : Dat) (h a : ℕ) (u : ℝ) : (D.up h).f a u = D.f a u := by
  unfold Dat.f Dat.up
  simp only
  rw [show (Nat.mul (D.cp a) (Nat.pow 2 h) : ℕ) = D.cp a * 2 ^ h from rfl,
    show (Nat.mul (D.cn a) (Nat.pow 2 h) : ℕ) = D.cn a * 2 ^ h from rfl, pow_add, pow_add]
  push_cast
  field_simp

theorem Dat.up_R (D : Dat) (h a b : ℕ) (u v w : ℝ) : (D.up h).R a b u v w = D.R a b u v w := by
  unfold Dat.R Dat.R0 Dat.pf
  simp only [Dat.up_f]
  rfl
theorem Dat.up_P (D : Dat) (h e a : ℕ) (u : ℝ) : (D.up h).P e a u = D.P e a u := by
  unfold Dat.P
  simp only [Dat.up_f]
  rfl
theorem Dat.up_ShOk {D : Dat} (hs : D.ShOk) (h : ℕ) : (D.up h).ShOk := fun a => Nat.add_le_add_right (hs a) h

/-- numbers which all pairs have in common -/
structure Glob where
  /-- distances are multiplied by `2 ^ ms` -/
  ms : ℕ
  /-- the degree of the zonal polynomials -/
  Lz : ℕ
  /-- the inequality is multiplied by `2 ^ om` -/
  om : ℕ
  /-- the unit of all numbers is `1 / κ`; the penalty is `kp / κ` -/
  κ : ℕ
  kp : ℕ
  /-- the products of the reference family are `τ a / 2 ^ θ` -/
  θ : ℕ
  τ : ℕ → ℤ
  /-- `∑ l, ζ l a * P l t = ∑ j, zc a j * (1 - t) ^ j / 2 ^ Lz` -/
  zc : ℕ → ℕ → ℤ

structure Pr where
  a : ℕ
  a' : ℕ
  es : List ℕ
  bs : Bx
  l : ℤ
  f0 : ℕ
  c0 : ℕ → ℕ
  f1 : ℕ
  c1 : ℕ → ℕ

namespace Pr
variable (D : Dat) (g : Glob) (p : Pr)

/-- the pair function in the unit `1 / κ` -/
def H (t : ℝ) : ℝ :=
  (p.es.map fun e => D.P e p.a t).sum + (D.R 0 p.a 1 t t + D.R p.a 0 t 1 t + D.R p.a p.a t t 1 + D.R 0 p.a' 1 t t +
    D.R p.a' 0 t 1 t + D.R p.a' p.a' t t 1) + 2 * ((∑ j ∈ range (g.Lz + 1), (g.zc p.a j : ℝ) * (1 - t) ^ j) / 2 ^ g.Lz) +
    g.kp * (t - g.τ p.a / 2 ^ g.θ) ^ 2

def sharesEx (E : Dat) (T : Ex) : List ℕ → Ex
  | [] => n 0
  | e :: es => add (E.Sx e p.a T) (sharesEx E T es)

/-- all with the factor `2 ^ (10 M)`, `M = 2 ms + 1` -/
def polyEx (E : Dat) (T : Ex) : Ex :=
  let o := n (Nat.pow 2 E.m)
  add (p.sharesEx E T p.es) (add (add (add (add (add (E.Kx 0 p.a o T T) (E.Kx p.a 0 T o T)) (E.Kx p.a p.a T T o))
    (E.Kx 0 p.a' o T T)) (E.Kx p.a' 0 T o T)) (E.Kx p.a' p.a' T T o))

/-- `2 ^ (om)` times the pair function minus the constant, for `S = 2 ^ ms s` -/
def total (M : ℕ) (S : Ex) : Ex :=
  let Y := mul S S
  let T := sub (n (Nat.pow 2 M)) Y
  let W := sub (mul (n (Nat.pow 2 (Nat.sub g.θ M))) T) (iz (g.τ p.a))
  sub (add (add (mul (n (Nat.pow 2 (Nat.sub g.om (Nat.mul M 10)))) (p.polyEx (D.up (Nat.sub M D.m)) T))
    (mul (n (Nat.pow 2 (Nat.sub g.om (Nat.sub (Nat.add (Nat.mul M g.Lz) g.Lz) 1)))) (hor (fun j => iz (g.zc p.a j)) M Y g.Lz g.Lz)))
    (mul (n (Nat.mul g.kp (Nat.pow 2 (Nat.sub g.om (Nat.mul 2 g.θ))))) (mul W W))) (iz (p.l * 2 ^ g.om))

def squares : Ex :=
  add (mul (mul (n p.f0) (add (n 1) x)) (sq g.Lz (Nat.succ g.Lz) p.c0)) (mul (mul (n p.f1) (sub (n 1) x)) (sq g.Lz (Nat.succ g.Lz) p.c1))

def ex (L : Lay1) (w : ℕ) : Ex :=
  sub (sub (sub (n (Nat.mul g.κ (Nat.pow 2 (Nat.add g.om g.ms))))
    (mul (p.bs.ex x) (p.total D g (Nat.succ (Nat.mul 2 g.ms)) (p.bs.ex x)))) (p.squares g))
    (n (Nat.mul (Nat.succ L.D) (Nat.pow 2 (Nat.sub w 1))))

def ok (L : Lay1) (w : ℕ) : Bool :=
  Nat.blt 0 p.bs.r && Nat.ble D.m (Nat.succ (Nat.mul 2 g.ms)) && Nat.ble (Nat.succ (Nat.mul 2 g.ms)) g.θ &&
    Nat.ble (Nat.mul (Nat.succ (Nat.mul 2 g.ms)) 10) g.om && Nat.blt 0 g.Lz &&
    Nat.ble (Nat.add (Nat.mul (Nat.succ (Nat.mul 2 g.ms)) g.Lz) g.Lz) g.om &&
    Nat.ble (Nat.mul 2 g.θ) g.om && check1 L w (p.ex D g L w)

variable {D g p}

theorem val_shares {φ : Ex → ℝ} (hv : IsVal φ) {E : Dat} (hs : E.ShOk) {T : Ex} {t : ℝ} (hT : φ T = 2 ^ E.m * t) :
    ∀ es : List ℕ, φ (p.sharesEx E T es) = (2 ^ E.m) ^ 10 * (es.map fun e => E.P e p.a t).sum
  | [] => by rw [sharesEx, hv.n]; simp
  | e :: es => by
    rw [sharesEx, hv.add, Dat.val_Sx hv hs _ _ hT, val_shares hv hs hT es, List.map_cons, List.sum_cons]
    ring

theorem sound (hs : D.ShOk) {L : Lay1} {w : ℕ} (h : p.ok D g L w = true)
    {s : ℝ} (h0 : 0 < s) (hb : p.bs.mem g.ms s) : p.H D g (1 - s ^ 2 / 2) ≤ g.κ * s⁻¹ + p.l := by
  obtain ⟨k0, h8⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨k0, h7⟩ := Bool.and_eq_true_iff.mp k0
  obtain ⟨k0, h6⟩ := Bool.and_eq_true_iff.mp k0
  obtain ⟨k0, h5⟩ := Bool.and_eq_true_iff.mp k0
  obtain ⟨k0, h4⟩ := Bool.and_eq_true_iff.mp k0
  obtain ⟨k0, h3⟩ := Bool.and_eq_true_iff.mp k0
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp k0
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h3 := Nat.le_of_ble_eq_true h3
  replace h4 := Nat.le_of_ble_eq_true h4
  replace h5 := Nat.blt_eq.mp h5
  replace h6 := Nat.le_of_ble_eq_true h6
  replace h7 := Nat.le_of_ble_eq_true h7
  obtain ⟨x, hx, ex⟩ := Bx.coord (Nat.blt_eq.mp h1) hb
  obtain ⟨φ, hv, vx, vc⟩ : ∃ φ : Ex → ℝ, IsVal φ ∧ φ Ex.x = x ∧ |φ (p.ex D g L w)| ≤ ((L.D : ℝ) + 1) * 2 ^ (w - 1) :=
    ⟨val1 L.w0 x, isVal1 L.w0 x, val1_x L.w0 x, check1_sound h8 hx⟩
  have hS : φ (p.bs.ex Ex.x) = 2 ^ g.ms * s := by rw [Bx.ex_val hv, vx, ex]
  have hc := (abs_le.mp vc).1
  unfold Pr.ex at hc
  rw [hv.sub, hv.sub, hv.sub, hv.n, hv.n, show (Nat.mul (Nat.succ L.D) (Nat.pow 2 (Nat.sub w 1)) : ℕ) =
    (L.D + 1) * 2 ^ (w - 1) from rfl, hv.mul, hS,
    show (Nat.mul g.κ (Nat.pow 2 (Nat.add g.om g.ms)) : ℕ) = g.κ * 2 ^ (g.om + g.ms) from rfl] at hc
  push_cast at hc
  have hsq : 0 ≤ φ (p.squares g) := by
    unfold squares
    simp only [hv.add, hv.sub, hv.mul, hv.n, vx]
    have e0 := hv.sq g.Lz (Nat.succ g.Lz) p.c0
    have e1 := hv.sq g.Lz (Nat.succ g.Lz) p.c1
    have g1 : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
    have g2 : 0 ≤ 1 - x := by linarith [(abs_le.mp hx).2]
    push_cast
    positivity
  set M := Nat.succ (Nat.mul 2 g.ms) with hM
  have hM' : M = 2 * g.ms + 1 := rfl
  set t := 1 - s ^ 2 / 2 with ht
  have hY : φ (mul (p.bs.ex Ex.x) (p.bs.ex Ex.x)) = 2 ^ M * (1 - t) := by
    rw [hv.mul, hS, hM', pow_succ, mul_comm 2 g.ms, pow_mul, ht]; ring
  have hT : φ (sub (n (Nat.pow 2 M)) (mul (p.bs.ex Ex.x) (p.bs.ex Ex.x))) = 2 ^ M * t := by
    rw [hv.sub, hY, hv.n, show (Nat.pow 2 M : ℕ) = 2 ^ M from rfl]
    push_cast; ring
  have hEm : (D.up (Nat.sub M D.m)).m = M := by show D.m + (M - D.m) = M; omega
  have hEs := Dat.up_ShOk hs (Nat.sub M D.m)
  have hT' : φ (sub (n (Nat.pow 2 M)) (mul (p.bs.ex Ex.x) (p.bs.ex Ex.x))) = 2 ^ (D.up (Nat.sub M D.m)).m * t := by
    rw [hEm, hT]
  have ho : φ (n (Nat.pow 2 (D.up (Nat.sub M D.m)).m)) = 2 ^ (D.up (Nat.sub M D.m)).m * 1 := by
    rw [hv.n, mul_one, show (Nat.pow 2 (D.up (Nat.sub M D.m)).m : ℕ) = 2 ^ (D.up (Nat.sub M D.m)).m from rfl]
    push_cast; rfl
  have htot : φ (p.total D g M (p.bs.ex Ex.x)) = 2 ^ g.om * (p.H D g t - p.l) := by
    unfold total polyEx H
    simp only
    rw [hv.sub, hv.add, hv.add, hv.mul, hv.mul, hv.mul, hv.mul, hv.sub, hv.mul, hT, hv.add, val_shares hv hEs hT',
      hv.add, hv.add, hv.add, hv.add, hv.add, Dat.val_Kx hv hEs _ _ ho hT' hT',
      Dat.val_Kx hv hEs _ _ hT' ho hT', Dat.val_Kx hv hEs _ _ hT' hT' ho,
      Dat.val_Kx hv hEs _ _ ho hT' hT', Dat.val_Kx hv hEs _ _ hT' ho hT', Dat.val_Kx hv hEs _ _ hT' hT' ho,
      hEm, val_hor_full hv _ _ _ _ hY]
    simp only [hv.n, val_iz hv, Dat.up_R, Dat.up_P]
    rw [show (Nat.pow 2 (Nat.sub g.om (Nat.mul M 10)) : ℕ) = 2 ^ (g.om - M * 10) from rfl,
      show (Nat.pow 2 (Nat.sub g.om (Nat.sub (Nat.add (Nat.mul M g.Lz) g.Lz) 1)) : ℕ) = 2 ^ (g.om - (M * g.Lz + g.Lz - 1)) from rfl,
      show (Nat.mul g.kp (Nat.pow 2 (Nat.sub g.om (Nat.mul 2 g.θ))) : ℕ) = g.kp * 2 ^ (g.om - 2 * g.θ) from rfl,
      show (Nat.pow 2 (Nat.sub g.θ M) : ℕ) = 2 ^ (g.θ - M) from rfl]
    have p1 : (2 : ℝ) ^ g.om = 2 ^ (g.om - M * 10) * (2 ^ M) ^ 10 := by
      rw [← pow_mul, ← pow_add]; congr 1
      have : M * 10 ≤ g.om := h4
      omega
    have p2 : (2 : ℝ) ^ g.om * 2 = 2 ^ (g.om - (M * g.Lz + g.Lz - 1)) * (2 ^ M) ^ g.Lz * 2 ^ g.Lz := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ]; congr 1
      have : M * g.Lz + g.Lz ≤ g.om := h6
      omega
    have p3 : (2 : ℝ) ^ g.om = 2 ^ (g.om - 2 * g.θ) * (2 ^ g.θ) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1
      have : 2 * g.θ ≤ g.om := h7
      omega
    have p4 : (2 : ℝ) ^ g.θ = 2 ^ (g.θ - M) * 2 ^ M := by
      rw [← pow_add]; congr 1
      have : M ≤ g.θ := h3
      omega
    push_cast
    generalize (p.es.map fun e => D.P e p.a t).sum = A
    generalize D.R 0 p.a 1 t t = r1
    generalize D.R p.a 0 t 1 t = r2
    generalize D.R p.a p.a t t 1 = r3
    generalize D.R 0 p.a' 1 t t = r4
    generalize D.R p.a' 0 t 1 t = r5
    generalize D.R p.a' p.a' t t 1 = r6
    generalize (∑ j ∈ range (g.Lz + 1), (g.zc p.a j : ℝ) * (1 - t) ^ j) = Z
    have q3 : (2 : ℝ) ^ g.om * (t - g.τ p.a / 2 ^ g.θ) ^ 2 =
        2 ^ (g.om - 2 * g.θ) * ((2 ^ (g.θ - M) * (2 ^ M * t) - g.τ p.a) * (2 ^ (g.θ - M) * (2 ^ M * t) - g.τ p.a)) := by
      rw [← mul_assoc (2 ^ (g.θ - M)) (2 ^ M) t, ← p4, p3]
      field_simp
    have q2 : (2 : ℝ) ^ g.om * (2 * (Z / 2 ^ g.Lz)) = 2 ^ (g.om - (M * g.Lz + g.Lz - 1)) * ((2 ^ M) ^ g.Lz * Z) := by
      have : (2 : ℝ) ^ g.om * (2 * (Z / 2 ^ g.Lz)) = 2 ^ g.om * 2 * (Z / 2 ^ g.Lz) := by ring
      rw [this, p2]
      field_simp
    have q1 : (2 : ℝ) ^ g.om * (A + (r1 + r2 + r3 + r4 + r5 + r6)) =
        2 ^ (g.om - M * 10) * ((2 ^ M) ^ 10 * A + (2 ^ M) ^ 10 * (r1 + r2 + r3 + r4 + r5 + r6)) := by
      rw [p1]; ring
    linear_combination (norm := skip) -q1 - q2 - g.kp * q3
    ring
  rw [htot] at hc
  have hp : (0 : ℝ) < 2 ^ (g.om + g.ms) := by positivity
  have h9 : 0 ≤ (g.κ : ℝ) * 2 ^ (g.om + g.ms) - 2 ^ g.ms * s * (2 ^ g.om * (p.H D g t - p.l)) := by linarith
  have h10 : 0 ≤ (g.κ : ℝ) - s * (p.H D g t - p.l) := by
    refine nonneg_of_mul_nonneg_right (b := (g.κ : ℝ) - s * (p.H D g t - p.l)) (h9.trans_eq ?_) hp
    rw [pow_add]; ring
  have h11 : p.H D g t - p.l ≤ g.κ * s⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h0]; linarith
  linarith

end Pr
end P24.Term
