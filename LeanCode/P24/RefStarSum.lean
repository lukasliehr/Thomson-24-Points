import P24.RefStar

/-! The polynomial of one star: the pairs of the point `0` with the other points, and the multipliers, which vanish on
displacements of unit vectors. -/

namespace P24.Ref
open Finset
noncomputable section

variable {b c : ℝ}

/-! ## The data of a pair -/

theorem XR_eq (k : Fin 3) : XR b c k = xv b c k := by
  have s : scl realO b c = scale b c := by
    simp only [scl, realO, scale]; norm_num [sq, add_assoc]
  fin_cases k
  · exact s
  · show b * scl realO b c = b * scale b c
    rw [s]
  · show c * scl realO b c = c * scale b c
    rw [s]

theorem act_ix (h : Fin 24) (A : Fin 3 → ℝ) (a : Fin 3) :
    act h A a = (if neg h a then -1 else 1) * A ⟨ix h a, ix_lt h a⟩ := by
  rw [act, sum_eq_single ⟨ix h a, ix_lt h a⟩]
  · simp only [mat, if_true]; split <;> simp
  · intro k _ hk
    have : ix h a ≠ k := fun e => hk (Fin.ext e.symm)
    simp [mat, this]
  · intro n; exact absurd (mem_univ _) n

theorem sg_eq (q : Bool) (x : ℝ) : sg realO q x = (if q then -1 else 1) * x := by
  cases q <;> simp [sg, realO]

theorem rw3_eq (h : Fin 24) (a : Fin 3) : rw3 realO (XR b c) h a = act h (xv b c) a := by
  rw [rw3, sg_eq, act_ix, ← XR_eq]

theorem spr_eq (h : Fin 24) : spr realO (XR b c) h = sR b c h := by
  have e : spr realO (XR b c) h = XR b c (0 : Fin 3) * rw3 realO (XR b c) h (0 : Fin 3) +
    (XR b c (1 : Fin 3) * rw3 realO (XR b c) h (1 : Fin 3) + XR b c (2 : Fin 3) * rw3 realO (XR b c) h (2 : Fin 3)) := rfl
  rw [e, rw3_eq, rw3_eq, rw3_eq, XR_eq, XR_eq, XR_eq, sR, dot, Fin.sum_univ_three]; ring

/-- `1 / u²` for the chord `u` between the points `0` and `h`. -/
def rh (b c : ℝ) (h : Fin 24) : ℝ := (2 - 2 * sR b c h)⁻¹

theorem PR_rho (h : Fin 24) : (PR b c h).rho = rh b c h := by
  show ((2 : ℕ) - (2 : ℕ) * spr realO (XR b c) h : ℝ)⁻¹ = _
  rw [spr_eq, rh]; norm_num
theorem PR_e (h : Fin 24) : (PR b c h).e = rh b c h * sR b c h / 2 := by
  show (PR b c h).rho * spr realO (XR b c) h * ((2 : ℕ) : ℝ)⁻¹ = _
  rw [spr_eq, PR_rho]; norm_num; ring
theorem PR_om (h : Fin 24) : (PR b c h).om = (Real.sqrt (2 - 2 * sR b c h))⁻¹ := by
  show (Real.sqrt ((2 : ℕ) - (2 : ℕ) * spr realO (XR b c) h : ℝ))⁻¹ = _
  rw [spr_eq]; norm_num

theorem PR_al (h : Fin 24) (a : Fin 3) :
    (PR b c h).al a = rh b c h * (act h (xv b c) a - sR b c h * xv b c a) := by
  have e : (PR b c h).al a = (PR b c h).rho * (rw3 realO (XR b c) h a - spr realO (XR b c) h * XR b c a) := by
    fin_cases a <;> rfl
  rw [e, PR_rho, rw3_eq, spr_eq, XR_eq]
theorem PR_be (h : Fin 24) (a : Fin 3) :
    (PR b c h).be a = rh b c h * (act (inv h) (xv b c) a - sR b c h * xv b c a) := by
  have e : (PR b c h).be a = (PR b c h).rho * (rw3 realO (XR b c) (inv h) a - spr realO (XR b c) h * XR b c a) := by
    fin_cases a <;> rfl
  rw [e, PR_rho, rw3_eq, spr_eq, XR_eq]

theorem lin_al (h : Fin 24) (p : Fin 3 → ℝ) :
    lin (PR b c h).al p = rh b c h * (dot (act h (xv b c)) p - sR b c h * dot (xv b c) p) := by
  simp only [lin, PR_al, dot, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring
theorem lin_be (h : Fin 24) (p : Fin 3 → ℝ) :
    lin (PR b c h).be p = rh b c h * (dot (act (inv h) (xv b c)) p - sR b c h * dot (xv b c) p) := by
  simp only [lin, PR_be, dot, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mm_eq (P : PD ℝ) (h : Fin 24) (a d : Fin 3) : mm realO P h a d = P.rho * mat h a d := by
  by_cases e : ix h a = d
  · have : Nat.beq (ix h a) d = true := by rw [Nat.beq_eq]; exact e
    rw [mm, this, cond_true, sg_eq, mat, if_pos e]; split <;> simp
  · have : Nat.beq (ix h a) d = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact e
    rw [mm, this, cond_false, mat, if_neg e]; simp [realO]

theorem bl_eq (h : Fin 24) (p q : Fin 3 → ℝ) : bl (PR b c h) h p q = rh b c h * dot p (act h q) := by
  simp only [bl, mm_eq, PR_rho, dot, act, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sR_inv (h : Fin 24) : sR b c (inv h) = sR b c h := by
  rw [sR, act_inv, inv_inv', dot_comm]; rfl
theorem rh_inv (h : Fin 24) : rh b c (inv h) = rh b c h := by rw [rh, sR_inv, rh]

/-! ## One pair -/

/-- The half of the pair polynomial that belongs to the star of the first point. -/
def starA (al be m D q e : ℝ) : ℝ :=
  (3 / 2 * (al * be) + 1 / 2 * m) + (3 / 2 * al ^ 2 - e * D) +
  (75 / 32 * (al * m) + (7 / 64 - 75 / 32 * e) * (D * be) + 375 / 64 * (al ^ 2 * be)) +
  ((7 / 64 - 75 / 32 * e) * (D * al) + 125 / 64 * al ^ 3) +
  ((7 / 64 - 3 / 4 * e) * (D * m) - 197 / 32 * e * (D * al * be) + 197 / 64 * (al ^ 2 * m) + 5 * (al ^ 3 * be)) +
  (e * (3 / 8 * e - 7 / 64) * D ^ 2 - 197 / 64 * e * (al ^ 2 * D) + 5 / 4 * al ^ 4) +
  (3 / 8 * (1 / 2 * m ^ 2 + e ^ 2 * (D * q)) + 197 / 64 * (al * be * m - e * (D * be ^ 2)) +
      15 / 4 * (al ^ 2 * be ^ 2) - 7 / 64 * e * (D * q))

theorem starA_pair (al be m D q e : ℝ) :
    starA al be m D q e + starA be al m q D e = pairP (al + be) (m - e * (D + q)) ((D + q) / 2) := by
  unfold starA pairP; ring

def PA (b c : ℝ) (h : ℕ) (p q : Fin 3 → ℝ) : ℝ :=
  (PR b c h).om * starA (lin (PR b c h).al p) (lin (PR b c h).be q) (bl (PR b c h) h p q) (dot p p) (dot q q) (PR b c h).e

/-- The variables of a pair: displacements `p` of the point `0` and `q` of the point `h`. -/
def zP (b c : ℝ) (h : Fin 24) (p q : Fin 3 → ℝ) : ℝ :=
  rh b c h * (dot (act h (xv b c)) p + dot (act (inv h) (xv b c)) q - sR b c h * (dot (xv b c) p + dot (xv b c) q))
def wP (b c : ℝ) (h : Fin 24) (p q : Fin 3 → ℝ) : ℝ :=
  rh b c h * (dot p (act h q) - sR b c h * ((dot p p + dot q q) / 2))

theorem PA_symm (h : Fin 24) (p q : Fin 3 → ℝ) : PA b c h p q + PA b c (inv h) q p =
    (Real.sqrt (2 - 2 * sR b c h))⁻¹ * pairP (zP b c h p q) (wP b c h p q) ((dot p p + dot q q) / 2) := by
  have m : dot q (act (inv h) p) = dot p (act h q) := by rw [act_inv, inv_inv', dot_comm]
  rw [PA, PA, PR_om, PR_om, sR_inv, ← mul_add, lin_al, lin_be, bl_eq, lin_al, lin_be, bl_eq, PR_e, PR_e, sR_inv, rh_inv,
    inv_inv', m, starA_pair]
  congr 2
  · unfold zP; ring
  · unfold wP; ring

/-! ## The tensors -/

def con2 (T : Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) : ℝ := ∑ a, ∑ d, T a d * (p a * q d)
def con3 (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) : ℝ := ∑ a, ∑ d, ∑ e, T a d e * (p a * p d * q e)
def con4 (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (p r q : Fin 3 → ℝ) : ℝ :=
  ∑ a, ∑ f, ∑ d, ∑ e, T a f d e * (p a * p f * (r d * q e))

theorem con2_add (T S : Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) :
    con2 (fun a d => T a d + S a d) p q = con2 T p q + con2 S p q := by
  simp only [con2, add_mul, sum_add_distrib]
theorem con3_sub (T S : Fin 3 → Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) :
    con3 (fun a d e => T a d e - S a d e) p q = con3 T p q - con3 S p q := by
  simp only [con3, sub_mul, sum_sub_distrib]
theorem con3_add (T S : Fin 3 → Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) :
    con3 (fun a d e => T a d e + S a d e) p q = con3 T p q + con3 S p q := by
  simp only [con3, add_mul, sum_add_distrib]
theorem con4_add (T S : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (p r q : Fin 3 → ℝ) :
    con4 (fun a f d e => T a f d e + S a f d e) p r q = con4 T p r q + con4 S p r q := by
  simp only [con4, add_mul, sum_add_distrib]
theorem con2_sum (n : ℕ) (T : ℕ → Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) :
    con2 (fun a d => ∑ k ∈ range n, T k a d) p q = ∑ k ∈ range n, con2 (T k) p q := by
  induction n with
  | zero => simp [con2]
  | succ n ih => simp only [sum_range_succ, con2_add, ih]
theorem con3_sum (n : ℕ) (T : ℕ → Fin 3 → Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) :
    con3 (fun a d e => ∑ k ∈ range n, T k a d e) p q = ∑ k ∈ range n, con3 (T k) p q := by
  induction n with
  | zero => simp [con3]
  | succ n ih => simp only [sum_range_succ, con3_add, ih]
theorem con4_sum (n : ℕ) (T : ℕ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (p r q : Fin 3 → ℝ) :
    con4 (fun a f d e => ∑ k ∈ range n, T k a f d e) p r q = ∑ k ∈ range n, con4 (T k) p r q := by
  induction n with
  | zero => simp [con4]
  | succ n ih => simp only [sum_range_succ, con4_add, ih]

/-- The coefficients of the star of the point `0`. -/
def T2r (b c : ℝ) (k : Fin 24) (a d : Fin 3) : ℝ :=
  Fin.cases (motive := fun _ => ℝ)
    (∑ j ∈ range 23, t20 realO KR (PR b c (j + 1)) a d + m2 realO tabs.l tabs.e (XR b c) 0 a d)
    (fun j => t2h realO KR (PR b c (j + 1)) (j + 1) a d + m2 realO tabs.l tabs.e (XR b c) (j + 1) a d) k
def T3r (b c : ℝ) (k : Fin 24) (a d e : Fin 3) : ℝ :=
  Fin.cases (motive := fun _ => ℝ)
    (∑ j ∈ range 23, t30 realO KR (PR b c (j + 1)) a d e - m3 realO tabs.l 0 a d e)
    (fun j => t3h realO KR (PR b c (j + 1)) (j + 1) a d e - m3 realO tabs.l (j + 1) a d e) k
def T4r (b c : ℝ) (k : Fin 24) (a f d e : Fin 3) : ℝ :=
  Fin.cases (motive := fun _ => ℝ)
    (∑ j ∈ range 23, t40 realO KR (PR b c (j + 1)) a f d e + KR.qt * etO realO tabs.e 0 * dd realO KR a f d e)
    (fun j => t4h realO KR (PR b c (j + 1)) (j + 1) a f d e) k
def T5r (b c : ℝ) (k : Fin 24) (a f d e : Fin 3) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) 0
    (fun j => t4s realO KR (PR b c (j + 1)) (j + 1) a f d e +
      KR.qt * etO realO tabs.e (j + 1) * (dl realO a f * dl realO d e)) k

/-- The polynomial of the star of the point `0`, for the displacements `y k` in the coordinates of the points. -/
def star (b c : ℝ) (y : Fin 24 → Fin 3 → ℝ) : ℝ :=
  ∑ k, con2 (T2r b c k) (y 0) (y k) + ∑ k, con3 (T3r b c k) (y 0) (y k) + ∑ k, con4 (T4r b c k) (y 0) (y 0) (y k) +
    ∑ k, con4 (T5r b c k) (y 0) (y k) (y k)

/-- The part of the rotations. -/
def gau (b c : ℝ) (k : ℕ) (p q : Fin 3 → ℝ) : ℝ := con2 (fun a d => gkO realO (XR b c) k a d) p q

def Lk (k : ℕ) (q : Fin 3 → ℝ) : ℝ := ∑ d : Fin 3, elO realO tabs.l k d * q d

theorem con_m2 (k : ℕ) (p q : Fin 3 → ℝ) : con2 (fun a d => m2 realO tabs.l tabs.e (XR b c) k a d) p q =
    gau b c k p q - dot (xv b c) p * (2 * Lk k q + etO realO tabs.e k * dot (xv b c) q) := by
  have e (a d : Fin 3) : m2 realO tabs.l tabs.e (XR b c) k a d = gkO realO (XR b c) k a d -
      xv b c a * (2 * elO realO tabs.l k d + etO realO tabs.e k * xv b c d) := by
    rw [← XR_eq, ← XR_eq, m2]; simp [realO]
  simp only [e, gau, con2, Lk, dot, Fin.sum_univ_three]; ring
theorem con_m3 (k : ℕ) (p q : Fin 3 → ℝ) : con3 (fun a d e => m3 realO tabs.l k a d e) p q = dot p p * Lk k q := by
  have e (a d e : Fin 3) : m3 realO tabs.l k a d e = (if a = d then 1 else 0) * elO realO tabs.l k e := by
    rw [m3, dl_eq]; rfl
  simp only [e, con3, Lk, dot, Fin.sum_univ_three, Fin.isValue, if_true, Fin.reduceEq, if_false]; ring
theorem con_dd (t : ℝ) (p : Fin 3 → ℝ) : con4 (fun a f d e => KR.qt * t * dd realO KR a f d e) p p p =
    1 / 4 * t * dot p p ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, k8, -, k10⟩ := KR_eq
  simp only [con4, dd, dl_eq, k8, k10]
  simp only [realO, dot, Fin.sum_univ_three, Fin.isValue, if_true, Fin.reduceEq, if_false]
  ring
theorem con_dl (t : ℝ) (p q : Fin 3 → ℝ) : con4 (fun a f d e => KR.qt * t * (dl realO a f * dl realO d e)) p q q =
    1 / 4 * t * (dot p p * dot q q) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, k10⟩ := KR_eq
  simp only [con4, dl_eq, k10]
  simp only [dot, Fin.sum_univ_three, Fin.isValue, if_true, Fin.reduceEq, if_false]
  ring

theorem range_fin (f : ℕ → ℝ) : ∑ j ∈ range 23, f j = ∑ j : Fin 23, f j := (Fin.sum_univ_eq_sum_range f 23).symm

/-- The star polynomial is the sum of the pairs of the point `0`, up to the rotations. -/
theorem star_eq (y : Fin 24 → Fin 3 → ℝ) (hN : ∀ k, dot (xv b c) (y k) = -(dot (y k) (y k)) / 2) :
    star b c y = ∑ j : Fin 23, PA b c (j + 1) (y 0) (y j.succ) + ∑ k : Fin 24, gau b c k (y 0) (y k) := by
  have z2 : con2 (T2r b c 0) (y 0) (y 0) = ∑ j : Fin 23, con2 (fun a d => t20 realO KR (PR b c (j + 1)) a d) (y 0) (y 0) +
      con2 (fun a d => m2 realO tabs.l tabs.e (XR b c) 0 a d) (y 0) (y 0) := by
    rw [← range_fin (fun j => con2 (fun a d => t20 realO KR (PR b c (j + 1)) a d) (y 0) (y 0)), ← con2_sum, ← con2_add]; rfl
  have z3 : con3 (T3r b c 0) (y 0) (y 0) = ∑ j : Fin 23, con3 (fun a d e => t30 realO KR (PR b c (j + 1)) a d e) (y 0) (y 0) -
      con3 (fun a d e => m3 realO tabs.l 0 a d e) (y 0) (y 0) := by
    rw [← range_fin (fun j => con3 (fun a d e => t30 realO KR (PR b c (j + 1)) a d e) (y 0) (y 0)), ← con3_sum, ← con3_sub]; rfl
  have z4 : con4 (T4r b c 0) (y 0) (y 0) (y 0) =
      ∑ j : Fin 23, con4 (fun a f d e => t40 realO KR (PR b c (j + 1)) a f d e) (y 0) (y 0) (y 0) +
      con4 (fun a f d e => KR.qt * etO realO tabs.e 0 * dd realO KR a f d e) (y 0) (y 0) (y 0) := by
    rw [← range_fin (fun j => con4 (fun a f d e => t40 realO KR (PR b c (j + 1)) a f d e) (y 0) (y 0) (y 0)), ← con4_sum,
      ← con4_add]; rfl
  have z5 : con4 (T5r b c 0) (y 0) (y 0) (y 0) = 0 := by
    have : T5r b c 0 = fun _ _ _ _ => 0 := rfl
    rw [this]; simp [con4]
  have s2 (j : Fin 23) : con2 (T2r b c j.succ) (y 0) (y j.succ) =
      con2 (fun a d => t2h realO KR (PR b c (j + 1)) (j + 1) a d) (y 0) (y j.succ) +
      con2 (fun a d => m2 realO tabs.l tabs.e (XR b c) (j + 1) a d) (y 0) (y j.succ) := by rw [← con2_add]; rfl
  have s3 (j : Fin 23) : con3 (T3r b c j.succ) (y 0) (y j.succ) =
      con3 (fun a d e => t3h realO KR (PR b c (j + 1)) (j + 1) a d e) (y 0) (y j.succ) -
      con3 (fun a d e => m3 realO tabs.l (j + 1) a d e) (y 0) (y j.succ) := by rw [← con3_sub]; rfl
  have s4 (j : Fin 23) : con4 (T4r b c j.succ) (y 0) (y 0) (y j.succ) =
      con4 (fun a f d e => t4h realO KR (PR b c (j + 1)) (j + 1) a f d e) (y 0) (y 0) (y j.succ) := rfl
  have s5 (j : Fin 23) : con4 (T5r b c j.succ) (y 0) (y j.succ) (y j.succ) =
      con4 (fun a f d e => t4s realO KR (PR b c (j + 1)) (j + 1) a f d e) (y 0) (y j.succ) (y j.succ) +
      con4 (fun a f d e => KR.qt * etO realO tabs.e (j + 1) * (dl realO a f * dl realO d e)) (y 0) (y j.succ) (y j.succ) := by
    rw [← con4_add]; rfl
  simp only [star, Fin.sum_univ_succ (n := 23), z2, z3, z4, z5, s2, s3, s4, s5, con_m2, con_m3, con_dd, con_dl]
  have pa (j : Fin 23) : PA b c (j + 1) (y 0) (y j.succ) =
      con2 (fun a d => t2h realO KR (PR b c (j + 1)) (j + 1) a d) (y 0) (y j.succ) +
      con2 (fun a d => t20 realO KR (PR b c (j + 1)) a d) (y 0) (y 0) +
      con3 (fun a d e => t3h realO KR (PR b c (j + 1)) (j + 1) a d e) (y 0) (y j.succ) +
      con3 (fun a d e => t30 realO KR (PR b c (j + 1)) a d e) (y 0) (y 0) +
      con4 (fun a f d e => t4h realO KR (PR b c (j + 1)) (j + 1) a f d e) (y 0) (y 0) (y j.succ) +
      con4 (fun a f d e => t40 realO KR (PR b c (j + 1)) a f d e) (y 0) (y 0) (y 0) +
      con4 (fun a f d e => t4s realO KR (PR b c (j + 1)) (j + 1) a f d e) (y 0) (y j.succ) (y j.succ) := by
    simp only [con2, con3, con4, c2h, c20, c3h, c30, c4h, c40, c4s, PA, starA]; ring
  simp only [pa, sum_add_distrib, sum_sub_distrib, hN]
  have cancel : ∑ j : Fin 23, (-(dot (y 0) (y 0)) / 2 * (2 * Lk (j + 1) (y j.succ) +
      etO realO tabs.e (j + 1) * (-(dot (y j.succ) (y j.succ)) / 2))) =
      -∑ j : Fin 23, dot (y 0) (y 0) * Lk (j + 1) (y j.succ) +
      ∑ j : Fin 23, 1 / 4 * etO realO tabs.e (j + 1) * (dot (y 0) (y 0) * dot (y j.succ) (y j.succ)) := by
    rw [← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [cancel]
  simp only [Fin.val_succ, Fin.val_zero]
  ring

end
end P24.Ref
