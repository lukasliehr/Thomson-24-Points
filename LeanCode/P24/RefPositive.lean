import P24.RefSos

/-! Positivity of the sum of the star polynomials for small displacements (C04 of the plan). -/

namespace P24.Ref
open Finset CAP
noncomputable section

variable {b c : ℝ}

/-! ## The tables -/

theorem T2_tb (h : Critical b c) (k : Fin 24) (a d : Fin 3) : |T2r b c k a d - tb tabs.t2 (9 * k + (3 * a + d))| ≤ eps := by
  refine Fin.cases ?_ (fun j => ?_) k
  · have t := (tab_zero h a d 0 0).1
    rw [show 9 * ((0 : Fin 24) : ℕ) + (3 * (a : ℕ) + d) = 3 * a + d by simp]; exact t
  · exact (tab_site h j.isLt a d 0 0).1
theorem T3_tb (h : Critical b c) (k : Fin 24) (a d e : Fin 3) :
    |T3r b c k a d e - tb tabs.t3 (27 * k + (9 * a + (3 * d + e)))| ≤ eps := by
  refine Fin.cases ?_ (fun j => ?_) k
  · have t := (tab_zero h a d e 0).2.1
    rw [show 27 * ((0 : Fin 24) : ℕ) + (9 * (a : ℕ) + (3 * d + e)) = 9 * a + (3 * d + e) by simp]; exact t
  · exact (tab_site h j.isLt a d e 0).2.1
theorem T4_tb (h : Critical b c) (k : Fin 24) (a f d e : Fin 3) :
    |T4r b c k a f d e - tb tabs.t4 (81 * k + (27 * a + (9 * f + (3 * d + e))))| ≤ eps := by
  refine Fin.cases ?_ (fun j => ?_) k
  · have t := (tab_zero h a d e f).2.2
    rw [show 81 * ((0 : Fin 24) : ℕ) + (27 * (a : ℕ) + (9 * f + (3 * d + e))) = 27 * a + (9 * f + (3 * d + e)) by simp]; exact t
  · exact (tab_site h j.isLt a d e f).2.2.1
theorem T5_tb (h : Critical b c) {k : Fin 24} (hk : k ≠ 0) (a f d e : Fin 3) :
    |T5r b c k a f d e - tb tabs.t5 (81 * k + (27 * a + (9 * f + (3 * d + e))))| ≤ eps := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
  exact (tab_site h j.isLt a d e f).2.2.2

theorem sl_tb (T i : ℕ) : (sl56 T i : ℝ) = tb T i * 2 ^ 40 + 2 ^ 55 := by unfold tb; ring

theorem beq_iff {n : ℕ} (a b : Fin n) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, ← Bool.not_eq_true, Nat.beq_eq]; exact fun e => h (Fin.ext e)

/-! ## Quadratic part -/

/-- `μ`, the reserve. -/
def mu : ℝ := 1 / 2 ^ 9

def lam (k : Fin 24) (a d : Fin 3) : ℝ := ∑ g, Gz (iv g a) (iv (mul g k) d)
def E2 (b c : ℝ) (x : Fin 24 × Fin 3 × Fin 3) : ℝ :=
  T2r b c x.1 x.2.1 x.2.2 / 2 - (if x.1 = 0 ∧ x.2.1 = x.2.2 then mu else 0) - lam x.1 x.2.1 x.2.2 / 2 ^ 22

theorem two_check (k : Fin 24) (a d : Fin 3) :
    |lam k a d * 2 ^ 20 + (if k = 0 ∧ a = d then (2:ℝ) ^ 33 else 0) -
      (tb tabs.t2 (9 * k + (3 * a + d)) + tb tabs.t2 (9 * inv k + (3 * d + a))) * 2 ^ 40| ≤ 5278440 := by
  have t := nearN_sound (allB3 (allB3 (allB_sound two_ok k.isLt) a) d)
  have s : ((sumN 24 fun g => entG gramRows (vr g a) (vr (mulN g k) d) : ℕ) : ℝ) = lam k a d + 24 * 2 ^ 22 := by
    rw [sumN_eq, ← Fin.sum_univ_eq_sum_range fun g => entG gramRows (vr g a) (vr (mulN g k) d), Nat.cast_sum]
    have e (g : Fin 24) : (entG gramRows (vr g a) (vr (mulN g k) d) : ℝ) = Gz (iv g a) (iv (mul g k) d) + 2 ^ 22 :=
      ent_vv g (mul g k) a d
    simp only [e, sum_add_distrib, lam, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have q : ((cond (Nat.beq k 0 && Nat.beq a d) 8589934592 0 : ℕ) : ℝ) = if k = 0 ∧ a = d then (2:ℝ) ^ 33 else 0 := by
    have k0 : Nat.beq k 0 = decide (k = 0) := beq_iff k 0
    rw [k0, beq_iff a d]
    by_cases h1 : k = 0 <;> by_cases h2 : a = d <;> simp [h1, h2]  <;> norm_num
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, s, q, sl_tb] at t
  refine le_trans (le_of_eq ?_) (t.trans (le_of_eq (by norm_num)))
  congr 1
  have i : invN k = (inv k : ℕ) := rfl
  rw [i]; push_cast; ring

def p2 : Equiv.Perm (Fin 24 × Fin 3 × Fin 3) :=
  ⟨fun x => (inv x.1, x.2.2, x.2.1), fun x => (inv x.1, x.2.2, x.2.1),
    fun x => by simp only [inv_inv'], fun x => by simp only [inv_inv']⟩

theorem abs2 {x y z u v d e : ℝ} (h1 : |x| ≤ d) (h2 : |y| ≤ d) (h3 : |u| ≤ e) (h4 : |v| ≤ e)
    (h : z = u + v - (x + y)) : |z| ≤ 2 * d + 2 * e := by
  rw [h]
  have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3; have := abs_le.mp h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Error of the comparison of the quadratic parts. -/
def e2 : ℝ := 5278440 / 2 ^ 42 + 1 / 2 ^ 41

theorem two_bound (h : Critical b c) (x : Fin 24 × Fin 3 × Fin 3) : |E2 b c x + E2 b c (p2 x)| ≤ 2 * e2 := by
  obtain ⟨k, a, d⟩ := x
  have c1 := two_check k a d
  have c2 := two_check (inv k) d a
  have t1 := T2_tb h k a d
  have t2 := T2_tb h (inv k) d a
  rw [inv_inv'] at c2
  simp only [E2, p2, Equiv.coe_fn_mk]
  have z : (inv k = 0 ∧ d = a) ↔ (k = 0 ∧ a = d) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.symm⟩
      rw [← inv_inv' k, h1, inv_zero']
    · rintro ⟨rfl, h2⟩; exact ⟨inv_zero', h2.symm⟩
  simp only [z] at c2 ⊢
  have m : (if k = 0 ∧ a = d then mu else 0) = (if k = 0 ∧ a = d then (2:ℝ) ^ 33 else 0) / 2 ^ 42 := by
    split <;> norm_num [mu]
  rw [m]
  obtain ⟨c1a, c1b⟩ := abs_le.mp c1
  obtain ⟨c2a, c2b⟩ := abs_le.mp c2
  obtain ⟨t1a, t1b⟩ := abs_le.mp t1
  obtain ⟨t2a, t2b⟩ := abs_le.mp t2
  generalize (if k = 0 ∧ a = d then (2:ℝ) ^ 33 else 0) = w at *
  unfold eps at t1a t1b t2a t2b
  unfold e2
  refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num at * <;> linarith

section
variable (y : Fin 24 → Fin 3 → ℝ)

theorem E2_sum : ∑ x, E2 b c x * N2 y x.1 x.2.1 x.2.2 = B2 b c y / 2 - mu * ms y - LLs y / 2 ^ 22 := by
  have m : ∑ x : Fin 24 × Fin 3 × Fin 3, (if x.1 = 0 ∧ x.2.1 = x.2.2 then mu else 0) * N2 y x.1 x.2.1 x.2.2 = mu * ms y := by
    simp only [Fintype.sum_prod_type]
    rw [sum_eq_single 0]
    · simp only [true_and, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum]
      congr 1
      simp only [N2, mul_one', ms, dot]
      rw [sum_comm]
    · intro k _ hk; simp [hk]
    · intro n; exact absurd (mem_univ _) n
  have t : ∑ x : Fin 24 × Fin 3 × Fin 3, T2r b c x.1 x.2.1 x.2.2 / 2 * N2 y x.1 x.2.1 x.2.2 = B2 b c y / 2 := by
    simp only [B2, Fintype.sum_prod_type, sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have l : ∑ x : Fin 24 × Fin 3 × Fin 3, lam x.1 x.2.1 x.2.2 / 2 ^ 22 * N2 y x.1 x.2.1 x.2.2 = LLs y / 2 ^ 22 := by
    simp only [LLs, Fintype.sum_prod_type, sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [lam]; ring
  simp only [E2, sub_mul, sum_sub_distrib, m, t, l]

theorem two_resid (h : Critical b c) : |B2 b c y / 2 - mu * ms y - LLs y / 2 ^ 22| ≤ e2 * L1 y ^ 2 := by
  have a := avg p2 (E2 b c) (fun x => N2 y x.1 x.2.1 x.2.2) (fun x => N2_inv y x.1 x.2.1 x.2.2)
  have r := resid (fun x => E2 b c x + E2 b c (p2 x)) (fun x => N2 y x.1 x.2.1 x.2.2) _ (two_bound h)
  simp only [add_mul, sum_add_distrib, a] at r
  rw [E2_sum] at r
  have e0 : 0 ≤ e2 := by unfold e2; positivity
  have n := mul_le_mul_of_nonneg_left (N2_abs y) e0
  rw [← two_mul, abs_mul, abs_two] at r
  linarith
end

/-! ## Cubic part -/

def G3 (x : Fin 3 × I × I) : ℝ := Gz (iv x.2.1.1 x.2.1.2) (iq x.1 x.2.2.1 x.2.2.2)
def S3 (x : Fin 3 × I × I) : ℝ :=
  if x.2.1.1 = 0 then tb tabs.t3 (27 * x.2.2.1 + (9 * x.1 + (3 * x.2.1.2 + x.2.2.2))) else 0
def E3 (b c : ℝ) (x : Fin 3 × I × I) : ℝ := t3f b c x - G3 x / 2 ^ 18

/-- The sum over the six images. -/
def six3 (f : Fin 3 × I × I → ℝ) (x : Fin 3 × I × I) : ℝ :=
  (f x + f (s3 x)) + ((f (r3 x) + f (s3 (r3 x))) + (f (r3 (r3 x)) + f (s3 (r3 (r3 x)))))

theorem inv_quot : ∀ g h : Fin 24, inv (mul (inv g) h) = mul (inv h) g ∧ mul (mul (inv h) g) (inv g) = inv h := by decide +kernel

theorem six_cast (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : Fin 3 × I × I → ℝ)
    (h : ∀ x : Fin 3 × I × I, (f x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℝ) = F x) (x : Fin 3 × I × I) :
    ((six f x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℕ) : ℝ) = six3 F x := by
  obtain ⟨a, ⟨g, d⟩, k, e⟩ := x
  have r1 : r3 (a, (g, d), (k, e)) = (d, (mul (inv g) k, e), (inv g, a)) := rfl
  have r2 : r3 (d, (mul (inv g) k, e), (inv g, a)) = (e, (inv k, a), (mul (inv k) g, d)) := by
    simp only [r3, Equiv.coe_fn_mk, inv_quot]
  have s (a' : Fin 3) (v w : I) : s3 (a', v, w) = (a', w, v) := rfl
  simp only [six, frcN_eq, Nat.add_eq, Nat.cast_add, six3, r1, r2, s, ← h]
  rfl

theorem g3_cast (x : Fin 3 × I × I) : (g3N gramRows x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℝ) = G3 x + 2 ^ 22 :=
  ent_vq _ _ _ _ _
theorem t3_cast (x : Fin 3 × I × I) : (t3N tabs x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℝ) = S3 x * 2 ^ 40 + 2 ^ 55 := by
  have z : Nat.beq x.2.1.1 0 = decide (x.2.1.1 = 0) := beq_iff x.2.1.1 0
  rw [t3N, S3, z]
  by_cases h : x.2.1.1 = 0
  · rw [decide_eq_true h, cond_true, if_pos h, sl_tb]; rfl
  · rw [decide_eq_false h, cond_false, if_neg h]; norm_num

theorem three_check (x : Fin 3 × I × I) : |six3 G3 x * 2 ^ 22 - six3 S3 x * 2 ^ 40| ≤ 11216218 := by
  have w : okThree gramRows tabs 11216218 x.1 = true := by
    obtain ⟨a, y⟩ := x
    fin_cases a
    · exact three0_ok
    · exact three1_ok
    · exact three2_ok
  have t := nearN_sound (allB3 (allB_sound (allB3 (allB_sound w x.2.1.1.isLt) x.2.1.2) x.2.2.1.isLt) x.2.2.2)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, six_cast _ _ g3_cast, six_cast _ _ t3_cast] at t
  refine le_trans (le_of_eq ?_) (t.trans (le_of_eq (by norm_num)))
  refine congrArg abs ?_
  simp only [six3]; push_cast; ring

theorem t3_near (h : Critical b c) (x : Fin 3 × I × I) : |t3f b c x - S3 x| ≤ eps := by
  unfold t3f S3
  split
  · exact T3_tb h _ _ _ _
  · simp [eps]

/-- Error of the comparison of the cubic parts. -/
def e3 : ℝ := 11216218 / 6 / 2 ^ 40 + 1 / 2 ^ 40

theorem three_bound (h : Critical b c) (x : Fin 3 × I × I) : |six3 (E3 b c) x| ≤ 6 * e3 := by
  have k := abs_le.mp (three_check x)
  have n := t3_near h
  have n1 := abs_le.mp (n x); have n2 := abs_le.mp (n (s3 x)); have n3 := abs_le.mp (n (r3 x))
  have n4 := abs_le.mp (n (s3 (r3 x))); have n5 := abs_le.mp (n (r3 (r3 x))); have n6 := abs_le.mp (n (s3 (r3 (r3 x))))
  unfold eps at n1 n2 n3 n4 n5 n6
  simp only [six3, E3, e3] at k ⊢
  refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num at * <;> linarith

theorem three_resid (h : Critical b c) (y : Fin 24 → Fin 3 → ℝ) :
    |∑ x, t3f b c x * M3 y x - CUs y / 2 ^ 18| ≤ e3 * (L1 y * L1 y ^ 2) := by
  have a1 := avg s3 (E3 b c) (M3 y) (M3_s y)
  have a2 := avg r3 (E3 b c) (M3 y) (M3_r y)
  have a3 := (avg r3 (fun x => E3 b c (s3 x)) (M3 y) (M3_r y)).trans a1
  have a4 := (avg r3 (fun x => E3 b c (r3 x)) (M3 y) (M3_r y)).trans a2
  have a5 := (avg r3 (fun x => E3 b c (s3 (r3 x))) (M3 y) (M3_r y)).trans a3
  have r := resid (six3 (E3 b c)) (M3 y) _ (three_bound h)
  simp only [six3, add_mul, sum_add_distrib, a1, a2, a3, a4, a5] at r
  have s : ∑ x, E3 b c x * M3 y x = ∑ x, t3f b c x * M3 y x - CUs y / 2 ^ 18 := by
    simp only [E3, sub_mul, sum_sub_distrib, CUs, sum_div, G3]
    refine congrArg₂ (· - ·) rfl ?_
    exact sum_congr rfl fun _ _ => by ring
  rw [s] at r
  have e0 : 0 ≤ e3 := by unfold e3; positivity
  have n := mul_le_mul_of_nonneg_left (M3_abs y) e0
  generalize ∑ x, t3f b c x * M3 y x - CUs y / 2 ^ 18 = z at *
  rw [show z + z + (z + z + (z + z)) = 6 * z by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)] at r
  linarith

/-! ## Quartic part -/

abbrev J4 := (Fin 3 × Fin 3) × I × I
def G4 (x : J4) : ℝ := Gz (iq x.1.1 x.2.1.1 x.2.1.2) (iq x.1.2 x.2.2.1 x.2.2.2)
def S4 (x : J4) : ℝ :=
  if x.2.1.1 = 0 then tb tabs.t4 (81 * x.2.2.1 + (27 * x.1.1 + (9 * x.1.2 + (3 * x.2.1.2 + x.2.2.2))))
  else if x.2.1.1 = x.2.2.1 then tb tabs.t5 (81 * x.2.2.1 + (27 * x.1.1 + (9 * x.1.2 + (3 * x.2.1.2 + x.2.2.2)))) else 0
def SB (x : J4) : ℝ :=
  if x.1.1 = x.1.2 then tb tabs.t2 (9 * mul (inv x.2.1.1) x.2.2.1 + (3 * x.2.1.2 + x.2.2.2)) else 0
def tB (b c : ℝ) (x : J4) : ℝ := if x.1.1 = x.1.2 then T2r b c (mul (inv x.2.1.1) x.2.2.1) x.2.1.2 x.2.2.2 else 0
def E4 (b c : ℝ) (x : J4) : ℝ := t4f b c x + 117 / 32 * tB b c x - G4 x / 2 ^ 16

def four4 (f : J4 → ℝ) (x : J4) : ℝ := (f x + f (sV x)) + (f (sA x) + f (sV (sA x)))
def eight4 (f : J4 → ℝ) (x : J4) : ℝ := four4 f x + four4 f (sR4 x)

theorem four_cast (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : J4 → ℝ)
    (h : ∀ x : J4, (f x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℝ) = F x) (x : J4) :
    ((four f x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℕ) : ℝ) = four4 F x := by
  simp only [four, Nat.add_eq, Nat.cast_add, four4, ← h]
  rfl

theorem eight_cast (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : J4 → ℝ)
    (h : ∀ x : J4, (f x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℝ) = F x) (x : J4) :
    ((eight f x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℕ) : ℝ) = eight4 F x := by
  obtain ⟨⟨a, p⟩, ⟨g, d⟩, k, e⟩ := x
  have F1 := four_cast f F h ((a, p), (g, d), k, e)
  rw [eight, beq_iff g k]
  by_cases q : g = k
  · subst q
    have F2 := four_cast f F h ((d, e), (inv g, a), inv g, p)
    have s : sR4 ((a, p), (g, d), g, e) = ((d, e), (inv g, a), inv g, p) := by
      show rotF _ = _
      simp only [rotF, if_true]
    rw [decide_eq_true rfl, cond_true, frcN_eq, Nat.add_eq, Nat.cast_add, eight4, s, ← F1, ← F2]
    rfl
  · have s : sR4 ((a, p), (g, d), k, e) = ((a, p), (g, d), k, e) := by
      show rotF _ = _
      simp only [rotF, q, if_false]
    rw [decide_eq_false q, cond_false, Nat.mul_eq, Nat.cast_mul, eight4, s, ← F1]
    push_cast; ring

theorem g4_cast (x : J4) : (g4N gramRows x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℝ) = G4 x + 2 ^ 22 :=
  ent_qq _ _ _ _ _ _
theorem t4_cast (x : J4) : (t4N tabs x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 : ℝ) =
    (32 * S4 x + 117 * SB x) * 2 ^ 40 + 149 * 2 ^ 55 := by
  have z : Nat.beq x.2.1.1 0 = decide (x.2.1.1 = 0) := beq_iff x.2.1.1 0
  have q1 : ((cond (Nat.beq x.2.1.1 0) (sl56 tabs.t4 (81 * x.2.2.1 + (27 * x.1.1 + (9 * x.1.2 + (3 * x.2.1.2 + x.2.2.2)))))
      (cond (Nat.beq x.2.1.1 x.2.2.1) (sl56 tabs.t5 (81 * x.2.2.1 + (27 * x.1.1 + (9 * x.1.2 + (3 * x.2.1.2 + x.2.2.2)))))
        36028797018963968) : ℕ) : ℝ) = S4 x * 2 ^ 40 + 2 ^ 55 := by
    rw [z, beq_iff x.2.1.1 x.2.2.1, S4]
    by_cases h : x.2.1.1 = 0
    · rw [decide_eq_true h, cond_true, if_pos h, sl_tb]
    · rw [decide_eq_false h, cond_false, if_neg h]
      by_cases k : x.2.1.1 = x.2.2.1
      · rw [decide_eq_true k, cond_true, if_pos k, sl_tb]
      · rw [decide_eq_false k, cond_false, if_neg k]; norm_num
  have q2 : ((cond (Nat.beq x.1.1 x.1.2) (sl56 tabs.t2 (9 * mul (inv x.2.1.1) x.2.2.1 + (3 * x.2.1.2 + x.2.2.2)))
      36028797018963968 : ℕ) : ℝ) = SB x * 2 ^ 40 + 2 ^ 55 := by
    rw [beq_iff x.1.1 x.1.2, SB]
    by_cases h : x.1.1 = x.1.2
    · rw [decide_eq_true h, cond_true, if_pos h, sl_tb]
    · rw [decide_eq_false h, cond_false, if_neg h]; norm_num
  have e : t4N tabs x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 =
      32 * (cond (Nat.beq x.2.1.1 0) (sl56 tabs.t4 (81 * x.2.2.1 + (27 * x.1.1 + (9 * x.1.2 + (3 * x.2.1.2 + x.2.2.2)))))
      (cond (Nat.beq x.2.1.1 x.2.2.1) (sl56 tabs.t5 (81 * x.2.2.1 + (27 * x.1.1 + (9 * x.1.2 + (3 * x.2.1.2 + x.2.2.2)))))
        36028797018963968)) + 117 * (cond (Nat.beq x.1.1 x.1.2)
        (sl56 tabs.t2 (9 * mul (inv x.2.1.1) x.2.2.1 + (3 * x.2.1.2 + x.2.2.2))) 36028797018963968) := by
    rw [t4N, frcN_eq]; rfl
  rw [e, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, q1, q2]; push_cast; ring

theorem eight_swap (f : J4 → ℝ) (a p : Fin 3) (v w : I) : eight4 f ((a, p), v, w) = eight4 f ((p, a), v, w) := by
  have h (x : J4) : four4 f (sA x) = four4 f x := by
    have : sA (sA x) = x := rfl
    simp only [four4, this]; ring
  have k (x : J4) : four4 f (sV x) = four4 f x := by
    have e1 : sV (sV x) = x := rfl
    have e2 : sA (sV x) = sV (sA x) := rfl
    have e3 : sV (sV (sA x)) = sA x := rfl
    simp only [four4, e1, e2, e3]; ring
  have e : ((p, a), v, w) = sA ((a, p), v, w) := rfl
  rw [e, eight4, eight4, h]
  congr 1
  obtain ⟨g, d⟩ := v
  obtain ⟨l, m⟩ := w
  by_cases q : g = l
  · subst q
    have s1 : sR4 ((a, p), (g, d), g, m) = ((d, m), (inv g, a), inv g, p) := by
      show rotF _ = _
      simp only [rotF, if_true]
    have s2 : sR4 (sA ((a, p), (g, d), g, m)) = sV ((d, m), (inv g, a), inv g, p) := by
      show rotF ((p, a), (g, d), g, m) = _
      simp only [rotF, if_true]; rfl
    rw [s1, s2, k]
  · have s1 : sR4 ((a, p), (g, d), l, m) = ((a, p), (g, d), l, m) := by
      show rotF _ = _
      simp only [rotF, q, if_false]
    have s2 : sR4 (sA ((a, p), (g, d), l, m)) = sA ((a, p), (g, d), l, m) := by
      show rotF ((p, a), (g, d), l, m) = _
      simp only [rotF, q, if_false]; rfl
    rw [s1, s2, h]

theorem four_check_le (a p : Fin 3) (v w : I) (w' : okFour gramRows tabs 4256819840 a p = true) :
    |eight4 G4 ((a, p), v, w) * 2 ^ 29 - (32 * eight4 S4 ((a, p), v, w) + 117 * eight4 SB ((a, p), v, w)) * 2 ^ 40| ≤ 4256819840 := by
  have t := nearN_sound (allB3 (allB_sound (allB3 (allB_sound w' v.1.isLt) v.2) w.1.isLt) w.2)
  have c1 := eight_cast _ _ g4_cast ((a, p), v, w)
  have c2 := eight_cast _ _ t4_cast ((a, p), v, w)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at t
  simp only at c1 c2
  rw [c1, c2] at t
  refine le_trans (le_of_eq ?_) (t.trans (le_of_eq (by norm_num)))
  refine congrArg abs ?_
  simp only [eight4, four4]; push_cast; ring

theorem four_check (x : J4) :
    |eight4 G4 x * 2 ^ 29 - (32 * eight4 S4 x + 117 * eight4 SB x) * 2 ^ 40| ≤ 4256819840 := by
  obtain ⟨⟨a, p⟩, v, w⟩ := x
  have le (a p : Fin 3) (h : a ≤ p) : okFour gramRows tabs 4256819840 a p = true := by
    fin_cases a <;> fin_cases p
    · exact four00_ok
    · exact four01_ok
    · exact four02_ok
    · exact absurd h (by decide)
    · exact four11_ok
    · exact four12_ok
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact four22_ok
  rcases le_total a p with h | h
  · exact four_check_le a p v w (le a p h)
  · rw [eight_swap G4, eight_swap S4, eight_swap SB]
    exact four_check_le p a v w (le p a h)

theorem t4_near (h : Critical b c) (x : J4) : |t4f b c x - S4 x| ≤ eps := by
  unfold t4f S4
  split
  · exact T4_tb h _ _ _ _ _
  · rename_i h0
    split
    · rename_i h1
      exact T5_tb h (h1 ▸ h0) _ _ _ _
    · simp [eps]
theorem tB_near (h : Critical b c) (x : J4) : |tB b c x - SB x| ≤ eps := by
  unfold tB SB
  split
  · exact T2_tb h _ _ _
  · simp [eps]

/-- Error of the comparison of the quartic parts. -/
def e4 : ℝ := 4256819840 / 8 / 2 ^ 45 + 5 / 2 ^ 40

theorem four_bound (h : Critical b c) (x : J4) : |eight4 (E4 b c) x| ≤ 8 * e4 := by
  have k := abs_le.mp (four_check x)
  have n (x : J4) : |t4f b c x + 117 / 32 * tB b c x - (S4 x + 117 / 32 * SB x)| ≤ 5 * eps := by
    have := abs_le.mp (t4_near h x)
    have := abs_le.mp (tB_near h x)
    have : 0 < eps := by unfold eps; positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have m (x : J4) : |four4 (E4 b c) x - (four4 S4 x + 117 / 32 * four4 SB x - four4 G4 x / 2 ^ 16)| ≤ 20 * eps := by
    have n1 := abs_le.mp (n x); have n2 := abs_le.mp (n (sV x)); have n3 := abs_le.mp (n (sA x))
    have n4 := abs_le.mp (n (sV (sA x)))
    simp only [four4, E4]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have m1 := abs_le.mp (m x); have m2 := abs_le.mp (m (sR4 x))
  simp only [eight4, e4] at k ⊢
  unfold eps at m1 m2
  refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num at * <;> linarith

theorem tB_sum (y : Fin 24 → Fin 3 → ℝ) : ∑ x, tB b c x * M4 y x = ms y * B2 b c y := by
  have r (σ : Fin 24) : ∑ x : J4, tB b c x * (y σ x.1.1 * y σ x.1.2 * (tr y σ x.2.1 * tr y σ x.2.2)) =
      dot (y σ) (y σ) * B2 b c y := by
    have q := quad_inv y (T2r b c) σ
    rw [B2, ← q, dot, sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a]
    · rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      simp only [tB, if_true]; ring
    · intro d _ hd
      exact sum_eq_zero fun x _ => by simp [tB, hd.symm]
    · intro n; exact absurd (mem_univ _) n
  rw [ms, sum_mul]
  simp only [← r, M4, mul_sum]
  rw [sum_comm]

theorem four_resid (h : Critical b c) (y : Fin 24 → Fin 3 → ℝ) :
    |∑ x, t4f b c x * M4 y x + 117 / 32 * (ms y * B2 b c y) - 4 * QQs y / 2 ^ 18| ≤ e4 * (3 * ms y * L1 y ^ 2) := by
  have a1 := avg sV (E4 b c) (M4 y) (M4_V y)
  have a2 := avg sA (E4 b c) (M4 y) (M4_A y)
  have a3 := (avg sA (fun x => E4 b c (sV x)) (M4 y) (M4_A y)).trans a1
  have f : ∑ x, four4 (E4 b c) x * M4 y x = 4 * ∑ x, E4 b c x * M4 y x := by
    simp only [four4, add_mul, sum_add_distrib, a1, a2, a3]; ring
  have g := (avg sR4 (four4 (E4 b c)) (M4 y) (M4_R y)).trans f
  have r := resid (eight4 (E4 b c)) (M4 y) _ (four_bound h)
  simp only [eight4, add_mul, sum_add_distrib, f, g] at r
  have s : ∑ x, E4 b c x * M4 y x = ∑ x, t4f b c x * M4 y x + 117 / 32 * (ms y * B2 b c y) - 4 * QQs y / 2 ^ 18 := by
    rw [← tB_sum]
    simp only [E4, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, QQs, mul_sum, sum_div, G4]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  rw [s] at r
  have e0 : 0 ≤ e4 := by unfold e4; positivity
  have n := mul_le_mul_of_nonneg_left (M4_abs y) e0
  generalize ∑ x, t4f b c x * M4 y x + 117 / 32 * (ms y * B2 b c y) - 4 * QQs y / 2 ^ 18 = z at *
  rw [show 4 * z + 4 * z = 8 * z by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at r
  linarith

/-- C04: the sum of the star polynomials controls the mass. -/
theorem star_positive (h : Critical b c) (y : Fin 24 → Fin 3 → ℝ) (hm : ms y ≤ 16 / 117) :
    1 / 1024 * ms y ≤ ∑ σ, star b c (fun k => y (mul σ k)) := by
  rw [star_sum]
  have m0 : 0 ≤ ms y := sum_nonneg fun σ _ => sum_nonneg fun a _ => mul_self_nonneg _
  have l0 := L1_nonneg y
  have l2 := L1_sq y
  have l3 : L1 y ≤ 22 / 7 := by
    refine abs_le_of_sq_le_sq' (by norm_num; linarith) (by norm_num) |>.2
  have r2 := abs_le.mp (two_resid y h)
  have r3 := abs_le.mp (three_resid h y)
  have r4 := abs_le.mp (four_resid h y)
  have s1 := LLs_nonneg y
  have s2 := sos y
  have e2p : e2 * L1 y ^ 2 ≤ 1 / 11000 * ms y := by
    have : e2 ≤ 1 / 792000 := by norm_num [e2]
    nlinarith [sq_nonneg (L1 y)]
  have e3p : e3 * (L1 y * L1 y ^ 2) ≤ 1 / 2500 * ms y := by
    have k : L1 y * L1 y ^ 2 ≤ 22 / 7 * (72 * ms y) := mul_le_mul l3 l2 (sq_nonneg _) (by norm_num)
    have : e3 ≤ 1 / 580000 := by norm_num [e3]
    have : 0 ≤ L1 y * L1 y ^ 2 := by positivity
    nlinarith
  have e4p : e4 * (3 * ms y * L1 y ^ 2) ≤ 1 / 2150 * ms y := by
    have k : L1 y ^ 2 ≤ 128 / 13 := by linarith
    have k' : 3 * ms y * L1 y ^ 2 ≤ 3 * ms y * (128 / 13) := mul_le_mul_of_nonneg_left k (by positivity)
    have : e4 ≤ 1 / 66000 := by norm_num [e4]
    have : 0 ≤ 3 * ms y * L1 y ^ 2 := by positivity
    nlinarith
  have hmu : mu = 1 / 512 := by norm_num [mu]
  rw [hmu] at r2
  have b0 : 0 ≤ B2 b c y := by norm_num at *; linarith
  have b1 : 117 / 32 * (ms y * B2 b c y) ≤ B2 b c y / 2 := by nlinarith
  norm_num at *
  linarith

end
end P24.Ref
