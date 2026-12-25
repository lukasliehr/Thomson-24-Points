import P24.SepHom
import P24.SepBernOrder

/-! Leaves with a trilinear multiplier of the Gram determinant. The determinant is carried as an
array of degree two; it is multiplied by the multiplier and raised to the degree of the slack at the
leaf, by two products of packed numbers. -/
namespace P24.Sep
open CAP CAP.Bernstein Finset MvPolynomial

def lnk (s a b : ℕ) : ℕ := Nat.add a (Nat.shiftLeft b s)
def triN (V m q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) : ℕ :=
  lnk (Nat.mul (Nat.mul V m) m) (lnk (Nat.mul V m) (lnk V q0 q1) (lnk V q2 q3))
    (lnk (Nat.mul V m) (lnk V q4 q5) (lnk V q6 q7))
def triS (q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add q0 q1) (Nat.add q2 q3)) (Nat.add (Nat.add q4 q5) (Nat.add q6 q7))

def chunk (V Y i : ℕ) : ℕ := Nat.land (Nat.shiftRight Y (Nat.mul (Nat.mul V 3) i)) (mask (Nat.mul V 3))
def plane (V m Y i : ℕ) : ℕ :=
  lnk (Nat.mul V m) (chunk V Y i) (lnk (Nat.mul V m) (chunk V Y (Nat.succ i)) (chunk V Y (Nat.succ (Nat.succ i))))
def spread (V m Y : ℕ) : ℕ :=
  lnk (Nat.mul (Nat.mul V m) m) (plane V m Y 0) (lnk (Nat.mul (Nat.mul V m) m) (plane V m Y 3) (plane V m Y 6))

noncomputable abbrev Uu (a : Fin 3) : H6 := X (.inl a)
noncomputable abbrev Vv (a : Fin 3) : H6 := X (.inr a)

noncomputable def triH (q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) : H6 :=
  ((C q0 * Uu 0 + C q1 * Vv 0) * Uu 1 + (C q2 * Uu 0 + C q3 * Vv 0) * Vv 1) * Uu 2 +
  ((C q4 * Uu 0 + C q5 * Vv 0) * Uu 1 + (C q6 * Uu 0 + C q7 * Vv 0) * Vv 1) * Vv 2

theorem homV_U (a : Fin 3) : HomV (fun b => if b = a then 1 else 0) (Uu a) := fun s hs b => by
  rw [support_X, Finset.mem_singleton] at hs
  rw [hs]
  by_cases h : b = a
  · simp [h]
  · simp [h]
theorem homV_V (a : Fin 3) : HomV (fun b => if b = a then 1 else 0) (Vv a) := fun s hs b => by
  rw [support_X, Finset.mem_singleton] at hs
  rw [hs]
  by_cases h : b = a
  · simp [h]
  · simp [h]
theorem HomV.add {d F G} (h : HomV d F) (h' : HomV d G) : HomV d (F + G) := fun s hs a => by
  classical
  exact (Finset.mem_union.mp (support_add hs)).elim (fun k => h s k a) (fun k => h' s k a)
theorem HomV.C_mul {d F} (h : HomV d F) (c : ℕ) : HomV d (C c * F) := fun s hs a => by
  refine h s ?_ a
  rw [mem_support_iff, coeff_C_mul] at hs
  exact mem_support_iff.mpr (right_ne_zero_of_mul hs)
theorem HomV.hom {d : ℕ} {e : Fin 3 → ℕ} {F} (h : HomV e F) (k : ∀ a, e a = d) : Hom d F :=
  fun s hs a => (h s hs a).trans (k a)

theorem hom_triH (q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) : Hom 1 (triH q0 q1 q2 q3 q4 q5 q6 q7) :=
  have r : ∀ a b, HomV _ (C a * Uu 0 + C b * Vv 0) := fun a b => ((homV_U 0).C_mul a).add ((homV_V 0).C_mul b)
  have p : ∀ a b c d, HomV _ ((C a * Uu 0 + C b * Vv 0) * Uu 1 + (C c * Uu 0 + C d * Vv 0) * Vv 1) :=
    fun a b c d => ((r a b).mul (homV_U 1)).add ((r c d).mul (homV_V 1))
  (((p q0 q1 q2 q3).mul (homV_U 2)).add ((p q4 q5 q6 q7).mul (homV_V 2))).hom fun a => by fin_cases a <;> simp

theorem triN_eq (V m q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) :
    hnum V m (triH q0 q1 q2 q3 q4 q5 q6 q7) = triN V m q0 q1 q2 q3 q4 q5 q6 q7 := by
  have l : ∀ s a b, lnk s a b = a + 2^s * b := fun s a b => by
    show a + b <<< s = _; rw [Nat.shiftLeft_eq, mul_comm]
  unfold triN
  simp only [l]
  simp [triH, hnum, pt, stride, Nat.mul_eq]
  ring

theorem triS_eq (q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) :
    hsum (triH q0 q1 q2 q3 q4 q5 q6 q7) = triS q0 q1 q2 q3 q4 q5 q6 q7 := by
  show _ = ((q0+q1)+(q2+q3))+((q4+q5)+(q6+q7))
  simp [triH, hsum]

theorem triH_nonneg (q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) {u v : ℕ → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    0 ≤ hval u v (triH q0 q1 q2 q3 q4 q5 q6 q7) := by
  have a0 := hu 0; have a1 := hu 1; have a2 := hu 2; have b0 := hv 0; have b1 := hv 1; have b2 := hv 2
  simp only [triH, hval, map_add, map_mul, coe_eval₂Hom, eval₂_C, eval₂_X, Sum.elim_inl, Sum.elim_inr]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, eq_natCast]
  positivity

/-- An array of degree two as a polynomial. -/
noncomputable def detH (g : ℕ → ℕ) : H6 :=
  ∑ k ∈ range 3, ∑ j ∈ range 3, ∑ i ∈ range 3,
    C (g (i + 3 * (j + 3 * k))) * ((Uu 0 ^ (2-i) * Vv 0 ^ i) * (Uu 1 ^ (2-j) * Vv 1 ^ j) * (Uu 2 ^ (2-k) * Vv 2 ^ k))

theorem homV_two (a : Fin 3) (i : ℕ) (hi : i < 3) : HomV (fun b => if b = a then 2 else 0) (Uu a ^ (2-i) * Vv a ^ i) := by
  have := ((homV_U a).pow (2-i)).mul ((homV_V a).pow i)
  convert this using 1
  funext b
  by_cases h : b = a <;> simp [h]; omega

theorem hom_detH (g : ℕ → ℕ) : Hom 2 (detH g) := by
  unfold detH
  refine Hom.sum _ _ fun k hk => Hom.sum _ _ fun j hj => Hom.sum _ _ fun i hi => ?_
  have := (((homV_two 0 i (mem_range.mp hi)).mul (homV_two 1 j (mem_range.mp hj))).mul (homV_two 2 k (mem_range.mp hk))).C_mul (g (i + 3 * (j + 3 * k)))
  exact this.hom fun a => by fin_cases a <;> simp

theorem hval_detH (g : ℕ → ℕ) (u v : ℕ → ℝ) : hval u v (detH g) = Phi 3 (hwω 2 u v) g := by
  rw [Phi_cube]
  simp only [detH, map_sum, map_mul, map_pow, hval, coe_eval₂Hom, eval₂_C, eval₂_X, Sum.elim_inl, Sum.elim_inr]
  simp [hwω, hw]

theorem hsum_detH (g : ℕ → ℕ) (B : ℕ) (h : ∀ e, e < 27 → g e ≤ B * cJ 2 e) : hsum (detH g) ≤ B * 64 := by
  have e : hsum (detH g) = ∑ e ∈ range (3*3*3), g e := by
    rw [sum_cube]
    simp [detH, hsum]
  rw [e]
  calc _ ≤ ∑ e ∈ range (3*3*3), B * cJ 2 e := sum_le_sum fun e he => h e (mem_range.mp he)
    _ = B * 64 := by rw [← mul_sum]; congr 1

theorem chunk_eq (V : ℕ) (g : ℕ → ℕ) (hg : ∀ e, e < 27 → g e < 2 ^ V) (i : ℕ) (hi : i < 9) :
    chunk V (packSum V 27 g) i = g (3*i) + 2^V * g (3*i+1) + 2^(2*V) * g (3*i+2) := by
  show (packSum V 27 g >>> (V*3*i)) &&& mask (V*3) = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, mul_assoc,
    packSum_div V (3*i) 27 g (by omega) (fun j hj => hg j (by omega)),
    packSum_mod V 3 _ _ (by omega) (fun j hj => hg _ (by omega))]
  simp only [packSum, sum_range_succ, range_zero, sum_empty]
  rw [show 0 + 3*i = 3*i by omega, show 1 + 3*i = 3*i+1 by omega, show 2 + 3*i = 3*i+2 by omega, mul_comm V 2]
  ring

theorem spread_eq (V m : ℕ) (g : ℕ → ℕ) (hg : ∀ e, e < 27 → g e < 2 ^ V) :
    hnum V m (detH g) = spread V m (packSum V 27 g) := by
  have l : ∀ s a b, lnk s a b = a + 2^s * b := fun s a b => by
    show a + b <<< s = _; rw [Nat.shiftLeft_eq, mul_comm]
  unfold spread plane
  simp only [l, chunk_eq V g hg 0 (by omega), chunk_eq V g hg 1 (by omega), chunk_eq V g hg 2 (by omega),
      chunk_eq V g hg 3 (by omega), chunk_eq V g hg 4 (by omega), chunk_eq V g hg 5 (by omega),
      chunk_eq V g hg 6 (by omega), chunk_eq V g hg 7 (by omega), chunk_eq V g hg 8 (by omega), Nat.succ_eq_add_one, Nat.reduceAdd]
  simp only [detH, sum_range_succ, range_zero, sum_empty, hnum, map_add, map_mul, map_pow, map_zero, eval_C, eval_X, pt,
    Sum.elim_inl, Sum.elim_inr, one_pow, one_mul, mul_one, zero_add, stride, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
    Fin.val_zero, Fin.val_one, Fin.val_two, if_true, pow_zero, pow_one, Nat.mul_eq]
  norm_num
  ring

def mulOk (P : Params) (B p q0 q1 q2 q3 q4 q5 q6 q7 X Y : ℕ) : Bool :=
  Nat.ble 1 p && Nat.ble 3 P.n &&
  Nat.blt (Nat.add (Nat.shiftLeft (Nat.mul p (Nat.mul 2 P.A)) (Nat.mul 3 P.n))
      (Nat.shiftLeft (Nat.mul (triS q0 q1 q2 q3 q4 q5 q6 q7) (Nat.mul 2 B)) (Nat.mul 3 (Nat.sub P.n 1))))
    (Nat.shiftLeft 1 (Nat.sub P.V 1)) &&
  UniPos.geTest P.V (cube P.n)
    (Nat.add (Nat.mul p X)
      (Nat.mul (Nat.mul (triN P.V (Nat.succ P.n) q0 q1 q2 q3 q4 q5 q6 q7) (spread P.V (Nat.succ P.n) Y))
        (binN P.V (Nat.succ P.n) (Nat.sub P.n 3))))
    (Nat.add (Nat.mul (Nat.mul p P.A) (binomJ P))
      (Nat.mul B (Nat.mul (triN P.V (Nat.succ P.n) q0 q1 q2 q3 q4 q5 q6 q7) (binN P.V (Nat.succ P.n) (Nat.sub P.n 1)))))

/-- The parameters of the determinant. -/
def dp (P : Params) (B : ℕ) : Params := { P with n := 2, th := 0, A := B }

def Safe2 (P : Params) (B X Y : ℕ) : Prop :=
  ∀ u v : ℕ → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) → Bad P X u v true → Bad (dp P B) Y u v false → False

theorem mul_sound (P : Params) (hp : Pre P) (B : ℕ) (hq : Pre (dp P B)) (p q0 q1 q2 q3 q4 q5 q6 q7 X Y : ℕ)
    (h : mulOk P B p q0 q1 q2 q3 q4 q5 q6 q7 X Y = true) : Safe2 P B X Y := by
  intro u v hu hv hx hy
  have h' : (Nat.ble 1 p && Nat.ble 3 P.n &&
      Nat.blt ((p * (2 * P.A)) <<< (3 * P.n) + (triS q0 q1 q2 q3 q4 q5 q6 q7 * (2 * B)) <<< (3 * (P.n - 1))) (1 <<< (P.V - 1)) &&
      UniPos.geTest P.V ((P.n+1)*(P.n+1)*(P.n+1))
        (p * X + triN P.V (P.n+1) q0 q1 q2 q3 q4 q5 q6 q7 * spread P.V (P.n+1) Y * binN P.V (P.n+1) (P.n-3))
        (p * P.A * binomJ P + B * (triN P.V (P.n+1) q0 q1 q2 q3 q4 q5 q6 q7 * binN P.V (P.n+1) (P.n-1)))) = true := h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.shiftLeft_eq, one_mul] at h'
  obtain ⟨⟨⟨lo, hn⟩, hbd⟩, test⟩ := h'
  obtain ⟨f, hX, hf, _, hfx⟩ := hx
  obtain ⟨g, hY, hg, hgy, _⟩ := hy
  have hY' : Y = packSum P.V 27 g := hY
  have hg' : ∀ e, e < 27 → g e ≤ 2 * B * cJ 2 e := hg
  have hgV : ∀ e, e < 27 → g e < 2 ^ P.V := fun e he =>
    (entries_lt (dp P B) hq g hg e he).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  set T := triH q0 q1 q2 q3 q4 q5 q6 q7 with hT
  set F1 := T * detH g * binH (P.n-3) with hF1
  set F2 := T * binH (P.n-1) with hF2
  have h1 : Hom P.n F1 := by
    have := ((hom_triH q0 q1 q2 q3 q4 q5 q6 q7).mul (hom_detH g)).mul (hom_binH (P.n-3))
    rwa [show 1 + 2 + (P.n - 3) = P.n by omega] at this
  have h2 : Hom P.n F2 := by
    have := (hom_triH q0 q1 q2 q3 q4 q5 q6 q7).mul (hom_binH (P.n-1))
    rwa [show 1 + (P.n - 1) = P.n by omega] at this
  obtain ⟨n1, v1⟩ := h1.arr P.V
  obtain ⟨n2, v2⟩ := h2.arr P.V
  have s1 : hsum F1 ≤ triS q0 q1 q2 q3 q4 q5 q6 q7 * (2 * B) * 2 ^ (3 * (P.n-1)) := by
    rw [hF1, map_mul, map_mul, hT, triS_eq, hsum_binH]
    calc _ ≤ triS q0 q1 q2 q3 q4 q5 q6 q7 * (2 * B * 64) * 2 ^ (3*(P.n-3)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hsum_detH g (2*B) hg'))
      _ = _ := by rw [show 3 * (P.n-1) = 6 + 3 * (P.n-3) by omega, pow_add]; ring
  have s2 : B * hsum F2 ≤ triS q0 q1 q2 q3 q4 q5 q6 q7 * (2 * B) * 2 ^ (3 * (P.n-1)) := by
    rw [hF2, map_mul, hT, triS_eq, hsum_binH]
    calc _ = triS q0 q1 q2 q3 q4 q5 q6 q7 * B * 2 ^ (3 * (P.n-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have c1 : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → p * f e + coeff (mon P.n e) F1 < 2^(P.V-1) := fun e he => by
    have a1 := coeff_le_hsum F1 (mon P.n e)
    have a2 : p * f e ≤ p * (2 * P.A) * 2 ^ (3 * P.n) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((hf e he).trans (Nat.mul_le_mul_left _ (cJ_le P.n e)))
    omega
  have c2 : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → p * P.A * cJ P.n e + B * coeff (mon P.n e) F2 < 2^(P.V-1) := fun e he => by
    have a1 := Nat.mul_le_mul_left B (coeff_le_hsum F2 (mon P.n e))
    have a2 : p * P.A * cJ P.n e ≤ p * (2 * P.A) * 2 ^ (3 * P.n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (cJ_le P.n e)
    omega
  have hcmp := UniPos.geTest_sound P.V _ (fun e => p * f e + coeff (mon P.n e) F1)
    (fun e => p * P.A * cJ P.n e + B * coeff (mon P.n e) F2) hp.1 c1 c2 (by
      rw [packSum_add, packSum_add, packSum_mul, packSum_mul, packSum_mul, ← n1, ← n2, ← hX, ← binomJ_eq,
        hF1, hF2, map_mul, map_mul, map_mul, hT, triN_eq, spread_eq _ _ g hgV, hnum_binH, hnum_binH, ← hY']
      exact test)
  have hm := Phi_mono (P.n+1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv) hcmp
  simp only [Phi_add, Phi_smul, Phi_cJ, Nat.cast_mul] at hm
  rw [← v1, ← v2, hF1, hF2, map_mul, map_mul, map_mul, hval_binH, hval_binH, hval_detH] at hm
  have t0 : 0 ≤ hval u v T := triH_nonneg _ _ _ _ _ _ _ _ hu hv
  have hJ : ∀ d, 0 ≤ Jv d u v := fun d => by
    unfold Jv
    have a0 := hu 0; have a1 := hu 1; have a2 := hu 2; have b0 := hv 0; have b1 := hv 1; have b2 := hv 2
    positivity
  have eJ : Jv (P.n-1) u v = Jv 2 u v * Jv (P.n-3) u v := by
    unfold Jv
    rw [show P.n - 1 = 2 + (P.n-3) by omega]
    ring
  have hgy' : Phi 3 (hwω 2 u v) g ≤ (B:ℝ) * Jv 2 u v := hgy
  have k1 : hval u v T * Phi 3 (hwω 2 u v) g * Jv (P.n-3) u v ≤ B * (hval u v T * Jv (P.n-1) u v) := by
    rw [eJ]
    calc _ ≤ hval u v T * (B * Jv 2 u v) * Jv (P.n-3) u v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgy' t0) (hJ _)
      _ = _ := by ring
  have hlo := mul_lt_mul_of_pos_left (hfx rfl) (show (0:ℝ) < p by exact_mod_cast lo)
  unfold Jv at hlo hm k1
  linarith only [hlo, hm, k1]

def posOk (P : Params) (X : ℕ) : Bool := UniPos.geTest P.V (cube P.n) X (offJ P)

theorem pos_sound (P : Params) (hp : Pre P) (B X Y : ℕ) (h : posOk P X = true) : Safe2 P B X Y := by
  intro u v hu hv hx _
  obtain ⟨f, hX, hf, _, hfx⟩ := hx
  have := leaf_good P hp X h f hX hf u v hu hv
  exact absurd (hfx rfl) (not_lt.mpr this.1)

end P24.Sep
