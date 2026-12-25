import P24.SepAreaDef
import P24.CountTotal

/-! # The global three-point count: from checked cells, pairs and areas to S17

The states of the ordered pairs are 0 (edge, product at least `.54`), 1 (edge, less than `.54`), 2 and 3 (no edge, two bands). -/
noncomputable section
namespace P24.Count
open Finset P24.Sep CaseGeometry Hull24 PriceCalc
open Plan (Poly ev hp cf)

variable {Y : Config}

/-! ### Constants which depend on the triple -/
section
variable {K R : ℕ} {H : Fin 24 → Fin 24 → Half} {Al : Fin 24 → Fin 24 → Fin 24 → Poly} {C : Fin 24 → Fin 24 → Fin 24 → ℝ}

/-- The inequality of the triple `i, j, k` with a real constant. -/
def CelR (Y : Config) (K R : ℕ) (H : Fin 24 → Fin 24 → Half) (Al : Fin 24 → Fin 24 → Fin 24 → Poly) (C : Fin 24 → Fin 24 → Fin 24 → ℝ) (i j k : Fin 24) : Prop :=
  C i j k + ((errR (H j i) (H j k) + errR (H k j) (H k i) + errR (H i k) (H i j) : ℤ) : ℝ) / 2^60 ≤
    (ev (Al i j k) (loc (H i j) (tt Y i j)) + ev (Al j k i) (loc (H j k) (tt Y j k)) + ev (Al k i j) (loc (H k i) (tt Y k i))) / 2^60 +
    (rootR K R (H j i) (H j k) (tt Y i j) (tt Y j k) (tt Y k i) + rootR K R (H k j) (H k i) (tt Y j k) (tt Y k i) (tt Y i j) +
      rootR K R (H i k) (H i j) (tt Y k i) (tt Y i j) (tt Y j k))

theorem CelR.rot (hC : ∀ i j k, C j k i = C i j k) {i j k : Fin 24} (h : CelR Y K R H Al C i j k) : CelR Y K R H Al C j k i := by
  unfold CelR at h ⊢
  rw [hC i j k, show errR (H k j) (H k i) + errR (H i k) (H i j) + errR (H j i) (H j k) =
    errR (H j i) (H j k) + errR (H k j) (H k i) + errR (H i k) (H i j) by ring]
  linarith

theorem CelR.swap (hC : ∀ i j k, C j i k = C i j k) (hA : ∀ i j k, Al j i k = Al i j k)
    (hl : ∀ i j, i ≠ j → (H j i).l = (H i j).l ∧ (H j i).w = (H i j).w) {i j k : Fin 24} (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i)
    (h : CelR Y K R H Al C i j k) : CelR Y K R H Al C j i k := by
  have E : ∀ a b, a ≠ b → loc (H b a) (tt Y b a) = loc (H a b) (tt Y a b) := fun a b hab => by
    unfold loc; rw [(hl a b hab).1, (hl a b hab).2, tt_symm]
  unfold CelR at h ⊢
  rw [hC i j k, hA i j k, hA k i j, hA j k i, E i j h1, E k i h3, E j k h2, errR_symm (H i j), errR_symm (H k i), errR_symm (H j k),
    rootR_symm K R (H i j), rootR_symm K R (H k i), rootR_symm K R (H j k), tt_symm j i, tt_symm i k, tt_symm k j,
    show errR (H i k) (H i j) + errR (H k j) (H k i) + errR (H j i) (H j k) =
      errR (H j i) (H j k) + errR (H k j) (H k i) + errR (H i k) (H i j) by ring]
  linarith

/-- The bound with constants which may depend on the points. -/
theorem progR (ha : admissible Y) (hs : stationary Y) (rows : List (List (List ℤ))) (cl : Fin 24 → ℕ) (sh : Fin 24 → Fin 24 → ℝ)
    (hg : ∀ i j, i ≠ j → HalfGood K R (H i j)) (hb : ∀ i j, i ≠ j → InBand (H i j) (tt Y i j))
    (hcell : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → CelR Y K R H Al C i j k)
    (hpair : ∀ i j, i ≠ j → T1 (fun k => ev (Al i j k) (loc (H i j) (tt Y i j)) / 2^60) i j + sh i j ≤
      cf (tt Y i j) + (1 + tt Y i j) * cf (tt Y i j) * (Fv (H i j) (tt Y i j) + Fv (H j i) (tt Y i j)) / 2 -
        (diagR K R (H i j) (tt Y i j) + diagR K R (H j i) (tt Y i j)) / 2 - ev (hp rows (cl i) (cl j)) (tt Y i j) / 2^60) :
    S3 C - 3 * (∑ i, ((hp rows (cl i) (cl i)).sum : ℝ)) / 2^60 + 3 * S2 sh ≤ 6 * energy Y := by
  have t := three_point ha hs (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) (fun a b => Fv (H a b) (tt Y a b))
    (fun i j => ev (hp rows (cl i) (cl j)) (tt Y i j) / 2^60) sh (fun i j k => ev (Al i j k) (loc (H i j) (tt Y i j)) / 2^60) C
    (by
      have := Plan.lin_psd ha.2 cl rows Plan.leg 1 Plan.leg_eq
      simp only [← sum_div]
      exact div_nonneg this (by positivity))
    (fun i j k h1 h2 h3 => by
      have c := hcell i j k h1 h2 h3
      have a1 := frc_err ha hg hb (i := j) (j := i) (k := k) h1 h2.symm
      have a2 := frc_err ha hg hb (i := k) (j := j) (k := i) h2 h3.symm
      have a3 := frc_err ha hg hb (i := i) (j := k) (k := j) h3 h1.symm
      have sw : ∀ i j k, frc Y (fun a b => Fv (H a b) (tt Y a b)) i j k = frc Y (fun a b => Fv (H a b) (tt Y a b)) i k j := fun i j k => by
        unfold frc; rw [tt_symm k j]; ring
      have ks : ∀ i j k, kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) i j k = kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) i k j := fun i j k => by
        unfold kern
        exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by rw [Q_swap, tt_symm k j]; ring
      have r : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → rootR K R (H j i) (H j k) (tt Y i j) (tt Y j k) (tt Y k i) =
          (tt Y i k - tt Y j i * tt Y j k) * (Fv (H j i) (tt Y j i) * qv (H j k) (tt Y j k) + Fv (H j k) (tt Y j k) * qv (H j i) (tt Y j i)) -
            kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) j i k := fun i j k _ _ _ => by
        rw [kern_root, rootR, tt_symm (Y := Y) j i, tt_symm (Y := Y) k i]
      unfold CelR at c
      rw [r i j k h1 h2 h3, r j k i h2 h3 h1, r k i j h3 h1 h2] at c
      push_cast at c
      rw [ks i j k, ks j k i, ks k i j, sw i j k, sw j k i, sw k i j]
      have e2 : ∀ a b c : ℝ, (a + b + c) / 2^60 = a / 2^60 + b / 2^60 + c / 2^60 := fun a b c => by ring
      rw [e2, e2] at c
      linarith)
    (fun i j h => by
      have p := hpair i j h
      have d : ∀ a b, a ≠ b → kern Y (K+1) R (fun l r a b => psi (H a b) l r (tt Y a b)) a b b = diagR K R (H a b) (tt Y a b) := fun a b _ => by
        have : tt Y b b = 1 := by simp [tt, ha.2]
        rw [kern_root, diagR]
        exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by rw [this, Zonal.Q_diag]; ring
      rw [d i j h, d j i h.symm, ff_cf ha, tt_symm j i]
      linarith)
  have z : ∀ i, tt Y i i = 1 := fun i => by simp [tt, ha.2]
  simp only [z, sum_ev_one, ← sum_div] at t
  rw [mul_div_assoc]
  exact t
end

/-! ### The cell of a face -/
/-- The value of the polynomial of a cell. -/
theorem cell_val {K R : ℕ} (hK : 1 ≤ K) {h1 h2 h3 : Half} {a1 a2 a3 : List ℤ} {C : ℤ} (s1 : shapeOk K R h1 = true) (s2 : shapeOk K R h2 = true)
    (s3 : shapeOk K R h3 = true) (u v w : ℝ) :
    cellV oR (loc h1 u) (loc h2 v) (loc h3 w) (mkCell K h1 h1 h2 h2 h3 h3 a1 a2 a3 C) =
      1000^(2*K) * (ev a1 (loc h1 u) + ev a2 (loc h2 v) + ev a3 (loc h3 w) - (C + (errR h1 h2 + errR h2 h3 + errR h3 h1) : ℤ) +
        2^60 * (rootR K R h1 h2 u v w + rootR K R h2 h3 v w u + rootR K R h3 h1 w u v)) := by
  have X : ∀ {h : Half} (_ : shapeOk K R h = true) (t : ℝ), affV oR h.l h.w (loc h t) = 1000 * t := fun hh t => loc_mul hh t
  have e : cellV oR (loc h1 u) (loc h2 v) (loc h3 w) (mkCell K h1 h1 h2 h2 h3 h3 a1 a2 a3 C) =
      ((1000^(2*K):ℤ):ℝ) * (hor oR (loc h1 u) (subH (C + (errR h1 h2 + errR h2 h3 + errR h3 h1)) a1) + (hor oR (loc h2 v) a2 + hor oR (loc h3 w) a3)) +
      (rootV oR 1000 (((1000^(2*K-2):ℤ)):ℝ) (affV oR h1.l h1.w (loc h1 u)) (affV oR h2.l h2.w (loc h2 v)) (affV oR h3.l h3.w (loc h3 w)) (loc h1 u) (loc h2 v) (mkRoot h1 h2) +
      (rootV oR 1000 (((1000^(2*K-2):ℤ)):ℝ) (affV oR h2.l h2.w (loc h2 v)) (affV oR h3.l h3.w (loc h3 w)) (affV oR h1.l h1.w (loc h1 u)) (loc h2 v) (loc h3 w) (mkRoot h2 h3) +
       rootV oR 1000 (((1000^(2*K-2):ℤ)):ℝ) (affV oR h3.l h3.w (loc h3 w)) (affV oR h1.l h1.w (loc h1 u)) (affV oR h2.l h2.w (loc h2 v)) (loc h3 w) (loc h1 u) (mkRoot h3 h1))) := rfl
  rw [e, X s1, X s2, X s3, hor_ev, hor_ev, hor_ev, ev_subH]
  push_cast only [Int.cast_pow, Int.cast_ofNat]
  rw [root_real hK s1 s2, root_real hK s2 s3, root_real hK s3 s1]
  push_cast; ring

/-- The weight of an edge. -/
def Gw (T : Table) (J : Hin) (s : ℕ) (t : ℝ) : ℝ := ev (quad (J.b s)) (loc (T.hf s 0) t) / 2^16

theorem quad_bd (b : ℕ × ℕ × ℕ) {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ ev (quad b) x ∧ ev (quad b) x ≤ bsum b := by
  obtain ⟨a, b, c⟩ := b
  have e : ev (quad (a, b, c)) x = a * (1-x)^2 + 2 * b * (x * (1-x)) + c * x^2 := by
    simp only [quad, Plan.ev_cons, Plan.ev_nil, Int.ofNat_eq_natCast]; push_cast; ring
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have y0 : 0 ≤ 1 - x := by linarith [h.2]
  have x0 := h.1
  rw [e]
  refine ⟨by positivity, ?_⟩
  simp only [bsum]; push_cast
  have h1 : (a:ℝ) * (1-x)^2 ≤ a * 1 := mul_le_mul_of_nonneg_left (by nlinarith) a0
  have h2 : (b:ℝ) * (2 * (x * (1-x))) ≤ b * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - (1-x))]) b0
  have h3 : (c:ℝ) * x^2 ≤ c * 1 := mul_le_mul_of_nonneg_left (by nlinarith) c0
  linarith

theorem Gw_nonneg {T : Table} {J : Hin} {s : ℕ} {t : ℝ} (hs : shapeOk T.K T.R (T.hf s 0) = true) (h : InBand (T.hf s 0) t) : 0 ≤ Gw T J s t :=
  div_nonneg (quad_bd _ (loc_mem hs h)).1 (by positivity)

/-- `p/2^22` approximates `1/|x-y|` in the band. -/
def CfGood (h : Half) (p : List ℤ) (ε : ℕ) : Prop := ∀ t, t < 1 → InBand h t → |cf t - ev p (loc h t) / 2^22| ≤ (ε:ℝ) / 2^22

theorem cf_good {K R : ℕ} {h : Half} {p : List ℤ} {ε : ℕ} {d : ℤ} {c1 c2 c3 : List ℤ} (hs : shapeOk K R h = true)
    (ck : cfOk h p (Int.ofNat ε) d c1 c2 c3 = true) : CfGood h p ε := by
  intro t t1 ht
  simp only [cfOk, Bool.and_eq_true] at ck
  have x := loc_mem hs ht
  have e := loc_mul hs t
  have a := pos01_sound ck.1.1 x
  have b := pos01_sound ck.1.2 x
  have c := pos01_sound ck.2 x
  simp only [Plan.ev_sub, Plan.ev_add, Plan.ev_mul, Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero, Int.ofNat_eq_natCast, Int.cast_natCast] at a b c
  have r : ((2 * (1000 - h.l) : ℤ) : ℝ) + loc h t * ((-2 * h.w : ℤ) : ℝ) = 1000 * (2 - 2 * t) := by push_cast; linarith
  rw [r] at b c
  have y0 := Plan.cf_pos t1
  have y2 := Plan.cf_sq t1
  set y := cf t
  set Q := ev p (loc h t)
  have q : 0 < 1000 * (2 - 2 * t) := by linarith
  have y6 : (y * 2^22)^2 * (1000 * (2 - 2*t)) = 1000 * 2^44 := by
    have : (y * 2^22)^2 * (1000 * (2 - 2*t)) = (y^2 * (2 - 2*t)) * (1000 * 2^44) := by ring
    rw [this, y2, one_mul]
  push_cast at b c
  have e0 : (0:ℝ) ≤ ε := Nat.cast_nonneg _
  have u1 : y * 2^22 ≤ ε + Q := by
    by_contra! bad
    have : (ε + Q)^2 ≤ (y * 2^22)^2 := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right this q.le
    nlinarith [y6]
  have u2 : Q - ε ≤ y * 2^22 := by
    by_contra! bad
    have : (y * 2^22)^2 ≤ (Q - ε)^2 := by gcongr
    have := mul_le_mul_of_nonneg_right this q.le
    nlinarith [y6]
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith

/-- The loss at one edge. -/
theorem hin_loss {G B e a b p q η : ℝ} (g0 : 0 ≤ G) (g1 : G ≤ B) (he : |e| ≤ 1) (a0 : 0 ≤ a) (a2 : a ≤ 2) (b0 : 0 ≤ b) (b2 : b ≤ 2)
    (ha : |a - p| ≤ η) (hb : |b - q| ≤ η) (h1 : η ≤ 1) : G * (e * (a * b)) ≤ G * (e * (p * q)) + 5 * η * B := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans ha
  have hp : |p| ≤ 3 := by rw [abs_le] at ha ⊢; constructor <;> linarith [ha.1, ha.2]
  have k : |a * b - p * q| ≤ 5 * η := by
    have e1 : a * b - p * q = (a - p) * b + p * (b - q) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg b0]
    have := mul_le_mul ha b2 b0 η0
    have := mul_le_mul hp hb (abs_nonneg _) (by norm_num)
    linarith
  have m : |G * (e * (a * b - p * q))| ≤ B * (1 * (5 * η)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg g0]
    exact mul_le_mul g1 (mul_le_mul he k (abs_nonneg _) zero_le_one) (by positivity) (g0.trans g1)
  have := (abs_le.mp m).2
  have e2 : G * (e * (a * b - p * q)) = G * (e * (a * b)) - G * (e * (p * q)) := by ring
  rw [e2] at this
  linarith

/-- The hinge terms of a triangle. -/
def hsum3 (G1 G2 G3 u v w : ℝ) : ℝ :=
  G1 * ((1 + u - v - w) * (cf v * cf w)) + G2 * ((1 + v - w - u) * (cf w * cf u)) + G3 * ((1 + w - u - v) * (cf u * cf v))

/-- The inequality of the triples of kind 0 with the states `s1, s2, s3`. -/
def FaceOk (T : Table) (J : Hin) (s1 s2 s3 : ℕ) (L : List (List (List ℤ))) (C : ℤ) : Prop := ∀ u v w : ℝ,
  InBand (T.hf s1 0) u → InBand (T.hf s2 0) v → InBand (T.hf s3 0) w → (s1 = s2 → u ≤ v) → (s2 = s3 → v ≤ w) → Supported u v w →
  (C:ℝ) / 2^60 - gram3 u v w * hor3 oR (loc (T.hf s1 0) u) (loc (T.hf s2 0) v) (loc (T.hf s3 0) w) L / 2^60 +
      hsum3 (Gw T J s1 u) (Gw T J s2 v) (Gw T J s3 w) u v w +
      ((errR (T.hf s1 0) (T.hf s2 0) + errR (T.hf s2 0) (T.hf s3 0) + errR (T.hf s3 0) (T.hf s1 0) : ℤ) : ℝ) / 2^60 ≤
    (ev (T.al s1 0) (loc (T.hf s1 0) u) + ev (T.al s2 0) (loc (T.hf s2 0) v) + ev (T.al s3 0) (loc (T.hf s3 0) w)) / 2^60 +
      (rootR T.K T.R (T.hf s1 0) (T.hf s2 0) u v w + rootR T.K T.R (T.hf s2 0) (T.hf s3 0) v w u + rootR T.K T.R (T.hf s3 0) (T.hf s1 0) w u v)

theorem face_ok {T : Table} {J : Hin} {s1 s2 s3 : ℕ} {L : List (List (List ℤ))} {C : ℤ} {z : Siz} {tr : P24.Sep.Tri} (hε : J.ε ≤ 2^22)
    (g1 : CfGood (T.hf s1 0) (J.p s1) J.ε) (g2 : CfGood (T.hf s2 0) (J.p s2) J.ε) (g3 : CfGood (T.hf s3 0) (J.p s3) J.ε)
    (ck : faceB T J s1 s2 s3 L C z tr = true) : FaceOk T J s1 s2 s3 L C := by
  intro u v w hu hv hw o1 o2 sup
  unfold faceB at ck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ck
  obtain ⟨⟨⟨⟨m0, k2⟩, hs⟩, hb⟩, hc⟩ := ck
  have m0' : (0:ℝ) ≤ z.m := by exact_mod_cast of_decide_eq_true m0
  have k2' : 2 ≤ T.K := Nat.le_of_ble_eq_true k2
  simp only [Bool.and_eq_true, faceBand, decide_eq_true_eq] at hs hb
  obtain ⟨⟨s1', s2'⟩, s3'⟩ := hs
  obtain ⟨⟨b1, b2⟩, b3⟩ := hb
  have X : ∀ {h : Half} (_ : shapeOk T.K T.R h = true) (t : ℝ), affV oR h.l h.w (loc h t) = 1000 * t := fun hh t => loc_mul hh t
  have k := chk_sound (face_par _ _ _ _ _ _ _) (sup_par _ _ _ _) hc (loc_mem s1' hu) (loc_mem s2' hv) (loc_mem s3' hw)
    (fun e => by have e := Nat.eq_of_beq_eq_true e; have o := o1 e; rw [← e]; exact loc_mono s1' o)
    (fun e => by have e := Nat.eq_of_beq_eq_true e; have o := o2 e; rw [← e]; exact loc_mono s2' o)
    (by
      show (z.m:ℝ) * (((441:ℤ):ℝ) * ((((1000:ℤ):ℝ) + -affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u)) *
          ((((1000:ℤ):ℝ) + -affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v)) * (((1000:ℤ):ℝ) + -affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w)))) +
        ((92:ℤ):ℝ) * (((1000:ℤ):ℝ) * (affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) * affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) +
          (affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) * affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) +
            affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w) * affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w))) + ((-(1000*1000*1000) : ℤ):ℝ) +
          -(((2:ℤ):ℝ) * (affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) * (affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) * affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w)))))) ≤ 0
      rw [X s1', X s2', X s3']
      refine mul_nonpos_of_nonneg_of_nonpos m0' ?_
      have g := sup.2
      unfold gram3 at g
      push_cast
      nlinarith [g])
  have val : faceV oR (1000^(2*T.K-1)) (1000^(2*T.K-3)) (T.hf s1 0) (T.hf s2 0) (T.hf s3 0) (mkFace J s1 s2 s3 L)
      (mkCell T.K (T.hf s1 0) (T.hf s1 0) (T.hf s2 0) (T.hf s2 0) (T.hf s3 0) (T.hf s3 0) (T.al s1 0) (T.al s2 0) (T.al s3 0) (C + hinE J s1 s2 s3))
      (loc (T.hf s1 0) u) (loc (T.hf s2 0) v) (loc (T.hf s3 0) w) =
      cellV oR (loc (T.hf s1 0) u) (loc (T.hf s2 0) v) (loc (T.hf s3 0) w)
        (mkCell T.K (T.hf s1 0) (T.hf s1 0) (T.hf s2 0) (T.hf s2 0) (T.hf s3 0) (T.hf s3 0) (T.al s1 0) (T.al s2 0) (T.al s3 0) (C + hinE J s1 s2 s3)) +
      (((1000^(2*T.K-3) : ℤ):ℝ) * (((1000*1000*1000 : ℤ):ℝ) + -(((1000:ℤ):ℝ) * (affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) * affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) +
          (affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) * affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) +
            affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w) * affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w)))) +
          ((2:ℤ):ℝ) * (affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) * (affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) * affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w))))) *
        hor3 oR (loc (T.hf s1 0) u) (loc (T.hf s2 0) v) (loc (T.hf s3 0) w) L +
      -(((1000^(2*T.K-1) : ℤ):ℝ) * (hor oR (loc (T.hf s1 0) u) (quad (J.b s1)) * ((((1000:ℤ):ℝ) + affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) +
            -(affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) + affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w))) *
            (hor oR (loc (T.hf s2 0) v) (J.p s2) * hor oR (loc (T.hf s3 0) w) (J.p s3))) +
          (hor oR (loc (T.hf s2 0) v) (quad (J.b s2)) * ((((1000:ℤ):ℝ) + affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v) +
            -(affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w) + affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u))) *
            (hor oR (loc (T.hf s3 0) w) (J.p s3) * hor oR (loc (T.hf s1 0) u) (J.p s1))) +
          hor oR (loc (T.hf s3 0) w) (quad (J.b s3)) * ((((1000:ℤ):ℝ) + affV oR (T.hf s3 0).l (T.hf s3 0).w (loc (T.hf s3 0) w) +
            -(affV oR (T.hf s1 0).l (T.hf s1 0).w (loc (T.hf s1 0) u) + affV oR (T.hf s2 0).l (T.hf s2 0).w (loc (T.hf s2 0) v))) *
            (hor oR (loc (T.hf s1 0) u) (J.p s1) * hor oR (loc (T.hf s2 0) v) (J.p s2)))))) := rfl
  rw [val, cell_val (by omega) s1' s2' s3', X s1', X s2', X s3'] at k
  simp only [hor_ev] at k
  have band : ∀ {h : Half} {t : ℝ}, 411 ≤ h.l ∧ h.l + h.w ≤ 811 → InBand h t → 0.411 ≤ t ∧ t ≤ 0.811 := fun {h t} b i => by
    have b1 : (411:ℝ) ≤ h.l := by exact_mod_cast b.1
    have b2 : (h.l:ℝ) + h.w ≤ 811 := by exact_mod_cast b.2
    exact ⟨by linarith [i.1], by linarith [i.2]⟩
  have hu' := band b1 hu
  have hv' := band b2 hv
  have hw' := band b3 hw
  have cb : ∀ t : ℝ, t ≤ 0.811 → 0 ≤ cf t ∧ cf t ≤ 2 := fun t ht => by
    have p := Plan.cf_pos (show t < 1 by linarith)
    have q := Plan.cf_sq (show t < 1 by linarith)
    exact ⟨p.le, by by_contra! h; nlinarith⟩
  have η1 : (J.ε:ℝ) / 2^22 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hε
  have qb : ∀ s t, shapeOk T.K T.R (T.hf s 0) = true → InBand (T.hf s 0) t → 0 ≤ Gw T J s t ∧ Gw T J s t ≤ bsum (J.b s) / 2^16 := fun s t a b => by
    have := quad_bd (J.b s) (loc_mem a b)
    exact ⟨div_nonneg this.1 (by positivity), div_le_div_of_nonneg_right this.2 (by positivity)⟩
  have G1 := qb s1 u s1' hu
  have G2 := qb s2 v s2' hv
  have G3 := qb s3 w s3' hw
  have e1 := g1 u (by linarith) hu
  have e2 := g2 v (by linarith) hv
  have e3 := g3 w (by linarith) hw
  have l1 := hin_loss G1.1 G1.2 (show |1 + u - v - w| ≤ 1 by rw [abs_le]; constructor <;> linarith) (cb v hv'.2).1 (cb v hv'.2).2 (cb w hw'.2).1 (cb w hw'.2).2 e2 e3 η1
  have l2 := hin_loss G2.1 G2.2 (show |1 + v - w - u| ≤ 1 by rw [abs_le]; constructor <;> linarith) (cb w hw'.2).1 (cb w hw'.2).2 (cb u hu'.2).1 (cb u hu'.2).2 e3 e1 η1
  have l3 := hin_loss G3.1 G3.2 (show |1 + w - u - v| ≤ 1 by rw [abs_le]; constructor <;> linarith) (cb u hu'.2).1 (cb u hu'.2).2 (cb v hv'.2).1 (cb v hv'.2).2 e1 e2 η1
  have P : (0:ℝ) < 1000^(2*T.K) * 2^60 := by positivity
  have p3 : (1000:ℝ)^(2*T.K) = 1000^(2*T.K-3) * 1000^3 := by rw [← pow_add]; congr 1; omega
  have p1 : (1000:ℝ)^(2*T.K) = 1000^(2*T.K-1) * 1000 := by rw [← pow_succ]; congr 1; omega
  have cl : (hinE J s1 s2 s3 : ℝ) / 2^60 = 5 * (J.ε / 2^22) * (bsum (J.b s1) / 2^16) + 5 * (J.ε / 2^22) * (bsum (J.b s2) / 2^16) + 5 * (J.ε / 2^22) * (bsum (J.b s3) / 2^16) := by
    simp only [hinE, Int.ofNat_eq_natCast]; push_cast; ring
  unfold hsum3
  set A := ev (T.al s1 0) (loc (T.hf s1 0) u) + ev (T.al s2 0) (loc (T.hf s2 0) v) + ev (T.al s3 0) (loc (T.hf s3 0) w)
  set Rt := rootR T.K T.R (T.hf s1 0) (T.hf s2 0) u v w + rootR T.K T.R (T.hf s2 0) (T.hf s3 0) v w u + rootR T.K T.R (T.hf s3 0) (T.hf s1 0) w u v
  set Q := hor3 oR (loc (T.hf s1 0) u) (loc (T.hf s2 0) v) (loc (T.hf s3 0) w) L
  set E := errR (T.hf s1 0) (T.hf s2 0) + errR (T.hf s2 0) (T.hf s3 0) + errR (T.hf s3 0) (T.hf s1 0)
  have k' : 0 ≤ (1000:ℝ)^(2*T.K) * 2^60 * (A / 2^60 + Rt - ((C:ℝ) / 2^60 + (hinE J s1 s2 s3 : ℝ) / 2^60 + (E:ℝ) / 2^60) + gram3 u v w * Q / 2^60 -
      (Gw T J s1 u * ((1 + u - v - w) * (ev (J.p s2) (loc (T.hf s2 0) v) / 2^22 * (ev (J.p s3) (loc (T.hf s3 0) w) / 2^22))) +
       Gw T J s2 v * ((1 + v - w - u) * (ev (J.p s3) (loc (T.hf s3 0) w) / 2^22 * (ev (J.p s1) (loc (T.hf s1 0) u) / 2^22))) +
       Gw T J s3 w * ((1 + w - u - v) * (ev (J.p s1) (loc (T.hf s1 0) u) / 2^22 * (ev (J.p s2) (loc (T.hf s2 0) v) / 2^22))))) := by
    refine k.trans_eq ?_
    unfold Gw gram3
    push_cast
    generalize ev (quad (J.b s1)) (loc (T.hf s1 0) u) = q1
    generalize ev (quad (J.b s2)) (loc (T.hf s2 0) v) = q2
    generalize ev (quad (J.b s3)) (loc (T.hf s3 0) w) = q3
    generalize ev (J.p s1) (loc (T.hf s1 0) u) = r1
    generalize ev (J.p s2) (loc (T.hf s2 0) v) = r2
    generalize ev (J.p s3) (loc (T.hf s3 0) w) = r3
    generalize (hinE J s1 s2 s3 : ℝ) = hE
    have a3 : ∀ x : ℝ, 1000^(2*T.K-3) * (1000*1000*1000 * x) = 1000^(2*T.K) * x := fun x => by rw [p3]; ring
    have a1 : ∀ x : ℝ, 1000^(2*T.K-1) * (1000 * x) = 1000^(2*T.K) * x := fun x => by rw [p1]; ring
    have b3 : (1000:ℝ)^(2*T.K-3) * (1000000000 + -(1000 * (1000*u*(1000*u) + (1000*v*(1000*v) + 1000*w*(1000*w)))) + 2*(1000*u*(1000*v*(1000*w)))) =
        1000^(2*T.K) * (1 + 2*u*v*w - u^2 - v^2 - w^2) := by rw [← a3]; ring
    have b1 : (1000:ℝ)^(2*T.K-1) * (q1 * ((1000 + 1000*u + -(1000*v + 1000*w)) * (r2 * r3)) + (q2 * ((1000 + 1000*v + -(1000*w + 1000*u)) * (r3 * r1)) + q3 * ((1000 + 1000*w + -(1000*u + 1000*v)) * (r1 * r2)))) =
        1000^(2*T.K) * (q1 * ((1 + u - v - w) * (r2 * r3)) + q2 * ((1 + v - w - u) * (r3 * r1)) + q3 * ((1 + w - u - v) * (r1 * r2))) := by rw [← a1]; ring
    rw [b3, b1]
    ring
  have k2 := (mul_nonneg_iff_of_pos_left P).mp k'
  rw [cl] at k2
  linarith


/-! ### The assembly -/
/-- The state of a pair. -/
def st (A : Faceted Y) (q : ℤ) (i j : Label) : ℕ :=
  if A.tab i j = true then (if prod Y i j < 0.54 then 1 else 0) else (if 1000 * prod Y i j ≤ q then 2 else 3)
/-- The numbers of third points for which the triple is a face and is no face. -/
def mulE (s c : ℕ) : ℕ := if Nat.ble s 1 then (if Nat.beq c 0 then 2 else 20) else (if Nat.beq c 0 then 0 else 22)

/-- The inequality of the pairs with the state `s`. -/
def PairG (T : Table) (rows : List (List (List ℤ))) (s : ℕ) : Prop := ∀ t, t < 1 → InBand (T.hf s 0) t →
  ev (mix (mulE s) (T.al s) 2) (loc (T.hf s 0) t) / 2^60 ≤
    cf t + (1 + t) * cf t * (Fv (T.hf s 0) t + Fv (T.hf s 0) t) / 2 - (diagR T.K T.R (T.hf s 0) t + diagR T.K T.R (T.hf s 0) t) / 2 - ev (hp rows 0 0) t / 2^60

/-- All that the data have to satisfy: `CF m` is the constant of the faces with `m` weak edges, `CO` that of all other triples, `la` the
factor of the areas, `L m` the polynomial below the area; the scale is `2^60`. -/
structure Cert (T : Table) (J : Hin) (rows : List (List (List ℤ))) (q : ℤ) (L : ℕ → List (List (List ℤ))) (CF : ℕ → ℤ) (CO : ℤ) (la : ℕ) : Prop where
  band0 : (T.hf 0 0).l = 540 ∧ (T.hf 0 0).w = 271
  band1 : (T.hf 1 0).l = 411 ∧ (T.hf 1 0).w = 129
  band2 : (T.hf 2 0).l = -1000 ∧ (T.hf 2 0).w = 1000 + q
  band3 : (T.hf 3 0).l = q ∧ (T.hf 3 0).w = 540 - q
  half : ∀ s, s < 4 → HalfGood T.K T.R (T.hf s 0)
  pair : ∀ s, s < 4 → PairG T rows s
  cell : ∀ s1 s2 s3, s1 ≤ s2 → s2 ≤ s3 → 2 ≤ s3 → s3 < 4 → KeyOk T 1 0 0 0 s1 s2 s3 CO
  face0 : FaceOk T J 0 0 0 (L 0) (CF 0)
  face1 : FaceOk T J 0 0 1 (L 1) (CF 1)
  face2 : FaceOk T J 0 1 1 (L 2) (CF 2)
  area0 : AreaLe (T.hf 0 0) (T.hf 0 0) (T.hf 0 0) True True la (L 0)
  area1 : AreaLe (T.hf 0 0) (T.hf 0 0) (T.hf 1 0) True False la (L 1)
  area2 : AreaLe (T.hf 0 0) (T.hf 1 0) (T.hf 1 0) False True la (L 2)
  tot0 : 6 * 223347074052 * 10^11 * 2^60 ≤ 10^20 * (258 * CF 0 + 6 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la
  tot1 : 6 * 223347074052 * 10^11 * 2^60 ≤ 10^20 * (258 * CF 1 + 6 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la
  tot2 : 6 * 223347074052 * 10^11 * 2^60 ≤ 10^20 * (264 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la

theorem Om_rot (u v w : ℝ) : Area.Om v w u = Area.Om u v w := by
  unfold Area.Om
  rw [show 1 + 2 * v * w * u - v ^ 2 - w ^ 2 - u ^ 2 = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 by ring, show 1 + v + w + u = 1 + u + v + w by ring]
theorem Om_swap (u v w : ℝ) : Area.Om u w v = Area.Om u v w := by
  unfold Area.Om
  rw [show 1 + 2 * u * w * v - u ^ 2 - w ^ 2 - v ^ 2 = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 by ring, show 1 + u + w + v = 1 + u + v + w by ring]
theorem X_rot (la : ℝ) (h : ℝ → ℝ) (u v w : ℝ) : X la h v w u = X la h u v w := by unfold X; rw [Om_rot]; ring
theorem X_swap (la : ℝ) (h : ℝ → ℝ) (u v w : ℝ) : X la h u w v = X la h u v w := by unfold X; rw [Om_swap]; ring

section
variable {T : Table} {J : Hin} {rows : List (List (List ℤ))} {q : ℤ} {L : ℕ → List (List (List ℤ))} {CF : ℕ → ℤ} {CO : ℤ} {la : ℕ}

/-- The weight of the edges as a function of the product. -/
def wgt (T : Table) (J : Hin) (t : ℝ) : ℝ := if t < 0.54 then Gw T J 1 t else Gw T J 0 t

theorem st_symm {A : Faceted Y} (c : Ctx Y A) (q : ℤ) (i j : Label) : st A q j i = st A q i j := by
  unfold st; rw [c.mesh.sym j i, pr_comm Y j i]

theorem st_edge {A : Faceted Y} {q : ℤ} {i j : Label} : A.tab i j = true ↔ st A q i j ≤ 1 := by
  unfold st; split_ifs with h <;> simp [h]
theorem st_lt (A : Faceted Y) (q : ℤ) (i j : Label) : st A q i j < 4 := by unfold st; split_ifs <;> norm_num

theorem st_band (ct : Cert T J rows q L CF CO la) {A : Faceted Y} (c : Ctx Y A) {i j : Label} (h : i ≠ j) :
    InBand (T.hf (st A q i j) 0) (prod Y i j) := by
  have a := abs_real_inner_le_norm (Y i) (Y j)
  rw [c.low.1.2, c.low.1.2, mul_one] at a
  have a1 : -1 ≤ prod Y i j := (abs_le.mp a).1
  unfold st InBand
  split_ifs with e e1 e2
  · have := c.lo i j e
    rw [ct.band1.1, ct.band1.2]; constructor <;> push_cast <;> linarith
  · have := c.hi i j h
    rw [ct.band0.1, ct.band0.2]; push Not at e1; constructor <;> push_cast <;> linarith
  · rw [ct.band2.1, ct.band2.2]; constructor <;> push_cast <;> linarith
  · have := c.non i j h (by simpa using e)
    rw [ct.band3.1, ct.band3.2]; push Not at e2; constructor <;> push_cast <;> linarith

theorem st_wgt {A : Faceted Y} {i j : Label} (e : A.tab i j = true) : wgt T J (prod Y i j) = Gw T J (st A q i j) (prod Y i j) := by
  unfold wgt st; rw [if_pos e]; split_ifs <;> rfl
theorem st_wk {A : Faceted Y} {i j : Label} (e : A.tab i j = true) : wk (prod Y i j) = st A q i j := by
  unfold wk st; rw [if_pos e]

/-- The constant of a triple. -/
abbrev Cc (A : Faceted Y) (T : Table) (J : Hin) (CF : ℕ → ℤ) (CO : ℤ) (la : ℕ) : Label → Label → Label → ℝ :=
  Ct A.tab Y ((la:ℝ) / 2^60) (wgt T J) ((CO:ℝ) / 2^60) ((CF 0:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11)) ((CF 1:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11))
    ((CF 2:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11))

theorem wks_rot (u v w : ℝ) : wks v w u = wks u v w := by unfold wks; ring
theorem wks_swap (u v w : ℝ) : wks u w v = wks u v w := by unfold wks; ring

theorem Cc_rot (A : Faceted Y) (i j k : Label) : Cc A T J CF CO la j k i = Cc A T J CF CO la i j k := by
  unfold Cc Ct
  rw [X_rot _ _ (prod Y j k) (prod Y k i) (prod Y i j), wks_rot (prod Y j k) (prod Y k i) (prod Y i j)]
  exact if_congr ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩ rfl rfl
theorem face_swap {A : Faceted Y} (c : Ctx Y A) (i j k : Label) : (A.tab j i = true ∧ A.tab i k = true ∧ A.tab k j = true) ↔
    (A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) := by
  rw [c.mesh.sym j i, c.mesh.sym i k, c.mesh.sym k j]; tauto
theorem Cc_swap {A : Faceted Y} (c : Ctx Y A) (i j k : Label) : Cc A T J CF CO la j i k = Cc A T J CF CO la i j k := by
  unfold Cc Ct
  rw [pr_comm Y i k, pr_comm Y k j, pr_comm Y j i, X_swap _ _ (prod Y k i) (prod Y i j) (prod Y j k), wks_swap (prod Y k i) (prod Y i j) (prod Y j k),
    X_rot _ _ (prod Y j k) (prod Y k i) (prod Y i j), wks_rot (prod Y j k) (prod Y k i) (prod Y i j)]
  exact if_congr (face_swap c i j k) rfl rfl

theorem sup_ro {u v w : ℝ} (h : Supported u v w) : Supported w u v := by
  obtain ⟨a, b⟩ := h
  rw [← gram_ro w u v] at a b
  exact ⟨a, by rw [show (1 - w) * (1 - u) * (1 - v) = (1 - u) * (1 - v) * (1 - w) by ring]; exact b⟩

/-- The constant of a face in terms of its states. -/
theorem Cc_face {A : Faceted Y} {i j k : Label} (e : A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) {m : ℕ} (hm : m < 3)
    (h : st A q i j + st A q j k + st A q k i = m) :
    Cc A T J CF CO la i j k = (CF m:ℝ) / 2^60 - (la:ℝ) / 2^60 * Area.Om (prod Y i j) (prod Y j k) (prod Y k i) +
      hsum3 (Gw T J (st A q i j) (prod Y i j)) (Gw T J (st A q j k) (prod Y j k)) (Gw T J (st A q k i) (prod Y k i)) (prod Y i j) (prod Y j k) (prod Y k i) := by
  unfold Cc Ct
  rw [if_pos e, X_rot _ _ (prod Y i j) (prod Y j k) (prod Y k i), wks_rot (prod Y i j) (prod Y j k) (prod Y k i)]
  have w : wks (prod Y i j) (prod Y j k) (prod Y k i) = m := by
    unfold wks; rw [st_wk (q := q) e.1, st_wk (q := q) e.2.1, st_wk (q := q) e.2.2]; exact h
  rw [w]
  have cw : ∀ x : ℝ, Cw ((CF 0:ℝ) / 2^60 - x) ((CF 1:ℝ) / 2^60 - x) ((CF 2:ℝ) / 2^60 - x) m = (CF m:ℝ) / 2^60 - x := fun x => by
    interval_cases m <;> simp [Cw]
  rw [cw]
  unfold X hsum3
  rw [st_wgt (q := q) e.1, st_wgt (q := q) e.2.1, st_wgt (q := q) e.2.2]
  ring

/-- The inequalities of the triples whose pairs are ordered by state and product. -/
theorem cells (ct : Cert T J rows q L CF CO la) {A : Faceted Y} (c : Ctx Y A) (i j k : Label) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i)
    (o1 : st A q i j ≤ st A q j k) (o2 : st A q j k ≤ st A q k i) (p1 : st A q i j = st A q j k → prod Y i j ≤ prod Y j k)
    (p2 : st A q j k = st A q k i → prod Y j k ≤ prod Y k i) :
    CelR Y T.K T.R (fun i j => T.hf (st A q i j) 0)
      (fun i j k => T.al (st A q i j) (if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then 0 else 1)) (Cc A T J CF CO la) i j k := by
  have b1 := st_band ct c h1
  have b2 := st_band ct c h2
  have b3 := st_band ct c h3
  have r1 : (A.tab j k = true ∧ A.tab k i = true ∧ A.tab i j = true) ↔ (A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) := by tauto
  have r2 : (A.tab k i = true ∧ A.tab i j = true ∧ A.tab j k = true) ↔ (A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true) := by tauto
  unfold CelR
  simp only [st_symm c q i j, st_symm c q j k, st_symm c q k i, r1, r2]
  by_cases e : A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true
  · simp only [if_pos e]
    have sup := sup_ro (sup_ro (c.dom e.1 e.2.1 e.2.2).2.2.2)
    have sup := sup_ro (sup_ro sup)
    have no : ¬(st A q i j = 1 ∧ st A q j k = 1 ∧ st A q k i = 1) := fun s => by
      have w : ∀ a b, A.tab a b = true → st A q a b = 1 → prod Y a b < 0.54 := fun a b ab s => by
        unfold st at s; rw [if_pos ab] at s; by_contra h; rw [if_neg h] at s; exact absurd s (by norm_num)
      exact three sup (c.lo _ _ e.1) (c.lo _ _ e.2.1) (c.lo _ _ e.2.2) (w _ _ e.1 s.1) (w _ _ e.2.1 s.2.1) (w _ _ e.2.2 s.2.2)
    have key : ∀ (s1 s2 s3 m : ℕ) (O1 O2 : Prop), m < 3 → s1 + s2 + s3 = m → (O1 → s1 = s2) → (O2 → s2 = s3) → FaceOk T J s1 s2 s3 (L m) (CF m) →
        AreaLe (T.hf s1 0) (T.hf s2 0) (T.hf s3 0) O1 O2 la (L m) → st A q i j = s1 → st A q j k = s2 → st A q k i = s3 →
        Cc A T J CF CO la i j k + ((errR (T.hf (st A q i j) 0) (T.hf (st A q j k) 0) + errR (T.hf (st A q j k) 0) (T.hf (st A q k i) 0) +
            errR (T.hf (st A q k i) 0) (T.hf (st A q i j) 0) : ℤ) : ℝ) / 2^60 ≤
          (ev (T.al (st A q i j) 0) (loc (T.hf (st A q i j) 0) (tt Y i j)) + ev (T.al (st A q j k) 0) (loc (T.hf (st A q j k) 0) (tt Y j k)) +
            ev (T.al (st A q k i) 0) (loc (T.hf (st A q k i) 0) (tt Y k i))) / 2^60 +
          (rootR T.K T.R (T.hf (st A q i j) 0) (T.hf (st A q j k) 0) (tt Y i j) (tt Y j k) (tt Y k i) +
            rootR T.K T.R (T.hf (st A q j k) 0) (T.hf (st A q k i) 0) (tt Y j k) (tt Y k i) (tt Y i j) +
            rootR T.K T.R (T.hf (st A q k i) 0) (T.hf (st A q i j) 0) (tt Y k i) (tt Y i j) (tt Y j k)) := fun s1 s2 s3 m O1 O2 hm sm x1 x2 f a t1 t2 t3 => by
      have C := Cc_face (T := T) (J := J) (CF := CF) (CO := CO) (la := la) (q := q) e hm (by rw [t1, t2, t3]; exact sm)
      rw [t1] at b1 p1 C
      rw [t2] at b2 p1 p2 C
      rw [t3] at b3 p2 C
      have f' := f _ _ _ b1 b2 b3 p1 p2 sup
      have a' := a _ _ _ b1 b2 b3 (fun o => p1 (x1 o)) (fun o => p2 (x2 o)) sup
      rw [C, t1, t2, t3]
      change _ ≤ (ev (T.al s1 0) (loc (T.hf s1 0) (prod Y i j)) + ev (T.al s2 0) (loc (T.hf s2 0) (prod Y j k)) + ev (T.al s3 0) (loc (T.hf s3 0) (prod Y k i))) / 2^60 +
        (rootR T.K T.R (T.hf s1 0) (T.hf s2 0) (prod Y i j) (prod Y j k) (prod Y k i) + rootR T.K T.R (T.hf s2 0) (T.hf s3 0) (prod Y j k) (prod Y k i) (prod Y i j) +
          rootR T.K T.R (T.hf s3 0) (T.hf s1 0) (prod Y k i) (prod Y i j) (prod Y j k))
      linarith
    have l3 := st_edge (q := q) |>.mp e.2.2
    have cases : (st A q i j = 0 ∧ st A q j k = 0 ∧ st A q k i = 0) ∨ (st A q i j = 0 ∧ st A q j k = 0 ∧ st A q k i = 1) ∨ (st A q i j = 0 ∧ st A q j k = 1 ∧ st A q k i = 1) := by omega
    rcases cases with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩
    · exact key 0 0 0 0 True True (by norm_num) rfl (fun _ => rfl) (fun _ => rfl) ct.face0 ct.area0 a b d
    · exact key 0 0 1 1 True False (by norm_num) rfl (fun _ => rfl) (fun h => h.elim) ct.face1 ct.area1 a b d
    · exact key 0 1 1 2 False True (by norm_num) rfl (fun h => h.elim) (fun _ => rfl) ct.face2 ct.area2 a b d
  · have C : Cc A T J CF CO la i j k = (CO:ℝ) / 2^60 := if_neg e
    simp only [if_neg e]
    rw [C]
    have s3 : 2 ≤ st A q k i := by
      by_contra! h
      exact e ⟨(st_edge (q := q)).mpr (by omega), (st_edge (q := q)).mpr (by omega), (st_edge (q := q)).mpr (by omega)⟩
    have k := ct.cell _ _ _ o1 o2 s3 (st_lt A q k i) _ _ _ b1 b2 b3 p1 p2 (gram c.low.1 i j k)
    rw [← add_div, ← Int.cast_add]
    exact k

/-- The inequality of a pair with the sum over the third points. -/
theorem pairs {A : Faceted Y} (c : Ctx Y A) {i j : Label} (h : i ≠ j) :
    T1 (fun k => ev (T.al (st A q i j) (if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then 0 else 1)) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60) i j =
      ev (mix (mulE (st A q i j)) (T.al (st A q i j)) 2) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60 := by
  have t := c.third_sum (fun i j => ev (T.al (st A q i j) 0) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60)
    (fun i j => ev (T.al (st A q i j) 1) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60) h
  have e : T1 (fun k => ev (T.al (st A q i j) (if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then 0 else 1)) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60) i j =
      if A.tab i j = true then 2 * (ev (T.al (st A q i j) 0) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60) + 20 * (ev (T.al (st A q i j) 1) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60)
      else 22 * (ev (T.al (st A q i j) 1) (loc (T.hf (st A q i j) 0) (tt Y i j)) / 2^60) := by
    rw [← t, T1]
    refine sum_congr rfl fun k _ => ?_
    by_cases a : k ≠ i ∧ k ≠ j
    · rw [if_pos a, if_pos a]; split_ifs <;> rfl
    · rw [if_neg a, if_neg a]
  rw [e, ev_mix, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  by_cases g : A.tab i j = true
  · have s := (st_edge (q := q)).mp g
    have m0 : mulE (st A q i j) 0 = 2 := by unfold mulE; rw [Nat.ble_eq_true_of_le s]; rfl
    have m1 : mulE (st A q i j) 1 = 20 := by unfold mulE; rw [Nat.ble_eq_true_of_le s]; rfl
    rw [if_pos g, m0, m1]; push_cast; ring
  · have s : Nat.ble (st A q i j) 1 = false := by
      rw [Bool.eq_false_iff]; exact fun h => g ((st_edge (q := q)).mpr (Nat.le_of_ble_eq_true h))
    have m0 : mulE (st A q i j) 0 = 0 := by unfold mulE; rw [s]; rfl
    have m1 : mulE (st A q i j) 1 = 22 := by unfold mulE; rw [s]; rfl
    rw [if_neg g, m0, m1]; push_cast; ring

/-- S17 from the data. -/
theorem s17_of (ct : Cert T J rows q L CF CO la) (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) : S17 := by
  intro Y low A i j k t
  by_contra! bad
  have c := ctx h09 h10 h11 h12 h15 h16 low A
  have sh : ∀ s, s < 4 → shapeOk T.K T.R (T.hf s 0) = true := fun s hs => (ct.half s hs).shape
  have w0 : ∀ t, 0.4112 < t → t < 0.811 → 0 ≤ wgt T J t := fun t a b => by
    unfold wgt
    split_ifs with e
    · refine Gw_nonneg (sh 1 (by norm_num)) ?_
      unfold InBand; rw [ct.band1.1, ct.band1.2]; constructor <;> push_cast <;> linarith
    · refine Gw_nonneg (sh 0 (by norm_num)) ?_
      push Not at e
      unfold InBand; rw [ct.band0.1, ct.band0.2]; constructor <;> push_cast <;> linarith
  have cell : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → CelR Y T.K T.R (fun i j => T.hf (st A q i j) 0)
      (fun i j k => T.al (st A q i j) (if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then 0 else 1)) (Cc A T J CF CO la) i j k := by
    refine sort3 (P := fun i j k => CelR Y T.K T.R (fun i j => T.hf (st A q i j) 0)
      (fun i j k => T.al (st A q i j) (if A.tab i j = true ∧ A.tab j k = true ∧ A.tab k i = true then 0 else 1)) (Cc A T J CF CO la) i j k) (fun i j k h => h.rot (Cc_rot A))
      (fun i j k h1 h2 h3 h => h.swap (Cc_swap c) (fun i j k => by simp only [st_symm c q i j, face_swap c i j k]) (fun i j _ => by simp only [st_symm c q i j, and_self]) h1 h2 h3)
      (κ := ℕ ×ₗ ℝ) (fun i j => toLex (st A q i j, tt Y i j)) (fun i j => by simp only [st_symm c q i j, tt_symm (Y := Y) i j]) (fun i j k h1 h2 h3 a b => ?_)
    have a' := Prod.Lex.toLex_le_toLex.mp a
    have b' := Prod.Lex.toLex_le_toLex.mp b
    simp only at a' b'
    exact cells ct c i j k h1 h2 h3 (by rcases a' with h | h <;> omega) (by rcases b' with h | h <;> omega)
      (fun e => by rcases a' with h | h <;> [omega; exact h.2]) (fun e => by rcases b' with h | h <;> [omega; exact h.2])
  have p := progR low.1 low.2.1 rows (fun _ => 0) (fun _ _ => 0) (fun i j _ => ct.half _ (st_lt A q i j)) (fun i j h => st_band ct c h) cell
    (fun i j h => by
      have k := ct.pair _ (st_lt A q i j) _ (tt_lt low.1 h) (st_band ct c h)
      rw [add_zero, pairs c h]
      simp only [st_symm c q i j]
      exact k)
  have z : S2 (fun _ _ : Fin 24 => (0:ℝ)) = 0 := by simp [S2]
  rw [z, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at p
  have E := low.2.2
  have pi := Real.pi_lt_d20
  have l0 : (0:ℝ) ≤ la := Nat.cast_nonneg _
  have lp : (la:ℝ) * Real.pi ≤ la * 3.14159265358979323847 := mul_le_mul_of_nonneg_left pi.le l0
  have t0 : ((6 * 223347074052 * 10^11 * 2^60 : ℤ):ℝ) ≤ ((10^20 * (258 * CF 0 + 6 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la : ℤ):ℝ) := Int.cast_le.mpr ct.tot0
  have t1 : ((6 * 223347074052 * 10^11 * 2^60 : ℤ):ℝ) ≤ ((10^20 * (258 * CF 1 + 6 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la : ℤ):ℝ) := Int.cast_le.mpr ct.tot1
  have t2 : ((6 * 223347074052 * 10^11 * 2^60 : ℤ):ℝ) ≤ ((10^20 * (264 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la : ℤ):ℝ) := Int.cast_le.mpr ct.tot2
  have S := c.total (la := (la:ℝ) / 2^60) (CO := (CO:ℝ) / 2^60) (C0 := (CF 0:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11)) (C1 := (CF 1:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11))
    (C2 := (CF 2:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11)) (h := wgt T J) (B := 6 * U + 72 * ((hp rows 0 0).sum:ℝ) / 2^60 - 11880 * ((CO:ℝ) / 2^60))
    w0 ?_ ?_ ?_ t bad.1 bad.2
  · have : S3 (Ct A.tab Y ((la:ℝ) / 2^60) (wgt T J) ((CO:ℝ) / 2^60) ((CF 0:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11)) ((CF 1:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11))
        ((CF 2:ℝ) / 2^60 - (la:ℝ) / 2^60 * (Real.pi / 11))) = S3 (Cc A T J CF CO la) := rfl
    rw [this] at S
    simp only [Nat.cast_ofNat] at p
    linarith
  all_goals
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at t0 t1 t2
    unfold U
    generalize ((hp rows 0 0).sum:ℝ) = D at *
    linarith

end
end P24.Count
