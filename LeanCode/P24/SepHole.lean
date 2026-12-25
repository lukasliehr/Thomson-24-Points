import P24.SepTyped

/-! A lower bound of the energy when all points lie on one side of a plane: programs with a pole. -/
noncomputable section
namespace P24.Sep
open Finset
open scoped RealInnerProductSpace
open Plan (Poly ev hp cf add sub smul)

/-- The data: bands `u` of the height above the pole with kernels, force and share, bands `t` of the products. -/
structure Hole where
  K : ℕ
  R : ℕ
  ul : ℕ → ℤ
  uw : ℕ → ℤ
  ker : ℕ → List (List (List ℤ))
  F : ℕ → List ℤ
  M : ℕ → ℤ
  be : ℕ → List ℤ
  tl : ℕ → ℤ
  tw : ℕ → ℤ
  q : ℕ → List ℤ
  ε : ℕ → ℤ
  ta : ℕ → List ℤ

namespace Hole
variable (T : Hole)
def kh (a : ℕ) : Half := ⟨T.ul a, T.uw a, T.ker a, [], [], 0, 0⟩
def fh (a : ℕ) : Half := ⟨T.ul a, T.uw a, List.replicate (T.K+1) [], T.F a, [], T.M a, 0⟩
def th (c : ℕ) : Half := ⟨T.tl c, T.tw c, List.replicate (T.K+1) [], [], T.q c, 1, T.ε c⟩

/-- The inequality of two points with the bands `a, b` and the band `c` of their product. -/
def KeyH (a b c : ℕ) (C : ℤ) : Prop := ∀ u v t : ℝ, InBand (T.kh a) u → InBand (T.kh b) v → InBand (T.th c) t → (a = b → u ≤ v) →
  0 ≤ 1 + 2*u*v*t - u^2 - v^2 - t^2 →
  ((C + (T.M a * T.ε c + T.M b * T.ε c) : ℤ) : ℝ) / 2^60 ≤
    (ev (T.be a) (loc (T.kh a) u) + ev (T.be b) (loc (T.kh b) v) + ev (T.ta c) (loc (T.th c) t)) / 2^60 +
    ((u - v*t) * (Fv (T.fh b) v * qv (T.th c) t) + (v - t*u) * (Fv (T.fh a) u * qv (T.th c) t) -
      ∑ l ∈ range (T.K+1), ∑ r ∈ range T.R, psi (T.kh a) l r u * psi (T.kh b) l r v * Zonal.Q l u v t)

def keyB (a b c : ℕ) (C : ℤ) (z : Siz) (tr : Tri) : Bool :=
  decide (0 ≤ z.m) && Nat.ble 1 T.K &&
  (shapeOk T.K T.R (T.fh a) && shapeOk T.K T.R (T.kh a) && shapeOk T.K T.R (T.kh b) && shapeOk T.K T.R (T.fh b) &&
    shapeOk T.K T.R (T.th c) && shapeOk T.K T.R (T.th c)) &&
  cellOk z (Nat.beq a b) false (mkCell T.K (T.fh a) (T.kh a) (T.kh b) (T.fh b) (T.th c) (T.th c) (T.be a) (T.be b) (T.ta c) C) tr

variable {T}
theorem psi_nil (K l r : ℕ) (a b M ε : ℤ) (F q : List ℤ) (t : ℝ) : psi ⟨a, b, List.replicate (K+1) [], F, q, M, ε⟩ l r t = 0 := by
  unfold psi
  have : (List.replicate (K+1) ([] : List (List ℤ))).getD l [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [this]; simp

theorem key_ok {a b c : ℕ} {C : ℤ} {z : Siz} {tr : Tri} (h : T.keyB a b c C z tr = true) : T.KeyH a b c C := by
  intro u v t hu hv ht o hd
  unfold keyB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨m0, k1⟩, hs⟩, hc⟩ := h
  have hs' := hs
  simp only [Bool.and_eq_true] at hs'
  have k := cell_real (Nat.le_of_ble_eq_true k1) hc (by simpa using m0) hs ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (show InBand (T.fh a) u from hu) hv ht (fun e => by
      have e := Nat.eq_of_beq_eq_true e
      subst e
      exact loc_mono hs'.1.1.1.1.2 (o rfl)) (fun e => by simp at e) (by linarith [hd])
  have e1 : errR (T.kh a) (T.kh b) + errR (T.fh b) (T.th c) + errR (T.th c) (T.fh a) = T.M a * T.ε c + T.M b * T.ε c := by
    simp only [errR, kh, fh, th]; ring
  rw [e1] at k
  refine k.trans (le_of_eq ?_)
  have f0 : ∀ a u, Fv (T.kh a) u = 0 := fun a u => by simp [Fv, kh]
  have q0 : ∀ a u, qv (T.kh a) u = 0 := fun a u => by simp [qv, kh]
  have q1 : ∀ a u, qv (T.fh a) u = 0 := fun a u => by simp [qv, fh]
  have f1 : ∀ c u, Fv (T.th c) u = 0 := fun a u => by simp [Fv, th]
  have p1 : ∀ a l r u, psi (T.fh a) l r u = 0 := fun a l r u => psi_nil ..
  have p2 : ∀ a l r u, psi (T.th a) l r u = 0 := fun a l r u => psi_nil ..
  have L : loc (T.fh a) u = loc (T.kh a) u := rfl
  simp only [rootR, f0, q0, q1, f1, p1, p2, L, zero_mul, mul_zero, sum_const_zero, sub_zero, add_zero, zero_add, zero_sub]
  ring

/-- What is known about a band of the heights. -/
structure Good (T : Hole) (a : ℕ) : Prop where
  F : ∀ u, InBand (T.kh a) u → |Fv (T.fh a) u| ≤ T.M a / 2^30
  be : ∀ u, InBand (T.kh a) u → diagR T.K T.R (T.kh a) u ≤ -(46 * ev (T.be a) (loc (T.kh a) u) / 2^60)

def bandB (T : Hole) (a : ℕ) (d : ℤ) (c1 c2 c3 : List ℤ) : Bool :=
  shapeOk T.K T.R (T.kh a) && (pos01 (sub [T.M a] (T.F a)) d c1 && (pos01 (add [T.M a] (T.F a)) d c2 &&
    pos01 (sub (smul (-46 * 1000^(2*T.K)) (T.be a)) (dgs (sub [1000000] (Plan.mul [T.ul a, T.uw a] [T.ul a, T.uw a])) 1000000 (T.ker a)).1) d c3))

theorem band_good {a : ℕ} {d : ℤ} {c1 c2 c3 : List ℤ} (h : T.bandB a d c1 c2 c3 = true) : T.Good a := by
  simp only [bandB, Bool.and_eq_true] at h
  obtain ⟨hs, h1, h2, h3⟩ := h
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have x := loc_mem hs hu
    have p := pos01_sound h1 x
    have q := pos01_sound h2 x
    simp only [Plan.ev_sub, Plan.ev_add, Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero] at p q
    have e : Fv (T.fh a) u = ev (T.F a) (loc (T.kh a) u) / 2^30 := rfl
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^30 by positivity), div_le_div_iff_of_pos_right (by positivity), abs_le]
    exact ⟨by linarith, by linarith⟩
  · have p := pos01_sound h3 (loc_mem hs hu)
    rw [Plan.ev_sub, Plan.ev_smul] at p
    have e := diag_real hs (T.ul a) (T.uw a) rfl rfl u
    rw [show (dgs (sub [1000000] (Plan.mul [T.ul a, T.uw a] [T.ul a, T.uw a])) 1000000 (T.ker a)) =
      dgs (sub [1000000] (Plan.mul [T.ul a, T.uw a] [T.ul a, T.uw a])) 1000000 (T.kh a).ker from rfl, e] at p
    push_cast at p
    have P : (0:ℝ) < 1000^(2*T.K) := by positivity
    have k : 0 < (1000:ℝ)^(2*T.K) * (-(46 * ev (T.be a) (loc (T.kh a) u)) - 2^60 * diagR T.K T.R (T.kh a) u) := by refine p.trans_eq ?_; ring
    have k := (pos_iff_pos_of_mul_pos k).mp P
    rw [← neg_div, le_div_iff₀ (by positivity)]
    linarith
end Hole

theorem gramv {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    0 ≤ 1 + 2 * ⟪a,b⟫ * ⟪b,c⟫ * ⟪c,a⟫ - ⟪a,b⟫ ^ 2 - ⟪b,c⟫ ^ 2 - ⟪c,a⟫ ^ 2 := by
  have k := abs_real_inner_le_norm (a - ⟪b,a⟫ • b) (c - ⟪b,c⟫ • b)
  have n : ∀ p : V, ‖p‖ = 1 → ‖p - ⟪b,p⟫ • b‖ ^ 2 = 1 - ⟪b,p⟫ ^ 2 := fun p hp => by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hb, hp, real_inner_comm]; simp; ring
  have e : ⟪a - ⟪b,a⟫ • b, c - ⟪b,c⟫ • b⟫ = ⟪a,c⟫ - ⟪b,a⟫ * ⟪b,c⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, real_inner_comm b a]; ring
  rw [e] at k
  have k := mul_self_le_mul_self (abs_nonneg _) k
  rw [abs_mul_abs_self] at k
  have c' : ‖a - ⟪b,a⟫ • b‖ * ‖c - ⟪b,c⟫ • b‖ * (‖a - ⟪b,a⟫ • b‖ * ‖c - ⟪b,c⟫ • b‖) = (1 - ⟪b,a⟫ ^ 2) * (1 - ⟪b,c⟫ ^ 2) := by
    rw [← n a ha, ← n c hc]; ring
  rw [c', real_inner_comm c a, real_inner_comm a b] at k
  nlinarith [k]

theorem sinev {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) : |⟪a,c⟫ - ⟪b,a⟫ * ⟪b,c⟫| ≤ 1 := by
  have g := gramv ha hb hc
  rw [real_inner_comm b a, real_inner_comm a c] at g
  rw [abs_le_one_iff_mul_self_le_one]
  have b1 : ∀ p : V, ‖p‖ = 1 → ⟪b,p⟫ ^ 2 ≤ 1 := fun p hp => by
    have := abs_real_inner_le_norm b p
    rw [hb, hp, mul_one] at this
    exact (sq_le_one_iff_abs_le_one _).mpr this
  nlinarith [g, mul_nonneg (sq_nonneg ⟪b,a⟫) (sub_nonneg.mpr (b1 c hc)), sq_nonneg ⟪b,c⟫, b1 a ha]

theorem S2_left (g : Fin 24 → ℝ) : S2 (fun i _ : Fin 24 => g i) = 23 * ∑ i, g i := by
  unfold S2
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have : (univ.filter fun j : Fin 24 => i ≠ j) = univ.erase i := by ext j; simp [ne_comm]
  rw [this, card_erase_of_mem (mem_univ i)]; simp

theorem S2_all (g : Fin 24 → Fin 24 → ℝ) : ∑ i, ∑ j, g i j = ∑ i, g i i + S2 g := by
  unfold S2
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : ∀ j, g i j = (if j = i then g i i else 0) + (if i ≠ j then g i j else 0) := fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_ite_eq' univ i]; simp

/-- The bound for a pole `p`; `cl` gives the band of a point and `st` the band of a pair. -/
theorem hole {Y : Config} (ha : admissible Y) (hs : stationary Y) (T : Hole) {p : V} (hp1 : ‖p‖ = 1) (cl : Fin 24 → ℕ) (st : Fin 24 → Fin 24 → ℕ)
    (rows : List (List (List ℤ))) (C : ℕ → ℕ → ℤ) (hC : ∀ a b, C a b = C b a)
    (hu : ∀ i, InBand (T.kh (cl i)) ⟪p, Y i⟫) (hb : ∀ i, T.Good (cl i))
    (ht : ∀ i j, i ≠ j → HalfGood T.K T.R (T.th (st i j)) ∧ InBand (T.th (st i j)) (tt Y i j))
    (hpair : ∀ i j, i ≠ j → ev (T.ta (st i j)) (loc (T.th (st i j)) (tt Y i j)) / 2^60 ≤ cf (tt Y i j) - ev (hp rows 0 0) (tt Y i j) / 2^60)
    (hkey : ∀ i j, i ≠ j → cl i ≤ cl j → T.KeyH (cl i) (cl j) (st i j) (C (cl i) (cl j))) :
    S2 (fun i j => (C (cl i) (cl j) : ℝ)) / 2^60 - 24 * ((hp rows 0 0).sum : ℝ) / 2^60 ≤ 2 * energy Y := by
  let u : Fin 24 → ℝ := fun i => ⟪p, Y i⟫
  let B : Fin 24 → ℝ := fun i => ev (T.be (cl i)) (loc (T.kh (cl i)) (u i)) / 2^60
  let F : Fin 24 → ℝ := fun i => Fv (T.fh (cl i)) (u i)
  let Ψ : ℕ → ℕ → Fin 24 → ℝ := fun l r i => psi (T.kh (cl i)) l r (u i)
  let Z : Fin 24 → Fin 24 → ℝ := fun i j => ev (hp rows 0 0) (tt Y i j) / 2^60
  let G : Fin 24 → Fin 24 → ℝ := fun i j => ∑ l ∈ range (T.K+1), ∑ r ∈ range T.R, Ψ l r i * Ψ l r j * Zonal.Q l (u i) (u j) (tt Y i j)
  let f : Fin 24 → Fin 24 → ℝ := fun i j => (u j - tt Y i j * u i) * (F i * cf (tt Y i j) ^ 3)
  let P : Fin 24 → Fin 24 → Prop := fun i j => (C (cl i) (cl j) : ℝ) / 2^60 ≤ B i + B j + ff Y i j - Z i j + (f i j + f j i) - G i j
  have Gs : ∀ i j, G i j = G j i := fun i j => sum_congr rfl fun l _ => sum_congr rfl fun r _ => by rw [Q_swap, tt_symm i j]; ring
  have h1 : ∀ i j, i ≠ j → cl i ≤ cl j → (cl i = cl j → u i ≤ u j) → P i j := fun i j h a b => by
    have k := hkey i j h a (u i) (u j) (tt Y i j) (hu i) (hu j) (ht i j h).2 b (by
      have g := gramv hp1 (ha.2 i) (ha.2 j)
      rw [real_inner_comm p (Y j)] at g
      show 0 ≤ 1 + 2 * ⟪p, Y i⟫ * ⟪p, Y j⟫ * ⟪Y i, Y j⟫ - ⟪p, Y i⟫^2 - ⟪p, Y j⟫^2 - ⟪Y i, Y j⟫^2
      nlinarith [g])
    have pr := hpair i j h
    have key : ∀ (a : ℕ) (x y σ : ℝ), |σ| ≤ 1 → |x| ≤ T.M a / 2^30 → |cf (tt Y i j) ^ 3 - y| ≤ T.ε (st i j) / 2^30 →
        σ * (x * y) - (T.M a * T.ε (st i j) : ℝ) / 2^60 ≤ σ * (x * cf (tt Y i j) ^ 3) := fun a x y σ h1 h2 h3 => by
      have m : |σ * (x * (cf (tt Y i j) ^ 3 - y))| ≤ 1 * ((T.M a / 2^30) * (T.ε (st i j) / 2^30)) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)) (by positivity) zero_le_one
      have := (abs_le.mp m).1
      have e : (T.M a * T.ε (st i j) : ℝ) / 2^60 = 1 * ((T.M a / 2^30) * (T.ε (st i j) / 2^30)) := by ring
      rw [e]; linarith [mul_sub σ (x * cf (tt Y i j) ^ 3) (x * y), mul_sub x (cf (tt Y i j) ^ 3) y]
    have q := (ht i j h).1.q _ (tt_lt ha h) (ht i j h).2
    have k1 := key (cl j) (F j) (qv (T.th (st i j)) (tt Y i j)) (u i - u j * tt Y i j) (by
      have := sinev hp1 (ha.2 j) (ha.2 i)
      rw [real_inner_comm p (Y j)] at this
      simp only [u]; rw [tt_symm i j]; exact this) ((hb j).F _ (hu j)) q
    have k2 := key (cl i) (F i) (qv (T.th (st i j)) (tt Y i j)) (u j - tt Y i j * u i) (by
      have := sinev hp1 (ha.2 i) (ha.2 j)
      rw [real_inner_comm p (Y i), mul_comm] at this
      exact this) ((hb i).F _ (hu i)) q
    show (C (cl i) (cl j) : ℝ) / 2^60 ≤ ev (T.be (cl i)) (loc (T.kh (cl i)) (u i)) / 2^60 + ev (T.be (cl j)) (loc (T.kh (cl j)) (u j)) / 2^60 + ff Y i j -
      ev (hp rows 0 0) (tt Y i j) / 2^60 + ((u j - tt Y i j * u i) * (F i * cf (tt Y i j) ^ 3) + (u i - tt Y j i * u j) * (F j * cf (tt Y j i) ^ 3)) - G i j
    rw [ff_cf ha, tt_symm j i, mul_comm (tt Y i j) (u j)]
    push_cast at k
    have e : ∀ a b c : ℝ, (a + (b + c)) / 2^60 = a / 2^60 + b / 2^60 + c / 2^60 := fun a b c => by ring
    have e2 : ∀ a b c : ℝ, (a + b + c) / 2^60 = a / 2^60 + b / 2^60 + c / 2^60 := fun a b c => by ring
    rw [e, e2] at k
    have g : G i j = ∑ l ∈ range (T.K+1), ∑ r ∈ range T.R, psi (T.kh (cl i)) l r (u i) * psi (T.kh (cl j)) l r (u j) * Zonal.Q l (u i) (u j) (tt Y i j) := rfl
    rw [g]
    linarith
  have h2 : ∀ i j, P j i → P i j := fun i j h => by
    simp only [P] at h ⊢
    rw [hC, Gs i j, show Z i j = Z j i by simp only [Z]; rw [tt_symm i j], ff_symm i j]
    linarith
  have h3 : ∀ i j, i ≠ j → P i j := fun i j h => by
    rcases lt_trichotomy (cl i) (cl j) with a | a | a
    · exact h1 i j h a.le fun e => absurd e a.ne
    · rcases le_total (u i) (u j) with b | b
      · exact h1 i j h a.le fun _ => b
      · exact h2 i j (h1 j i h.symm a.ge fun _ => b)
    · exact h2 i j (h1 j i h.symm a.le fun e => absurd e a.ne)
  have s := S2_mono h3
  have e : S2 (fun i j => B i + B j + ff Y i j - Z i j + (f i j + f j i) - G i j) =
      46 * ∑ i, B i + 2 * energy Y - S2 Z + 2 * S2 f - S2 G := by
    have : (fun i j => B i + B j + ff Y i j - Z i j + (f i j + f j i) - G i j) =
        (fun i j => (((((B i + B j) + ff Y i j) + (-1) * Z i j) + f i j) + f j i) + (-1) * G i j) := by funext i j; ring
    rw [this]
    simp only [S2_add, S2_mul]
    rw [S2_flip (fun i _ => B i), S2_flip f, S2_left, energy_S2]; ring
  have f0 : S2 f = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have := congrArg (fun v => ⟪p, v⟫) (hs i)
    simp only [inner_sum, real_inner_smul_right, inner_sub_right, inner_zero_right] at this
    have e : ∀ j, (if i ≠ j then f i j else 0) = F i * (ff Y i j ^ 3 * (u j - tt Y i j * u i)) := fun j => by
      by_cases h : i = j
      · subst h; simp [ff]
      · rw [if_pos h, ff_cf ha]; simp only [f]; ring
    rw [sum_congr rfl fun j _ => e j, ← mul_sum]
    rw [show ∑ j, ff Y i j ^ 3 * (u j - tt Y i j * u i) = 0 from by
      rw [← this]]
    ring
  have g0 : -(∑ i, diagR T.K T.R (T.kh (cl i)) (u i)) ≤ S2 G := by
    have : 0 ≤ ∑ i, ∑ j, G i j := by
      have e : ∑ i, ∑ j, G i j = ∑ l ∈ range (T.K+1), ∑ r ∈ range T.R, ∑ i, ∑ j, Ψ l r i * Ψ l r j * Zonal.Q l ⟪p, Y i⟫ ⟪p, Y j⟫ ⟪Y i, Y j⟫ := by
        simp only [G]
        rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
      rw [e]
      exact sum_nonneg fun l _ => sum_nonneg fun r _ => Q_pole hp1 ha.2 l _
    rw [S2_all] at this
    have d : ∀ i, G i i = diagR T.K T.R (T.kh (cl i)) (u i) := fun i => by
      have o : tt Y i i = 1 := by simp [tt, ha.2]
      simp only [G, diagR]
      exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by rw [o, Zonal.Q_diag]; ring
    rw [sum_congr rfl fun i _ => d i] at this
    linarith
  have b0 : ∑ i, diagR T.K T.R (T.kh (cl i)) (u i) ≤ -(46 * ∑ i, B i) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    have := (hb i).be _ (hu i)
    simp only [B, u]
    rw [← mul_div_assoc]
    exact this
  have z0 : -(24 * ((hp rows 0 0).sum : ℝ) / 2^60) ≤ S2 Z := by
    have := Plan.lin_psd ha.2 (fun _ => 0) rows Plan.leg 1 Plan.leg_eq
    have k : 0 ≤ ∑ i, ∑ j, Z i j := by
      simp only [Z, ← sum_div]
      exact div_nonneg this (by positivity)
    rw [S2_all] at k
    have d : ∀ i, Z i i = ((hp rows 0 0).sum : ℝ) / 2^60 := fun i => by
      have o : tt Y i i = 1 := by simp [tt, ha.2]
      simp only [Z, o, sum_ev_one]
    rw [sum_congr rfl fun i _ => d i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at k
    push_cast at k ⊢
    linarith [mul_div_assoc (24:ℝ) ((hp rows 0 0).sum : ℝ) (2^60)]
  rw [e, f0] at s
  have s' : S2 (fun i j => (C (cl i) (cl j) : ℝ) / 2^60) = S2 (fun i j => (C (cl i) (cl j) : ℝ)) / 2^60 := by
    have := S2_mul (1 / 2^60) (fun i j => (C (cl i) (cl j) : ℝ))
    simp only [one_div_mul_eq_div] at this
    exact this
  rw [s'] at s
  linarith

/-- The sum of constants which depend on the number of marked points. -/
theorem S2_marks (cl : Fin 24 → ℕ) (h : ∀ i, cl i ≤ 1) (g : ℕ → ℝ) :
    S2 (fun i j => g (cl i + cl j)) = 552 * g 0 + 46 * (∑ i, cl i : ℕ) * (g 1 - g 0) + ((∑ i, cl i : ℕ):ℝ) * ((∑ i, cl i : ℕ) - 1) * (g 2 - 2 * g 1 + g 0) := by
  have e : ∀ i j, g (cl i + cl j) = g 0 + (g 1 - g 0) * cl i + (g 1 - g 0) * cl j + (g 2 - 2 * g 1 + g 0) * ((cl i : ℝ) * cl j) := fun i j => by
    have a := h i
    have b := h j
    interval_cases cl i <;> interval_cases cl j <;> norm_num <;> ring
  have a := S2_all (fun i j => g (cl i + cl j))
  have sq : ∀ i, (cl i : ℝ) * cl i = cl i := fun i => by
    have a := h i
    interval_cases cl i <;> norm_num
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq] at a
  rw [← sum_mul] at a
  simp only [e]
  push_cast at a ⊢
  linear_combination -a

end P24.Sep
