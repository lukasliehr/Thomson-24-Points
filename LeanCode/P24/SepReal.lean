import P24.SepCell
import P24.PlanPoly
import P24.ZonalFeatures

/-! The value of a checked cell in terms of the kernels `Zonal.Q`. -/
namespace P24.Sep
open Finset

/-- The scale of the coefficients: `2^30` for rows, forces and `q`, `2^60` for the shares and constants. -/
structure Half where
  l : ℤ
  w : ℤ
  /-- rows of the kernels for `k = 0, …, K` -/
  ker : List (List (List ℤ))
  F : List ℤ
  q : List ℤ
  /-- `|F| ≤ M`, `|f' - q| ≤ ε` -/
  M : ℤ
  ε : ℤ

/-- Coefficients from a packed number: digits of `W` bits with the bias `2^(W-1)`. -/
def pl (W : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, N => Int.subNatNat (Nat.land N (CAP.mask W)) (Nat.shiftLeft 1 (Nat.sub W 1)) :: pl W n (Nat.shiftRight N W)

def mkRoot (h k : Half) : Root := ⟨List.zipWith List.zip h.ker k.ker, h.F, k.q, k.F, h.q⟩
def errR (h k : Half) : ℤ := h.M * k.ε + k.M * h.ε

def subH (c : ℤ) : List ℤ → List ℤ
  | [] => [-c]
  | a :: l => (a - c) :: l

/-- `h1, h1'` are the two ends of the first pair; the roots join `h1', h2`, then `h2', h3`, then `h3', h1`. -/
def mkCell (K : ℕ) (h1 h1' h2 h2' h3 h3' : Half) (a1 a2 a3 : List ℤ) (C : ℤ) : Cell3 :=
  ⟨1000, h1.l, h1.w, h2.l, h2.w, h3.l, h3.w, 1000^(2*K), 1000^(2*K-2),
   subH (C + (errR h1' h2 + errR h2' h3 + errR h3' h1)) a1, a2, a3, mkRoot h1' h2, mkRoot h2' h3, mkRoot h3' h1⟩

theorem hor_ev (l : List ℤ) (x : ℝ) : hor oR x l = Plan.ev l x := by
  induction l with
  | nil => show ((0:ℤ):ℝ) = 0; simp
  | cons c l ih =>
    cases l with
    | nil => show (c:ℝ) = _; simp [Plan.ev]
    | cons d l => show (c:ℝ) + x * hor oR x (d :: l) = _; rw [ih]; rfl

theorem ev_subH (c : ℤ) (l : List ℤ) (x : ℝ) : Plan.ev (subH c l) x = Plan.ev l x - c := by
  cases l with
  | nil => simp [subH]
  | cons a l => simp only [subH, Plan.ev_cons]; push_cast; ring

/-! ### The sum over the kernels -/
theorem arms_nil (x y : ℝ) : arms oR x y [] = 0 := by show ((0:ℤ):ℝ) = 0; simp
theorem arms_cons (x y : ℝ) (p) (l) : arms oR x y (p :: l) = Plan.ev p.1 x * Plan.ev p.2 y + arms oR x y l := by
  show hor oR x p.1 * hor oR y p.2 + arms oR x y l = _
  rw [hor_ev, hor_ev]

theorem arms_zip (x y : ℝ) : ∀ (R : ℕ) (a b : List (List ℤ)), a.length ≤ R →
    arms oR x y (List.zip a b) = ∑ r ∈ range R, Plan.ev (a.getD r []) x * Plan.ev (b.getD r []) y
  | R, [], b, _ => by simp [arms_nil]
  | R, a :: l, [], _ => by simp [arms_nil]
  | 0, a :: l, b :: m, h => by simp at h
  | R+1, a :: l, b :: m, h => by
    rw [List.zip_cons_cons, arms_cons, arms_zip x y R l m (by simpa using h), sum_range_succ']
    simp [add_comm]

theorem clen_val (σ π d x y : ℝ) (G : ℕ → ℝ) (hG : ∀ k, G (k+2) = 2 * σ * G (k+1) - π * G k) :
    ∀ l : List (List (List ℤ × List ℤ)), (clen oR σ π d x y l).2.2 = d ^ l.length ∧
      ∀ j, (clen oR σ π d x y l).1 * G j + (clen oR σ π d x y l).2.1 * G (j+1) =
        ∑ i ∈ range l.length, d ^ (l.length - 1 - i) * arms oR x y (l.getD i []) * G (j + i) := by
  intro l
  induction l with
  | nil =>
    have e : clen oR σ π d x y [] = (0, 0, 1) := by
      show (((0:ℤ):ℝ), ((0:ℤ):ℝ), ((1:ℤ):ℝ)) = _; simp
    rw [e]; simp
  | cons a l ih =>
    have e : clen oR σ π d x y (a :: l) = ((clen oR σ π d x y l).2.2 * arms oR x y a + -(π * (clen oR σ π d x y l).2.1),
      (clen oR σ π d x y l).1 + (σ + σ) * (clen oR σ π d x y l).2.1, d * (clen oR σ π d x y l).2.2) := rfl
    rw [e]
    refine ⟨by simp only [ih.1, List.length_cons]; ring, fun j => ?_⟩
    have k := ih.2 (j+1)
    simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, add_zero]
    have s : ∑ i ∈ range l.length, d ^ (l.length + 1 - 1 - (i+1)) * arms oR x y (l.getD i []) * G (j + (i+1)) =
        ∑ i ∈ range l.length, d ^ (l.length - 1 - i) * arms oR x y (l.getD i []) * G (j + 1 + i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show l.length + 1 - 1 - (i+1) = l.length - 1 - i by omega, show j + (i+1) = j + 1 + i by ring]
    rw [s, ← k, ih.1, show l.length + 1 - 1 - 0 = l.length by omega, hG j]
    ring

/-! ### The functions of a half -/
noncomputable section
def loc (h : Half) (t : ℝ) : ℝ := (1000 * t - h.l) / h.w
def psi (h : Half) (l r : ℕ) (t : ℝ) : ℝ := Plan.ev ((h.ker.getD l []).getD r []) (loc h t) / 2^30
def Fv (h : Half) (t : ℝ) : ℝ := Plan.ev h.F (loc h t) / 2^30
def qv (h : Half) (t : ℝ) : ℝ := Plan.ev h.q (loc h t) / 2^30
def InBand (h : Half) (t : ℝ) : Prop := (h.l:ℝ) ≤ 1000 * t ∧ 1000 * t ≤ h.l + h.w

/-- The part of a root in the inequality of a triple. -/
def rootR (K R : ℕ) (h k : Half) (u v w : ℝ) : ℝ :=
  (w - u*v) * (Fv h u * qv k v + Fv k v * qv h u) - ∑ l ∈ range (K+1), ∑ r ∈ range R, psi h l r u * psi k l r v * Zonal.Q l u v w

def shapeOk (K R : ℕ) (h : Half) : Bool :=
  Nat.beq h.ker.length (K+1) && (h.ker.all fun a => Nat.ble a.length R) && decide (0 < h.w)

theorem loc_mul {K R : ℕ} {h : Half} (hs : shapeOk K R h = true) (t : ℝ) : (h.l:ℝ) + h.w * loc h t = 1000 * t := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  have : (h.w:ℝ) ≠ 0 := by exact_mod_cast hs.2.ne'
  unfold loc; field_simp; ring

theorem loc_mem {K R : ℕ} {h : Half} (hs : shapeOk K R h = true) {t : ℝ} (ht : InBand h t) : 0 ≤ loc h t ∧ loc h t ≤ 1 := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  have : (0:ℝ) < h.w := by exact_mod_cast hs.2
  exact ⟨div_nonneg (by linarith [ht.1]) this.le, (div_le_one this).mpr (by linarith [ht.2])⟩

theorem getD_len {K R : ℕ} {h : Half} (hs : shapeOk K R h = true) (i : ℕ) : (h.ker.getD i []).length ≤ R := by
  simp only [shapeOk, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hs
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < h.ker.length
  · rw [List.getElem?_eq_getElem hi]; exact hs.1.2 _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (not_lt.mp hi)]; simp

theorem root_real {K R : ℕ} (hK : 1 ≤ K) {h k : Half} (hs : shapeOk K R h = true) (ks : shapeOk K R k = true) (u v w : ℝ) :
    rootV oR 1000 ((1000:ℝ)^(2*K-2)) (1000*u) (1000*v) (1000*w) (loc h u) (loc k v) (mkRoot h k) =
      1000^(2*K) * 2^60 * rootR K R h k u v w := by
  have lh : h.ker.length = K+1 := by simp only [shapeOk, Bool.and_eq_true] at hs; exact Nat.eq_of_beq_eq_true hs.1.1
  have lk : k.ker.length = K+1 := by simp only [shapeOk, Bool.and_eq_true] at ks; exact Nat.eq_of_beq_eq_true ks.1.1
  let σ : ℝ := 1000^2 * (w - u*v)
  let π : ℝ := 1000^4 * ((1-u^2)*(1-v^2))
  let G : ℕ → ℝ := fun j => 1000^(2*j) * Zonal.Q j u v w
  have hG : ∀ j, G (j+2) = 2 * σ * G (j+1) - π * G j := fun j => by
    simp only [G, σ, π, Zonal.Q_step]; ring
  have c := (clen_val σ π (1000^2) (loc h u) (loc k v) G hG (mkRoot h k).ker).2 0
  have G0 : G 0 = 1 := by simp [G, Zonal.Q]
  have G1 : G 1 = σ := by simp [G, σ, Zonal.Q]
  have len : (mkRoot h k).ker.length = K+1 := by simp [mkRoot, lh, lk]
  rw [G0, zero_add, G1, len] at c
  have s : ∑ i ∈ range (K+1), ((1000:ℝ)^2) ^ (K + 1 - 1 - i) * arms oR (loc h u) (loc k v) ((mkRoot h k).ker.getD i []) * G (0 + i) =
      1000^(2*K) * 2^60 * ∑ l ∈ range (K+1), ∑ r ∈ range R, psi h l r u * psi k l r v * Zonal.Q l u v w := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e : (mkRoot h k).ker.getD i [] = List.zip (h.ker.getD i []) (k.ker.getD i []) := by
      simp only [mkRoot, List.getD_eq_getElem?_getD]
      rw [List.getElem?_zipWith, List.getElem?_eq_getElem (l := h.ker) (i := i) (by omega), List.getElem?_eq_getElem (l := k.ker) (i := i) (by omega)]; rfl
    rw [e, arms_zip _ _ R _ _ (getD_len hs i), mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have p : ((1000:ℝ)^2) ^ (K + 1 - 1 - i) * 1000^(2*i) = 1000^(2*K) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    simp only [G, zero_add, psi]
    rw [← p]; ring
  rw [s] at c
  have e : rootV oR 1000 ((1000:ℝ)^(2*K-2)) (1000*u) (1000*v) (1000*w) (loc h u) (loc k v) (mkRoot h k) =
      1000^(2*K-2) * (((1000:ℤ):ℝ) * (1000*w) + -(1000*u*(1000*v))) *
        (hor oR (loc h u) h.F * hor oR (loc k v) k.q + hor oR (loc k v) k.F * hor oR (loc h u) h.q) +
      -((clen oR (((1000:ℤ):ℝ) * (1000*w) + -(1000*u*(1000*v)))
          ((((1000*1000:ℤ):ℝ) + -(1000*u*(1000*u))) * (((1000*1000:ℤ):ℝ) + -(1000*v*(1000*v)))) ((1000*1000:ℤ):ℝ) (loc h u) (loc k v) (mkRoot h k).ker).1 +
        (((1000:ℤ):ℝ) * (1000*w) + -(1000*u*(1000*v))) * (clen oR (((1000:ℤ):ℝ) * (1000*w) + -(1000*u*(1000*v)))
          ((((1000*1000:ℤ):ℝ) + -(1000*u*(1000*u))) * (((1000*1000:ℤ):ℝ) + -(1000*v*(1000*v)))) ((1000*1000:ℤ):ℝ) (loc h u) (loc k v) (mkRoot h k).ker).2.1) := rfl
  rw [e, show ((1000:ℤ):ℝ) * (1000*w) + -(1000*u*(1000*v)) = σ by simp only [σ]; push_cast; ring,
    show (((1000*1000:ℤ):ℝ) + -(1000*u*(1000*u))) * (((1000*1000:ℤ):ℝ) + -(1000*v*(1000*v))) = π by simp only [π]; push_cast; ring,
    show ((1000*1000:ℤ):ℝ) = 1000^2 by norm_num]
  have c' : (clen oR σ π (1000^2) (loc h u) (loc k v) (mkRoot h k).ker).1 + σ * (clen oR σ π (1000^2) (loc h u) (loc k v) (mkRoot h k).ker).2.1 =
      1000^(2*K) * 2^60 * ∑ l ∈ range (K+1), ∑ r ∈ range R, psi h l r u * psi k l r v * Zonal.Q l u v w := by
    rw [← c]; ring
  rw [c']
  simp only [hor_ev, rootR, Fv, qv, σ]
  have p : (1000:ℝ)^(2*K) = 1000^(2*K-2) * 1000^2 := by rw [← pow_add]; congr 1; omega
  rw [p]; ring

/-- The meaning of a checked cell. -/
theorem cell_real {K R : ℕ} (hK : 1 ≤ K) {h1 h1' h2 h2' h3 h3' : Half} {a1 a2 a3 : List ℤ} {C : ℤ} {z : Siz} {s t : Bool} {T : Tri}
    (ck : cellOk z s t (mkCell K h1 h1' h2 h2' h3 h3' a1 a2 a3 C) T = true) (hm : 0 ≤ z.m)
    (hs : (shapeOk K R h1 && shapeOk K R h1' && shapeOk K R h2 && shapeOk K R h2' && shapeOk K R h3 && shapeOk K R h3') = true)
    (e1 : h1'.l = h1.l ∧ h1'.w = h1.w) (e2 : h2'.l = h2.l ∧ h2'.w = h2.w) (e3 : h3'.l = h3.l ∧ h3'.w = h3.w)
    {u v w : ℝ} (hu : InBand h1 u) (hv : InBand h2 v) (hw : InBand h3 w)
    (o1 : s = true → loc h1 u ≤ loc h2 v) (o2 : t = true → loc h2 v ≤ loc h3 w)
    (hd : 0 ≤ 1 + 2*u*v*w - u^2 - v^2 - w^2) :
    ((C + (errR h1' h2 + errR h2' h3 + errR h3' h1) : ℤ) : ℝ) / 2^60 ≤
      (Plan.ev a1 (loc h1 u) + Plan.ev a2 (loc h2 v) + Plan.ev a3 (loc h3 w)) / 2^60 +
      (rootR K R h1' h2 u v w + rootR K R h2' h3 v w u + rootR K R h3' h1 w u v) := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨s1, s1'⟩, s2⟩, s2'⟩, s3⟩, s3'⟩ := hs
  have E1 : loc h1' u = loc h1 u := by unfold loc; rw [e1.1, e1.2]
  have E2 : loc h2' v = loc h2 v := by unfold loc; rw [e2.1, e2.2]
  have E3 : loc h3' w = loc h3 w := by unfold loc; rw [e3.1, e3.2]
  have X : ∀ {h : Half} (_ : shapeOk K R h = true) (t : ℝ), affV oR h.l h.w (loc h t) = 1000 * t := fun hh t => loc_mul hh t
  have k := cellOk_sound z s t _ T ck _ _ _ (loc_mem s1 hu) (loc_mem s2 hv) (loc_mem s3 hw) o1 o2 (by
    show (z.m:ℝ) * (((1000:ℤ):ℝ) * (affV oR h1.l h1.w (loc h1 u) * affV oR h1.l h1.w (loc h1 u) + (affV oR h2.l h2.w (loc h2 v) * affV oR h2.l h2.w (loc h2 v) +
      affV oR h3.l h3.w (loc h3 w) * affV oR h3.l h3.w (loc h3 w))) + ((-(1000*1000*1000) : ℤ):ℝ) +
      -(((2:ℤ):ℝ) * (affV oR h1.l h1.w (loc h1 u) * (affV oR h2.l h2.w (loc h2 v) * affV oR h3.l h3.w (loc h3 w))))) ≤ 0
    rw [X s1, X s2, X s3]
    have m0 : (0:ℝ) ≤ z.m := by exact_mod_cast hm
    refine mul_nonpos_of_nonneg_of_nonpos m0 ?_
    push_cast
    nlinarith [hd])
  have e : cellV oR (loc h1 u) (loc h2 v) (loc h3 w) (mkCell K h1 h1' h2 h2' h3 h3' a1 a2 a3 C) =
      ((1000^(2*K):ℤ):ℝ) * (hor oR (loc h1 u) (subH (C + (errR h1' h2 + errR h2' h3 + errR h3' h1)) a1) + (hor oR (loc h2 v) a2 + hor oR (loc h3 w) a3)) +
      (rootV oR 1000 (((1000^(2*K-2):ℤ)):ℝ) (affV oR h1.l h1.w (loc h1 u)) (affV oR h2.l h2.w (loc h2 v)) (affV oR h3.l h3.w (loc h3 w)) (loc h1 u) (loc h2 v) (mkRoot h1' h2) +
      (rootV oR 1000 (((1000^(2*K-2):ℤ)):ℝ) (affV oR h2.l h2.w (loc h2 v)) (affV oR h3.l h3.w (loc h3 w)) (affV oR h1.l h1.w (loc h1 u)) (loc h2 v) (loc h3 w) (mkRoot h2' h3) +
       rootV oR 1000 (((1000^(2*K-2):ℤ)):ℝ) (affV oR h3.l h3.w (loc h3 w)) (affV oR h1.l h1.w (loc h1 u)) (affV oR h2.l h2.w (loc h2 v)) (loc h3 w) (loc h1 u) (mkRoot h3' h1))) := rfl
  rw [e, X s1, X s2, X s3, hor_ev, hor_ev, hor_ev, ev_subH] at k
  nth_rw 2 [← E1] at k
  nth_rw 3 [← E2] at k
  nth_rw 3 [← E3] at k
  push_cast only [Int.cast_pow, Int.cast_ofNat] at k
  rw [root_real hK s1' s2, root_real hK s2' s3, root_real hK s3' s1] at k
  have P : (0:ℝ) < 1000^(2*K) := by positivity
  have k' : 0 ≤ (1000:ℝ)^(2*K) * (Plan.ev a1 (loc h1 u) - ((C + (errR h1' h2 + errR h2' h3 + errR h3' h1) : ℤ) : ℝ) + (Plan.ev a2 (loc h2 v) + Plan.ev a3 (loc h3 w)) +
      2^60 * (rootR K R h1' h2 u v w + rootR K R h2' h3 v w u + rootR K R h3' h1 w u v)) := by
    refine k.trans_eq ?_; ring
  have k2 := (mul_nonneg_iff_of_pos_left P).mp k'
  rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  linarith

end
end P24.Sep
