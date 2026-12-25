import P24.SepReal
import P24.PlanLeg

/-! Checks in one variable: the approximation of `f'`, the bound of the force function, and the inequality of a pair. -/
namespace P24.Sep
open Finset
open Plan (Poly add smul mul sub hom ev lin)

/-! ### Positivity by Bernstein coefficients on consecutive intervals -/
def posList : Poly → Bool
  | [] => false
  | c :: l => decide (0 < c) && l.all fun c => decide (0 ≤ c)
/-- Positivity on `[a/d, last/d]`. -/
def posCuts (p : Poly) (d : Int) : Int → List Int → Bool
  | a, [] => posList (hom [a] [d] p).1
  | a, b :: l => decide (a < b) && (posList (hom [a, b] [d, d] p).1 && posCuts p d b l)
def last (a : Int) : List Int → Int
  | [] => a
  | b :: l => last b l
/-- Positivity on `[0, 1]`. -/
def pos01 (p : Poly) (d : Int) (cuts : List Int) : Bool := decide (0 < d) && (posCuts p d 0 cuts && decide (last 0 cuts = d))

theorem ev_nonneg {p : Poly} (h : (p.all fun c => decide (0 ≤ c)) = true) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg h.1) (mul_nonneg hx (ih h.2))

theorem ev_pos {p : Poly} (h : posList p = true) {x : ℝ} (hx : 0 ≤ x) : 0 < ev p x := by
  cases p with
  | nil => simp [posList] at h
  | cons a p =>
    simp only [posList, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1) (mul_nonneg hx (ev_nonneg h.2 hx))

theorem posCuts_sound (p : Poly) {d : ℤ} (hd : 0 < d) (a : ℤ) (l : List ℤ)
    (h : posCuts p d a l = true) {x : ℝ} (h0 : (a : ℝ) ≤ d * x) (h1 : d * x ≤ last a l) : 0 < ev p x := by
  have d0 : (0 : ℝ) < d := Int.cast_pos.mpr hd
  induction l generalizing a with
  | nil =>
    have e : (a : ℝ) = d * x := le_antisymm h0 h1
    have k := ev_pos h (x := 0) le_rfl
    rw [Plan.hom_fst [a] [d] p 0 (y := x) (by simp [e])] at k
    exact (pos_iff_pos_of_mul_pos k).mp (pow_pos (by simpa using d0) _)
  | cons b l ih =>
    simp only [posCuts, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total (d * x) b with g | g
    · rcases eq_or_lt_of_le g with g | g
      · exact ih b h.2.2 g.ge (by simpa [last] using h1)
      · have g' : 0 < (b : ℝ) - d * x := by linarith
        have s : 0 ≤ (d * x - a) / (b - d * x) := div_nonneg (by linarith) g'.le
        have k := ev_pos h.2.1 s
        rw [Plan.hom_fst [a, b] [d, d] p _ (y := x) (by simp only [Plan.ev_cons, Plan.ev_nil]; field_simp; ring)] at k
        refine (pos_iff_pos_of_mul_pos k).mp (pow_pos ?_ _)
        simp only [Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero]
        positivity
    · exact ih b h.2.2 g (by simpa [last] using h1)

theorem pos01_sound {p : Poly} {d : ℤ} {cuts : List ℤ} (h : pos01 p d cuts = true) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : 0 < ev p x := by
  simp only [pos01, Bool.and_eq_true, decide_eq_true_eq] at h
  have d0 : (0 : ℝ) < d := Int.cast_pos.mpr h.1
  refine posCuts_sound p h.1 0 cuts h.2.1 (by push_cast; exact mul_nonneg d0.le hx.1) ?_
  rw [h.2.2]; nlinarith [hx.2]

/-! ### The derivative of the potential -/
/-- `(q ± ε)² (1000 - T)³` against `125000000 * 2^60`. -/
def cube3 (l w : ℤ) : Poly := mul [1000 - l, -w] (mul [1000 - l, -w] [1000 - l, -w])
def halfOk (h : Half) (d : ℤ) (c1 c2 c3 c4 c5 : List ℤ) : Bool :=
  pos01 (sub [h.M] h.F) d c1 && pos01 (add [h.M] h.F) d c2 && pos01 (add [h.ε] h.q) d c3 &&
  pos01 (sub (mul (mul (add [h.ε] h.q) (add [h.ε] h.q)) (cube3 h.l h.w)) [125000000 * 2^60]) d c4 &&
  pos01 (sub [125000000 * 2^60] (mul (mul (sub h.q [h.ε]) (sub h.q [h.ε])) (cube3 h.l h.w))) d c5

noncomputable section
/-- What is known about a half. -/
structure HalfGood (K R : ℕ) (h : Half) : Prop where
  shape : shapeOk K R h = true
  F : ∀ t, InBand h t → |Fv h t| ≤ h.M / 2^30
  q : ∀ t, t < 1 → InBand h t → |Plan.cf t ^ 3 - qv h t| ≤ h.ε / 2^30

theorem half_good {K R : ℕ} {h : Half} {d : ℤ} {c1 c2 c3 c4 c5 : List ℤ} (hs : shapeOk K R h = true) (ck : halfOk h d c1 c2 c3 c4 c5 = true) : HalfGood K R h := by
  simp only [halfOk, Bool.and_eq_true] at ck
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := ck
  refine ⟨hs, fun t ht => ?_, fun t t1 ht => ?_⟩
  · have x := loc_mem hs ht
    have a := pos01_sound k1 x
    have b := pos01_sound k2 x
    simp only [Plan.ev_sub, Plan.ev_add, Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero] at a b
    unfold Fv
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^30 by positivity), div_le_div_iff_of_pos_right (by positivity), abs_le]
    exact ⟨by linarith, by linarith⟩
  · have x := loc_mem hs ht
    have e := loc_mul hs t
    have a := pos01_sound k3 x
    have b := pos01_sound k4 x
    have c := pos01_sound k5 x
    simp only [cube3, Plan.ev_sub, Plan.ev_add, Plan.ev_mul, Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero] at a b c
    have r : (((1000 - h.l : ℤ) : ℝ) + loc h t * ((-h.w : ℤ) : ℝ)) = 1000 * (1 - t) := by push_cast; linarith
    rw [r] at b c
    have y0 := Plan.cf_pos t1
    have y2 := Plan.cf_sq t1
    set y := Plan.cf t
    set Q := ev h.q (loc h t)
    have p : 0 < 1 - t := by linarith
    have y6 : (y^3)^2 * (1000 * (1-t))^3 = 125000000 := by
      have : (y^3)^2 * (1000 * (1-t))^3 = (y^2 * (2 - 2*t))^3 * 125000000 := by ring
      rw [this, y2]; norm_num
    have p3 : 0 < (1000 * (1-t))^3 := by positivity
    have y3 : 0 < y^3 := by positivity
    have u1 : y^3 * 2^30 ≤ h.ε + Q := by
      by_contra! bad
      have : (h.ε + Q)^2 ≤ (y^3 * 2^30)^2 := by gcongr
      have := mul_le_mul_of_nonneg_right this p3.le
      push_cast at b
      nlinarith [y6]
    have u2 : Q - h.ε ≤ y^3 * 2^30 := by
      by_contra! bad
      have : (y^3 * 2^30)^2 ≤ (Q - h.ε)^2 := by gcongr
      have := mul_le_mul_of_nonneg_right this p3.le
      push_cast at c
      nlinarith [y6]
    unfold qv
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]; linarith
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith
end

/-! ### The inequality of a pair -/
def sqs : List Poly → Poly
  | [] => []
  | a :: l => add (mul a a) (sqs l)
/-- `∑ π^k d^(K-k) S_k` and the next weight. -/
def dgs (π : Poly) (d : ℤ) : List (List Poly) → Poly × ℤ
  | [] => ([], 1)
  | a :: l => match dgs π d l with
    | (s, w) => (add (smul w (sqs a)) (mul π s), d * w)

/-- `2^60 * 2000 * 1000^(2K) * 1000^L` times the slack of the inequality of a pair in the band of `h`, `h'`. -/
def pairPoly (K : ℕ) (h h' : Half) (fl A H : Poly) : Poly :=
  let Lz : ℕ := H.length
  let D : ℤ := 1000^(2*K)
  let E : ℤ := 1000^Lz
  let π : Poly := sub [1000000] (mul [h.l, h.w] [h.l, h.w])
  sub (smul (D*E) (sub (mul fl (add [2000 * 2^30] (mul [1000 + h.l, h.w] (add h.F h'.F)))) (smul 2000 A)))
    (add (smul (1000*E) (add (dgs π 1000000 h.ker).1 (dgs π 1000000 h'.ker).1)) (smul (2000*D) (hom [h.l, h.w] [1000] H).1))

def pairOk (K : ℕ) (h h' : Half) (fl A H : Poly) (d : ℤ) (c1 c2 c3 : List ℤ) : Bool :=
  pos01 (sub [1000 * 2^60] (mul [2 * (1000 - h.l), -2 * h.w] (mul fl fl))) d c1 &&
  pos01 (add [2000 * 2^30] (mul [1000 + h.l, h.w] (add h.F h'.F))) d c2 &&
  pos01 (pairPoly K h h' fl A H) d c3

noncomputable section
theorem ev_sqs (x : ℝ) : ∀ (R : ℕ) (a : List Poly), a.length ≤ R → ev (sqs a) x = ∑ r ∈ range R, ev (a.getD r []) x ^ 2
  | R, [], _ => by simp [sqs]
  | 0, a :: l, h => by simp at h
  | R+1, a :: l, h => by
    rw [sqs, Plan.ev_add, Plan.ev_mul, ev_sqs x R l (by simpa using h), sum_range_succ']
    simp [add_comm, sq]

theorem dgs_val (π : Poly) (d : ℤ) (x : ℝ) : ∀ l : List (List Poly), (dgs π d l).2 = d ^ l.length ∧
    ev (dgs π d l).1 x = ∑ i ∈ range l.length, (d:ℝ) ^ (l.length - 1 - i) * ev π x ^ i * ev (sqs (l.getD i [])) x := by
  intro l
  induction l with
  | nil => simp [dgs]
  | cons a l ih =>
    have e : dgs π d (a :: l) = (add (smul (dgs π d l).2 (sqs a)) (mul π (dgs π d l).1), d * (dgs π d l).2) := rfl
    rw [e]
    refine ⟨by simp only [ih.1, List.length_cons]; ring, ?_⟩
    simp only [Plan.ev_add, Plan.ev_smul, Plan.ev_mul, ih.1, ih.2, List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
    rw [mul_sum, show l.length + 1 - 1 - 0 = l.length by omega]
    have s : ∀ i, ev π x * ((d:ℝ) ^ (l.length - 1 - i) * ev π x ^ i * ev (sqs (l.getD i [])) x) =
        (d:ℝ) ^ (l.length + 1 - 1 - (i+1)) * ev π x ^ (i+1) * ev (sqs (l.getD i [])) x := fun i => by
      rw [show l.length + 1 - 1 - (i+1) = l.length - 1 - i by omega]; ring
    rw [sum_congr rfl fun i _ => s i]
    push_cast; ring

/-- The diagonal part of the kernels. -/
def diagR (K R : ℕ) (h : Half) (t : ℝ) : ℝ := ∑ l ∈ range (K+1), ∑ r ∈ range R, psi h l r t ^ 2 * (1 - t^2)^l

theorem diag_real {K R : ℕ} {h : Half} (hs : shapeOk K R h = true) (l w : ℤ) (hl : h.l = l) (hw : h.w = w) (t : ℝ) :
    ev (dgs (sub [1000000] (mul [l, w] [l, w])) 1000000 h.ker).1 (loc h t) = 1000^(2*K) * 2^60 * diagR K R h t := by
  have lh : h.ker.length = K+1 := by have := hs; simp only [shapeOk, Bool.and_eq_true] at this; exact Nat.eq_of_beq_eq_true this.1.1
  have e := loc_mul hs t
  subst hl hw
  rw [(dgs_val _ _ _ _).2, lh, diagR, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have p : ev (sub [1000000] (mul [h.l, h.w] [h.l, h.w])) (loc h t) = 1000000 * (1 - t^2) := by
    simp only [Plan.ev_sub, Plan.ev_mul, Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero]
    rw [show (h.l:ℝ) + loc h t * h.w = 1000 * t by linarith]; push_cast; ring
  rw [p, ev_sqs _ R _ (getD_len hs i), mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have q : ((1000000:ℤ):ℝ) ^ (K + 1 - 1 - i) * (1000000 * (1-t^2))^i = 1000^(2*K) * (1-t^2)^i := by
    rw [mul_pow, ← mul_assoc]; push_cast
    rw [← pow_add, show K - i + i = K by omega, pow_mul]; norm_num
  rw [q, psi]; ring

theorem pair_real {K R : ℕ} {h h' : Half} {fl A H : Poly} {d : ℤ} {c1 c2 c3 : List ℤ} (hs : shapeOk K R h = true) (hs' : shapeOk K R h' = true)
    (el : h'.l = h.l) (ew : h'.w = h.w) (ck : pairOk K h h' fl A H d c1 c2 c3 = true) {t : ℝ} (t1 : t < 1) (ht : InBand h t) :
    ev A (loc h t) / 2^60 ≤ Plan.cf t + (1 + t) * Plan.cf t * (Fv h t + Fv h' t) / 2 - (diagR K R h t + diagR K R h' t) / 2 - ev H t / 2^60 := by
  simp only [pairOk, Bool.and_eq_true] at ck
  have x := loc_mem hs ht
  have e := loc_mul hs t
  have a := pos01_sound ck.1.1 x
  have b := pos01_sound ck.1.2 x
  have c := pos01_sound ck.2 x
  have E : loc h' t = loc h t := by unfold loc; rw [el, ew]
  have dg := diag_real hs h.l h.w rfl rfl t
  have dg' := diag_real hs' h.l h.w el ew t
  rw [E] at dg'
  have ho := Plan.hom_fst [h.l, h.w] [1000] H (loc h t) (y := t) (by simp only [Plan.ev_cons, Plan.ev_nil]; push_cast; linarith)
  have lin1 : ((1000 + h.l : ℤ):ℝ) + loc h t * h.w = 1000 * (1 + t) := by push_cast; linarith
  have lin2 : ((2 * (1000 - h.l) : ℤ):ℝ) + loc h t * ((-2 * h.w : ℤ):ℝ) = 1000 * (2 - 2*t) := by push_cast; linarith
  simp only [pairPoly, Plan.ev_sub, Plan.ev_add, Plan.ev_smul, Plan.ev_mul, dg, dg', ho, Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero, lin1, lin2] at a b c
  have fE : Fv h' t = ev h'.F (loc h t) / 2^30 := by unfold Fv; rw [E]
  have fE0 : Fv h t = ev h.F (loc h t) / 2^30 := rfl
  have y0 := Plan.cf_pos t1
  have y2 := Plan.cf_sq t1
  set y := Plan.cf t
  set f := ev fl (loc h t)
  have p : 0 < 2 - 2*t := by linarith
  have low : f / 2^30 ≤ y := by
    rw [div_le_iff₀ (by positivity)]
    by_contra! bad
    have k : (y * 2^30)^2 ≤ f^2 := by gcongr
    have := mul_le_mul_of_nonneg_right k p.le
    push_cast at a
    nlinarith [y2]
  have G0 : 0 ≤ 1 + (1+t) * (Fv h t + Fv h' t) / 2 := by
    rw [fE, fE0]; push_cast at b
    have : 0 < (2000 * 2^30 : ℝ) * (1 + (1+t) * (ev h.F (loc h t) / 2^30 + ev h'.F (loc h t) / 2^30) / 2) := by
      refine b.trans_eq ?_; ring
    exact ((pos_iff_pos_of_mul_pos this).mp (by positivity)).le
  have m := mul_le_mul_of_nonneg_right low G0
  push_cast at c
  have P : (0:ℝ) < 1000^(2*K) * 1000^H.length * (2000 * 2^60) := by positivity
  have c' : 0 < (1000:ℝ)^(2*K) * 1000^H.length * (2000 * 2^60) * (f / 2^30 * (1 + (1+t) * (Fv h t + Fv h' t) / 2) - ev A (loc h t) / 2^60 -
      (diagR K R h t + diagR K R h' t) / 2 - ev H t / 2^60) := by
    refine c.trans_eq ?_
    rw [fE, fE0]; ring
  have := (pos_iff_pos_of_mul_pos c').mp P
  nlinarith [m]

end
end P24.Sep
