import P24.RefPoly
import Mathlib.Tactic

/-! The scalar inequality for one pair (A03 of the plan, with the constants 7/32, 3/8, 197/64, 5/4). -/

namespace P24.Ref
open Pol
noncomputable section
namespace Pol

def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * ev p x
def ev2 : List Poly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: P, x, y => ev p y + x * ev2 P x y

@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (a : ℤ) (p : Poly) (x : ℝ) : ev (a :: p) x = a + x * ev p x := rfl
@[simp] theorem ev2_nil (x y : ℝ) : ev2 [] x y = 0 := rfl
@[simp] theorem ev2_cons (p : Poly) (P : List Poly) (x y : ℝ) : ev2 (p :: P) x y = ev p y + x * ev2 P x y := rfl

theorem ev_add (p q : Poly) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih, Int.cast_add]; ring

theorem ev_smul (c : ℤ) (p : Poly) (x : ℝ) : ev (smul c p) x = c * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp only [smul, ev_cons, ih, Int.cast_mul]; ring

theorem ev_mul (p q : Poly) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih, Int.cast_zero]; ring

theorem hom_snd (A B p : Poly) (x : ℝ) : ev (hom A B p).2 x = ev B x ^ p.length := by
  induction p with
  | nil => simp [hom]
  | cons c l ih => simp only [hom, ev_mul, ih, List.length_cons]; ring

theorem hom_fst (A B p : Poly) (x : ℝ) {y : ℝ} (h : ev A x = ev B x * y) :
    ev (hom A B p).1 x = ev B x ^ p.length * ev p y := by
  induction p with
  | nil => simp [hom]
  | cons c l ih =>
    simp only [hom, ev_add, ev_smul, ev_mul, ih, hom_snd, List.length_cons, ev_cons, h]; ring

theorem ev_nonneg {p : Poly} (h : nn p = true) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [nn, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg h.1) (mul_nonneg hx (ih h.2))

theorem ev2_add (p q : List Poly) (x y : ℝ) : ev2 (add2 p q) x y = ev2 p x y + ev2 q x y := by
  induction p generalizing q with
  | nil => simp [add2]
  | cons a p ih =>
    cases q with
    | nil => simp [add2]
    | cons b q => simp only [add2, ev2_cons, ih, ev_add]; ring

theorem ev2_smul (c : ℤ) (p : List Poly) (x y : ℝ) : ev2 (smul2 c p) x y = c * ev2 p x y := by
  induction p with
  | nil => simp [smul2]
  | cons a p ih => simp only [smul2, ev2_cons, ih, ev_smul]; ring

theorem ev2_out (c w : Poly) (x y : ℝ) : ev2 (out c w) x y = ev w x * ev c y := by
  induction w with
  | nil => simp [out]
  | cons a w ih => simp only [out, ev2_cons, ih, ev_smul, ev_cons]; ring

theorem hom2_snd (a b q : ℤ) (P : List Poly) (s : ℝ) : ev (hom2 a b q P).2 s = (q + q * s) ^ P.length := by
  induction P with
  | nil => simp [hom2]
  | cons c l ih => simp only [hom2, ev_mul, ih, List.length_cons, ev_cons, ev_nil]; ring

theorem hom2_fst (a b q : ℤ) (P : List Poly) (s y : ℝ) {x : ℝ} (h : a + b * s = (q + q * s) * x) :
    ev2 (hom2 a b q P).1 s y = (q + q * s) ^ P.length * ev2 P x y := by
  induction P with
  | nil => simp [hom2]
  | cons c l ih =>
    simp only [hom2, ev2_add, ev2_out, ev2_smul, ev2_cons, ev_nil, ev_mul, ih, hom2_snd, List.length_cons, ev_cons]
    linear_combination (q + q * s) ^ l.length * ev2 l x y * h

theorem ev2_nonneg {P : List Poly} {s y : ℝ} (hs : 0 ≤ s) (h : ∀ p ∈ P, 0 ≤ ev p y) : 0 ≤ ev2 P s y := by
  induction P with
  | nil => exact le_rfl
  | cons a p ih =>
    exact add_nonneg (h a List.mem_cons_self) (mul_nonneg hs (ih fun p hp => h p (List.mem_cons_of_mem _ hp)))

private theorem param {a b q : ℤ} (hq : 0 < q) {x : ℝ} (h1 : a ≤ q * x) (h2 : q * x < b) :
    ∃ s : ℝ, 0 ≤ s ∧ a + b * s = (q + q * s) * x := by
  refine ⟨(q * x - a) / (b - q * x), div_nonneg (by linarith) (by linarith), ?_⟩
  have : (b : ℝ) - q * x ≠ 0 := by linarith
  field_simp; ring

theorem cell_sound {P : List Poly} {q a b c d : ℤ} (hq : 0 < q) (h : cell P q a b c d = true) {x y : ℝ}
    (h1 : a ≤ q * x) (h2 : q * x < b) (h3 : c ≤ q * y) (h4 : q * y < d) : 0 ≤ ev2 P x y := by
  obtain ⟨s, s0, hs⟩ := param hq h1 h2
  obtain ⟨t, t0, ht⟩ := param hq h3 h4
  have q0 : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have k : 0 ≤ ev2 (hom2 a b q P).1 s y := by
    refine ev2_nonneg s0 fun p hp => ?_
    have n := ev_nonneg (List.all_eq_true.mp h p hp) t0
    rw [hom_fst [c, d] [q, q] p t (y := y) (by simp only [ev_cons, ev_nil]; linear_combination ht)] at n
    refine nonneg_of_mul_nonneg_right n ?_
    simp only [ev_cons, ev_nil]; positivity
  rw [hom2_fst a b q P s y hs] at k
  exact nonneg_of_mul_nonneg_right k (by positivity)

theorem cover_sound {P : List Poly} {q : ℤ} (hq : 0 < q) (T : Tr) {x y : ℝ} : ∀ {a b c d : ℤ},
    cover P q T a b c d = true → a ≤ q * x → q * x < b → c ≤ q * y → q * y < d → 0 ≤ ev2 P x y := by
  induction T with
  | l => intro a b c d h h1 h2 h3 h4; exact cell_sound hq h h1 h2 h3 h4
  | x m s t ihs iht =>
    intro a b c d h h1 h2 h3 h4
    simp only [cover, Bool.and_eq_true] at h
    rcases lt_or_ge (q * x) (m : ℝ) with g | g
    · exact ihs h.1 h1 g h3 h4
    · exact iht h.2 g h2 h3 h4
  | y m s t ihs iht =>
    intro a b c d h h1 h2 h3 h4
    simp only [cover, Bool.and_eq_true] at h
    rcases lt_or_ge (q * y) (m : ℝ) with g | g
    · exact ihs h.1 h1 h2 h3 g
    · exact iht h.2 h1 h2 g h4
end Pol

/-! ## The inequality -/

/-- The lower bound of one pair: `P(z, w, a)`. -/
def pairP (z w a : ℝ) : ℝ :=
  w + 3 / 2 * z ^ 2 + 25 / 32 * (3 * z * w + 5 / 2 * z ^ 3) + 3 / 8 * w ^ 2 + 197 / 64 * z ^ 2 * w + 5 / 4 * z ^ 4 +
    7 / 32 * a * (z + w)

/-- The difference of the two sides times `v ^ 3`, for `v = 1 + e` and `a = 0`. -/
def Qr (e w : ℝ) : ℝ :=
  23 / 16 * (1 + e) ^ 2 - 7 / 32 * ((1 - (1 + e) ^ 2) / 2 + w) -
    (1 + e) ^ 3 * (23 / 16 + 39 / 32 * ((1 - (1 + e) ^ 2) / 2 - w) + pairP ((1 - (1 + e) ^ 2) / 2 - w) w 0)

def LD : List Poly := [[0, 0, 240, -576, -640], [0, 0, 568, -4288, -1920], [0, 584, -3652, -10688, -1920], [0, 1736, -15804, -12096, -640], [620, -3460, -24380, -6400], [1714, -14524, -18316, -1280], [-189, -17668, -6720], [-3747, -10204, -960], [-4035, -2880], [-1915, -320], [-440], [-40]]
def LE : List Poly := [[620, 584, 240], [1714, 1736, 568], [-189, -3460, -3652, -576], [-3747, -14524, -15804, -4288], [-4035, -17668, -24380, -10688, -640], [-1915, -10204, -18316, -12096, -1920], [-440, -2880, -6720, -6400, -1920], [-40, -320, -960, -1280, -640]]
def LM : List Poly := [[240, 0, -584, 0, 620], [0, 568, 0, -1736, 0, 1714], [576, 0, -3652, 0, 3460, 0, -189], [0, 4288, 0, -15804, 0, 14524, 0, -3747], [-640, 0, 10688, 0, -24380, 0, 17668, 0, -4035], [0, -1920, 0, 12096, 0, -18316, 0, 10204, 0, -1915], [0, 0, -1920, 0, 6400, 0, -6720, 0, 2880, 0, -440], [0, 0, 0, -640, 0, 1280, 0, -960, 0, 320, 0, -40]]
def LW : List Poly := [[240, 0, 584, 0, 620], [0, 568, 0, 1736, 0, 1714], [-576, 0, -3652, 0, -3460, 0, -189], [0, -4288, 0, -15804, 0, -14524, 0, -3747], [-640, 0, -10688, 0, -24380, 0, -17668, 0, -4035], [0, -1920, 0, -12096, 0, -18316, 0, -10204, 0, -1915], [0, 0, -1920, 0, -6400, 0, -6720, 0, -2880, 0, -440], [0, 0, 0, -640, 0, -1280, 0, -960, 0, -320, 0, -40]]

theorem chartD (e w : ℝ) : 512 * Qr e w = ev2 LD e w := by
  simp only [Qr, pairP, LD, ev2_cons, ev2_nil, ev_cons, ev_nil]
  push_cast
  ring

theorem chartE (e y : ℝ) : 512 * Qr e (e ^ 2 * y) = e ^ 4 * ev2 LE e y := by
  simp only [Qr, pairP, LE, ev2_cons, ev2_nil, ev_cons, ev_nil]
  push_cast
  ring

theorem chartM (r x : ℝ) : 512 * Qr (r * x) (-r ^ 2) = r ^ 4 * ev2 LM r x := by
  simp only [Qr, pairP, LM, ev2_cons, ev2_nil, ev_cons, ev_nil]
  push_cast
  ring

theorem chartW (r x : ℝ) : 512 * Qr (r * x) (r ^ 2) = r ^ 4 * ev2 LW r x := by
  simp only [Qr, pairP, LW, ev2_cons, ev2_nil, ev_cons, ev_nil]
  push_cast
  ring

theorem okE : cover LE 1000 .l (-251) 251 (-1001) 1001 = true := by decide +kernel
theorem okM : cover LM 1000 (.y 0 (.y (-501) .l .l) (.y 500 .l (.y 750 .l .l))) 0 482 (-1001) 1001 = true := by decide +kernel
theorem okW : cover LW 1000 .l 0 186 (-1001) 1001 = true := by decide +kernel
theorem okD0 : cover LD 1000 .l (-435) (-249) (-232) 35 = true := by decide +kernel
theorem okD1 : cover LD 1000 (.y (-99) .l .l) 249 463 (-232) 35 = true := by decide +kernel
theorem okD2 : cover LD 1000 .l 463 525 (-232) 35 = true := by decide +kernel
theorem okD3 : cover LD 1000 .l 525 569 (-232) 18 = true := by decide +kernel
theorem okD4 : cover LD 1000 .l 569 681 (-232) (-50) = true := by decide +kernel

theorem Qr_nonneg {e w : ℝ} (h1 : -(4345 / 10000) ≤ e) (h2 : -(2315 / 10000) ≤ w) (h3 : w ≤ 342 / 10000)
    (h4 : -(6805 / 10000) ≤ (1 - (1 + e) ^ 2) / 2 - w) : 0 ≤ Qr e w := by
  have q0 : (0 : ℤ) < 1000 := by norm_num
  by_cases s : e ^ 2 ≤ (1 / 4) ^ 2
  · obtain ⟨s1, s2⟩ := abs_le.mp (abs_le_of_sq_le_sq s (by norm_num))
    have chart (hw : |w| ≤ e ^ 2) : 0 ≤ Qr e w := by
      rcases eq_or_ne e 0 with rfl | he
      · have : w = 0 := abs_nonpos_iff.mp (by simpa using hw)
        subst this; norm_num [Qr, pairP]
      · have e2 : 0 < e ^ 2 := by positivity
        obtain ⟨k1, k2⟩ := abs_le.mp hw
        have y1 : -1 ≤ w / e ^ 2 := by rw [le_div_iff₀ e2]; linarith
        have y2 : w / e ^ 2 ≤ 1 := by rw [div_le_iff₀ e2]; linarith
        have c := cover_sound q0 _ okE (x := e) (y := w / e ^ 2) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith)
        have i := chartE e (w / e ^ 2)
        rw [mul_div_cancel₀ _ e2.ne'] at i
        have : 0 ≤ e ^ 4 * ev2 LE e (w / e ^ 2) := by positivity
        linarith
    by_cases hw : |w| ≤ e ^ 2
    · exact chart hw
    push Not at hw
    have w0 : 0 < |w| := lt_of_le_of_lt (sq_nonneg e) hw
    set r := Real.sqrt |w| with hr
    have r0 : 0 < r := Real.sqrt_pos.mpr w0
    have r2 : r ^ 2 = |w| := Real.sq_sqrt w0.le
    have x2 : (e / r) ^ 2 ≤ 1 ^ 2 := by rw [div_pow, div_le_iff₀ (by positivity), r2]; linarith
    obtain ⟨x1, x3⟩ := abs_le.mp (abs_le_of_sq_le_sq x2 (by norm_num))
    have er : r * (e / r) = e := mul_div_cancel₀ _ r0.ne'
    rcases le_or_gt 0 w with p | p
    · rw [abs_of_nonneg p] at r2
      have rb : r ≤ 185 / 1000 := abs_le_of_sq_le_sq' (by rw [r2]; norm_num; linarith) (by norm_num) |>.2
      have c := cover_sound q0 _ okW (x := r) (y := e / r) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
      have i := chartW r (e / r)
      rw [er, r2] at i
      have : 0 ≤ r ^ 4 * ev2 LW r (e / r) := by positivity
      linarith
    · rw [abs_of_neg p] at r2
      have rb : r ≤ 4815 / 10000 := abs_le_of_sq_le_sq' (by rw [r2]; norm_num; linarith) (by norm_num) |>.2
      have c := cover_sound q0 _ okM (x := r) (y := e / r) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
      have i := chartM r (e / r)
      rw [er, r2, neg_neg] at i
      have : 0 ≤ r ^ 4 * ev2 LM r (e / r) := by positivity
      linarith
  · push Not at s
    have i := chartD e w
    have fin (h : 0 ≤ ev2 LD e w) : 0 ≤ Qr e w := by linarith
    apply fin
    rcases le_or_gt e 0 with n | n
    · have : e < -(1 / 4) := by nlinarith
      exact cover_sound q0 _ okD0 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith)
    · have e1 : 1 / 4 < e := by nlinarith
      rcases lt_or_ge e (463 / 1000) with t | t
      · exact cover_sound q0 _ okD1 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith)
      rcases lt_or_ge e (525 / 1000) with t' | t'
      · exact cover_sound q0 _ okD2 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith)
      rcases lt_or_ge e (569 / 1000) with t3 | t3
      · exact cover_sound q0 _ okD3 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; nlinarith)
      · exact cover_sound q0 _ okD4 (by push_cast; linarith) (by push_cast; nlinarith) (by push_cast; linarith)
          (by push_cast; nlinarith)

/-- The scalar inequality: `v` is the ratio of the chords, `v² = 1 - 2 (z + w)`. -/
theorem pair_scalar {v z w a : ℝ} (hv : 5655 / 10000 ≤ v) (h2 : -(2315 / 10000) ≤ w) (h3 : w ≤ 342 / 10000)
    (h4 : -(6805 / 10000) ≤ z) (e : v ^ 2 = 1 - 2 * (z + w)) (ha : 0 ≤ a) :
    pairP z w a ≤ 23 / 16 * (v⁻¹ - 1) - 39 / 32 * z - 7 / 32 * v⁻¹ ^ 3 * (z + 2 * w - a * (z + w)) := by
  have v0 : 0 < v := by linarith
  have hz : (1 - (1 + (v - 1)) ^ 2) / 2 - w = z := by rw [add_sub_cancel, e]; ring
  have q := Qr_nonneg (e := v - 1) (w := w) (by linarith) h2 h3 (by rw [hz]; exact h4)
  have hz2 : (1 - (1 + (v - 1)) ^ 2) / 2 + w = z + 2 * w := by linarith
  rw [Qr, hz, hz2, add_sub_cancel] at q
  have split : pairP z w a = pairP z w 0 + 7 / 32 * a * (z + w) := by unfold pairP; ring
  have t : a * (z + w) ≤ v⁻¹ ^ 3 * (a * (z + w)) := by
    have k : 0 ≤ (z + w) * (v⁻¹ ^ 3 - 1) := by
      rcases le_total v 1 with h | h
      · have : 1 ≤ v⁻¹ := (one_le_inv₀ v0).mpr h
        exact mul_nonneg (by nlinarith) (sub_nonneg.mpr (one_le_pow₀ this))
      · have : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.mpr (pow_le_one₀ (by positivity) this))
    nlinarith [mul_nonneg ha k]
  have main : pairP z w 0 ≤ 23 / 16 * (v⁻¹ - 1) - 39 / 32 * z - 7 / 32 * v⁻¹ ^ 3 * (z + 2 * w) := by
    have v3 : 0 < v ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ v3
    have r : v ^ 3 * (23 / 16 * (v⁻¹ - 1) - 39 / 32 * z - 7 / 32 * v⁻¹ ^ 3 * (z + 2 * w)) =
        23 / 16 * v ^ 2 - v ^ 3 * (23 / 16 + 39 / 32 * z) - 7 / 32 * (z + 2 * w) := by
      field_simp; ring
    rw [r]; linarith
  rw [split]; linarith

end
end P24.Ref
