import P24.AngOwn
import P24.AngTab

/-! # A cell of the tables: averages of the stored values against the functions at the point -/
set_option linter.style.longLine false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv f13)
noncomputable section

/-- `4 u (1 - u)` -/
def qd (u : ℝ) : ℝ := 4 * (u * (1 - u))
theorem Wt.q0 {u : ℝ} (h : Wt u) : 0 ≤ qd u := by unfold qd; have := mul_nonneg h.lo h.co; linarith
theorem Wt.q1 {u : ℝ} (_ : Wt u) : qd u ≤ 1 := by unfold qd; nlinarith [sq_nonneg (2*u - 1)]

theorem quad_real {N : Nd} (hN : N ∈ ndL) : (at' DN N.m : ℝ) / 64 ≤ 2^36 * ((N.iv.v : ℝ)/2^8) * (xn (N.m+1) - xn N.m)^2 ∧
    2^36 * ((N.eta : ℝ)/64) * (xn (N.m+1) - xn N.m)^2 ≤ (at' DE N.m : ℝ) / 64 ∧ 0 ≤ (at' DN N.m : ℝ) := by
  have h := List.all_eq_true.mp quad N hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : xn (N.m+1) - xn N.m = (at' T24.One.X (N.m+1) - at' T24.One.X N.m) / 10000 := by unfold xn; ring
  have h1' : (at' DN N.m : ℝ) * (2^8 * 8 * 10000^2) ≤ (N.iv.v : ℝ) * ((at' T24.One.X (N.m+1) - at' T24.One.X N.m) * (at' T24.One.X (N.m+1) - at' T24.One.X N.m)) * 2^45 := by
    have := (Int.cast_le (R := ℝ)).mpr h1; unfold T24.One.sq at this; push_cast at this; linarith
  have h2' : (N.eta : ℝ) * ((at' T24.One.X (N.m+1) - at' T24.One.X N.m) * (at' T24.One.X (N.m+1) - at' T24.One.X N.m)) * 2^45 ≤ (at' DE N.m : ℝ) * (2^6 * 8 * 10000^2) := by
    have := (Int.cast_le (R := ℝ)).mpr h2; unfold T24.One.sq at this; push_cast at this; linarith
  refine ⟨?_, ?_, by exact_mod_cast h3⟩ <;> rw [e] <;> generalize (at' T24.One.X (N.m+1) - at' T24.One.X N.m : ℝ) = D at * <;> rw [div_pow] <;> linarith

/-- all corners of a cell have valid values -/
def AllN (P : ℕ → ℕ → ℕ → Prop) (i j l : ℕ) : Prop := ∀ a b c, (a = i ∨ a = i+1) → (b = j ∨ b = j+1) → (c = l ∨ c = l+1) → P a b c

/-- the correction of a row at a corner -/
def CorrOK (tab : ℕ → ℕ) (K : ℝ) (i j l : ℕ) : Prop := AllN (fun a b c => K ≤ (corr (tab a) (pos b c) : ℝ)) i j l

theorem f13_hc (h i : ℕ) : (f13 h i : ℝ) = 64 * hc' h i := by unfold hc'; ring

theorem buds_real {I J L : Nd} (hI : I ∈ ndL) (hJ : J ∈ ndL) (hL : L ∈ ndL) {h : ℕ} (g : buds I J L h = true) :
    CorrOK (fun a => (nva a).t) (2^36 * ((xn (I.m+1) - xn I.m)^2 * hc' h 0 + (xn (J.m+1) - xn J.m)^2 * hc' h 13 + (xn (L.m+1) - xn L.m)^2 * hc' h 26)) I.m J.m L.m ∧
    CorrOK (fun a => (nva a).e) (2^36 * ((xn (I.m+1) - xn I.m)^2 * max (hc' h 39 - (I.eta : ℝ)/64) 0 + (xn (J.m+1) - xn J.m)^2 * hc' h 52 + (xn (L.m+1) - xn L.m)^2 * hc' h 65)) I.m J.m L.m := by
  have r := List.all_eq_true.mp rows I hI
  simp only [Bool.and_eq_true] at r
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := r
  have r1 : I.t = (nva I.m).t := by unfold nva; exact Nat.eq_of_beq_eq_true r1
  have r2 : I.t' = (nva (I.m+1)).t := by unfold nva; exact Nat.eq_of_beq_eq_true r2
  have r3 : I.e = (nva I.m).e := by unfold nva; exact Nat.eq_of_beq_eq_true r3
  have r4 : I.e' = (nva (I.m+1)).e := by unfold nva; exact Nat.eq_of_beq_eq_true r4
  have wI := (ivr hI).2.2.1; have wJ := (ivr hJ).2.2.1; have wL := (ivr hL).2.2.1
  rw [div_eq_iff (by norm_num)] at wI wJ wL
  unfold buds at g; beta_reduce at g
  obtain ⟨g1, g2⟩ := both_iff.mp g
  have sp {t t' p0 p1 p2 p3 need : ℕ} (g : bud8 t t' p0 p1 p2 p3 need = true) : (bud t p0 need = true ∧ bud t p1 need = true ∧ bud t p2 need = true ∧ bud t p3 need = true) ∧
      bud t' p0 need = true ∧ bud t' p1 need = true ∧ bud t' p2 need = true ∧ bud t' p3 need = true := by
    unfold bud8 at g
    obtain ⟨g1, g2⟩ := both_iff.mp g
    obtain ⟨g3, g4⟩ := both_iff.mp g1
    obtain ⟨g5, g6⟩ := both_iff.mp g2
    exact ⟨⟨(both_iff.mp g3).1, (both_iff.mp g3).2, both_iff.mp g4⟩, (both_iff.mp g5).1, (both_iff.mp g5).2, both_iff.mp g6⟩
  have bd {t p need : ℕ} (g : bud t p need = true) : need ≤ corr t p * 100000000 := Nat.le_of_ble_eq_true g
  constructor
  · obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := sp g1
    have fin {t p : ℕ} (g : bud t p (Nat.mul 1073741824 (T24.Curv.sumT I.iv J.iv L.iv h)) = true) :
        2^36 * ((xn (I.m+1) - xn I.m)^2 * hc' h 0 + (xn (J.m+1) - xn J.m)^2 * hc' h 13 + (xn (L.m+1) - xn L.m)^2 * hc' h 26) ≤ (corr t p : ℝ) := by
      have k : ((1073741824 * (I.iv.w * f13 h 0 + J.iv.w * f13 h 13 + L.iv.w * f13 h 26) : ℕ) : ℝ) ≤ ((corr t p * 100000000 : ℕ) : ℝ) := Nat.cast_le.mpr (bd g)
      push_cast at k
      rw [wI, wJ, wL, f13_hc, f13_hc, f13_hc] at k
      linarith
    rintro a b c (rfl|rfl) (rfl|rfl) (rfl|rfl)
    · beta_reduce; rw [← r1]; exact fin a0
    · beta_reduce; rw [← r1]; exact fin a1
    · beta_reduce; rw [← r1]; exact fin a2
    · beta_reduce; rw [← r1]; exact fin a3
    · beta_reduce; rw [← r2]; exact fin b0
    · beta_reduce; rw [← r2]; exact fin b1
    · beta_reduce; rw [← r2]; exact fin b2
    · beta_reduce; rw [← r2]; exact fin b3
  · obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := sp g2
    have fin {t p : ℕ} (g : bud t p (Nat.mul 1073741824 (T24.Curv.sumE I.iv J.iv L.iv I.eta h)) = true) :
        2^36 * ((xn (I.m+1) - xn I.m)^2 * max (hc' h 39 - (I.eta : ℝ)/64) 0 + (xn (J.m+1) - xn J.m)^2 * hc' h 52 + (xn (L.m+1) - xn L.m)^2 * hc' h 65) ≤ (corr t p : ℝ) := by
      have k : ((1073741824 * (I.iv.w * (f13 h 39 - I.eta) + J.iv.w * f13 h 52 + L.iv.w * f13 h 65) : ℕ) : ℝ) ≤ ((corr t p * 100000000 : ℕ) : ℝ) := Nat.cast_le.mpr (bd g)
      have s : 64 * max (hc' h 39 - (I.eta : ℝ)/64) 0 ≤ ((f13 h 39 - I.eta : ℕ) : ℝ) := by
        have : f13 h 39 ≤ (f13 h 39 - I.eta) + I.eta := by omega
        have : (f13 h 39 : ℝ) ≤ ((f13 h 39 - I.eta : ℕ) : ℝ) + I.eta := by exact_mod_cast this
        rw [f13_hc] at this
        have z : (0:ℝ) ≤ ((f13 h 39 - I.eta : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases max_cases (hc' h 39 - (I.eta : ℝ)/64) 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
      push_cast at k
      have s' := mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ (xn (I.m+1) - xn I.m)^2 * 10000^2 by positivity)
      rw [wI, wJ, wL, f13_hc h 52, f13_hc h 65] at k
      linarith
    rintro a b c (rfl|rfl) (rfl|rfl) (rfl|rfl)
    · beta_reduce; rw [← r3]; exact fin a0
    · beta_reduce; rw [← r3]; exact fin a1
    · beta_reduce; rw [← r3]; exact fin a2
    · beta_reduce; rw [← r3]; exact fin a3
    · beta_reduce; rw [← r4]; exact fin b0
    · beta_reduce; rw [← r4]; exact fin b1
    · beta_reduce; rw [← r4]; exact fin b2
    · beta_reduce; rw [← r4]; exact fin b3
end
end P24.Ang
