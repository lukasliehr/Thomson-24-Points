import P24.SepHoleA
import P24.SepHoleB
import P24.Interface

/-! S10: every closed cap of height `.84` contains a point. -/
noncomputable section
namespace P24.Sep
open Finset
open scoped RealInnerProductSpace
open Plan (Poly ev hp cf)

def high (Y : Config) (p : V) (i : Fin 24) : ℕ := if ⟪p, Y i⟫ ≤ 0.71 then 0 else 1
def near (Y : Config) (i j : Fin 24) : ℕ := if tt Y i j ≤ 0.35 then 0 else 1
def total (C : ℕ → ℤ) (s : ℤ) (M : ℤ) : ℤ := 552 * C 0 + 46 * M * (C 1 - C 0) + M * (M - 1) * (C 2 - 2 * C 1 + C 0) - 24 * s

theorem hole_pair {T : Hole} {c : ℕ} {fl : Poly} {rows : List (List (List ℤ))} {d : ℤ} {c1 c2 c3 : List ℤ} (hs : shapeOk T.K T.R (T.th c) = true)
    (ck : pairOk T.K (T.th c) (T.th c) fl (T.ta c) (hp rows 0 0) d c1 c2 c3 = true) {t : ℝ} (t1 : t < 1) (ht : InBand (T.th c) t) :
    ev (T.ta c) (loc (T.th c) t) / 2^60 ≤ cf t - ev (hp rows 0 0) t / 2^60 := by
  have k := pair_real hs hs rfl rfl ck t1 ht
  have f : Fv (T.th c) t = 0 := by simp [Fv, Hole.th]
  have g : diagR T.K T.R (T.th c) t = 0 := by
    unfold diagR
    refine sum_eq_zero fun l _ => sum_eq_zero fun r _ => ?_
    rw [show psi (T.th c) l r t = 0 from Hole.psi_nil ..]; simp
  rw [f, g] at k
  linarith

theorem cap_case {Y : Config} (low : Low Y) (h9 : ∀ i j, i ≠ j → prod Y i j < 0.811) {p : V} (hp1 : ‖p‖ = 1) (no : ∀ i, ⟪p, Y i⟫ ≤ 0.84)
    (T : Hole) (rows : List (List (List ℤ))) (C : ℕ → ℤ)
    (bu : T.ul 0 = -1000 ∧ T.uw 0 = 1710 ∧ T.ul 1 = 710 ∧ T.uw 1 = 130) (bt : T.tl 0 = -1000 ∧ T.tw 0 = 1350 ∧ T.tl 1 = 350 ∧ T.tw 1 = 461)
    (b0 : T.Good 0) (b1 : T.Good 1) (g0 : HalfGood T.K T.R (T.th 0)) (g1 : HalfGood T.K T.R (T.th 1))
    (p0 : ∀ t, t < 1 → InBand (T.th 0) t → ev (T.ta 0) (loc (T.th 0) t) / 2^60 ≤ cf t - ev (hp rows 0 0) t / 2^60)
    (p1 : ∀ t, t < 1 → InBand (T.th 1) t → ev (T.ta 1) (loc (T.th 1) t) / 2^60 ≤ cf t - ev (hp rows 0 0) t / 2^60)
    (k : ∀ a b c, a ≤ b → b < 2 → c < 2 → T.KeyH a b c (C (a + b))) :
    10^9 * total C (hp rows 0 0).sum (∑ i, high Y p i : ℕ) < 446694148104 * 2^60 := by
  have ha := low.1
  have bd : ∀ a b : V, ‖a‖ = 1 → ‖b‖ = 1 → -1 ≤ ⟪a, b⟫ := fun a b h1 h2 => by
    have := abs_real_inner_le_norm a b
    rw [h1, h2, mul_one] at this
    exact (abs_le.mp this).1
  have hi : ∀ i, high Y p i = 0 ∨ high Y p i = 1 := fun i => by unfold high; split_ifs <;> simp
  have hn : ∀ i j, near Y i j = 0 ∨ near Y i j = 1 := fun i j => by unfold near; split_ifs <;> simp
  have h := hole ha low.2.1 T hp1 (high Y p) (near Y) rows (fun a b => C (a + b)) (fun a b => by rw [add_comm])
    (fun i => by
      have l := bd p (Y i) hp1 (ha.2 i)
      have u := no i
      unfold high InBand
      split_ifs with e
      · simp only [Hole.kh, bu.1, bu.2.1]; constructor <;> push_cast <;> linarith
      · simp only [Hole.kh, bu.2.2.1, bu.2.2.2]; push Not at e; constructor <;> push_cast <;> linarith)
    (fun i => by rcases hi i with e | e <;> rw [e] <;> assumption)
    (fun i j hij => by
      refine ⟨by rcases hn i j with e | e <;> rw [e] <;> assumption, ?_⟩
      have l := bd (Y i) (Y j) (ha.2 i) (ha.2 j)
      have u : tt Y i j < 0.811 := h9 i j hij
      unfold near InBand
      split_ifs with e
      · simp only [Hole.th, bt.1, bt.2.1]; constructor <;> push_cast <;> linarith
      · simp only [Hole.th, bt.2.2.1, bt.2.2.2]; push Not at e; constructor <;> push_cast <;> linarith)
    (fun i j hij => by
      have l := bd (Y i) (Y j) (ha.2 i) (ha.2 j)
      have u : tt Y i j < 0.811 := h9 i j hij
      have t1 := tt_lt ha hij
      unfold near
      split_ifs with e
      · exact p0 _ t1 (by simp only [InBand, Hole.th, bt.1, bt.2.1]; constructor <;> push_cast <;> linarith)
      · push Not at e
        exact p1 _ t1 (by simp only [InBand, Hole.th, bt.2.2.1, bt.2.2.2]; constructor <;> push_cast <;> linarith))
    (fun i j _ hle => k _ _ _ hle (by rcases hi j with e | e <;> omega) (by rcases hn i j with e | e <;> omega))
  have m := S2_marks (high Y p) (fun i => by rcases hi i with e | e <;> omega) (fun c => (C c : ℝ))
  rw [m] at h
  have e := low.2.2
  unfold U at e
  have : ((10^9 * total C (hp rows 0 0).sum (∑ i, high Y p i : ℕ) : ℤ) : ℝ) < ((446694148104 * 2^60 : ℤ) : ℝ) := by
    unfold total
    push_cast at h ⊢
    rw [← sub_div, div_le_iff₀ (by positivity)] at h
    linarith
  exact_mod_cast this

theorem case_A {Y : Config} (low : Low Y) (h9 : ∀ i j, i ≠ j → prod Y i j < 0.811) {p : V} (hp1 : ‖p‖ = 1) (no : ∀ i, ⟪p, Y i⟫ ≤ 0.84) :
    10^9 * total HoleA.Ck (hp HoleA.rows 0 0).sum (∑ i, high Y p i : ℕ) < 446694148104 * 2^60 := by
  have h0 := HoleA.half0
  have h1 := HoleA.half1
  rw [Bool.and_eq_true] at h0 h1
  refine cap_case low h9 hp1 no HoleA.T HoleA.rows HoleA.Ck ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (Hole.band_good HoleA.band0) (Hole.band_good HoleA.band1)
    (half_good h0.1 h0.2) (half_good h1.1 h1.2) (fun t a b => hole_pair h0.1 HoleA.pair0 a b) (fun t a b => hole_pair h1.1 HoleA.pair1 a b) ?_
  intro a b c h1 h2 h3
  have a2 : a < 2 := by omega
  interval_cases b <;> interval_cases a <;> interval_cases c
  exacts [Hole.key_ok HoleA.cell000, Hole.key_ok HoleA.cell001, Hole.key_ok HoleA.cell010, Hole.key_ok HoleA.cell011, Hole.key_ok HoleA.cell110, Hole.key_ok HoleA.cell111]

theorem case_B {Y : Config} (low : Low Y) (h9 : ∀ i j, i ≠ j → prod Y i j < 0.811) {p : V} (hp1 : ‖p‖ = 1) (no : ∀ i, ⟪p, Y i⟫ ≤ 0.84) :
    10^9 * total HoleB.Ck (hp HoleB.rows 0 0).sum (∑ i, high Y p i : ℕ) < 446694148104 * 2^60 := by
  have h0 := HoleB.half0
  have h1 := HoleB.half1
  rw [Bool.and_eq_true] at h0 h1
  refine cap_case low h9 hp1 no HoleB.T HoleB.rows HoleB.Ck ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (Hole.band_good HoleB.band0) (Hole.band_good HoleB.band1)
    (half_good h0.1 h0.2) (half_good h1.1 h1.2) (fun t a b => hole_pair h0.1 HoleB.pair0 a b) (fun t a b => hole_pair h1.1 HoleB.pair1 a b) ?_
  intro a b c h1 h2 h3
  have a2 : a < 2 := by omega
  interval_cases b <;> interval_cases a <;> interval_cases c
  exacts [Hole.key_ok HoleB.cell000, Hole.key_ok HoleB.cell001, Hole.key_ok HoleB.cell010, Hole.key_ok HoleB.cell011, Hole.key_ok HoleB.cell110, Hole.key_ok HoleB.cell111]

theorem all_M : ((List.range 5).all fun M => decide (446694148104 * 2^60 ≤ 10^9 * total HoleA.Ck (hp HoleA.rows 0 0).sum (Int.ofNat M))) = true ∧
    ((List.range 25).all fun M => Nat.blt M 5 || decide (446694148104 * 2^60 ≤ 10^9 * total HoleB.Ck (hp HoleB.rows 0 0).sum (Int.ofNat M))) = true := by decide +kernel

theorem s10 (h09 : S09) : S10 := fun Y low p hp1 => by
  by_contra no
  push Not at no
  have a := case_A low (h09 Y low) hp1 no
  have b := case_B low (h09 Y low) hp1 no
  have M : ∑ i, high Y p i ≤ 24 := by
    refine (sum_le_card_nsmul univ _ 1 fun i _ => ?_).trans (by simp)
    unfold high; split_ifs <;> simp
  have c := all_M
  rw [List.all_eq_true, List.all_eq_true] at c
  by_cases h : ∑ i, high Y p i < 5
  · have := c.1 _ (List.mem_range.mpr h)
    rw [decide_eq_true_eq] at this
    exact absurd a (not_lt.mpr this)
  · have := c.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le M))
    rw [Bool.or_eq_true, decide_eq_true_eq, Nat.blt_eq] at this
    exact absurd b (not_lt.mpr (this.resolve_left h))

end P24.Sep
