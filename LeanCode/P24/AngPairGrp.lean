import P24.AngPairVal

/-! # Pairs that are not edges, third part: the minimum of a group bounds the pair function -/
namespace P24.Ang
open T24.Rows Finset P24.Curv
open T24.One (at' gam)

theorem vrow_real {r : Row} (h : rowOK r = true) (y : ℕ → ℕ) : (vrow r y : ℝ) = 2^66 + 2^25 * ∑ l ∈ range 6, (y l : ℝ) +
    2^58 * ((r.c : ℝ) / 2^46 - ∑ l ∈ range 6, al y l * (((nth 0 r.q l : ℤ) : ℝ) / 2^24)) := by
  obtain ⟨c, f, q⟩ := r
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := h
  obtain ⟨q0, q1, q2, q3, q4, q5, rfl⟩ : ∃ a b c d e f, q = [a, b, c, d, e, f] := by
    match q, h1 with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  have zz (x : ℤ) (hx : -2^25 ≤ x) : ((z x : ℕ) : ℤ) = x + 2^25 := Int.toNat_of_nonneg (by omega)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := h3
  have cc : ((cA ⟨c, f, [q0, q1, q2, q3, q4, q5]⟩ : ℕ) : ℤ) = c * 4096 - 2^34 * (q0 + (q1 + (q2 + (q3 + (q4 + (q5 + 0)))))) + 2^66 := Int.toNat_of_nonneg h2
  have e : ((vrow ⟨c, f, [q0, q1, q2, q3, q4, q5]⟩ y : ℕ) : ℤ) = c * 4096 - 2^34 * (q0 + (q1 + (q2 + (q3 + (q4 + (q5 + 0)))))) + 2^66 +
      (y 0 * (q0 + 2^25) + y 1 * (q1 + 2^25) + y 2 * (q2 + 2^25) + y 3 * (q3 + 2^25) + y 4 * (q4 + 2^25) + y 5 * (q5 + 2^25)) := by
    rw [← cc, ← zz q0 g0, ← zz q1 g1, ← zz q2 g2, ← zz q3 g3, ← zz q4 g4, ← zz q5 g5]
    unfold vrow; push_cast; rfl
  have e := congrArg (Int.cast (R := ℝ)) e
  push_cast at e
  rw [e]
  simp only [sum_range_succ, sum_range_zero, al]
  have n0 : (nth 0 [q0, q1, q2, q3, q4, q5] 0 : ℤ) = q0 := rfl
  have n1 : (nth 0 [q0, q1, q2, q3, q4, q5] 1 : ℤ) = q1 := rfl
  have n2 : (nth 0 [q0, q1, q2, q3, q4, q5] 2 : ℤ) = q2 := rfl
  have n3 : (nth 0 [q0, q1, q2, q3, q4, q5] 3 : ℤ) = q3 := rfl
  have n4 : (nth 0 [q0, q1, q2, q3, q4, q5] 4 : ℤ) = q4 := rfl
  have n5 : (nth 0 [q0, q1, q2, q3, q4, q5] 5 : ℤ) = q5 := rfl
  rw [n0, n1, n2, n3, n4, n5]
  ring

/-- ends of the seven intervals -/
def bnd7 : List ℤ := [-10000, -6620, -5010, -2430, 1000, 2510, 4866, 5400]
theorem chain_mem {t : ℝ} {b : ℤ} (hb : t ≤ (b : ℝ) / 10^4) : ∀ (l : List Piece) (a : ℤ), chain a b l = true → a < b → (a : ℝ) / 10^4 ≤ t →
    ∃ p ∈ l, (p.a : ℝ) / 10^4 ≤ t ∧ t ≤ (p.b : ℝ) / 10^4
  | [], a, h, ab, _ => absurd (of_decide_eq_true h) ab.ne
  | p :: l, a, h, ab, ha => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h1 := of_decide_eq_true h1
    rcases le_or_gt t ((p.b : ℝ) / 10^4) with k | k
    · exact ⟨p, List.mem_cons_self, by rw [h1]; exact ha, k⟩
    · have : p.b < b := by
        have := k.trans_le hb
        have : (p.b : ℝ) < b := by linarith
        exact_mod_cast this
      obtain ⟨q, hq, r⟩ := chain_mem hb l p.b h2 this k.le
      exact ⟨q, List.mem_cons_of_mem _ hq, r⟩
theorem cover {k : ℕ} (hk : k < 7) {t : ℝ} (h1 : ((bnd7.getD k 0 : ℤ) : ℝ) / 10^4 ≤ t) (h2 : t ≤ ((bnd7.getD (k+1) 0 : ℤ) : ℝ) / 10^4) :
    ∃ p ∈ pieces3, p.g = k ∧ (p.a : ℝ) / 10^4 ≤ t ∧ t ≤ (p.b : ℝ) / 10^4 := by
  have c := List.all_eq_true.mp pieces3_cover k (List.mem_range.mpr hk)
  rw [nth_getD, nth_getD] at c
  have lt : ∀ k < 7, bnd7.getD k 0 < bnd7.getD (k+1) 0 := by decide
  obtain ⟨p, hp, r⟩ := chain_mem h2 _ _ c (lt k hk) h1
  obtain ⟨a, b⟩ := List.mem_filter.mp hp
  exact ⟨p, a, eq_of_beq b, r⟩

/-- **One group.**  A number that is at most the minimum of the rows of a group gives a lower bound in the interval of the group. -/
theorem group_val {k : ℕ} (hk : k < 7) {t : ℝ} (h1 : ((bnd7.getD k 0 : ℤ) : ℝ) / 10^4 ≤ t) (h2 : t ≤ ((bnd7.getD (k+1) 0 : ℤ) : ℝ) / 10^4) {y : ℕ → ℕ} {m : ℕ}
    (hm : m ≤ gmin k y) : (m : ℝ) - 2^66 - 2^25 * ∑ l ∈ range 6, (y l : ℝ) ≤ 2^58 * (2 * gf y t) + 2^33 * ∑ l ∈ range 6, |al y l| := by
  obtain ⟨p, hp, g, a, b⟩ := cover hk h1 h2
  have hs := List.all_eq_true.mp pieces_rows p hp
  have key := piece_val (List.all_eq_true.mp pieces_ok p hp) a b (al y) (W := ((m : ℝ) - 2^66 - 2^25 * ∑ l ∈ range 6, (y l : ℝ)) / 2^58) fun h hh => ?_
  · rw [div_le_iff₀ (by positivity)] at key
    refine key.trans (le_of_eq ?_)
    unfold gf
    rw [← sum_div]
    simp only [sum_range_succ, sum_range_zero]; ring
  · have := List.all_eq_true.mp hs h (List.mem_range.mpr hh)
    obtain ⟨r, hr, q⟩ := List.any_eq_true.mp this
    rw [g] at hr
    obtain ⟨q1, q2⟩ := (Bool.and_eq_true _ _).mp q
    have q1 := of_decide_eq_true q1
    have q2 := eq_of_beq q2
    have v := vrow_real (row_ok hk hr) y
    have w : (m : ℝ) ≤ vrow r y := by exact_mod_cast hm.trans (gmin_le k y hr)
    have c : (r.c : ℝ) ≤ ((p.c.getD h 0 : ℕ) : ℝ) := by exact_mod_cast q1
    have e : ∑ l ∈ range 6, al y l * (((nth 0 r.q l : ℤ) : ℝ) / 2^24) = ∑ l ∈ range 6, al y l * ((qr (l+1) h p.a p.b : ℝ) / 2^24) := by
      rw [q2]; simp only [sum_range_succ, sum_range_zero]; rfl
    rw [e] at v
    rw [div_le_iff₀ (by positivity)]
    linarith
end P24.Ang
