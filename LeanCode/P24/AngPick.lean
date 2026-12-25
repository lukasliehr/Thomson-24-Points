import P24.AngOwn
import P24.AngFields

/-! # The interval of the nodes that belongs to an edge -/
set_option linter.style.longLine false
namespace P24.Ang
open T24.One
noncomputable section

theorem node_xn {n : ℕ} (h : n < 26) : node n = xn n := by
  have e : ∀ n < 26, ((grid.getD n 0 : ℕ) : ℤ) = at' T24.One.X n := by decide
  have := e n h
  unfold node xn
  rw [← this, Int.cast_natCast]
theorem grid_mono : ∀ q < 26, ∀ p < q, grid.getD p 0 ≤ grid.getD q 0 ∧ (p ≠ 7 → grid.getD p 0 < grid.getD q 0) := by decide
theorem node_le {p q : ℕ} (hq : q < 26) (h : p ≤ q) : node p ≤ node q := by
  rcases h.lt_or_eq with h | rfl
  · unfold node; have : ((grid.getD p 0 : ℕ) : ℝ) ≤ (grid.getD q 0 : ℕ) := by exact_mod_cast (grid_mono q hq p h).1
    linarith
  · exact le_rfl
theorem node_lt {p q : ℕ} (hq : q < 26) (h : p < q) (h7 : p ≠ 7) : node p < node q := by
  unfold node; have : ((grid.getD p 0 : ℕ) : ℝ) < (grid.getD q 0 : ℕ) := by exact_mod_cast (grid_mono q hq p h).2 h7
  linarith
theorem node7 : node 7 = 0.54 := by unfold node grid; norm_num
theorem node8 : node 8 = 0.54 := by unfold node grid; norm_num

theorem find (f : ℕ → ℝ) (u : ℝ) (lo : ℕ) (a : f lo ≤ u) : ∀ d, u < f (lo + d) → ∃ n, lo ≤ n ∧ n < lo + d ∧ f n ≤ u ∧ u < f (n+1)
  | 0, h => absurd (lt_of_le_of_lt a h) (lt_irrefl _)
  | d+1, h => by
    by_cases g : u < f (lo + d)
    · obtain ⟨n, h1, h2, h3⟩ := find f u lo a d g; exact ⟨n, h1, by omega, h3⟩
    · exact ⟨lo + d, by omega, by omega, not_lt.mp g, h⟩

/-- the nodes with positive weight lie between `LO` and `HI` -/
structure Pick (LO HI : ℕ) (u : ℝ) (n : ℕ) (w : ℝ) : Prop where
  mem : n ∈ ivs
  wt : Wt w
  eq : u = pt n w
  rng : ∀ p, (p = n ∧ 1 - w ≠ 0 ∨ p = n+1 ∧ w ≠ 0) → LO ≤ p ∧ p ≤ HI
  strong : 0.54 ≤ u → 8 ≤ n
  weak : u < 0.54 → n ≤ 6

theorem at_node {LO HI n : ℕ} {u : ℝ} (hn : n ∈ ivs) (e : u = node n) (h : LO ≤ n ∧ n ≤ HI) (s : 0.54 ≤ u → 8 ≤ n) (w : u < 0.54 → n ≤ 6) : Pick LO HI u n 0 :=
  ⟨hn, ⟨le_rfl, zero_le_one⟩, by rw [e, node_xn (by have := ivs_mem.mp hn; omega)]; unfold pt; ring, by rintro p (⟨rfl, -⟩ | ⟨-, h⟩); exacts [h, absurd rfl h], s, w⟩
theorem at_last {LO HI n : ℕ} {u : ℝ} (hn : n ∈ ivs) (e : u = node (n+1)) (h : LO ≤ n+1 ∧ n+1 ≤ HI) (s : 0.54 ≤ u → 8 ≤ n) (w : u < 0.54 → n ≤ 6) : Pick LO HI u n 1 :=
  ⟨hn, ⟨zero_le_one, le_rfl⟩, by rw [e, node_xn (by have := ivs_mem.mp hn; omega)]; unfold pt; ring, by rintro p (⟨-, h⟩ | ⟨rfl, -⟩); exacts [absurd (sub_self _) h, h], s, w⟩
theorem at_mid {LO HI n : ℕ} {u : ℝ} (hn : n ∈ ivs) (a : node n ≤ u) (b : u < node (n+1)) (h : LO ≤ n ∧ n + 1 ≤ HI) (s : 0.54 ≤ u → 8 ≤ n) (w : u < 0.54 → n ≤ 6) :
    ∃ t, Pick LO HI u n t := by
  have hn' := ivs_mem.mp hn
  rw [node_xn (by omega)] at a b
  have d : 0 < xn (n+1) - xn n := by linarith
  refine ⟨(u - xn n) / (xn (n+1) - xn n), hn, ⟨div_nonneg (by linarith) d.le, (div_le_one d).mpr (by linarith)⟩, ?_, by rintro p (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> omega, s, w⟩
  have k : (u - xn n) / (xn (n+1) - xn n) * (xn (n+1) - xn n) = u - xn n := div_mul_cancel₀ _ d.ne'
  unfold pt; linarith

theorem pick {LO HI : ℕ} {u : ℝ} (h2 : HI ≤ 25) (a : node LO ≤ u) (h1 : LO ≤ 25) (b : u ≤ node HI) (s : HI ≤ 7 → u < 0.54) : ∃ n w, Pick LO HI u n w := by
  by_cases hu : u < 0.54
  · have L6 : LO ≤ 6 := by
      by_contra h
      have := node_le (p := 7) (q := LO) (by omega) (by omega)
      rw [node7] at this; linarith
    have key : ∀ H, H ≤ 7 → H ≤ HI → u ≤ node H → ∃ n w, Pick LO HI u n w := by
      intro H h7 hH hb
      rcases hb.lt_or_eq with hb | hb
      · have LH : LO < H := by
          by_contra h
          have := node_le (p := H) (q := LO) (by omega) (by omega); linarith
        obtain ⟨n, n1, n2, n3, n4⟩ := find node u LO a (H - LO) (by rwa [Nat.add_sub_cancel' LH.le])
        obtain ⟨t, p⟩ := at_mid (LO := LO) (HI := HI) (ivs_mem.mpr (by omega)) n3 n4 (by omega) (fun h => absurd h (not_le.mpr hu)) (fun _ => by omega)
        exact ⟨n, t, p⟩
      · have H6 : H ≤ 6 := by
          rcases h7.lt_or_eq with h | rfl
          · omega
          · rw [node7] at hb; linarith
        have LH : LO ≤ H := by
          by_contra h
          have := node_lt (p := H) (q := LO) (by omega) (by omega) (by omega); linarith
        exact ⟨H, 0, at_node (ivs_mem.mpr (by omega)) hb ⟨LH, hH⟩ (fun h => absurd h (not_le.mpr hu)) (fun _ => H6)⟩
    by_cases h7 : HI ≤ 7
    · exact key HI h7 le_rfl b
    · exact key 7 le_rfl (by omega) (by rw [node7]; exact hu.le)
  · have hu := not_lt.mp hu
    have H8 : 8 ≤ HI := by by_contra h; exact absurd (s (by omega)) (not_lt.mpr hu)
    have LH : LO ≤ HI := by
      by_contra h
      have := node_lt (p := HI) (q := LO) (by omega) (by omega) (by omega); linarith
    rcases b.lt_or_eq with b | b
    · have a' : node (max LO 8) ≤ u := by
        rcases le_total LO 8 with h | h
        · rw [max_eq_right h, node8]; exact hu
        · rwa [max_eq_left h]
      have L' : max LO 8 < HI := by
        by_contra h
        have := node_le (p := HI) (q := max LO 8) (by omega) (by omega); linarith
      obtain ⟨n, n1, n2, n3, n4⟩ := find node u (max LO 8) a' (HI - max LO 8) (by rwa [Nat.add_sub_cancel' L'.le])
      obtain ⟨t, p⟩ := at_mid (LO := LO) (HI := HI) (ivs_mem.mpr (by omega)) n3 n4 (by omega) (fun _ => by omega) (fun h => absurd hu (not_le.mpr h))
      exact ⟨n, t, p⟩
    · by_cases h25 : HI = 25
      · subst h25
        exact ⟨24, 1, at_last (ivs_mem.mpr (by omega)) b ⟨LH, le_rfl⟩ (fun _ => by omega) (fun h => absurd hu (not_le.mpr h))⟩
      · exact ⟨HI, 0, at_node (ivs_mem.mpr (by omega)) b ⟨LH, le_rfl⟩ (fun _ => H8) (fun h => absurd hu (not_le.mpr h))⟩
end
end P24.Ang
