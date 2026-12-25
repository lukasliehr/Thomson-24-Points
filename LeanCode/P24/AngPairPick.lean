import P24.AngPairBit
import P24.AngPairGrp

/-! # Pairs that are not edges: the interval of a product, and the bound of one slot -/
namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Rows (Row)

/-- what A24 says about a pair with `c` common neighbours -/
structure Rng24 (c : ℕ) (t : ℝ) : Prop where
  h0 : c = 0 → t ≤ 0.251
  h1 : c = 1 → -0.662 ≤ t ∧ t < 0.486
  h2 : c = 2 → -0.501 ≤ t ∧ t < 0.54
  h3 : c = 3 → -0.501 ≤ t ∧ t ≤ 0.4866

/-- the list of marks used in `mins` -/
def mlist (c h r k : ℕ) : List ℕ := [mku c, b2 c, h ||| r, h, k, mkz c ||| k, mkw c ||| k]

/-- some interval contains the product and is not marked -/
theorem pick_group {c h r k : ℕ} {t : ℝ} (hc : c ≤ 3) (R : Rng24 c t) (lo : -1 ≤ t) (hh : h ≠ 0 → 0.10 ≤ t) (hr : r ≠ 0 → -0.243 < t) (hk : k ≠ 0 → t ≤ 0.10)
    (hhk : h = 0 ∨ k = 0) : ∃ j < 7, ((bnd7.getD j 0 : ℤ) : ℝ) / 10^4 ≤ t ∧ t ≤ ((bnd7.getD (j+1) 0 : ℤ) : ℝ) / 10^4 ∧ (mlist c h r k).getD j 0 = 0 := by
  have z {x : ℕ} {p : Prop} (a : x ≠ 0 → p) (b : ¬p) : x = 0 := by by_contra n; exact b (a n)
  have v (j : ℕ) (a b : ℤ) (hj : j < 7) (ea : bnd7.getD j 0 = a) (eb : bnd7.getD (j+1) 0 = b) (h1 : (a:ℝ) / 10^4 ≤ t) (h2 : t ≤ (b:ℝ) / 10^4) (m : (mlist c h r k).getD j 0 = 0) :
      ∃ j < 7, ((bnd7.getD j 0 : ℤ) : ℝ) / 10^4 ≤ t ∧ t ≤ ((bnd7.getD (j+1) 0 : ℤ) : ℝ) / 10^4 ∧ (mlist c h r k).getD j 0 = 0 := ⟨j, hj, by rw [ea]; exact h1, by rw [eb]; exact h2, m⟩
  obtain ⟨R0, R1, R2, R3⟩ := R
  -- the three middle intervals do not depend on the number of common neighbours
  have g2 (a : -0.501 ≤ t) (b : t ≤ -0.243) := v 2 (-5010) (-2430) (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) (by
    have e1 := z hh (by linarith); have e2 := z hr (by linarith); subst e1; subst e2; rfl)
  have g3 (a : -0.243 ≤ t) (b : t ≤ 0.10) (e : h = 0) := v 3 (-2430) 1000 (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) e
  have g4 (a : 0.10 ≤ t) (b : t ≤ 0.251) (e : k = 0) := v 4 1000 2510 (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) e
  have g234 (a : -0.501 ≤ t) (b : t ≤ 0.251) : ∃ j < 7, ((bnd7.getD j 0 : ℤ) : ℝ) / 10^4 ≤ t ∧ t ≤ ((bnd7.getD (j+1) 0 : ℤ) : ℝ) / 10^4 ∧ (mlist c h r k).getD j 0 = 0 := by
    rcases le_or_gt t (-0.243) with q | q
    · exact g2 a q
    · rcases lt_trichotomy t 0.10 with p | p | p
      · exact g3 q.le p.le (z hh (by linarith))
      · rcases hhk with e | e
        · exact g3 q.le p.le e
        · exact g4 p.ge b e
      · exact g4 p.le b (z hk (by linarith))
  have k0 (b : 0.10 < t) : k = 0 := z hk (by linarith)
  have g5 (hc : c ≠ 0) (a : 0.251 ≤ t) (b : t ≤ 0.4866) := v 5 2510 4866 (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) (by
    show mkz c ||| k = 0
    rw [k0 (by linarith), Nat.or_zero]; exact if_neg hc)
  interval_cases c
  · have b := R0 rfl
    rcases le_or_gt t (-0.662) with q | q
    · exact v 0 (-10000) (-6620) (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) rfl
    · rcases le_or_gt t (-0.501) with p | p
      · exact v 1 (-6620) (-5010) (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) rfl
      · exact g234 p.le b
  · obtain ⟨a, b⟩ := R1 rfl
    rcases le_or_gt t (-0.501) with p | p
    · exact v 1 (-6620) (-5010) (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) rfl
    · rcases le_or_gt t 0.251 with q | q
      · exact g234 p.le q
      · exact g5 (by decide) q.le (by linarith)
  · obtain ⟨a, b⟩ := R2 rfl
    rcases le_or_gt t 0.251 with q | q
    · exact g234 a q
    · rcases le_or_gt t 0.4866 with p | p
      · exact g5 (by decide) q.le p
      · exact v 6 4866 5400 (by decide) rfl rfl (by norm_num; linarith) (by norm_num; linarith) (by
          show mkw 2 ||| k = 0
          rw [k0 (by linarith)]; rfl)
  · obtain ⟨a, b⟩ := R3 rfl
    rcases le_or_gt t 0.251 with q | q
    · exact g234 a q
    · exact g5 (by decide) q.le b

/-- the product of a pair that is not an edge -/
theorem pair_rng (h22 : S22) (h23 : S23) (h24 : S24) {Y : Config} (hY : Low Y) {A : Faceted Y} {M : ℕ} {σ : Equiv.Perm Label} (hσ : Num A M σ) {i j : Label} (hij : i ≠ j)
    (h : tabOf M i j = false) : (com (tabOf M) i j).card ≤ 3 ∧ Rng24 (com (tabOf M) i j).card (prod (fun i => Y (σ i)) i j) := by
  have ne : σ i ≠ σ j := σ.injective.ne hij
  have na : A.tab (σ i) (σ j) = false := (hσ i j).trans h
  have e : (com A.tab (σ i) (σ j)).card = (com (tabOf M) i j).card := by
    have : com A.tab (σ i) (σ j) = (com (tabOf M) i j).map σ.toEmbedding := by
      ext k
      simp only [com, mem_inter, mem_map, Hull24.hood_mem, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨σ.symm k, ⟨?_, ?_⟩, σ.apply_symm_apply k⟩
        · rw [← hσ, σ.apply_symm_apply]; exact a
        · rw [← hσ, σ.apply_symm_apply]; exact b
      · rintro ⟨m, ⟨a, b⟩, rfl⟩
        exact ⟨(hσ _ _).trans a, (hσ _ _).trans b⟩
    rw [this, card_map]
  have t := (h24 Y hY A).1 _ _ ne na
  have u := h23 A.tab (h22 Y hY A) _ _ ne na
  rw [e] at t u
  exact ⟨u, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩⟩

theorem prod_lo {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (i j : Label) : -1 ≤ prod Y i j := by
  have := abs_real_inner_le_norm (Y i) (Y j)
  rw [hY i, hY j, one_mul] at this
  exact (abs_le.mp this).1

/-- **One slot.** -/
theorem slot_val {c h r k : ℕ} {t : ℝ} (hc : c ≤ 3) (R : Rng24 c t) (lo : -1 ≤ t) (hh : h ≠ 0 → 0.10 ≤ t) (hr : r ≠ 0 → -0.243 < t) (hk : k ≠ 0 → t ≤ 0.10)
    (hhk : h = 0 ∨ k = 0) (y : ℕ → ℕ) :
    ((tmin (fun j => gmin j y) (fun j => (mlist c h r k).getD j 0) : ℕ) : ℝ) - 2^66 - 2^25 * ∑ l ∈ range 6, (y l : ℝ) ≤ 2^58 * (2 * gf y t) + 2^33 * ∑ l ∈ range 6, |al y l| := by
  obtain ⟨j, hj, a, b, e⟩ := pick_group hc R lo hh hr hk hhk
  exact group_val hj a b (tmin_le hj e)
end P24.Ang
