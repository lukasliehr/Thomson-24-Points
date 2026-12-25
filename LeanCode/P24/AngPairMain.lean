import P24.AngPairFin

/-! # `PairSound` -/
set_option linter.unusedVariables false
namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Root)
open T24.One (at' gam)

theorem pairsL_nil : T24.Ang.pairsL [] = 0 := rfl
theorem lan_zero (n : ℕ) : lan 0 n = 0 := by unfold lan; rw [Nat.zero_shiftRight, Nat.zero_mod]
theorem marks_symm {Z : Config} {l : List ℕ} {P : ℝ → Prop} (hc : ∀ p ∈ l, p / 32 < 24 ∧ p % 32 < 24) (h : ∀ p ∈ l, P (pr Z p)) :
    Marks (T24.Ang.pairsL l) fun i j => P (prod Z i j) :=
  list_marks l _ (fun i j q => by rw [prod_comm]; exact q) fun p hp => ⟨(hc p hp).1, (hc p hp).2, h p hp⟩

theorem slotN {M : ℕ} (sym : ∀ i j : Label, tabOf M i j = tabOf M j i) (irr : ∀ i : Label, tabOf M i i = false) :
    (T24.Ang.SA + T24.Ang.SB - T24.Ang.sel (T24.Ang.adjL M)) * T24.Ang.G72 = ps fun s => (if slr s ≠ slc s ∧ tabOf M (slr s) (slc s) = false then 1 else 0) * (2^72 - 1) := by
  rw [used_slots, sel_lanes]
  have e : (ps fun s => if slr s ≠ slc s then lan (T24.Ang.adjL M) (sln s) else 0) = ps fun s => if slr s ≠ slc s ∧ tabOf M (slr s) (slc s) = true then 1 else 0 := by
    refine ps_congr fun s => ?_
    have := (adj_lanes M sym irr (slr s) (slc s)).1
    unfold sln
    by_cases u : slr s ≠ slc s
    · rw [if_pos u, this]; simp only [u, true_and, ne_eq, not_false_eq_true]
    · rw [if_neg u, if_neg fun q => u q.1]
  rw [e, G72_eq, ps_sub, ps_mul]
  · refine ps_congr fun s => ?_
    by_cases u : slr s ≠ slc s <;> cases b : tabOf M (slr s) (slc s) <;> simp [u]
  · intro s
    by_cases u : slr s ≠ slc s
    · rw [if_pos u]; split_ifs <;> decide
    · rw [if_neg fun q => u q.1]; exact Nat.zero_le _

theorem pair_sound (h16 : S16) (h22 : S22) (h23 : S23) (h24 : S24) : PairSound := by
  intro R E LO HI P B rs ok fit he hf hE hc Y hY A σ hσ rge hhi hlo
  have sym (i j : Label) : tabOf R.A i j = tabOf R.A j i := by rw [← hσ, ← hσ]; exact A.mask_sym _ _
  have irr (i : Label) : tabOf R.A i i = false := by rw [← hσ]; exact A.mask_loop _
  have hZ (i : Label) : ‖(fun i => Y (σ i)) i‖ = 1 := hY.1.2 _
  obtain ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp hc
  have cd (p : ℕ) (hp : p ∈ R.hi10 ++ R.lo10) : p / 32 < 24 ∧ p % 32 < 24 := by
    have := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp c1 p hp)
    exact ⟨blt_iff.mp this.1, blt_iff.mp this.2⟩
  have mh : Marks (T24.Ang.pairsL R.hi10) fun i j => 0.10 ≤ prod (fun i => Y (σ i)) i j := marks_symm (P := fun t => 0.10 ≤ t) (fun p hp => cd p (List.mem_append_left _ hp)) hhi
  have mk : Marks (T24.Ang.pairsL R.lo10) fun i j => prod (fun i => Y (σ i)) i j ≤ 0.10 := marks_symm (P := fun t => t ≤ 0.10) (fun p hp => cd p (List.mem_append_right _ hp)) hlo
  have mr := raised_marks h16 h24 R.F R.A E LO HI rs he hf hE Y hY A σ hσ rge
  have none : T24.Ang.pairsL R.hi10 = 0 ∨ T24.Ang.pairsL R.lo10 = 0 := by
    rcases (Bool.or_eq_true _ _).mp c2 with q | q <;> have q := List.isEmpty_iff.mp q <;> rw [q]
    · exact .inl pairsL_nil
    · exact .inr pairsL_nil
  obtain ⟨S, b0, b1, e0, e1, H⟩ := leaf_parts (X := gm B) (Y := fun l => T24.Ang.sel (gm B l)) ok
  have S := small_all S
  refine ⟨gam_all fit S, ?_⟩
  -- the lanes
  let c : Fin 288 → ℕ := fun s => if slr s ≠ slc s then (com (tabOf R.A) (slr s) (slc s)).card else 0
  let y : ℕ → Fin 288 → ℕ := fun l s => if slr s ≠ slc s then lan (gm B l) (sln s) else 0
  let m : ℕ → Fin 288 → ℕ := fun X s => if slr s ≠ slc s then lan X (sln s) else 0
  have ec : T24.Ang.sel (T24.Ang.cntL R.A) = ps c := by
    rw [sel_lanes]; refine ps_congr fun s => ?_
    show _ = if slr s ≠ slc s then _ else 0
    unfold sln; rw [(adj_lanes R.A sym irr (slr s) (slc s)).2]
  have hc32 (s) : c s < 32 := by
    show (if slr s ≠ slc s then _ else 0) < 32
    split_ifs
    · exact (card_le_univ _).trans_lt (by rw [Fintype.card_fin]; decide)
    · decide
  have hy (l) (hl : l < 6) (s) : y l s ≤ 2^36 := by
    show (if slr s ≠ slc s then _ else 0) ≤ 2^36
    split_ifs
    · exact (lan_lt _ _).le
    · exact Nat.zero_le _
  have m1 {X : ℕ} {T : Label → Label → Prop} (h : Marks X T) (s) : m X s ≤ 1 := by
    show (if slr s ≠ slc s then _ else 0) ≤ 1
    split_ifs with u
    · exact (h _ _ u).1
    · exact Nat.zero_le _
  have m2 {X : ℕ} {T : Label → Label → Prop} (h : Marks X T) (s) (u : slr s ≠ slc s) (q : m X s ≠ 0) : T (slr s) (slc s) := by
    have q : (if slr s ≠ slc s then lan X (sln s) else 0) ≠ 0 := q
    rw [if_pos u] at q; exact (h _ _ u).2 q
  rw [ec] at e0 e1
  rw [bits_low hc32] at e0
  rw [bits_high hc32] at e1
  obtain ⟨o1, o2, o3⟩ := marks_eq hc32 e0 e1
  rw [slotN sym irr, trace_sum, o2, o3, o1, e1] at H
  have ey (l : ℕ) : T24.Ang.sel (gm B l) = ps (y l) := sel_lanes _
  have em (X : ℕ) : T24.Ang.sel X = ps (m X) := sel_lanes _
  rw [ey, ey, ey, ey, ey, ey, em, em, em] at H
  have lb (s) (u : slr s ≠ slc s) (l) (hl : l < 6) : lbd l ≤ y l s := by
    show lbd l ≤ if slr s ≠ slc s then _ else 0
    rw [if_pos u]; unfold lbd; have := (S l hl s u).1; omega
  have F := leaf3_spec total_sum hy hc32 (m1 mh) (m1 mr) (m1 mk) (fun s => by split_ifs <;> decide) (fun s q l hl => by
    by_cases u : slr s ≠ slc s
    · exact lb s u l hl
    · rw [if_neg fun q => u q.1] at q; exact absurd q (by decide)) H
  refine final_real fit hZ sym (c := c) (h := m (T24.Ang.pairsL R.hi10)) (r := m (T24.Ang.raised R.F LO HI rs)) (k := m (T24.Ang.pairsL R.lo10)) (y := y) (fun l s u => ?_) (fun s => rfl) lb (fun s u b => ?_) ?_ F
  · show (if slr s ≠ slc s then lan (gm B l) (sln s) else 0) = _
    rw [if_pos u]; exact lan_xg _ _ _ _
  · have q := pair_rng h22 h23 h24 hY hσ u b
    have ce : c s = (com (tabOf R.A) (slr s) (slc s)).card := if_pos u
    rw [ce]
    refine ⟨q.1, q.2, m2 mh s u, m2 mr s u, m2 mk s u, ?_⟩
    have z (X : ℕ) (e : X = 0) : m X s = 0 := by
      show (if slr s ≠ slc s then lan X (sln s) else 0) = 0
      rw [e, lan_zero, ite_self]
    exact none.imp (z _) (z _)
  · exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => lan_xg _ _ _ _
end P24.Ang
