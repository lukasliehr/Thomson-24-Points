import P24.IndStat
import P24.WalkIso
/-!
# The real-number side of an individual certificate (A35)
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.Ind
open Finset T24.Rows Hull24 CaseGeometry
open scoped RealInnerProductSpace

/-! ### Sums over pairs -/
theorem pairs_perm {f : Label → Label → ℝ} (h : ∀ i j, f i j = f j i) (τ : Equiv.Perm Label) : pairs (fun i j => f (τ i) (τ j)) = pairs f := by
  have a := sum_eq_diag_pairs f h
  have b := sum_eq_diag_pairs (fun i j => f (τ i) (τ j)) fun i j => h _ _
  have c : ∑ i, ∑ j, f (τ i) (τ j) = ∑ i, ∑ j, f i j := by
    rw [← Equiv.sum_comp τ (fun i => ∑ j, f i j)]
    exact sum_congr rfl fun i _ => Equiv.sum_comp τ (fun j => f (τ i) j)
  have d : ∑ i, f (τ i) (τ i) = ∑ i, f i i := Equiv.sum_comp τ (fun i => f i i)
  linarith
theorem pairs_mean (a : Label → ℝ) : pairs (fun i j => (a i + a j) / 2) = 23/2 * ∑ i, a i := by
  have h := sum_eq_diag_pairs (fun i j => (a i + a j) / 2) fun i j => by ring
  have e : ∑ i : Label, ∑ j : Label, (a i + a j) / 2 = 24 * ∑ i, a i := by
    simp only [add_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [← sum_div]; push_cast; ring
  have d : ∑ i : Label, (a i + a i) / 2 = ∑ i, a i := sum_congr rfl fun i _ => by ring
  rw [e, d] at h; linarith
theorem GS_cons (v : Label → ℤ) (vs : List (Label → ℤ)) (i j : Label) : GS (v :: vs) i j = v i * v j + GS vs i j := by simp [GS]
theorem GS_nil (i j : Label) : GS [] i j = 0 := rfl
theorem GS_tr (vs : List (Label → ℤ)) : 0 ≤ ∑ i, (GS vs i i : ℝ) := by
  induction vs with
  | nil => simp [GS_nil]
  | cons v vs ih =>
    simp only [GS_cons]; push_cast; rw [sum_add_distrib]
    exact add_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) ih
theorem GS_ab_sum (vs : List (Label → ℤ)) : pairs (fun i j => |(GS vs i j : ℝ)|) ≤ 23/2 * ∑ i, (GS vs i i : ℝ) := by
  induction vs with
  | nil => simp [GS_nil, pairs]
  | cons v vs ih =>
    have p : pairs (fun i j => |(GS (v :: vs) i j : ℝ)|) ≤ pairs fun i j => ((v i : ℝ)^2 + (v j : ℝ)^2) / 2 + |(GS vs i j : ℝ)| := by
      refine pairs_mono fun i j _ => ?_
      rw [GS_cons]; push_cast
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((v i : ℝ) + v j), sq_nonneg ((v i : ℝ) - v j)]
    rw [pairs_add, pairs_mean] at p
    refine p.trans ((add_le_add le_rfl ih).trans (le_of_eq ?_))
    rw [← mul_add, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun i _ => by rw [GS_cons]; push_cast; ring
theorem GS_psd (vs : List (Label → ℤ)) {X : Label → V} (hX : ∀ i, ‖X i‖ = 1) (n : ℕ) : 0 ≤ ∑ i, ∑ j, (GS vs i j : ℝ) * Zonal.P n ⟪X i, X j⟫ := by
  induction vs with
  | nil => simp [GS_nil]
  | cons v vs ih =>
    have := zonal_weights (fun i => (v i : ℝ)) hX n
    have e : ∑ i, ∑ j, (GS (v :: vs) i j : ℝ) * Zonal.P n ⟪X i, X j⟫ = ∑ i, ∑ j, (v i : ℝ) * v j * Zonal.P n ⟪X i, X j⟫ + ∑ i, ∑ j, (GS vs i j : ℝ) * Zonal.P n ⟪X i, X j⟫ := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [GS_cons]; push_cast; ring
    rw [e]; exact add_nonneg this ih
theorem GS_comm (vs : List (Label → ℤ)) (i j : Label) : GS vs i j = GS vs j i := by
  unfold GS; exact congrArg _ (List.map_congr_left fun v _ => mul_comm _ _)
theorem GS_pairs (vs : List (Label → ℤ)) {X : Label → V} (hX : ∀ i, ‖X i‖ = 1) (n : ℕ) : -(1/2) * ∑ i, (GS vs i i : ℝ) ≤ pairs fun i j => (GS vs i j : ℝ) * Zonal.P n ⟪X i, X j⟫ := by
  have h := sum_eq_diag_pairs (fun i j => (GS vs i j : ℝ) * Zonal.P n ⟪X i, X j⟫) fun i j => by rw [GS_comm, real_inner_comm]
  have d : ∑ i, (GS vs i i : ℝ) * Zonal.P n ⟪X i, X i⟫ = ∑ i, (GS vs i i : ℝ) := sum_congr rfl fun i _ => by
    rw [real_inner_self_eq_norm_sq, hX]; norm_num [Zonal.P_one]
  have p := GS_psd vs hX n
  rw [h, d] at p; linarith

/-! ### The pieces -/
def br (g : ℕ) : ℤ := T24.Rows.nth 0 [-10000, -6620, -5010, 2510, 4112, 4866, 5400, 8110] g
theorem chain_get {b : ℤ} : ∀ (l : List Piece) (a : ℤ), chain a b l = true → ∀ {t : ℝ}, (a:ℝ) ≤ t → t ≤ b → a < b → ∃ p ∈ l, (p.a:ℝ) ≤ t ∧ t ≤ p.b
  | [], a, h, t, h1, h2, ab => by
    simp only [chain, decide_eq_true_eq] at h; omega
  | p :: l, a, h, t, h1, h2, ab => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨e, h⟩ := h
    rcases le_total t p.b with k | k
    · exact ⟨p, List.mem_cons_self .., by rw [e]; exact h1, k⟩
    · by_cases q : p.b < b
      · obtain ⟨p', m, r⟩ := chain_get l p.b h k h2 q
        exact ⟨p', List.mem_cons_of_mem _ m, r⟩
      · have : (b:ℝ) ≤ p.b := by exact_mod_cast not_lt.mp q
        exact ⟨p, List.mem_cons_self .., by rw [e]; exact h1, h2.trans this⟩
theorem piece_get {ps : List Piece} (T : Tab ps) {g : ℕ} (hg : g < 7) {t : ℝ} (h1 : (br g : ℝ) ≤ t) (h2 : t ≤ br (g+1)) : ∃ p ∈ ps, p.g = g ∧ (p.a:ℝ) ≤ t ∧ t ≤ p.b := by
  have c := List.all_eq_true.mp T.cover g (List.mem_range.mpr hg)
  have ab : br g < br (g+1) := by interval_cases g <;> decide
  obtain ⟨p, hp, r⟩ := chain_get _ _ c h1 h2 ab
  obtain ⟨m, e⟩ := List.mem_filter.mp hp
  exact ⟨p, m, by simpa using e, r⟩
/-- the group of a pair -/
theorem group_get {m e : ℕ} {t : ℝ} (lo : -1 ≤ t) (hi : t ≤ 0.811) (he : e = 1 → m = 2 ∧ 0.4112 ≤ t) (h01 : e ≤ 1) (hm : e = 0 → m ≤ 3) (h0 : e = 0 → m = 0 → t ≤ 0.251)
    (h1 : e = 0 → m = 1 → -0.662 ≤ t ∧ t ≤ 0.486) (h2 : e = 0 → m = 2 → -0.501 ≤ t ∧ t ≤ 0.54) (h3 : e = 0 → m = 3 → -0.501 ≤ t ∧ t ≤ 0.4866) :
    ∃ g < 7, inh (1 - (m % 2 ||| m / 2 % 2)) (m % 2) (m / 2 % 2) e g = 0 ∧ (br g : ℝ) ≤ 10^4 * t ∧ 10^4 * t ≤ br (g+1) := by
  have b0 : (br 0 : ℝ) = -10000 := by norm_num [br, T24.Rows.nth]
  have b1 : (br 1 : ℝ) = -6620 := by norm_num [br, T24.Rows.nth]
  have b2 : (br 2 : ℝ) = -5010 := by norm_num [br, T24.Rows.nth]
  have b3 : (br 3 : ℝ) = 2510 := by norm_num [br, T24.Rows.nth]
  have b4 : (br 4 : ℝ) = 4112 := by norm_num [br, T24.Rows.nth]
  have b5 : (br 5 : ℝ) = 4866 := by norm_num [br, T24.Rows.nth]
  have b6 : (br 6 : ℝ) = 5400 := by norm_num [br, T24.Rows.nth]
  have b7 : (br 7 : ℝ) = 8110 := by norm_num [br, T24.Rows.nth]
  -- the interval of `t`
  have loc : ∀ a c : ℕ, a < c → c ≤ 7 → (br a : ℝ) ≤ 10^4 * t → 10^4 * t ≤ br c → ∃ g, a ≤ g ∧ g < c ∧ (br g : ℝ) ≤ 10^4 * t ∧ 10^4 * t ≤ br (g+1) := by
    intro a c ac hc p q
    induction c with
    | zero => omega
    | succ c ih =>
      by_cases k : (br c : ℝ) ≤ 10^4 * t
      · exact ⟨c, by omega, by omega, k, q⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ac with r | r
        · obtain ⟨g, x, y, z⟩ := ih r (by omega) (not_le.mp k).le
          exact ⟨g, x, by omega, z⟩
        · rw [← r] at k; exact absurd p k
  interval_cases e
  · have hm := hm rfl
    interval_cases m
    · obtain ⟨g, x, y, z⟩ := loc 0 3 (by norm_num) (by norm_num) (by rw [b0]; linarith) (by rw [b3]; linarith [h0 rfl rfl])
      exact ⟨g, by omega, by interval_cases g <;> decide, z⟩
    · obtain ⟨g, x, y, z⟩ := loc 1 5 (by norm_num) (by norm_num) (by rw [b1]; linarith [(h1 rfl rfl).1]) (by rw [b5]; linarith [(h1 rfl rfl).2])
      exact ⟨g, by omega, by interval_cases g <;> decide, z⟩
    · obtain ⟨g, x, y, z⟩ := loc 2 6 (by norm_num) (by norm_num) (by rw [b2]; linarith [(h2 rfl rfl).1]) (by rw [b6]; linarith [(h2 rfl rfl).2])
      exact ⟨g, by omega, by interval_cases g <;> decide, z⟩
    · obtain ⟨g, x, y, z⟩ := loc 2 5 (by norm_num) (by norm_num) (by rw [b2]; linarith [(h3 rfl rfl).1]) (by rw [b5]; linarith [(h3 rfl rfl).2])
      exact ⟨g, by omega, by interval_cases g <;> decide, z⟩
  · obtain ⟨rfl, k⟩ := he rfl
    obtain ⟨g, x, y, z⟩ := loc 4 7 (by norm_num) (by norm_num) (by rw [b4]; linarith) (by rw [b7]; linarith)
    exact ⟨g, by omega, by interval_cases g <;> decide, z⟩

theorem card_rel {G H : AdjTable} {τ : Equiv.Perm Label} (h : ∀ i j, H i j = G (τ i) (τ j)) (i j : Label) : (com H i j).card = (com G (τ i) (τ j)).card :=
  card_equiv τ fun v => by simp only [com, mem_inter, hood_mem, h]
theorem U_num : 2^46 * U ≤ 15716653116794966 := by unfold U; norm_num
/-- **A35 for one certificate** -/
theorem realCert (h09 : S09) (h11 : S11) (h22 : S22) (h23 : S23) (h24 : S24) (h25 : S25) : RealCert := by
  intro ps T W M w hw hs Y low A ⟨σ, hσ⟩
  have hY := low.1.2
  have adm := h22 Y low A
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm Label, ∀ i j, M i j = A.tab (τ i) (τ j) := ⟨σ.symm, fun i j => by rw [hσ]; simp⟩
  have ce := h25 Y low A
  -- one pair
  have one : ∀ i j, i < j → ((w i j : ℤ) : ℝ) ≤ 2^46 * (‖Y (τ i) - Y (τ j)‖⁻¹ + 1.1 * (if A.tab (τ i) (τ j) = true then polyF (prod Y (τ i) (τ j)) else 0)) -
      2^25 * (∑ l ∈ range 6, (GS (W l) i j : ℝ) * Zonal.P (l+1) ⟪Y (τ i), Y (τ j)⟫) + 1/2 * ∑ l ∈ range 6, |(GS (W l) i j : ℝ)| := by
    intro i j ij
    have ne : τ i ≠ τ j := fun e => ij.ne (τ.injective e)
    have cr : (com M i j).card = (com A.tab (τ i) (τ j)).card := card_rel hτ i j
    have up := h09 Y low _ _ ne
    have lo : -1 ≤ prod Y (τ i) (τ j) := by
      have := abs_real_inner_le_norm (Y (τ i)) (Y (τ j))
      rw [hY, hY, one_mul] at this; exact (abs_le.mp this).1
    have non : xE M i j = 0 → A.tab (τ i) (τ j) = false := by
      intro h; rw [xE, hτ] at h
      cases k : A.tab (τ i) (τ j) with
      | false => rfl
      | true => rw [k] at h; simp at h
    have edg : xE M i j = 1 → A.tab (τ i) (τ j) = true := by
      intro h; rw [xE, hτ] at h
      cases k : A.tab (τ i) (τ j) with
      | true => rfl
      | false => rw [k] at h; simp at h
    have v := fun h => (h24 Y low A).1 _ _ ne (non h)
    obtain ⟨g, g7, hi, b1, b2⟩ := group_get (m := (com M i j).card) (e := xE M i j) (t := prod Y (τ i) (τ j)) lo up.le
      (fun h => ⟨by rw [cr]; exact adm.mesh.adj _ _ (edg h), ((h11 Y low A).1 _ _ (edg h)).le⟩) (by unfold xE; split_ifs <;> norm_num)
      (fun h => by rw [cr]; exact h23 _ adm _ _ ne (non h))
      (fun h m => (v h).1 (cr ▸ m)) (fun h m => ⟨((v h).2.1 (cr ▸ m)).1, ((v h).2.1 (cr ▸ m)).2.le⟩)
      (fun h m => ⟨((v h).2.2.1 (cr ▸ m)).1, ((v h).2.2.1 (cr ▸ m)).2.le⟩) (fun h m => (v h).2.2.2 (cr ▸ m))
    obtain ⟨p, hp, pg, p1, p2⟩ := piece_get T g7 b1 b2
    have be := List.all_eq_true.mp T.below p hp
    have ch := inner_eq_chord hY (τ i) (τ j)
    have r0 : 0 < ‖Y (τ i) - Y (τ j)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ne (low.1.1 e))
    have q := pair_row be p1 p2 r0 (by rw [prod, ch]; ring) (E := (xE M i j : ℝ)) (Nat.cast_nonneg _) (fun l => (GS (W l) i j : ℝ)) (w := ((w i j : ℤ) : ℝ)) (by
      intro h h7
      have := hw i j ij p hp (by rw [pg]; exact hi) h h7
      exact_mod_cast this)
    refine q.trans (le_of_eq ?_)
    have x : (xE M i j : ℝ) * (1.1 * polyF (prod Y (τ i) (τ j))) = 1.1 * (if A.tab (τ i) (τ j) = true then polyF (prod Y (τ i) (τ j)) else 0) := by
      rw [xE, hτ]; split_ifs <;> simp
    rw [x]; rfl
  -- the sum
  have S := pairs_mono one
  rw [pairs_add, show pairs (fun i j => 2^46 * (‖Y (τ i) - Y (τ j)‖⁻¹ + 1.1 * (if A.tab (τ i) (τ j) = true then polyF (prod Y (τ i) (τ j)) else 0)) -
      2^25 * (∑ l ∈ range 6, (GS (W l) i j : ℝ) * Zonal.P (l+1) ⟪Y (τ i), Y (τ j)⟫)) = pairs (fun i j => 2^46 * (‖Y (τ i) - Y (τ j)‖⁻¹ + 1.1 * (if A.tab (τ i) (τ j) = true then polyF (prod Y (τ i) (τ j)) else 0)) +
      (-2^25) * (∑ l ∈ range 6, (GS (W l) i j : ℝ) * Zonal.P (l+1) ⟪Y (τ i), Y (τ j)⟫)) from congrArg pairs (funext fun i => funext fun j => by ring),
    pairs_add, pairs_mul, pairs_mul, pairs_mul, pairs_add, pairs_mul, pairs_sum, pairs_sum] at S
  have en : pairs (fun i j => ‖Y (τ i) - Y (τ j)‖⁻¹) = energy Y := by
    rw [energy_eq_pairs]; exact pairs_perm (f := fun i j => ‖Y i - Y j‖⁻¹) (fun i j => by rw [norm_sub_rev]) τ
  have ef : pairs (fun i j => if A.tab (τ i) (τ j) = true then polyF (prod Y (τ i) (τ j)) else 0) < 0 := by
    rw [pairs_perm (f := fun i j => if A.tab i j = true then polyF (prod Y i j) else 0) (fun i j => by rw [adm.mesh.sym i j, show prod Y i j = prod Y j i from real_inner_comm _ _]) τ]
    refine lt_of_eq_of_lt ?_ ce
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases a : i < j <;> simp [a]
  rw [en] at S
  have t1 := sum_le_sum fun l (_ : l ∈ range 6) => GS_pairs (W l) (X := fun i => Y (τ i)) (fun i => hY _) (l+1)
  have t2 := sum_le_sum fun l (_ : l ∈ range 6) => GS_ab_sum (W l)
  have t3 := sum_nonneg fun l (_ : l ∈ range 6) => GS_tr (W l)
  rw [← mul_sum] at t1 t2
  have hs' : ((15716653116794966 + 16777222 * ∑ l ∈ range 6, ∑ i : Label, GS (W l) i i : ℤ) : ℝ) ≤ ((∑ i : Label, ∑ j : Label, (if i < j then w i j else 0) : ℤ) : ℝ) := by exact_mod_cast hs
  have pw : ((∑ i : Label, ∑ j : Label, (if i < j then w i j else 0) : ℤ) : ℝ) = pairs fun i j => ((w i j : ℤ) : ℝ) := by
    unfold pairs; push_cast; rfl
  rw [pw] at hs'
  push_cast at hs'
  have lowE := low.2.2
  have u := U_num
  generalize ∑ l ∈ range 6, ∑ i : Label, (GS (W l) i i : ℝ) = tr at *
  generalize ∑ l ∈ range 6, pairs (fun i j => (GS (W l) i j : ℝ) * Zonal.P (l+1) ⟪Y (τ i), Y (τ j)⟫) = a at *
  generalize ∑ l ∈ range 6, pairs (fun i j => |(GS (W l) i j : ℝ)|) = b at *
  linarith
end P24.Ind
