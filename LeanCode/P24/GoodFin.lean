import P24.GoodMain

/-! The final statement: a labelled minimizer satisfies `Good`. -/

namespace P24.Good
open Finset CaseGeometry Hull24 P24.Term
open scoped RealInnerProductSpace
noncomputable section
variable {Y : Config} {A : Faceted Y} {σ : Equiv.Perm Label}

theorem one_tab : ∀ g, mu (mu g 1) 4 = mu g 5 ∧ mu (mu g 1) 5 = mu g 4 ∧ mu g 4 ≠ mu g 5 := by decide +kernel
theorem s45 : S 4 = true ∧ S 5 = true := by decide +kernel

theorem ne_rel (σ : Equiv.Perm Label) (g : Label) {a : Label} (ha : a ≠ 0) : σ g ≠ σ (mu g a) :=
  fun e => mu_ne g a ha (σ.injective e)

theorem lowers (low : Low Y) (h09 : S09) (L : Labelled A σ) (g : Label) {a : Label} (ha : a ≠ 0) :
    (loT a : ℝ) / 10000 ≤ prod Y (σ g) (σ (mu g a)) := by
  have u := low.1.2
  rcases low_tab a ha with h | ⟨s, h⟩ | ⟨s1, s2, h⟩ | ⟨s1, s2, s3, s4, ne, h⟩
  · rw [h]
    have := inner_low (u (σ g)) (u (σ (mu g a)))
    unfold prod; norm_num; linarith
  · rw [h]; exact strong L s
  · have k := low_one (u (σ g)) (u (σ (mu g a))) (u (σ (mu g (k1 a))))
      (add_nonneg (div_nonneg (es_nonneg _) (by norm_num)) (div_nonneg (es_nonneg _) (by norm_num)))
      (strong L s1) (strong_via L s2)
    have h := (Int.cast_le (R := ℝ)).mpr h
    push_cast at h
    rw [← add_div, div_pow] at k
    unfold prod; linarith
  · have n : σ (mu g (k1 a)) ≠ σ (mu g (k2 a)) := fun e => ne (mu_left_inj g _ _ (σ.injective e))
    have k := low_two (u (σ g)) (u (σ (mu g a))) (u (σ (mu g (k1 a)))) (u (σ (mu g (k2 a))))
      (add_nonneg (add_nonneg (add_nonneg (div_nonneg (es_nonneg _) (by norm_num)) (div_nonneg (es_nonneg _) (by norm_num)))
        (div_nonneg (es_nonneg _) (by norm_num))) (div_nonneg (es_nonneg _) (by norm_num)))
      (strong L s1) (strong_via L s2) (strong L s3) (strong_via L s4) (h09 Y low _ _ n).le
    have h := (Int.cast_le (R := ℝ)).mpr h
    push_cast at h
    rw [← add_div, ← add_div, ← add_div, div_pow] at k
    unfold prod; linarith

theorem strong57 (L : Labelled A σ) {g c : Label} (h : S c = true) : 0.57 ≤ prod Y (σ g) (σ (mu g c)) := by
  have := strong L (g := g) h
  have := es_low c
  norm_num at *; linarith

theorem nonadjacent (L : Assigned A.tab σ) (g : Label) {a : Label} (a1 : a ≠ 1) (s : S a = false) :
    A.tab (σ g) (σ (mu g a)) = false := by
  rw [edge L]; unfold E; rw [s, beq_eq_false_iff_ne.mpr a1]; rfl

theorem uppers (low : Low Y) (h09 : S09) (h10 : S10) (h11 : S11) (h14 : S14) (h24 : S24) (L : Labelled A σ) (g : Label)
    {a : Label} (ha : a ≠ 0) : prod Y (σ g) (σ (mu g a)) ≤ (hiT a : ℝ) / 10000 := by
  have ne := ne_rel σ g ha
  by_cases c : a = 1 ∨ S a = true
  · have := h09 Y low _ _ ne
    rw [high_one a c]; norm_num at this ⊢; exact this.le
  obtain ⟨a1, s⟩ := not_or.mp c
  have s := Bool.eq_false_iff.mpr s
  have t := (h24 Y low A).1 _ _ ne (nonadjacent L.assigned g a1 s)
  rw [com_card L.assigned] at t
  rcases high_tab a (on A σ g) (on A σ (mu g a)) ha a1 s with ⟨h, n⟩ | ⟨h, n⟩ | ⟨h, n | ⟨-, k, k12, p1, q1, p2, q2, wp, wq⟩⟩
  · have := t.1 n
    rw [h]; norm_num at this ⊢; exact this
  · rw [h]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp n with n | n
    · have := t.1 n; norm_num at this ⊢; linarith
    · have := (t.2.1 n).2; norm_num at this ⊢; exact this.le
  · have := (t.2.1 n).2
    rw [h]; norm_num at this ⊢; linarith
  · rw [h]
    by_contra! v
    have v : 0.516 < prod Y (σ g) (σ (mu g a)) := by norm_num at v ⊢; exact v
    have e12 : mu (mu g (k1 a)) (mu (iv (k1 a)) (k2 a)) = mu g (k2 a) := via g _ _
    have pq : A.tab (σ (mu g (k1 a))) (σ (mu g (k2 a))) = true := by
      rw [← e12, edge L.assigned]; unfold E; rw [k12, Bool.true_or]
    have pqs : 0.57 ≤ prod Y (σ (mu g (k1 a))) (σ (mu g (k2 a))) := by rw [← e12]; exact strong57 L k12
    have pi := (tab_sym A _ _).trans ((edge L.assigned g (k1 a)).trans p1)
    have qi := (tab_sym A _ _).trans ((edge L.assigned g (k2 a)).trans q1)
    have pj := (tab_sym A _ _).trans ((edge_via L.assigned g a (k1 a)).trans p2)
    have qj := (tab_sym A _ _).trans ((edge_via L.assigned g a (k2 a)).trans q2)
    have w {c : Label} (h : (S c || S (mu (iv a) c)) = true) :
        0.57 ≤ prod Y (σ g) (σ (mu g c)) ∨ 0.57 ≤ prod Y (σ (mu g a)) (σ (mu g c)) := by
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · exact .inl (strong57 L h)
      · right
        have := strong57 L (g := mu g a) h
        rwa [via] at this
    have x := crossing A low h09 h10 h11 pq pi pj qi qj ne (by linarith) (w wp) (w wq)
    exact (h14 Y low _ _ _ _ ne (tab_ne pq) (tab_ne pi).symm (tab_ne qi).symm (tab_ne pj).symm (tab_ne qj).symm x).1
      ⟨v.le, by linarith, by linarith⟩

theorem diagonals (low : Low Y) (h09 : S09) (h10 : S10) (h11 : S11) (h14 : S14) (L : Labelled A σ) (g : Label) :
    Scen (prod Y (σ g) (σ (mu g 1))) (prod Y (σ (mu g 4)) (σ (mu g 5))) ∨
      Scen (prod Y (σ (mu g 4)) (σ (mu g 5))) (prod Y (σ g) (σ (mu g 1))) := by
  obtain ⟨o1, o2, n45⟩ := one_tab g
  have t {g c : Label} (h : S c = true) : A.tab (σ g) (σ (mu g c)) = true := by
    rw [edge L.assigned]; unfold E; rw [h, Bool.true_or]
  have a1 := t (g := g) s45.1
  have a2 := t (g := g) s45.2
  have b1 := t (g := mu g 1) s45.2
  have b2 := t (g := mu g 1) s45.1
  have w1 := strong57 L (g := g) s45.1
  have w2 := strong57 L (g := g) s45.2
  have w3 := strong57 L (g := mu g 1) s45.2
  have w4 := strong57 L (g := mu g 1) s45.1
  rw [o2] at b1 w3
  rw [o1] at b2 w4
  have n45 : σ (mu g 4) ≠ σ (mu g 5) := fun e => n45 (σ.injective e)
  cases o : on A σ g
  · have o' := on_four L.assigned g
    rw [o] at o'
    unfold on at o'
    rw [four_one] at o'
    refine (scen A low h09 h10 h11 h14 (i := σ (mu g 4)) (k := σ (mu g 5)) (p := σ g) (q := σ (mu g 1)) o'
      ((tab_sym A _ _).trans a1) ((tab_sym A _ _).trans b1) ((tab_sym A _ _).trans a2) ((tab_sym A _ _).trans b2)
      (ne_rel σ g (by decide)) w1 w2).symm
  · exact scen A low h09 h10 h11 h14 o a1 a2 b1 b2 n45 (by rw [prod_comm]; exact w1) (by rw [prod_comm]; exact w3)

theorem s_far : S 13 = false ∧ S 9 = false ∧ S 14 = false ∧ S 12 = true ∧ S (mu (iv 13) 12) = false ∧ mu (iv 13) 12 = 1 := by
  decide +kernel

/-- **A43**: the labelled minimizer satisfies the bounds which the final certificate uses. -/
theorem good (h09 : S09) (h10 : S10) (h11 : S11) (h14 : S14) (h24 : S24) :
    ∀ Y, Low Y → ∀ (A : Faceted Y) σ, Labelled A σ → P24.Term.Good (fun i => Y (σ i)) := fun Y low A σ L => by
  have four := on_four L.assigned
  obtain ⟨s13, s9, s14, s12, -, i12⟩ := s_far
  have com {g a : Label} (a0 : a ≠ 0) (a1 : a ≠ 1) (s : S a = false) :=
    com_card L.assigned g a ▸ (h24 Y low A).1 _ _ (ne_rel σ g a0) (nonadjacent L.assigned g a1 s)
  refine ⟨⟨fun i j e => σ.injective (low.1.1 e), fun i => low.1.2 _⟩, ?_, fun g a ha => lowers low h09 L g ha,
    fun g a ha => uppers low h09 h10 h11 h14 h24 L g ha, diagonals low h09 h10 h11 h14 L,
    ⟨univ.filter fun g => on A σ (mu g 13) = false, half_at four 13, fun g hg => ?_, fun g hg => ?_⟩,
    ⟨univ.filter fun g => on A σ (mu g 9) = false, half_at four 9, fun g hg => ?_⟩,
    ⟨univ.filter fun g => on A σ g = false, half four, fun g hg => ?_⟩⟩
  · exact fun i => (Equiv.sum_comp σ fun j => forceTerm (Y (σ i)) (Y j)).trans (low.2.1 (σ i))
  · refine (com (g := g) (by decide) (by decide) s13).1 ?_
    rw [cn13, (mem_filter.mp hg).2]; rfl
  · have o : on A σ (mu g 13) = true := by
      by_contra n
      exact hg (mem_filter.mpr ⟨mem_univ _, Bool.eq_false_iff.mpr n⟩)
    have e := via g 13 12
    rw [i12] at e
    unfold on at o
    rw [e] at o
    have k := low_one (low.1.2 (σ g)) (low.1.2 (σ (mu g 13))) (low.1.2 (σ (mu g 12))) (by norm_num) (strong57 L s12)
      ((h11 Y low A).1 _ _ o).le
    norm_num at k ⊢; linarith
  · refine ((com (g := g) (by decide) (by decide) s9).2.1 ?_).2.le
    rw [cn9, (mem_filter.mp hg).2]; rfl
  · refine ((com (g := g) (by decide) (by decide) s14).2.1 ?_).2.le
    rw [cn14, (mem_filter.mp hg).2]; rfl

end
end P24.Good
