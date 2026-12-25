import P24.PairHalf

/-! A24: a pair with three common neighbours has product at most .4866. -/

namespace P24.Pair
open Finset CaseGeometry Hull24 Plan
open scoped RealInnerProductSpace
noncomputable section
variable {Y : Config} {A : Faceted Y}

theorem sector_le (K : Known A) {v a b : Label} (h : nx A v a b) : tu K.hy v a b ≤ 2 * Real.pi / 3 := by
  rw [K.nx_angle h]
  have c := corner_cos A K.hy K.cap K.sep (K.nx_tri h)
  have e : Real.arccos (-(1 / 2)) = 2 * Real.pi / 3 := by
    rw [Real.arccos_neg, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; ring
  rw [← e]
  exact Real.arccos_le_arccos c

theorem no_return (K : Known A) {v a b : Label} (h : nx A v a b) (h' : nx A v b a) : False := by
  have r := tu_rev K.hy A K.cap (K.nx_e h).1 (K.nx_e h').1 h.1.2.1
  linarith [K.nx_lt h, K.nx_lt h']

theorem opposite (K : Known A) {v i a j b : Label} (ij : i ≠ j) (no : A.tab i j = false) (nab : A.tab a b = false)
    (h : hood A.tab v = {i, a, j, b}) (n : nx A v i a) : prod Y i j ≤ 0.4866 := by
  have mem (x : Label) : A.tab v x = true ↔ x = i ∨ x = a ∨ x = j ∨ x = b := by
    have : x ∈ hood A.tab v ↔ A.tab v x = true := by simp [hood]
    rw [← this, h]; simp
  have vi := (mem i).mpr (by simp)
  have vj := (mem j).mpr (by simp)
  have nji : A.tab j i ≠ true := fun e => by rw [K.sym e] at no; cases no
  have nba : A.tab b a ≠ true := fun e => by rw [K.sym e] at nab; cases nab
  have n2 : nx A v a j := by
    obtain ⟨c, hc, -⟩ := K.nx_ex (K.nx_e n).2.2
    have e := K.nx_e hc
    rcases (mem c).mp e.2.2 with rfl | rfl | rfl | rfl
    · exact (no_return K n hc).elim
    · exact (K.ne e.2.1 rfl).elim
    · exact hc
    · rw [e.2.1] at nab; cases nab
  have n3 : nx A v j b := by
    obtain ⟨c, hc, -⟩ := K.nx_ex vj
    have e := K.nx_e hc
    rcases (mem c).mp e.2.2 with rfl | rfl | rfl | rfl
    · exact (nji e.2.1).elim
    · exact (no_return K n2 hc).elim
    · exact (K.ne e.2.1 rfl).elim
    · exact hc
  have n4 : nx A v b i := by
    obtain ⟨c, hc, -⟩ := K.nx_ex (K.nx_e n3).2.2
    have e := K.nx_e hc
    rcases (mem c).mp e.2.2 with rfl | rfl | rfl | rfl
    · exact hc
    · exact (nba e.2.1).elim
    · exact (no_return K n3 hc).elim
    · exact (K.ne e.2.1 rfl).elim
  have s1 := K.split_first n vj ij (K.ne (K.nx_e n2).2.1)
  have s2 := K.split_first n3 vi ij.symm (K.ne (K.nx_e n4).2.1)
  have r := tu_rev K.hy A K.cap vi vj ij
  have l1 := sector_le K n
  have l2 := sector_le K n2
  have l3 := sector_le K n3
  have l4 := sector_le K n4
  have p := Real.pi_pos
  have c : Real.cos (tu K.hy v i j) ≤ -(1 / 2) := by
    have e : Real.cos (tu K.hy v i j) = -Real.cos (tu K.hy v i j - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
    rw [e, ← Real.cos_abs, ← Real.cos_pi_div_three]
    refine neg_le_neg (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_)
    rw [abs_le]; constructor <;> linarith
  have t := tu_cos K.hy v i j
  have u0 := K.low _ _ vi
  have u1 := K.sep _ _ (K.ne vi)
  have v0 := K.low _ _ vj
  have v1 := K.sep _ _ (K.ne vj)
  have f : 0.342279 ≤ fac Y v i j := by
    unfold fac
    apply Real.le_sqrt_of_sq_le
    have a : 0.342279 ≤ 1 - prod Y v i ^ 2 := by nlinarith
    have b : 0.342279 ≤ 1 - prod Y v j ^ 2 := by nlinarith
    nlinarith
  have q : prod Y v i * prod Y v j ≤ 0.657721 := by nlinarith
  rw [t]
  nlinarith

theorem three_high (K : Known A) (m : Adm A.tab) {i j : Label} (ij : i ≠ j) (no : A.tab i j = false)
    (h : (com A.tab i j).card = 3) : prod Y i j ≤ 0.4866 := by
  obtain ⟨v, a, b, -, nab, hv⟩ := centre K m ij no h
  have mem (x : Label) : A.tab v x = true ↔ x = i ∨ x = a ∨ x = j ∨ x = b := by
    have : x ∈ hood A.tab v ↔ A.tab v x = true := by simp [hood]
    rw [← this, hv]; simp
  obtain ⟨c, hc, -⟩ := K.nx_ex ((mem i).mpr (by simp))
  have e := K.nx_e hc
  rcases (mem c).mp e.2.2 with rfl | rfl | rfl | rfl
  · exact (K.ne e.2.1 rfl).elim
  · exact opposite K ij no nab hv hc
  · rw [e.2.1] at no; cases no
  · refine opposite K ij no (a := c) (b := a) ?_ ?_ hc
    · by_contra x
      have x : A.tab c a = true := by simpa using x
      rw [K.sym x] at nab; cases nab
    · rw [hv]; ext x; simp; tauto

end
end P24.Pair
