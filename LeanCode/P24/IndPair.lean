import P24.IndSel

/-! # The slots and the pairs -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option maxRecDepth 20000
namespace P24.Ind
open Finset

/-- the slot of the pair `i < j` -/
def so (i j : ℕ) : ℕ := if mk ((24*i+j)/2) = 1 ∧ ps ((24*i+j)/2) = 24*i+j then (24*i+j)/2 else (24*j+i)/2
/-- the pair of a slot -/
def pl1 (t : ℕ) : ℕ := min (ps t / 24) (ps t % 24)
def pl2 (t : ℕ) : ℕ := max (ps t / 24) (ps t % 24)
theorem so_facts : ∀ i < 24, ∀ j < 24, i < j → so i j < 288 ∧ mk (so i j) = 1 ∧ (ps (so i j) = 24*i+j ∨ ps (so i j) = 24*j+i) ∧ pl1 (so i j) = i ∧ pl2 (so i j) = j := by decide +kernel
theorem pl_facts : ∀ t < 288, mk t = 1 → pl1 t < pl2 t ∧ pl2 t < 24 ∧ so (pl1 t) (pl2 t) = t := by decide +kernel
theorem mk_sum : ∑ t ∈ range 288, mk t = 276 := by decide +kernel
/-- a sum over the slots is a sum over the pairs -/
theorem slot_sum (h : ℕ → ℤ) : ∑ t ∈ range 288, (mk t : ℤ) * h t = ∑ i : Fin 24, ∑ j : Fin 24, if i < j then h (so i j) else 0 := by
  have a : ∑ t ∈ range 288, (mk t : ℤ) * h t = ∑ t ∈ (range 288).filter (fun t => mk t = 1), h t := by
    rw [sum_filter]
    refine sum_congr rfl fun t ht => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (slot_facts t (mem_range.mp ht)).2.2.1 with e | e
    · rw [e, if_neg (by norm_num)]; simp
    · rw [e, if_pos rfl]; simp
  rw [a, ← sum_product', univ_product_univ, ← sum_filter]
  symm
  refine sum_nbij' (fun p : Fin 24 × Fin 24 => so p.1 p.2) (fun t => (⟨pl1 t % 24, Nat.mod_lt _ (by norm_num)⟩, ⟨pl2 t % 24, Nat.mod_lt _ (by norm_num)⟩)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    have ij : (i : ℕ) < j := (mem_filter.mp hp).2
    have f := so_facts i i.2 j j.2 ij
    exact mem_filter.mpr ⟨mem_range.mpr f.1, f.2.1⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.mp ht
    have f := pl_facts t (mem_range.mp h1) h2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    show pl1 t % 24 < pl2 t % 24
    omega
  · rintro ⟨i, j⟩ hp
    have ij : (i : ℕ) < j := (mem_filter.mp hp).2
    have f := so_facts i i.2 j j.2 ij
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show pl1 (so i j) % 24 = i; rw [f.2.2.2.1]; exact Nat.mod_eq_of_lt i.2
    · show pl2 (so i j) % 24 = j; rw [f.2.2.2.2]; exact Nat.mod_eq_of_lt j.2
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.mp ht
    have f := pl_facts t (mem_range.mp h1) h2
    show so (pl1 t % 24) (pl2 t % 24) = t
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt f.2.1]; exact f.2.2
  · intro p _; rfl
end P24.Ind
