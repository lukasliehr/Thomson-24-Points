import P24.SepNearData
import P24.SepFar
import P24.CrossMain
import P24.Interface

/-! S09: the products of a stationary configuration below `U` are less than `.811`. -/
noncomputable section
namespace P24.Sep
open Finset
open scoped RealInnerProductSpace
open Plan (Poly ev hp cf)

namespace Near
theorem far01 {t : ℝ} (t1 : t < 1) (l : -1 ≤ t) : (Ck 1 : ℝ) / 2^60 ≤ cf t - ev (hp rows 0 1) t / 2^60 := by
  rcases le_total t 0.2 with a | a
  · exact low_ok low10 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.65 with b | b
  · exact low_ok low11 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.86 with c | c
  · exact low_ok low12 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.95 with d | d
  · exact low_ok low13 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.985 with e | e
  · exact low_ok low14 t1 (by push_cast; linarith) (by push_cast; linarith)
  · exact low_ok low15 t1 (by push_cast; linarith) (by push_cast; linarith)

theorem far11 {t : ℝ} (t1 : t < 1) (l : -1 ≤ t) : (Ck 2 : ℝ) / 2^60 ≤ cf t - ev (hp rows 1 1) t / 2^60 := by
  rcases le_total t 0.2 with a | a
  · exact low_ok low20 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.65 with b | b
  · exact low_ok low21 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.86 with c | c
  · exact low_ok low22 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.95 with d | d
  · exact low_ok low23 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.985 with e | e
  · exact low_ok low24 t1 (by push_cast; linarith) (by push_cast; linarith)
  · exact low_ok low25 t1 (by push_cast; linarith) (by push_cast; linarith)

theorem near00 {t : ℝ} (t1 : t < 1) (l : 0.87 ≤ t) : (Ck 0 : ℝ) / 2^60 ≤ cf t - ev (hp rows 0 0) t / 2^60 := by
  rcases le_total t 0.95 with d | d
  · exact low_ok low00 t1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t 0.985 with e | e
  · exact low_ok low01 t1 (by push_cast; linarith) (by push_cast; linarith)
  · exact low_ok low02 t1 (by push_cast; linarith) (by push_cast; linarith)

/-- One product is at least `.87`. -/
theorem bound {Z : Config} (ha : admissible Z) (h1 : 0.87 ≤ tt Z 0 1) : U ≤ energy Z := by
  have low : ∀ i j, -1 ≤ tt Z i j := fun i j => by
    have := abs_real_inner_le_norm (Z i) (Z j)
    rw [ha.2, ha.2, mul_one] at this
    exact (abs_le.mp this).1
  have m0 : ∀ i j : Fin 24, i ≠ j → Mark.ro i + Mark.ro j = 0 → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide +kernel
  have k := class_low ha (fun i => Mark.ro i) rows Ck fun i j h => by
    have t1 := tt_lt ha h
    have r1 := Far.ro_lt i
    have r2 := Far.ro_lt j
    have : (Mark.ro i + Mark.ro j = 0 ∧ Mark.ro i = 0 ∧ Mark.ro j = 0) ∨ (Mark.ro i + Mark.ro j = 1 ∧ Mark.ro i = 0 ∧ Mark.ro j = 1) ∨
      (Mark.ro i + Mark.ro j = 1 ∧ Mark.ro i = 1 ∧ Mark.ro j = 0) ∨ (Mark.ro i + Mark.ro j = 2 ∧ Mark.ro i = 1 ∧ Mark.ro j = 1) := by omega
    rcases this with ⟨e, a, b⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩
    · have e' : 0.87 ≤ tt Z i j := by
        rcases m0 i j h e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · rw [tt_symm]; exact h1
      simp only [a, b]; exact near00 t1 e'
    · simp only [a, b]; exact far01 t1 (low i j)
    · simp only [a, b]; rw [Plan.hp_comm]; exact far01 t1 (low i j)
    · simp only [a, b]; exact far11 t1 (low i j)
  have m := S2_marks (fun i => Mark.ro i) (fun i => Nat.lt_succ_iff.mp (Far.ro_lt i)) (fun c => (Ck c : ℝ))
  have s : ∑ i : Fin 24, Mark.ro i = 22 := by decide +kernel
  rw [m, s, Far.sum_ro (fun r => ((hp rows r r).sum : ℝ))] at k
  have t : (446694148104 * 2^60 : ℝ) ≤ 10^9 * (552 * (Ck 0 : ℝ) + 1012 * ((Ck 1 : ℝ) - Ck 0) + 462 * ((Ck 2 : ℝ) - 2 * Ck 1 + Ck 0) - (2 * ((hp rows 0 0).sum : ℝ) + 22 * ((hp rows 1 1).sum : ℝ))) := by
    have t := final
    generalize (hp rows 0 0).sum = B at t ⊢
    generalize (hp rows 1 1).sum = D at t ⊢
    generalize Ck 0 = C0 at t ⊢
    generalize Ck 1 = C1 at t ⊢
    generalize Ck 2 = C2 at t ⊢
    exact_mod_cast t
  unfold U
  rw [← sub_div, div_le_iff₀ (by positivity)] at k
  simp only [Nat.cast_ofNat] at k
  linarith
end Near

theorem mark_two {i j : Fin 24} (h : i ≠ j) : ∃ σ : Equiv.Perm (Fin 24), σ 0 = i ∧ σ 1 = j := by
  refine ⟨(Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i 1) j), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) h
    have : Equiv.swap 0 i 0 = Equiv.swap 0 i 1 := by rw [Equiv.swap_apply_left]; exact e
    exact absurd ((Equiv.swap 0 i).injective this) (by decide)
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

theorem s09 : S09 := fun Y low => by
  obtain ⟨p, hp, top⟩ := exists_max_image ((univ : Finset (Fin 24 × Fin 24)).filter fun p => p.1 ≠ p.2) (fun p => prod Y p.1 p.2) ⟨(0, 1), by simp⟩
  have ne : p.1 ≠ p.2 := (mem_filter.mp hp).2
  have top : ∀ i j, i ≠ j → prod Y i j ≤ prod Y p.1 p.2 := fun i j h => top (i, j) (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine fun i j h => (top i j h).trans_lt ?_
  by_contra! big
  obtain ⟨σ, s0, s1⟩ := mark_two ne
  let Z : Config := fun i => Y (σ i)
  have ha : admissible Z := ⟨low.1.1.comp σ.injective, fun i => low.1.2 (σ i)⟩
  have x : tt Z 0 1 = prod Y p.1 p.2 := by unfold tt prod; simp only [Z, s0, s1]
  have e : U ≤ energy Z := by
    rcases le_total 0.87 (prod Y p.1 p.2) with a | a
    · exact Near.bound ha (x ▸ a)
    · exact Far.bound ha (Cross.stationary_perm low.2.1 σ) (x ▸ big) fun i j h => (top _ _ (σ.injective.ne h)).trans a
  rw [Cross.energy_perm Y σ] at e
  exact absurd low.2.2 (not_lt.mpr e)

end P24.Sep
