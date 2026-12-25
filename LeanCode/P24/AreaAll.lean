import P24.AreaSum
import P24.GoodFin

/-! # The sum of the 44 areas in relative labels -/
namespace P24.Area
open Finset CaseGeometry P24.Plan P24.Term P24.Good
open scoped RealInnerProductSpace
noncomputable section

section
variable {Y : Config} {A : Faceted Y} (K : Known A) {σ : Equiv.Perm Label} (L : Labelled A σ)
  (G : P24.Term.Good fun i => Y (σ i))
include K L

/-- the angle at `g` between the relative points `a`, `b` -/
def an (Y : Config) (σ : Equiv.Perm Label) (a b g : Label) : ℝ := a3 Y (σ g) (σ (mu g a)) (σ (mu g b))
/-- the area of the triangle of `g` and the relative points `a`, `b` -/
def tr (Y : Config) (σ : Equiv.Perm Label) (a b g : Label) : ℝ := ar Y (σ g) (σ (mu g a)) (σ (mu g b))

theorem sd (g : Label) {c : Label} (h : S c = true) : A.tab (σ g) (σ (mu g c)) = true := by
  rw [edge L.assigned]; unfold E; rw [h, Bool.true_or]

include G
/-- the quadrilateral at a point whose diagonal is present -/
theorem quad_on (g : Label) (o : on A σ g = true) :
    an Y σ 4 5 g = an Y σ 1 4 g + an Y σ 1 5 g ∧
    tr Y σ 4 5 g + tr Y σ 4 5 (mu g 1) = an Y σ 4 5 g + an Y σ 4 5 (mu g 1) + an Y σ 4 5 (mu g 4) + an Y σ 4 5 (mu g 5) - 2 * Real.pi ∧
    tr Y σ 4 5 (mu g 4) + tr Y σ 4 5 (mu g 5) = an Y σ 4 5 g + an Y σ 4 5 (mu g 1) + an Y σ 4 5 (mu g 4) + an Y σ 4 5 (mu g 5) - 2 * Real.pi := by
  have f4 := on_four L.assigned g
  have f1 : on A σ (mu g 1) = true := by
    have := on_four L.assigned (mu g 4); rw [m44, f4, Bool.not_not, o] at this; exact this
  have ip := sd K L g (c := 4) (by decide)
  have iq := sd K L g (c := 5) (by decide)
  have kq := sd K L (mu g 1) (c := 4) (by decide)
  have kp := sd K L (mu g 1) (c := 5) (by decide)
  rw [m14] at kq; rw [m15] at kp
  have pq : 0 < 1 - prod Y (σ (mu g 4)) (σ (mu g 5)) ^ 2 := by
    have h1 := G.low (mu g 4) 1 (by decide)
    have h2 := G.high (mu g 4) 1 (by decide)
    rw [four_one] at h1 h2
    have e1 : loT 1 = -2049 := rfl
    have e2 : hiT 1 = 8110 := rfl
    rw [e1] at h1; rw [e2] at h2
    have h1 : (-0.2049 : ℝ) ≤ prod Y (σ (mu g 4)) (σ (mu g 5)) := by
      refine le_trans (by norm_num) h1
    have h2 : prod Y (σ (mu g 4)) (σ (mu g 5)) ≤ 0.811 := h2.trans (by norm_num)
    nlinarith
  have only : ∀ l, A.tab (σ g) l = true → A.tab (σ (mu g 1)) l = true → l = σ (mu g 4) ∨ l = σ (mu g 5) := by
    intro l h1 h2
    have e : σ (mu g (mu (iv g) (σ.symm l))) = l := by rw [iv_mu, Equiv.apply_symm_apply]
    rw [← e, edge L.assigned, o] at h1
    rw [← e, edge_via L.assigned, f1] at h2
    rcases two_only _ h1 h2 with h | h
    · left; rw [← e, h]
    · right; rw [← e, h]
  have cv : Convex4 Y (σ g) (σ (mu g 4)) (σ (mu g 1)) (σ (mu g 5)) := by
    have swap1 {i p k q : Label} (h : Convex4 Y i p k q) : Convex4 Y k p i q := ⟨h.2, h.1⟩
    have swap2 {i p k q : Label} (h : Convex4 Y i p k q) : Convex4 Y i q k p := ⟨by rw [add_comm]; exact h.1, by rw [add_comm]; exact h.2⟩
    have o' : A.tab (σ (mu g 1)) (σ g) = true := K.sym o
    obtain ⟨q, hq, h⟩ := quad_at g
    have c := L.convex q hq
    rcases h with ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨u, v⟩ | ⟨u, v⟩⟩ | ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨u, v⟩ | ⟨u, v⟩⟩ <;> rw [a, b, u, v] at c
    · exact c.1 o
    · exact swap2 (c.1 o)
    · exact swap1 (c.1 o')
    · exact swap1 (swap2 (c.1 o'))
    · exact c.2 o
    · exact swap1 (c.2 o')
    · exact swap2 (c.2 o)
    · exact swap1 (swap2 (c.2 o'))
  obtain ⟨h1, h2, h3⟩ := quad_all K ip o iq kp kq pq only cv
  unfold an tr
  rw [m14, m15, m44, m45, m54, m55, a3_comm Y (σ g) (σ (mu g 1)) (σ (mu g 4))]
  exact ⟨h1, h2, h3⟩

theorem quad_sum (g : Label) : tr Y σ 4 5 g + tr Y σ 4 5 (mu g 1) + tr Y σ 4 5 (mu g 4) + tr Y σ 4 5 (mu g 5) =
    2 * (an Y σ 4 5 g + an Y σ 4 5 (mu g 1) + an Y σ 4 5 (mu g 4) + an Y σ 4 5 (mu g 5)) - 4 * Real.pi := by
  by_cases o : on A σ g = true
  · obtain ⟨-, h2, h3⟩ := quad_on K L G g o; linarith
  · have o4 : on A σ (mu g 4) = true := by rw [on_four L.assigned, Bool.eq_false_iff.mpr o]; rfl
    obtain ⟨-, h2, h3⟩ := quad_on K L G _ o4
    rw [four_one, m44, m45] at h2 h3; linarith

/-- the five angles at a point -/
theorem five (g : Label) : an Y σ 4 12 g + an Y σ 12 16 g + an Y σ 16 8 g + an Y σ 8 5 g + an Y σ 4 5 g = 2 * Real.pi := by
  have h := at_vertex K L g
  have c (a b : Label) : a3 Y (σ g) (σ (mu g a)) (σ (mu g b)) = an Y σ a b g := rfl
  have s (a b : Label) : an Y σ a b g = an Y σ b a g := a3_comm ..
  by_cases o : on A σ g = true
  · obtain ⟨h1, -, -⟩ := quad_on K L G g o
    rw [if_pos o, L1] at h
    simp only [c] at h
    repeat rw [sum_insert (by decide)] at h
    rw [sum_singleton] at h
    simp only [] at h
    rw [s 12 4, s 16 12, s 8 16, s 5 8, s 4 1, s 5 1] at h
    linarith
  · rw [if_neg o, L0] at h
    simp only [c] at h
    repeat rw [sum_insert (by decide)] at h
    rw [sum_singleton] at h
    simp only [] at h
    rw [s 12 4, s 16 12, s 8 16, s 5 8, s 5 4] at h
    linarith

omit G in
theorem tri_one (g : Label) : tr Y σ 4 12 g = an Y σ 4 12 g + an Y σ 8 5 (mu g 4) + an Y σ 16 8 (mu g 12) - Real.pi := by
  have e := sd K L (mu g 4) (c := 8) (by decide)
  rw [m48] at e
  have h := gir_face K (sd K L g (c := 4) (by decide)) e (sd K L g (c := 12) (by decide))
  unfold an tr
  rw [m48, m45, m1216, m128, h, a3_comm Y (σ (mu g 4))]
omit G in
theorem tri_two (g : Label) : tr Y σ 12 16 g = an Y σ 12 16 g + an Y σ 12 16 (mu g 12) + an Y σ 12 16 (mu g 16) - Real.pi := by
  have e := sd K L (mu g 12) (c := 12) (by decide)
  rw [m1212] at e
  have h := gir_face K (sd K L g (c := 12) (by decide)) e (sd K L g (c := 16) (by decide))
  unfold an tr
  rw [m1212, m1216, m1612, m1616, h, a3_comm Y (σ (mu g 12))]

/-- The areas of the 24 + 8 + 12 faces have the sum `4π`. -/
theorem area_sum : (∑ g, (Om ⟪Y (σ g), Y (σ (mu g 4))⟫ ⟪Y (σ g), Y (σ (mu g 12))⟫ ⟪Y (σ (mu g 4)), Y (σ (mu g 12))⟫ +
    Om ⟪Y (σ g), Y (σ (mu g 12))⟫ ⟪Y (σ g), Y (σ (mu g 16))⟫ ⟪Y (σ (mu g 12)), Y (σ (mu g 16))⟫ / 3 +
    Om ⟪Y (σ g), Y (σ (mu g 4))⟫ ⟪Y (σ g), Y (σ (mu g 5))⟫ ⟪Y (σ (mu g 4)), Y (σ (mu g 5))⟫ / 2)) = 4 * Real.pi := by
  change (∑ g, (tr Y σ 4 12 g + tr Y σ 12 16 g / 3 + tr Y σ 4 5 g / 2)) = _
  have a := sum_congr rfl fun g (_ : g ∈ (univ : Finset Label)) => five K L G g
  have b := sum_congr rfl fun g (_ : g ∈ (univ : Finset Label)) => quad_sum K L G g
  have c := sum_congr rfl fun g (_ : g ∈ (univ : Finset Label)) => tri_one K L g
  have d := sum_congr rfl fun g (_ : g ∈ (univ : Finset Label)) => tri_two K L g
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div] at a b c d ⊢
  rw [shift 1 (tr Y σ 4 5), shift 4 (tr Y σ 4 5), shift 5 (tr Y σ 4 5), shift 1 (an Y σ 4 5), shift 4 (an Y σ 4 5), shift 5 (an Y σ 4 5)] at b
  rw [shift 4 (an Y σ 8 5), shift 12 (an Y σ 16 8)] at c
  rw [shift 12 (an Y σ 12 16), shift 16 (an Y σ 12 16)] at d
  push_cast at a b c d
  linarith
end
end
end P24.Area
