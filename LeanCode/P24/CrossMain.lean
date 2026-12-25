import P24.CrossBCert
import P24.CrossCCert
import P24.CrossEdge

/-! A14: two crossing short arcs cannot both have large products, and A15. -/

namespace P24.Cross
open Finset P24.Sep P24.Sep.Cross CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem energy_perm (Y : Config) (σ : Equiv.Perm Label) : energy (fun i => Y (σ i)) = energy Y :=
  energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩

theorem stationary_perm {Y : Config} (h : stationary Y) (σ : Equiv.Perm Label) : stationary (fun i => Y (σ i)) := fun i => by
  have := h (σ i)
  rw [← Equiv.sum_comp σ] at this
  exact this

/-- Four labels are the images of `0, 1, 2, 3`. -/
theorem relabel {i j k l : Label} (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    ∃ σ : Equiv.Perm Label, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l := by
  let f : Label → Label := fun a => if a = 0 then i else if a = 1 then j else if a = 2 then k else l
  have inj : Set.InjOn f (({0, 1, 2, 3} : Finset Label) : Set Label) := by
    intro a ha b hb h
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> first
      | rfl
      | (exfalso; simp [f] at h; first | exact ij h | exact kl h | exact ik h | exact il h | exact jk h | exact jl h | exact ij h.symm | exact kl h.symm | exact ik h.symm | exact il h.symm | exact jk h.symm | exact jl h.symm)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset Label)) (by simp) (subset_univ _) inj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv fun a => mem_univ a), ?_, ?_, ?_, ?_⟩
  · exact (hg 0 (by simp)).trans (by simp [f])
  · exact (hg 1 (by simp)).trans (by simp [f])
  · exact (hg 2 (by simp)).trans (by simp [f])
  · exact (hg 3 (by simp)).trans (by simp [f])

variable {S A B : ℤ} {P Q p t c lam Sr T m N M : ℝ}

/-- One row of the table. -/
theorem row {tb : Table} {rows : List (List (List ℤ))} {Ck : ℕ → ℤ} {s0 s1 : List ℤ} (R : Arc.Row P Q p t c lam Sr T)
    (C : Cert tb rows Ck s0 s1 S A B p c lam m N M) (hS : (S : ℝ) ≤ 1000 * Sr) (hA : (A : ℝ) ≤ 1000 * (2 * P - 1)) (hB : 1000 * T ≤ B)
    (hm : 2 * m = 2 * (P + Q) - 2) (h09 : S09) {Y : Config} (low : Low Y) {i j k l : Label}
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (cr : Cross Y i j k l)
    (h1 : 2 * P - 1 ≤ prod Y i j) (h2 : 2 * P - 1 ≤ prod Y k l) (h3 : 2 * m ≤ prod Y i j + prod Y k l) : False := by
  obtain ⟨σ, s0, s1, s2, s3⟩ := relabel ij kl ik il jk jl
  let Z : Config := fun i => Y (σ i)
  have up : ∀ i j, i ≠ j → tt Z i j ≤ 0.811 := fun i j h => (h09 Y low _ _ (σ.injective.ne h)).le
  have z0 : Z 0 = Y i := congrArg Y s0
  have z1 : Z 1 = Y j := congrArg Y s1
  have z2 : Z 2 = Y k := congrArg Y s2
  have z3 : Z 3 = Y l := congrArg Y s3
  have x : tt Z 0 1 = prod Y i j := by unfold tt prod; rw [z0, z1]
  have y : tt Z 2 3 = prod Y k l := by unfold tt prod; rw [z2, z3]
  have ha : admissible Z := ⟨low.1.1.comp σ.injective, fun i => low.1.2 (σ i)⟩
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, g⟩ := Arc.arcs R (ha.2 0) (ha.2 1) (ha.2 2) (ha.2 3) (by rw [z0, z1, z2, z3]; exact cr)
    (up 0 2 (by decide)) (up 0 3 (by decide)) (up 1 2 (by decide)) (up 1 3 (by decide))
    (by have := x ▸ h1; linarith) (by have := y ▸ h2; linarith) (by have := x ▸ y ▸ h3; linarith)
  have t0 : ∀ i j : Fin 24, ty i j = 0 → (i, j) ∈ ([(0,2),(0,3),(1,2),(1,3),(2,0),(3,0),(2,1),(3,1)] : List (Fin 24 × Fin 24)) := by decide +kernel
  have t1 : ∀ i j : Fin 24, i ≠ j → ty i j = 1 → (i, j) ∈ ([(0,1),(1,0),(2,3),(3,2)] : List (Fin 24 × Fin 24)) := by decide +kernel
  have r := C.run (Y := Z) ha (stationary_perm low.2.1 σ) (fun i j e => by
      have := t0 i j e
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | (show _ ≤ 1000 * ⟪Z _, Z _⟫; linarith) | (rw [tt_symm]; show _ ≤ 1000 * ⟪Z _, Z _⟫; linarith))
    (fun i j h e => by
      have := t1 i j h e
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by rw [x]; linarith, by show 1000 * ⟪Z _, Z _⟫ ≤ _; linarith⟩
      · rw [tt_symm]; exact ⟨by rw [x]; linarith, by show 1000 * ⟪Z _, Z _⟫ ≤ _; linarith⟩
      · exact ⟨by rw [y]; linarith, by show 1000 * ⟪Z _, Z _⟫ ≤ _; linarith⟩
      · rw [tt_symm]; exact ⟨by rw [y]; linarith, by show 1000 * ⟪Z _, Z _⟫ ≤ _; linarith⟩)
    up (by rw [x, y]; exact h3) (by rw [hm]; convert g using 2; ring)
  rw [energy_perm Y σ] at r
  exact absurd low.2.2 (not_lt.mpr r)

theorem s14 (h09 : S09) : S14 := by
  intro Y low i j k l ij kl ik il jk jl cr
  have b := @row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Arc.rowB CrossB.cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) h09 Y low i j k l ij kl ik il jk jl cr
  have c := @row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Arc.rowC CrossC.cert (by norm_num) (by norm_num) (by norm_num) (by norm_num) h09 Y low i j k l ij kl ik il jk jl cr
  norm_num at b c
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · linarith [c (by linarith) (by linarith)]
  · linarith [b (by linarith) (by linarith)]
  · linarith [c (by linarith) (by linarith)]

end
end P24.Cross
