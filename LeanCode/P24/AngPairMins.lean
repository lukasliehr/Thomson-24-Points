import P24.AngPairMin

/-! # Pairs that are not edges, fifth part: the packed minima -/
set_option linter.unusedVariables false
namespace P24.Ang
open T24.Rows Finset
open P24.Walk (pl pl_add pl_mul pl_shl pl_sub pl_and pl_or pl_shr_and)
section
variable {y : ℕ → Fin 288 → ℕ}
/-- the evaluator of a list of rows -/
theorem evA_eq (r0 : Row) : ∀ l : List Row, (∀ r ∈ r0 :: l, ∀ s, vrow r (fun k => y k s) < 2^71) →
    evA r0 (ps (y 0)) (ps (y 1)) (ps (y 2)) (ps (y 3)) (ps (y 4)) (ps (y 5)) l = ps fun s => 2^71 + rmin r0 (fun k => y k s) l
  | [], _ => by
    unfold evA; rw [st0_eq]
    refine ps_congr fun s => ?_
    unfold rmin vrow; ring
  | r :: l, h => by
    have ih := evA_eq r0 l fun a ha s => h a (by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)) s
    have b (s) : rmin r0 (fun k => y k s) l < 2^71 := (rmin_le r0 _ l r0 List.mem_cons_self).trans_lt (h r0 List.mem_cons_self s)
    unfold evA T24.Ang.st
    rw [ih, st0_eq]
    exact mn_eq b fun s => h r (List.mem_cons_of_mem _ List.mem_cons_self) s
theorem evA'_eq {k : ℕ} (hk : k < 7) (hy : ∀ l < 6, ∀ s, y l s ≤ 2^36) :
    evA' (ps (y 0)) (ps (y 1)) (ps (y 2)) (ps (y 3)) (ps (y 4)) (ps (y 5)) (rows k pieces3) = ps fun s => 2^71 + gmin k fun l => y l s := by
  have lt : ∀ r ∈ rows k pieces3, ∀ s, vrow r (fun l => y l s) < 2^71 := fun r hr s => (vrow_lt hk hr fun l hl => hy l hl s).trans_lt (by decide)
  have ne := rows_ne k hk
  unfold gmin
  generalize rows k pieces3 = L at lt ne ⊢
  cases L with
  | nil => exact absurd rfl ne
  | cons r l => exact evA_eq r l lt

/-- adding a group -/
theorem grp_eq {m g i : Fin 288 → ℕ} (hm : ∀ s, m s < 2^71) (hg : ∀ s, g s ≤ 2^68) (hi : ∀ s, i s ≤ 1) :
    T24.Ang.grp (ps fun s => 2^71 + m s) (ps fun s => 2^71 + g s) (ps i) = ps fun s => 2^71 + min (m s) (g s + i s * 2^69) := by
  unfold T24.Ang.grp
  simp only [oa, os, ol]
  rw [TOP_eq, ps_sub fun s => Nat.le_add_right _ _, ps_shl, ps_add]
  have e : (ps fun s => 2^71 + g s - 2^71 + i s * 2^69) = ps fun s => g s + i s * 2^69 := ps_congr fun s => by rw [Nat.add_sub_cancel_left]
  rw [e]
  exact mn_eq hm fun s => by have := hg s; have := hi s; omega

theorem gmin_lt {k : ℕ} (hk : k < 7) (hy : ∀ l < 6, ∀ s, y l s ≤ 2^36) (s : Fin 288) : gmin k (fun l => y l s) ≤ 2^68 := by
  obtain ⟨r, hr, e⟩ := gmin_mem hk fun l => y l s
  rw [e]; exact vrow_lt hk hr fun l hl => hy l hl s

/-- the minimum over the groups with a start value `t`; `c` is added where a group does not count -/
def tmi (t c : ℕ) (g i : ℕ → ℕ) : ℕ := min (min (min (min (min (min (min t (g 0 + i 0 * c)) (g 1 + i 1 * c)) (g 2 + i 2 * c)) (g 3 + i 3 * c)) (g 4 + i 4 * c)) (g 5 + i 5 * c)) (g 6 + i 6 * c)
theorem tmi_le (t c : ℕ) {g i : ℕ → ℕ} {k : ℕ} (hk : k < 7) (h : i k = 0) : tmi t c g i ≤ g k := by
  have e : g k + i k * c = g k := by rw [h, zero_mul, add_zero]
  rw [← e]; unfold tmi; clear e h
  interval_cases k <;> simp only [min_le_iff, le_refl, true_or, or_true]
theorem tmi_top (t c : ℕ) (g i : ℕ → ℕ) : tmi t c g i ≤ t := by unfold tmi; simp only [min_le_iff, le_refl, true_or]
theorem tmi_ge {t c b : ℕ} {g i : ℕ → ℕ} (hb : b ≤ t) (h : ∀ k < 7, b ≤ g k) : b ≤ tmi t c g i := by
  have q (k) (hk : k < 7) : b ≤ g k + i k * c := (h k hk).trans (Nat.le_add_right _ _)
  exact le_min (le_min (le_min (le_min (le_min (le_min (le_min hb (q 0 (by decide))) (q 1 (by decide))) (q 2 (by decide))) (q 3 (by decide))) (q 4 (by decide))) (q 5 (by decide))) (q 6 (by decide))
/-- the same with the numbers of the program -/
def tmin (g i : ℕ → ℕ) : ℕ := tmi (2^70) (2^69) g i
theorem tmin_le {g i : ℕ → ℕ} {k : ℕ} (hk : k < 7) (h : i k = 0) : tmin g i ≤ g k := tmi_le _ _ hk h
theorem tmin_top (g i : ℕ → ℕ) : tmin g i ≤ 2^70 := tmi_top _ _ g i
theorem tmin_ge {g i : ℕ → ℕ} {b : ℕ} (hb : b ≤ 2^70) (h : ∀ k < 7, b ≤ g k) : b ≤ tmin g i := tmi_ge hb h

/-- **The packed minima.** -/
theorem mins_eq (hy : ∀ l < 6, ∀ s, y l s ≤ 2^36) {z u v w h r k : Fin 288 → ℕ} (hz : ∀ s, z s ≤ 1) (hu : ∀ s, u s ≤ 1) (hv : ∀ s, v s ≤ 1) (hw : ∀ s, w s ≤ 1)
    (hh : ∀ s, h s ≤ 1) (hr : ∀ s, r s ≤ 1) (hk : ∀ s, k s ≤ 1) :
    T24.Ang.mins (ps (y 0)) (ps (y 1)) (ps (y 2)) (ps (y 3)) (ps (y 4)) (ps (y 5)) (ps z) (ps u) (ps v) (ps w) (ps h) (ps r) (ps k) =
      ps fun s => 2^71 + tmin (fun j => gmin j fun l => y l s) (fun j => [u s, v s, h s ||| r s, h s, k s, z s ||| k s, w s ||| k s].getD j 0) := by
  have o {a b : Fin 288 → ℕ} (ha : ∀ s, a s ≤ 1) (hb : ∀ s, b s ≤ 1) : (ps a ||| ps b = ps fun s => a s ||| b s) ∧ ∀ s, (a s ||| b s) ≤ 1 := by
    refine ⟨ps_or (fun s => (ha s).trans_lt (by decide)) fun s => (hb s).trans_lt (by decide), fun s => ?_⟩
    have := ha s; have := hb s
    exact Nat.lt_succ_iff.mp (Nat.or_lt_two_pow (n := 1) (by omega) (by omega))
  have g (j) (hj : j < 7) := gmin_lt hj hy
  unfold T24.Ang.mins
  simp only [oa, ol, oo]
  rw [n0_rows, n1_rows, n2_rows, n3_rows, n4_rows, n5_rows, n6_rows, evA'_eq (by decide) hy, evA'_eq (by decide) hy, evA'_eq (by decide) hy, evA'_eq (by decide) hy,
    evA'_eq (by decide) hy, evA'_eq (by decide) hy, evA'_eq (by decide) hy, TOP_eq, NS_shl, ps_add, (o hh hr).1, (o hz hk).1, (o hw hk).1]
  have M {m g' : Fin 288 → ℕ} (hm : ∀ s, m s < 2^71) (s) : min (m s) (g' s) < 2^71 := (min_le_left _ _).trans_lt (hm s)
  have m0 : ∀ s : Fin 288, (fun _ : Fin 288 => 2^70) s < 2^71 := fun _ => (by decide : 2^70 < 2^71)
  have m1 := M m0 (g' := fun s => gmin 0 (fun l => y l s) + u s * 2^69)
  have m2 := M m1 (g' := fun s => gmin 1 (fun l => y l s) + v s * 2^69)
  have m3 := M m2 (g' := fun s => gmin 2 (fun l => y l s) + (h s ||| r s) * 2^69)
  have m4 := M m3 (g' := fun s => gmin 3 (fun l => y l s) + h s * 2^69)
  have m5 := M m4 (g' := fun s => gmin 4 (fun l => y l s) + k s * 2^69)
  have m6 := M m5 (g' := fun s => gmin 5 (fun l => y l s) + (z s ||| k s) * 2^69)
  rw [grp_eq m0 (g 0 (by decide)) hu, grp_eq m1 (g 1 (by decide)) hv, grp_eq m2 (g 2 (by decide)) (o hh hr).2, grp_eq m3 (g 3 (by decide)) hh, grp_eq m4 (g 4 (by decide)) hk,
    grp_eq m5 (g 5 (by decide)) (o hz hk).2, grp_eq m6 (g 6 (by decide)) (o hw hk).2]
  rfl
end
end P24.Ang
