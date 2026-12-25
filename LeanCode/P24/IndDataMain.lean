import P24.IndDataA0
import P24.IndDataA1
import P24.IndDataA2
import P24.IndDataA3
import P24.IndDataA4
import P24.IndDataA5
import P24.IndDataA6
import P24.IndDataA7
import P24.IndDataB
import T24.All

/-! # Every listed graph outside `angular` has its place in a block that passes -/
set_option linter.style.longLine false
set_option exponentiation.threshold 1000
namespace P24.Ind
open T24

theorem blocks_all : Blk 0 1048 := dataa0.trans (dataa1.trans (dataa2.trans (dataa3.trans (dataa4.trans (dataa5.trans (dataa6.trans dataa7))))))

theorem at1_getD (l : List ℕ) (k : ℕ) : at1 l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k

/-- every chunk has at most 32 graphs, all of them but the last one exactly 32, the last one 26 -/
theorem chunk_len : (List.range 1048).all (fun c => Nat.ble (chunkAt c).length 32 && Nat.ble (min 32 (33530 - 32 * c)) (chunkAt c).length) = true := by decide +kernel
theorem chunk_le {c : ℕ} (h : c < 1048) : (chunkAt c).length ≤ 32 ∧ min 32 (33530 - 32 * c) ≤ (chunkAt c).length := by
  have := List.all_eq_true.mp chunk_len c (List.mem_range.mpr h)
  rw [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
theorem small_keys : keys.all (fun l => l.all fun m => m.all fun A => Nat.blt A (2^768)) = true := by decide +kernel
theorem skip_nodup : (List.range 1048).all (fun c => decide (skipAt c).Nodup) = true := by decide +kernel

theorem nthL_all {α : Type} {p : List α → Prop} (h0 : p []) : ∀ (l : List (List α)) (_ : ∀ a ∈ l, p a) (i : ℕ), p (T24.nthL l i)
  | [], _, _ => h0
  | a :: _, h, 0 => h a (List.mem_cons_self ..)
  | _ :: l, h, i+1 => nthL_all h0 l (fun a ha => h a (List.mem_cons_of_mem _ ha)) i

theorem chunk_small (c : ℕ) : ∀ A ∈ chunkAt c, A < 2^768 := by
  have k := List.all_eq_true.mp small_keys
  have h1 : ∀ m ∈ T24.nthL keys (c / 32), ∀ A ∈ m, A < 2^768 := by
    refine nthL_all (p := fun l => ∀ m ∈ l, ∀ A ∈ m, A < 2^768) (fun m hm => (List.not_mem_nil hm).elim) keys (fun l hl m hm A hA => ?_) _
    exact Nat.le_of_ble_eq_true (n := A+1) (List.all_eq_true.mp (List.all_eq_true.mp (k l hl) m hm) A hA)
  exact nthL_all (p := fun m => ∀ A ∈ m, A < 2^768) (fun A hA => (List.not_mem_nil hA).elim) _ h1 _

theorem at1_small {l : List ℕ} (h : ∀ A ∈ l, A < 2^768) (k : ℕ) : at1 l k < 2^768 := by
  rw [at1_getD]
  by_cases e : k < l.length
  · rw [List.getD_eq_getElem _ _ e]; exact h _ (List.getElem_mem e)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.two_pow_pos _
theorem key_small (i : ℕ) : keyAt i < 2^768 := by rw [keyAt_eq]; exact at1_small (chunk_small _) _

/-- **Certificates in blocks** -/
theorem dataCert : DataCert := by
  intro i hi ha
  have hc : i / 32 < 1048 := by omega
  by_cases hk : i % 32 ∈ skipAt (i / 32)
  · have hm := mem_flat skips 0 (i / 32) (i % 32) hk
    rw [Nat.zero_add, Nat.div_add_mod, skips_exact, List.mem_append] at hm
    rcases hm with hm | hm
    · rcases mem_merge2 _ _ _ _ hm with hm | hm
      · obtain ⟨c, hc, hj⟩ := mem_flatten_nthL _ _ hm
        obtain ⟨Ds, hD, hl⟩ := datab c (Nat.zero_le _) (hc.trans_eq fine_length)
        obtain ⟨k, hk1, hk2⟩ := at1_mem keyAt hj
        refine ⟨_, Ds, _, k, Or.inr hD, hk1.trans_le (fine_le c), hk1.trans_le hl, not_mem_rest hk1, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_range.sublist (List.drop_sublist _ _)
        · rw [List.length_map]; exact fine_le c
        · intro A hA
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hA
          exact key_small j
        · rw [← at1_getD]; exact hk2
      · exact (ha hm).elim
    · have : 33530 ≤ i := (by decide : ∀ t ∈ [33530, 33531, 33532, 33533, 33534, 33535], 33530 ≤ t) i hm
      omega
  · obtain ⟨Ds, hD, hl⟩ := blocks_all (i / 32) (Nat.zero_le _) hc
    obtain ⟨l1, l2⟩ := chunk_le hc
    refine ⟨_, Ds, _, i % 32, Or.inl hD, Nat.mod_lt _ (by decide), ?_, hk, ?_, l1, chunk_small _, ?_⟩
    · have : i % 32 < min 32 (33530 - 32 * (i / 32)) := by rw [lt_min_iff]; omega
      omega
    · exact of_decide_eq_true (List.all_eq_true.mp skip_nodup _ (List.mem_range.mpr hc))
    · rw [← at1_getD, keyAt_eq]
end P24.Ind
