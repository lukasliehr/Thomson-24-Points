import P24.WalkTurn
import T24.All
/-! # A31: every admissible triangulation below the thresholds with a listed reduction, or with at most one vertex of degree 7, is stored -/
namespace P24.Walk
open Finset Hull24
theorem roots : Roots := T24.roots_traversed
theorem zero : Root0 := T24.root_zero
theorem Red.lt {T : AdjTable} (A : Adm T) {q s t : ℕ} (r : Red T q s t) : key q s t < 48 * 2^44 := by
  obtain ⟨h1, h2⟩ := red_bounds A.mesh A.high r
  unfold key
  omega
theorem s31 : S31 := by
  intro T A B h
  change Stored T
  have seen := fam_seen roots zero
  by_cases one : num T 7 ≤ 1
  · have f : Fam 24 T := ⟨Tri.of_adm A, one⟩
    obtain ⟨R, ⟨σ, hσ, rfl⟩, v⟩ := seen 24 (by omega) (by omega) T f
    obtain ⟨H, w⟩ := v.leaf
    have A' := adm_rel σ A
    exact (excl_sound A' (below_rel σ B) (Class.com23 A') (leaf_split (f.rel hσ) w).1).rel
  have two : 2 ≤ num T 7 := by omega
  obtain ⟨q, s, t, r, hM⟩ := (listed_iff T).mp (h.resolve_left one)
  refine climb (P := fun k => ∃ q s t, Red T q s t ∧ T24.has (pats T) q ≠ 0 ∧ k = key q s t) (B := 48 * 2^44) ?_ ?_ ⟨q, s, t, r, hM, rfl⟩
  · rintro _ ⟨q, s, t, r, hM, rfl⟩; exact r.lt A
  · rintro _ ⟨q, s, t, r, hM, rfl⟩
    have up : Up T q s t := by
      have r' := r
      rcases r with ⟨y, a, b, c, d, h1, h2, h3, h4, h5, h6, rfl, rfl, rfl⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, rfl⟩
      · exact list_del (seen 23 (by omega) (by omega)) A B two (Class.del_ok A h1 h2 h3 h4 h5 h6) hM
      · exact list_con (seen 23 (by omega) (by omega)) A B two h1 h2 h3 h4 h5 hM
      · exact list_flip (seen 24 (by omega) (by omega)) A B h1 h2 h3 h4 h5 h6 h7 hM
    rcases up with h | ⟨q', s', t', h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨_, h3, q', s', t', h1, h2, rfl⟩
end P24.Walk

