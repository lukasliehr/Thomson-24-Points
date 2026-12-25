import P24.WalkPlay
import P24.WalkFam
/-! # The nodes of the traversal: which insertions and splits are tried -/
namespace P24.Walk
open Finset Hull24
section
variable {R : AdjTable}
theorem ls_ne {r : Finset Vertex} : ls r ≠ 0 ↔ r.Nonempty := by rw [Ne, ls_zero, nonempty_iff_ne_empty]
theorem minus_mb (X Y : Finset VV) : T24.minus (mb X) (mb Y) = mb (X \ Y) := by
  change mb X - (mb X &&& mb Y) = _
  rw [mb_and, mb_sub inter_subset_left, sdiff_inter_self_left]
theorem word_LT (R : AdjTable) : word R &&& T24.LT = mb ((dart R).filter fun p => p.2 < p.1) := by
  rw [LT_eq]; change mb _ &&& mb _ = _
  rw [mb_and]; congr 1; ext p; simp
/-- common neighbours in a set -/
def cms (R : AdjTable) (p : VV) (S : Finset Vertex) : Finset Vertex := hood R p.1 ∩ hood R p.2 ∩ S
theorem mem_cms {p : VV} {S : Finset Vertex} {v : Vertex} : v ∈ cms R p S ↔ (R p.1 v = true ∧ R p.2 v = true) ∧ v ∈ S := by simp [cms, and_assoc]
theorem mem_oneC (sym : ∀ i j, R i j = R j i) {S : Finset Vertex} {p : VV} : p ∈ oneC R S ↔ (cms R p S).Nonempty := by
  simp only [oneC, mem_filter, mem_univ, true_and, Finset.Nonempty, mem_cms]
  exact exists_congr fun v => by rw [sym v p.1, sym v p.2]; tauto
theorem mem_twoC (sym : ∀ i j, R i j = R j i) {S : Finset Vertex} {p : VV} : p ∈ twoC R S ↔ 1 < (cms R p S).card := by
  rw [one_lt_card]
  simp only [twoC, mem_filter, mem_univ, true_and, mem_cms]
  constructor
  · rintro ⟨v, hv, w, hw, ne, h1, h2⟩
    exact ⟨v, ⟨⟨(sym _ _).trans h1.1, (sym _ _).trans h1.2⟩, hv⟩, w, ⟨⟨(sym _ _).trans h2.1, (sym _ _).trans h2.2⟩, hw⟩, ne⟩
  · rintro ⟨v, ⟨h1, hv⟩, w, ⟨h2, hw⟩, ne⟩
    exact ⟨v, hv, w, hw, ne, ⟨(sym _ _).trans h1.1, (sym _ _).trans h1.2⟩, (sym _ _).trans h2.1, (sym _ _).trans h2.2⟩
/-- neighbours of the vertices of degree 7 -/
def nx7 (R : AdjTable) : Finset Vertex := univ.filter fun i => ∃ v ∈ dset R 7, R v i = true
theorem sev_word (h : (dset R 7).card ≤ 1) : T24.sev (word R) (wd (dset R 7)) = wd (nx7 R) := by
  unfold T24.sev
  rcases card_le_one_iff_subset_singleton.mp h with ⟨v, hv⟩
  rcases subset_singleton_iff.mp hv with e | e
  · rw [wd_zero.mpr e, ifz_zero, eq_comm, wd_zero]
    ext i; simp [nx7, e]
  · rw [ifz_pos (by rw [Ne, wd_zero, e]; simp), e, ix_single, row_word]
    congr 1; ext i; simp [nx7, e]
/-- edges without a common neighbour of degree 7 -/
def Ed0 (R : AdjTable) : Finset VV := (dart R).filter fun p => p.2 < p.1 ∧ cms R p (dset R 7) = ∅
/-- edges whose insertion stays in the family -/
def Ed (R : AdjTable) : Finset VV := (Ed0 R).filter fun p => (dset R 7).card + (cms R p (dset R 6)).card ≤ 1
theorem edges_word (dg : Dg R) (sym : ∀ i j, R i j = R j i) (h : (dset R 7).card ≤ 1) : T24.edges (word R) (dw R) = mb (Ed0 R) := by
  unfold T24.edges
  rw [s7_dw dg, msk_ls, sev_word h]
  change T24.minus (word R &&& T24.LT) (T24.spr (wd (nx7 R)) * wd (nx7 R)) = _
  rw [sq_wd, word_LT, minus_mb]
  congr 1; ext p
  simp only [Ed0, mem_sdiff, mem_filter, mem_product, nx7, mem_univ, true_and, eq_empty_iff_forall_notMem, mem_cms]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun v hv => h3 ⟨⟨v, hv.2, (sym _ _).trans hv.1.1⟩, v, hv.2, (sym _ _).trans hv.1.2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro ⟨⟨v, hv, e⟩, w, hw, f⟩
    obtain rfl := card_le_one.mp h v hv w hw
    exact h3 v ⟨⟨(sym _ _).trans e, (sym _ _).trans f⟩, hv⟩
theorem Ed_none (sym : ∀ i j, R i j = R j i) (h : dset R 7 = ∅) : Ed0 R \ twoC R (dset R 6) = Ed R := by
  ext p; rw [mem_sdiff, mem_twoC sym, Ed, mem_filter, h]; simp
theorem Ed_one (sym : ∀ i j, R i j = R j i) (h : (dset R 7).card = 1) : Ed0 R \ oneC R (dset R 6) = Ed R := by
  ext p; rw [mem_sdiff, mem_oneC sym, Ed, mem_filter, h, not_nonempty_iff_eq_empty, ← card_eq_zero]
  refine and_congr_right fun _ => ?_
  omega
theorem Ed0_none (h : dset R 7 = ∅) : Ed0 R = (dart R).filter fun p => p.2 < p.1 := by
  ext p; simp [Ed0, h, cms]
theorem fam_split {rt : ℕ → ℕ} {visit : ℕ → ℕ → ℕ → ℕ → ℕ} {n : ℕ} (dg : Dg R) {E : Finset VV} {H : ℕ}
    (h : T24.fam rt visit n (word R) (dw R) (nb R) (mb E) H ≠ 0) :
    H ≠ 0 ∧ (∀ a b, (a, b) ∈ E → ∃ H', T24.fins rt visit n (word R) (dw R) (nb R) (32 * a.val + b.val) H' ≠ 0) ∧
      ((dset R 4).card ≤ 2 → ∃ H', T24.fspl rt visit n (word R) (dw R) (nb R) (wd (dset R 4)) (wd (dset R 6)) (wd (dset R 7)) (dset R 7).card H' ≠ 0) := by
  unfold T24.fam at h
  beta_reduce at h
  rw [s4_dw dg, s6_dw dg, s7_dw dg, msk_ls, msk_ls, msk_ls, cnt_ls, cnt_ls, ifz_ite] at h
  have r : T24.run (T24.fins rt visit n (word R) (dw R) (nb R)) (mb E) H ≠ 0 := by
    split_ifs at h
    · exact (run_wd h).1
    · exact h
  refine ⟨(run_mb r).1, (run_mb r).2, fun c => ?_⟩
  change (if (dset R 4).card - 2 = 0 then _ else _) ≠ 0 at h
  rw [if_pos (by omega)] at h
  exact ⟨_, h⟩
theorem node_split {rt : ℕ → ℕ} {visit : ℕ → ℕ → ℕ → ℕ → ℕ} {n : ℕ} (dg : Dg R) (sym : ∀ i j, R i j = R j i) (h1 : (dset R 7).card ≤ 1) {H : ℕ}
    (h : T24.node rt visit n (word R) (dw R) (nb R) H ≠ 0) : T24.fam rt visit n (word R) (dw R) (nb R) (mb (Ed R)) H ≠ 0 := by
  unfold T24.node at h
  rw [edges_word dg sym h1, s6_dw dg, msk_ls, twos_word, s7_dw dg, ifz_ite] at h
  split_ifs at h with c
  · rwa [minus_mb, Ed_none sym (ls_zero.mp c)] at h
  · rwa [minus_mb, Ed_one sym (by have := card_pos.mpr (ls_ne.mp c); omega)] at h
/-! ### Order 23 -/
theorem oneC_union (S K : Finset Vertex) : oneC R S ∪ oneC R K = oneC R (S ∪ K) := by
  ext p; simp only [oneC, mem_union, mem_filter, mem_univ, true_and, or_and_right, exists_or]
theorem nodeA_split {rt ky : ℕ → ℕ} {visit : ℕ → ℕ → ℕ → ℕ → ℕ} (dg : Dg R) (sym : ∀ i j, R i j = R j i) (h1 : dset R 7 = ∅) {H : ℕ}
    (h : T24.node23 rt ky visit (word R) (dw R) (nb R) H ≠ 0) :
    T24.has (T24.cls (dset R 4).card 2 0) 41 = 0 ∧
    (∃ H', T24.run (T24.tins ky (nb R) (word R) (dw R) (wd (dset R 4)) (wd (dset R 6)) 0 (dset R 4).card 0)
      (mb ((dart R).filter fun p => p.2 < p.1) &&& T24.kept 5 (wd (dset R 5)) (wd (dset R 6)) 0 (ls (dset R 5)) (ls (dset R 6)) 0 (mb (twoC R (dset R 6)))
        (T24.cls ((dset R 4).card + 1) 2 0)) H' ≠ 0) ∧
    ∃ H', T24.fam rt visit 23 (word R) (dw R) (nb R) (mb (Ed R)) H' ≠ 0 := by
  unfold T24.node23 T24.nodeF T24.nodeE T24.nodeA at h
  rw [s4_dw dg, s5_dw dg, s6_dw dg, s7_dw dg, msk_ls, msk_ls, msk_ls, msk_ls, cnt_ls, sev_word (by rw [h1]; simp), h1, ls_zero.mpr rfl, ifz_zero, twos_word] at h
  obtain ⟨h2, h3⟩ := ifz_ne h
  have z : wd (nx7 R) = 0 := by rw [wd_zero]; ext i; simp [nx7, h1]
  have e : T24.minus (word R &&& T24.LT) (mb (twoC R (dset R 6))) = mb (Ed R) := by
    rw [word_LT, minus_mb, ← Ed0_none h1, Ed_none sym h1]
  change T24.run _ (word R &&& T24.LT &&& _) (T24.fam rt visit 23 (word R) (dw R) (nb R) (T24.minus (word R &&& T24.LT) (mb (twoC R (dset R 6)))) H) ≠ 0 at h3
  rw [e, word_LT] at h3
  refine ⟨h2, ⟨_, h3⟩, ⟨H, ?_⟩⟩
  refine (run_sound ?_ h3).1
  exact lt_of_le_of_lt Nat.and_le_left (mb_lt _)
theorem nodeC_tail {ky : ℕ → ℕ} {A D S m4 m5 r7 n4 I O x : ℕ} {s : Finset Vertex}
    (k : T24.nodeC ky A D S m4 m5 (wd s) r7 n4 I O x ≠ 0) : x ≠ 0 := by
  unfold T24.nodeC T24.nodeD at k
  rw [ifz_ite] at k
  split_ifs at k
  · exact k
  · unfold T24.tspl at k; exact (run_wd k).1
theorem nodeB_split {rt ky : ℕ → ℕ} {visit : ℕ → ℕ → ℕ → ℕ → ℕ} (dg : Dg R) (sym : ∀ i j, R i j = R j i) (h1 : (dset R 7).card = 1) {H : ℕ}
    (h : T24.node23 rt ky visit (word R) (dw R) (nb R) H ≠ 0) :
    let n4 := (dset R 4).card
    let I := dset R 6 ∩ nx7 R
    let O := dset R 6 \ I
    (∃ H', T24.nodeC ky (word R) (dw R) (nb R) (wd (dset R 4)) (wd (dset R 5)) (wd (dset R 6)) (wd (nx7 R)) n4 (wd I) (wd O) H' ≠ 0) ∧
    (∃ H', T24.run (T24.tins ky (nb R) (word R) (dw R) (wd (dset R 4)) (wd (dset R 6)) (wd (nx7 R)) n4 1)
      (mb (Ed0 R) &&& T24.insX n4 (fun l M m => T24.kept l (wd (dset R 5)) (wd (dset R 6)) (wd (dset R 7)) (ls (dset R 5)) (ls (dset R 6)) (ls (dset R 7)) M m)
        (mb (oneC R I)) (mb (twoC R I)) (mb (oneC R O)) (mb (twoC R O)) (mb (oneC R (dset R 4)))) H' ≠ 0) ∧
    ∃ H', T24.fam rt visit 23 (word R) (dw R) (nb R) (mb (Ed R)) H' ≠ 0 := by
  have ne : ls (dset R 7) ≠ 0 := ls_ne.mpr (card_pos.mp (by omega))
  unfold T24.node23 T24.nodeF T24.nodeE T24.nodeB at h
  rw [s4_dw dg, s5_dw dg, s6_dw dg, s7_dw dg, msk_ls, msk_ls, msk_ls, msk_ls, cnt_ls, sev_word h1.le, ifz_pos ne, edges_word dg sym h1.le] at h
  have a1 : Nat.land (wd (dset R 6)) (wd (nx7 R)) = wd (dset R 6 ∩ nx7 R) := wd_and _ _
  have a2 : Nat.sub (wd (dset R 6)) (wd (dset R 6 ∩ nx7 R)) = wd (dset R 6 \ (dset R 6 ∩ nx7 R)) := wd_sub inter_subset_left
  rw [a1, a2, twos_word, twos_word, twos_word] at h
  have a3 : T24.minus (mb (Ed0 R)) (Nat.lor (mb (oneC R (dset R 6 ∩ nx7 R))) (mb (oneC R (dset R 6 \ (dset R 6 ∩ nx7 R))))) = mb (Ed R) := by
    have : Nat.lor (mb (oneC R (dset R 6 ∩ nx7 R))) (mb (oneC R (dset R 6 \ (dset R 6 ∩ nx7 R)))) = mb (oneC R (dset R 6)) := by
      refine (mb_or _ _).trans ?_
      rw [oneC_union, union_sdiff_of_subset inter_subset_left]
    rw [this, minus_mb, Ed_one sym h1]
  rw [a3] at h
  have r := nodeC_tail h
  refine ⟨⟨_, h⟩, ⟨_, r⟩, ⟨H, ?_⟩⟩
  exact (run_sound (lt_of_le_of_lt Nat.and_le_left (mb_lt _)) r).1
end
end P24.Walk
