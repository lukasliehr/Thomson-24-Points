import P24.CrossRun
import P24.CrossCPair
import P24.CrossCCell1
import P24.CrossCCell2
import P24.CrossCCell3
import P24.CrossCCell4
import P24.CrossCCell5

/-! The checked data of row (c) of A14 as a certificate. -/

namespace P24.Sep.CrossC
open P24.Cross

theorem half_ok {s r : ℕ} {d : ℤ} {c1 c2 c3 c4 c5 : List ℤ} (h : (shapeOk tab.K tab.R (tab.hf s r) && halfOk (tab.hf s r) d c1 c2 c3 c4 c5) = true) :
    HalfGood tab.K tab.R (tab.hf s r) := by
  rw [Bool.and_eq_true] at h; exact half_good h.1 h.2
theorem pair_ok {s a b t : ℕ} {fl : Plan.Poly} {l : List ℤ} {d : ℤ} {c1 c2 c3 : List ℤ} (e : shl sh0 sh1 s = l) (ha : HalfGood tab.K tab.R (tab.hf s a))
    (hb : HalfGood tab.K tab.R (tab.hf s b)) (hl : (tab.hf s b).l = (tab.hf s a).l ∧ (tab.hf s b).w = (tab.hf s a).w)
    (h : pairOk tab.K (tab.hf s a) (tab.hf s b) fl (Plan.add (mix (Cross.mul t) (tab.al s) 5) l) (Plan.hp rows a b) d c1 c2 c3 = true) :
    PairGood tab rows sh0 sh1 (s, a, b, t) := by
  subst e; intro x x1 hx; exact pair_real ha.shape hb.shape hl.1 hl.2 h x1 hx

theorem g00 : HalfGood tab.K tab.R (tab.hf 0 0) := half_ok half00
theorem g10 : HalfGood tab.K tab.R (tab.hf 1 0) := half_ok half10
theorem g20 : HalfGood tab.K tab.R (tab.hf 2 0) := half_ok half20
theorem g21 : HalfGood tab.K tab.R (tab.hf 2 1) := half_ok half21
theorem g30 : HalfGood tab.K tab.R (tab.hf 3 0) := half_ok half30
theorem g31 : HalfGood tab.K tab.R (tab.hf 3 1) := half_ok half31
theorem g41 : HalfGood tab.K tab.R (tab.hf 4 1) := half_ok half41
theorem g51 : HalfGood tab.K tab.R (tab.hf 5 1) := half_ok half51

theorem band : ∀ q ∈ prs, (tab.hf q.1 q.2.1).l = lo 563 509 q.1 ∧ (tab.hf q.1 q.2.1).l + (tab.hf q.1 q.2.1).w = hi 744 q.1 := by decide +kernel
theorem band_eq : ∀ s : Fin 6, 2 ≤ s.val → s.val ≤ 3 → (tab.hf s 1).l = (tab.hf s 0).l ∧ (tab.hf s 1).w = (tab.hf s 0).w := by decide +kernel
theorem final : 6 * 223347074052 * 2^60 ≤ 10^9 * ((∑ t ∈ Finset.range 4, (Cross.N t : ℤ) * ∑ c ∈ Finset.range 5, (Cross.mul t c : ℤ) * Ck c) -
    3 * (4 * (Plan.hp rows 0 0).sum + 20 * (Plan.hp rows 1 1).sum)) := by decide +kernel

theorem cert : Cert tab rows Ck sh0 sh1 563 509 744 0.7627 0.1094 0.863 0.5255 (106928592 * 10^11) (483084711219513 * 10^4) where
  half := by
    intro q hq
    simp only [prs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> [exact g00; exact g10; exact g20; exact g21; exact g30; exact g31; exact g41; exact g51]
  band := band
  pair := by
    have p2 := pair_ok (t := 2) rfl g20 g21 (band_eq 2 (by decide) (by decide)) pair2
    have p3 := pair_ok (t := 2) rfl g30 g31 (band_eq 3 (by decide) (by decide)) pair3
    intro q hq
    simp only [prs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pair_ok rfl g00 g00 ⟨rfl, rfl⟩ pair0
    · exact pair_ok rfl g10 g10 ⟨rfl, rfl⟩ pair1
    · exact p2
    · exact pair_swap p2 (band_eq 2 (by decide) (by decide))
    · exact p3
    · exact pair_swap p3 (band_eq 3 (by decide) (by decide))
    · exact pair_ok rfl g41 g41 ⟨rfl, rfl⟩ pair4
    · exact pair_ok rfl g51 g51 ⟨rfl, rfl⟩ pair5
  cell := by
    intro q hq
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact key_ok cell0_001; exact key_ok cell1_022; exact key_ok cell1_023; exact key_ok cell1_033; exact key_ok cell2_122; exact key_ok cell2_123;
       exact key_ok cell2_133; exact key_ok cell3_224; exact key_ok cell3_225; exact key_ok cell3_234; exact key_ok cell3_235; exact key_ok cell3_334;
       exact key_ok cell3_335; exact key_ok cell4_444; exact key_ok cell4_445; exact key_ok cell4_455; exact key_ok cell4_555]
  c0 := by norm_num
  N0 := by norm_num
  M0 := by norm_num
  sh0 := by
    intro t
    have a : (tab.hf 0 0).l = 563 := (band (0, 0, 0, 0) (by decide)).1
    have b := (band (0, 0, 0, 0) (by decide)).2
    simp only [a, hi] at b
    have b : (tab.hf 0 0).w = 811 - 563 := by linarith
    simp only [sh0, Plan.ev_cons, Plan.ev_nil, loc, a, b]; push_cast; ring
  sh1 := by
    intro t
    have a : (tab.hf 1 0).l = 509 := (band (1, 0, 0, 1) (by decide)).1
    have b := (band (1, 0, 0, 1) (by decide)).2
    simp only [a, hi] at b
    have b : (tab.hf 1 0).w = 744 - 509 := by linarith
    simp only [sh1, Plan.ev_cons, Plan.ev_nil, loc, a, b]; push_cast; ring
  fin := final

end P24.Sep.CrossC
