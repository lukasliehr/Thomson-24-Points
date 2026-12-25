import P24.SepFarPair0
import P24.SepFarPair1
import P24.SepFarCell0
import P24.SepFarCell1
import P24.SepFarCell2
import P24.SepFarCell3
import P24.Interface

/-! All products are less than `.87` and one is at least `.811`: the energy is greater than `U`. -/
noncomputable section
namespace P24.Sep.Far
open Finset Mark
open Plan (Poly ev hp cf)

def bnd (t : ℝ) : ℕ := if t ≤ 0.25 then 0 else if t ≤ 0.7 then 1 else 2
/-- The state of a pair. -/
def st (Z : Config) (i j : Fin 24) : ℕ := if ty i j = 0 then 0 else if ty i j = 1 then 1 + bnd (tt Z i j) else 4 + bnd (tt Z i j)
def InS (t s : ℕ) : Prop := (t = 0 ∧ s = 0) ∨ (t = 1 ∧ 1 ≤ s ∧ s ≤ 3) ∨ (t = 2 ∧ 4 ≤ s ∧ s ≤ 6)

theorem key0 (s2 s3 : ℕ) (h1 : 1 ≤ s2) (h2 : s2 ≤ s3) (h3 : s3 ≤ 3) : KeyOk tab 0 0 0 1 0 s2 s3 (Ck 0) := by
  have : s2 ≤ 3 := h2.trans h3
  interval_cases s2 <;> interval_cases s3
  exacts [key_ok cell0_011, key_ok cell0_012, key_ok cell0_013, key_ok cell0_022, key_ok cell0_023, key_ok cell0_033]
theorem key1 (s1 s2 s3 : ℕ) (h1 : 1 ≤ s1) (h2 : s1 ≤ s2) (h3 : s2 ≤ 3) (h4 : 4 ≤ s3) (h5 : s3 ≤ 6) : KeyOk tab 1 1 0 1 s1 s2 s3 (Ck 1) := by
  have : s1 ≤ 3 := h2.trans h3
  interval_cases s1 <;> interval_cases s2 <;> interval_cases s3
  exacts [key_ok cell1_114, key_ok cell1_115, key_ok cell1_116, key_ok cell1_124, key_ok cell1_125, key_ok cell1_126, key_ok cell1_134, key_ok cell1_135, key_ok cell1_136, key_ok cell1_224, key_ok cell1_225, key_ok cell1_226, key_ok cell1_234, key_ok cell1_235, key_ok cell1_236, key_ok cell1_334, key_ok cell1_335, key_ok cell1_336]
theorem key2 (s1 s2 s3 : ℕ) (h1 : 4 ≤ s1) (h2 : s1 ≤ s2) (h3 : s2 ≤ s3) (h5 : s3 ≤ 6) : KeyOk tab 2 1 1 1 s1 s2 s3 (Ck 2) := by
  have a : s2 ≤ 6 := h3.trans h5
  have : s1 ≤ 6 := h2.trans a
  interval_cases s1 <;> interval_cases s2 <;> interval_cases s3
  exacts [key_ok cell2_444, key_ok cell2_445, key_ok cell2_446, key_ok cell2_455, key_ok cell2_456, key_ok cell2_466, key_ok cell2_555, key_ok cell2_556, key_ok cell2_566, key_ok cell2_666]

theorem keys {ri rj rk s1 s2 s3 : ℕ} (a1 : ri < 2) (a2 : rj < 2) (a3 : rk < 2) (h : 1 ≤ ri + rj + rk) (c1 : InS (ri+rj) s1) (c2 : InS (rj+rk) s2) (c3 : InS (rk+ri) s3)
    (o1 : s1 ≤ s2) (o2 : s2 ≤ s3) : KeyOk tab (ri+rj+rk-1) ri rj rk s1 s2 s3 (Ck (ri+rj+rk-1)) := by
  unfold InS at c1 c2 c3
  have : (ri = 0 ∧ rj = 0 ∧ rk = 1 ∧ s1 = 0 ∧ 1 ≤ s2 ∧ s3 ≤ 3) ∨ (ri = 1 ∧ rj = 0 ∧ rk = 1 ∧ 1 ≤ s1 ∧ s2 ≤ 3 ∧ 4 ≤ s3 ∧ s3 ≤ 6) ∨ (ri = 1 ∧ rj = 1 ∧ rk = 1 ∧ 4 ≤ s1 ∧ s3 ≤ 6) := by omega
  clear c1 c2 c3 h a1 a2 a3
  rcases this with ⟨rfl, rfl, rfl, rfl, b1, b2⟩ | ⟨rfl, rfl, rfl, b1, b2, b3, b4⟩ | ⟨rfl, rfl, rfl, b1, b2⟩
  · exact key0 _ _ b1 o2 b2
  · exact key1 _ _ _ b1 o1 b2 b3 b4
  · exact key2 _ _ _ b1 o1 o2 b2

theorem good_of {h : Half} {d : ℤ} {c1 c2 c3 c4 c5 : List ℤ} (ck : (shapeOk 5 13 h && halfOk h d c1 c2 c3 c4 c5) = true) : HalfGood 5 13 h := by
  rw [Bool.and_eq_true] at ck
  exact half_good ck.1 ck.2

def PairP (s a b : ℕ) : Prop := ∀ t, t < 1 → InBand (tab.hf s a) t → ev (mix (mul (a+b)) (tab.al s) 3) (loc (tab.hf s a) t) / 2^60 ≤
  cf t + (1 + t) * cf t * (Fv (tab.hf s a) t + Fv (tab.hf s b) t) / 2 - (diagR 5 13 (tab.hf s a) t + diagR 5 13 (tab.hf s b) t) / 2 - ev (hp rows a b) t / 2^60

theorem pair_of {s a b : ℕ} {fl : Poly} {d : ℤ} {c1 c2 c3 : List ℤ} (ha : HalfGood 5 13 (tab.hf s a)) (hb : HalfGood 5 13 (tab.hf s b))
    (el : (tab.hf s b).l = (tab.hf s a).l) (ew : (tab.hf s b).w = (tab.hf s a).w)
    (ck : pairOk 5 (tab.hf s a) (tab.hf s b) fl (Plan.add (mix (mul (a+b)) (tab.al s) 3) []) (hp rows a b) d c1 c2 c3 = true) : PairP s a b := fun t t1 ht => by
  have k := pair_real ha.shape hb.shape el ew ck t1 ht
  rw [Plan.ev_add, Plan.ev_nil, add_zero] at k
  exact k

theorem PairP.symm {s a b : ℕ} (el : (tab.hf s b).l = (tab.hf s a).l) (ew : (tab.hf s b).w = (tab.hf s a).w) (h : PairP s a b) : PairP s b a := fun t t1 ht => by
  have k := h t t1 (by unfold InBand at ht ⊢; rwa [el, ew] at ht)
  have e : loc (tab.hf s b) t = loc (tab.hf s a) t := by unfold loc; rw [el, ew]
  rw [e, add_comm b a, Plan.hp_comm]
  linarith

theorem halves_ok {r r' s : ℕ} (h : r < 2) (h' : r' < 2) (c : InS (r+r') s) : HalfGood 5 13 (tab.hf s r) ∧ PairP s r r' ∧
    (tab.hf s r').l = (tab.hf s r).l ∧ (tab.hf s r').w = (tab.hf s r).w := by
  have g0 := good_of half00
  have g1 := good_of half10
  have g2 := good_of half11
  have g3 := good_of half20
  have g4 := good_of half21
  have g5 := good_of half30
  have g6 := good_of half31
  have g7 := good_of half41
  have g8 := good_of half51
  have g9 := good_of half61
  unfold InS at c
  have : (r = 0 ∧ r' = 0 ∧ s = 0) ∨ (r = 0 ∧ r' = 1 ∧ (s = 1 ∨ s = 2 ∨ s = 3)) ∨ (r = 1 ∧ r' = 0 ∧ (s = 1 ∨ s = 2 ∨ s = 3)) ∨ (r = 1 ∧ r' = 1 ∧ (s = 4 ∨ s = 5 ∨ s = 6)) := by omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩
  · exact ⟨g0, pair_of g0 g0 rfl rfl pair0, rfl, rfl⟩
  · exact ⟨g1, pair_of g1 g2 rfl rfl pair1, rfl, rfl⟩
  · exact ⟨g3, pair_of g3 g4 rfl rfl pair2, rfl, rfl⟩
  · exact ⟨g5, pair_of g5 g6 rfl rfl pair3, rfl, rfl⟩
  · exact ⟨g2, (pair_of g1 g2 rfl rfl pair1).symm rfl rfl, rfl, rfl⟩
  · exact ⟨g4, (pair_of g3 g4 rfl rfl pair2).symm rfl rfl, rfl, rfl⟩
  · exact ⟨g6, (pair_of g5 g6 rfl rfl pair3).symm rfl rfl, rfl, rfl⟩
  · exact ⟨g7, pair_of g7 g7 rfl rfl pair4, rfl, rfl⟩
  · exact ⟨g8, pair_of g8 g8 rfl rfl pair5, rfl, rfl⟩
  · exact ⟨g9, pair_of g9 g9 rfl rfl pair6, rfl, rfl⟩

theorem ro_lt (i : ℕ) : ro i < 2 := by unfold ro; cases Nat.blt i 2 <;> simp
theorem st_in (Z : Config) (i j : Fin 24) : InS (ro i + ro j) (st Z i j) := by
  have a := ro_lt i
  have b := ro_lt j
  have c : bnd (tt Z i j) < 3 := by unfold bnd; split_ifs <;> simp
  have t : ty i j = ro i + ro j := rfl
  unfold st InS
  rw [t]
  split_ifs <;> omega

theorem marked_two (i j k : Fin 24) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i) : 1 ≤ ro i + ro j + ro k := by
  have : ∀ i j k : Fin 24, i ≠ j → j ≠ k → k ≠ i → 1 ≤ ro i + ro j + ro k := by decide +kernel
  exact this i j k h1 h2 h3

theorem sum_ro (g : ℕ → ℝ) : ∑ i : Fin 24, g (ro i) = 2 * g 0 + 22 * g 1 := by
  have e : ∀ i : ℕ, ro i = if i < 2 then 0 else 1 := fun i => by
    by_cases h : i < 2
    · rw [if_pos h, ro, Nat.blt_eq.mpr h]; rfl
    · rw [if_neg h, ro, Bool.eq_false_iff.mpr fun a => h (Nat.blt_eq.mp a)]; rfl
  rw [Fin.sum_univ_eq_sum_range (fun i => g (ro i)) 24]
  simp only [e, sum_range_succ, sum_range_zero]
  norm_num
  ring

theorem total : 3 * 446694148104 * 2^60 ≤ 10^9 * ((∑ t ∈ range 3, (N t : ℤ) * ∑ c ∈ range 3, (mul t c : ℤ) * Ck c) - 3 * (2 * (hp rows 0 0).sum + 22 * (hp rows 1 1).sum)) := by decide +kernel

/-- The bound for a configuration whose first two points have the largest product. -/
theorem bound {Z : Config} (ha : admissible Z) (hs : stationary Z) (h1 : 0.811 ≤ tt Z 0 1) (h2 : ∀ i j, i ≠ j → tt Z i j ≤ 0.87) : U ≤ energy Z := by
  have low : ∀ i j, -1 ≤ tt Z i j := fun i j => by
    have := abs_real_inner_le_norm (Z i) (Z j)
    rw [ha.2, ha.2, mul_one] at this
    exact (abs_le.mp this).1
  have m0 : ∀ i j : Fin 24, i ≠ j → ty i j = 0 → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide +kernel
  have hb : ∀ i j, i ≠ j → InBand (tab.hf (st Z i j) (ro i)) (tt Z i j) := fun i j h => by
    have l := low i j
    have u := h2 i j h
    have c := st_in Z i j
    have L : ∀ r, r < 2 → (tab.hf 0 0).l = 811 ∧ (tab.hf 0 0).w = 59 ∧ ((r = 0 ∨ r = 1) → (tab.hf 1 r).l = -1000 ∧ (tab.hf 1 r).w = 1250 ∧ (tab.hf 2 r).l = 250 ∧ (tab.hf 2 r).w = 450 ∧
        (tab.hf 3 r).l = 700 ∧ (tab.hf 3 r).w = 170) ∧ (tab.hf 4 1).l = -1000 ∧ (tab.hf 4 1).w = 1250 ∧ (tab.hf 5 1).l = 250 ∧ (tab.hf 5 1).w = 450 ∧ (tab.hf 6 1).l = 700 ∧ (tab.hf 6 1).w = 170 := by
      intro r hr
      refine ⟨rfl, rfl, fun e => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases e with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have L := L (ro i) (ro_lt i)
    have r1 := ro_lt i
    have r2 := ro_lt j
    have t : ty i j = ro i + ro j := rfl
    by_cases e0 : ty i j = 0
    · have r : ro i = 0 := by omega
      have e : 0.811 ≤ tt Z i j := by
        rcases m0 i j h e0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · rw [tt_symm]; exact h1
      rw [show st Z i j = 0 by unfold st; rw [if_pos e0], r]
      unfold InBand; rw [L.1, L.2.1]; constructor <;> push_cast <;> linarith
    · by_cases e1 : ty i j = 1
      · have L := L.2.2.1 (by omega)
        rw [show st Z i j = 1 + bnd (tt Z i j) by unfold st; rw [if_neg e0, if_pos e1]]
        unfold InBand bnd
        split_ifs with q1 q2
        · rw [L.1, L.2.1]; constructor <;> push_cast <;> linarith
        · rw [L.2.2.1, L.2.2.2.1]; push Not at q1; constructor <;> push_cast <;> linarith
        · rw [L.2.2.2.2.1, L.2.2.2.2.2]; push Not at q2; constructor <;> push_cast <;> linarith
      · have r : ro i = 1 := by omega
        have L := L.2.2.2
        rw [show st Z i j = 4 + bnd (tt Z i j) by unfold st; rw [if_neg e0, if_neg e1], r]
        unfold InBand bnd
        split_ifs with q1 q2
        · rw [L.1, L.2.1]; constructor <;> push_cast <;> linarith
        · rw [L.2.2.1, L.2.2.2.1]; push Not at q1; constructor <;> push_cast <;> linarith
        · rw [L.2.2.2.2.1, L.2.2.2.2.2]; push Not at q2; constructor <;> push_cast <;> linarith
  have H := fun i j : Fin 24 => halves_ok (ro_lt i) (ro_lt j) (st_in Z i j)
  have k := typed (Y := Z) ha hs tab typing rows Ck (st Z) (fun _ _ => 0) (fun i j => by unfold st; rw [typing.tsymm, tt_symm])
    (fun i j _ => (H i j).1) hb (fun i j _ => (H i j).2.2)
    (fun i j k a b c o1 o2 => by
      have x := st_in Z k i
      exact keys (ro_lt i) (ro_lt j) (ro_lt k) (marked_two i j k a b c) (st_in Z i j) (st_in Z j k) x o1 o2)
    (fun i j h => by
      rw [add_zero]
      exact (H i j).2.1 _ (tt_lt ha h) (hb i j h))
  have z : S2 (fun _ _ : Fin 24 => (0:ℝ)) = 0 := by simp [S2]
  rw [z, sum_ro (fun r => ((hp rows r r).sum : ℝ))] at k
  have t : (3 * 446694148104 * 2^60 : ℝ) ≤ 10^9 * (((∑ t ∈ range 3, (N t : ℤ) * ∑ c ∈ range 3, (mul t c : ℤ) * Ck c : ℤ) : ℝ) - 3 * (2 * ((hp rows 0 0).sum : ℝ) + 22 * ((hp rows 1 1).sum : ℝ))) := by
    have t := total
    generalize (∑ t ∈ range 3, (N t : ℤ) * ∑ c ∈ range 3, (mul t c : ℤ) * Ck c) = A at t ⊢
    generalize (hp rows 0 0).sum = B at t ⊢
    generalize (hp rows 1 1).sum = D at t ⊢
    exact_mod_cast t
  unfold U
  rw [mul_zero, add_zero, ← sub_div, div_le_iff₀ (by positivity)] at k
  linarith

end P24.Sep.Far
