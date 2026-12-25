import P24.SepCross

/-! The energy bound with two crossing arcs `01`, `23` from the checked data of a program (A52). -/

namespace P24.Cross
open Finset P24.Sep P24.Sep.Cross
open Plan (ev hp add cf)
open scoped RealInnerProductSpace
noncomputable section

/-! ## States of the pairs -/
/-- The state of a pair from its type and the side of `.45`. -/
def stN (t : ℕ) (b : Bool) : ℕ := bif Nat.ble t 1 then t else Nat.add (bif Nat.beq t 2 then 2 else 4) (bif b then 1 else 0)
/-- state, class of the first and of the second point, type -/
def prs : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (1, 0, 0, 1), (2, 0, 1, 2), (2, 1, 0, 2), (3, 0, 1, 2), (3, 1, 0, 2), (4, 1, 1, 3), (5, 1, 1, 3)]
/-- kind of the triple, classes of the points, states of the pairs -/
def cells : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0, 0, 0, 1), (1, 0, 0, 1, 0, 2, 2), (1, 0, 0, 1, 0, 2, 3), (1, 0, 0, 1, 0, 3, 3), (2, 0, 0, 1, 1, 2, 2),
   (2, 0, 0, 1, 1, 2, 3), (2, 0, 0, 1, 1, 3, 3), (3, 1, 0, 1, 2, 2, 4), (3, 1, 0, 1, 2, 2, 5), (3, 1, 0, 1, 2, 3, 4),
   (3, 1, 0, 1, 2, 3, 5), (3, 1, 0, 1, 3, 3, 4), (3, 1, 0, 1, 3, 3, 5), (4, 1, 1, 1, 4, 4, 4), (4, 1, 1, 1, 4, 4, 5),
   (4, 1, 1, 1, 4, 5, 5), (4, 1, 1, 1, 5, 5, 5)]

theorem prs_all : ∀ i j : Fin 24, i ≠ j → ∀ b : Bool, (stN (ty i j) b, ro i, ro j, ty i j) ∈ prs := by decide +kernel

def cl (i : ℕ) : ℕ := bif Nat.blt i 4 then i else 4
theorem cl_lt (i : ℕ) : cl i < 5 := by
  unfold cl; cases h : Nat.blt i 4
  · exact Nat.lt_succ_self 4
  · exact (Nat.blt_eq.mp h).trans (by decide)
theorem cl_ne {i j : Fin 24} (h : i ≠ j) : ¬(cl i = cl j ∧ cl i < 4) := by
  revert i j; decide +kernel
theorem ro_cl (i : Fin 24) : ro (cl i) = ro i := by revert i; decide +kernel
theorem ty_cl (i j : Fin 24) : ty (cl i) (cl j) = ty i j := by revert i j; decide +kernel
theorem kd_cl (i j k : Fin 24) : kd (cl i) (cl j) (cl k) = kd i j k := by
  have h : allN (fun i => allN (fun j => allN (fun k => Nat.beq (kd (cl i) (cl j) (cl k)) (kd i j k)) 24) 24) 24 = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (allN_ok (allN_ok (allN_ok h i i.isLt) j j.isLt) k k.isLt)
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cells_cl : ∀ i j k : Fin 5, ¬(i = j ∧ i.val < 4) → ¬(j = k ∧ j.val < 4) → ¬(k = i ∧ k.val < 4) → ∀ x y z : Bool,
    stN (ty i j) x ≤ stN (ty j k) y → stN (ty j k) y ≤ stN (ty k i) z →
      (kd i j k, ro i, ro j, ro k, stN (ty i j) x, stN (ty j k) y, stN (ty k i) z) ∈ cells := by decide +kernel
theorem cells_all {i j k : Fin 24} (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i) (x y z : Bool) (a : stN (ty i j) x ≤ stN (ty j k) y)
    (b : stN (ty j k) y ≤ stN (ty k i) z) :
    (kd i j k, ro i, ro j, ro k, stN (ty i j) x, stN (ty j k) y, stN (ty k i) z) ∈ cells := by
  have n : ∀ {i j : Fin 24}, i ≠ j → ¬((⟨cl i, cl_lt i⟩ : Fin 5) = ⟨cl j, cl_lt j⟩ ∧ cl i < 4) := fun h e => cl_ne h ⟨congrArg Fin.val e.1, e.2⟩
  have h := cells_cl ⟨cl i, cl_lt i⟩ ⟨cl j, cl_lt j⟩ ⟨cl k, cl_lt k⟩ (n h1) (n h2) (n h3) x y z
  dsimp only at h
  rw [ty_cl, ty_cl, ty_cl, kd_cl, ro_cl, ro_cl, ro_cl] at h
  exact h a b

/-! ## The data -/
def shl (s0 s1 : List ℤ) (s : ℕ) : List ℤ := match s with | 0 => s0 | 1 => s1 | _ => []

/-- The inequality of the pairs. -/
def PairGood (T : Table) (rows : List (List (List ℤ))) (s0 s1 : List ℤ) (q : ℕ × ℕ × ℕ × ℕ) : Prop := ∀ t : ℝ, t < 1 → InBand (T.hf q.1 q.2.1) t →
  ev (add (mix (mul q.2.2.2) (T.al q.1) 5) (shl s0 s1 q.1)) (loc (T.hf q.1 q.2.1) t) / 2^60 ≤
    cf t + (1 + t) * cf t * (Fv (T.hf q.1 q.2.1) t + Fv (T.hf q.1 q.2.2.1) t) / 2 -
      (diagR T.K T.R (T.hf q.1 q.2.1) t + diagR T.K T.R (T.hf q.1 q.2.2.1) t) / 2 - ev (hp rows q.2.1 q.2.2.1) t / 2^60
/-- The band of a state. -/
def lo (S A : ℤ) (s : ℕ) : ℤ := match s with | 0 => S | 1 => A | 2 => -1000 | 3 => 450 | 4 => -1000 | _ => 450
def hi (B : ℤ) (s : ℕ) : ℤ := match s with | 0 => 811 | 1 => B | 2 => 450 | 3 => 811 | 4 => 450 | _ => 811

structure Cert (T : Table) (rows : List (List (List ℤ))) (Ck : ℕ → ℤ) (s0 s1 : List ℤ) (S A B : ℤ) (p c lam m N M : ℝ) : Prop where
  half : ∀ q ∈ prs, HalfGood T.K T.R (T.hf q.1 q.2.1)
  band : ∀ q ∈ prs, (T.hf q.1 q.2.1).l = lo S A q.1 ∧ (T.hf q.1 q.2.1).l + (T.hf q.1 q.2.1).w = hi B q.1
  pair : ∀ q ∈ prs, PairGood T rows s0 s1 q
  cell : ∀ q ∈ cells, KeyOk T q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 (Ck q.1)
  c0 : 0 < c
  N0 : 0 ≤ N
  M0 : 0 ≤ M
  sh0 : ∀ t, ev s0 (loc (T.hf 0 0) t) = N * (4 * c * (t - p) + (t - p)^2)
  sh1 : ∀ t, ev s1 (loc (T.hf 1 0) t) = (M - N * (4 * c) * lam) * (t - m)
  fin : 6 * 223347074052 * 2^60 ≤ 10^9 * ((∑ t ∈ range 4, (Sep.Cross.N t : ℤ) * ∑ c ∈ range 5, (mul t c : ℤ) * Ck c) -
    3 * (4 * (hp rows 0 0).sum + 20 * (hp rows 1 1).sum))

theorem pair_swap {T : Table} {rows : List (List (List ℤ))} {s0 s1 : List ℤ} {s a b t : ℕ} (h : PairGood T rows s0 s1 (s, a, b, t))
    (e : (T.hf s b).l = (T.hf s a).l ∧ (T.hf s b).w = (T.hf s a).w) : PairGood T rows s0 s1 (s, b, a, t) := by
  intro x x1 hx
  have hx' : InBand (T.hf s a) x := by
    unfold InBand at hx ⊢; simp only at hx; rwa [e.1, e.2] at hx
  have k := h x x1 hx'
  simp only at k ⊢
  rw [loc_same e, Plan.hp_comm rows b a]
  linarith

section
variable {T : Table} {rows : List (List (List ℤ))} {Ck : ℕ → ℤ} {s0 s1 : List ℤ} {S A B : ℤ} {p c lam m N M : ℝ}

theorem sum_ro (f : ℕ → ℝ) : ∑ i : Fin 24, f (ro i) = 4 * f 0 + 20 * f 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (ro i)) 24]
  simp only [sum_range_succ, sum_range_zero, ro, Nat.blt, Nat.ble, cond_true, cond_false]
  ring

/-- The sum over the marked pairs. -/
theorem S2_mark (g : Fin 24 → Fin 24 → ℝ) (h : ∀ i j : Fin 24, i ≠ j → 2 ≤ ty i j → g i j = 0) (s : ∀ i j, g j i = g i j) :
    S2 g = 2 * (g 0 2 + g 0 3 + g 1 2 + g 1 3) + 2 * (g 0 1 + g 2 3) := by
  have t : ∀ i j : Fin 24, i ≠ j → ¬(i ∈ ({0, 1, 2, 3} : Finset (Fin 24)) ∧ j ∈ ({0, 1, 2, 3} : Finset (Fin 24))) → 2 ≤ ty i j := by decide +kernel
  have z : ∀ i j : Fin 24, ¬(i ∈ ({0, 1, 2, 3} : Finset (Fin 24)) ∧ j ∈ ({0, 1, 2, 3} : Finset (Fin 24))) → (if i ≠ j then g i j else 0) = 0 :=
    fun i j n => by
      split_ifs with e
      · exact h i j e (t i j e n)
      · rfl
  unfold S2
  rw [← sum_subset (subset_univ ({0, 1, 2, 3} : Finset (Fin 24))) (fun i _ hi => sum_eq_zero fun j _ => z i j fun e => hi e.1)]
  have r : ∀ i : Fin 24, ∑ j, (if i ≠ j then g i j else 0) = ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 24)), (if i ≠ j then g i j else 0) := fun i =>
    (sum_subset (subset_univ _) (fun j _ hj => z i j fun e => hj e.2)).symm
  simp_rw [r]
  have q : ∀ f : Fin 24 → ℝ, ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 24)), f i = f 0 + f 1 + f 2 + f 3 := fun f => by
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  simp_rw [q]
  rw [if_neg (by decide : ¬((0 : Fin 24) ≠ 0)), if_neg (by decide : ¬((1 : Fin 24) ≠ 1)), if_neg (by decide : ¬((2 : Fin 24) ≠ 2)),
    if_neg (by decide : ¬((3 : Fin 24) ≠ 3)), if_pos (by decide : (0 : Fin 24) ≠ 1), if_pos (by decide : (0 : Fin 24) ≠ 2),
    if_pos (by decide : (0 : Fin 24) ≠ 3), if_pos (by decide : (1 : Fin 24) ≠ 0), if_pos (by decide : (1 : Fin 24) ≠ 2),
    if_pos (by decide : (1 : Fin 24) ≠ 3), if_pos (by decide : (2 : Fin 24) ≠ 0), if_pos (by decide : (2 : Fin 24) ≠ 1),
    if_pos (by decide : (2 : Fin 24) ≠ 3), if_pos (by decide : (3 : Fin 24) ≠ 0), if_pos (by decide : (3 : Fin 24) ≠ 1),
    if_pos (by decide : (3 : Fin 24) ≠ 2), s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3]
  ring

theorem Cert.run (C : Cert T rows Ck s0 s1 S A B p c lam m N M) {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (h0 : ∀ i j : Fin 24, ty i j = 0 → (S : ℝ) ≤ 1000 * tt Y i j) (h1 : ∀ i j : Fin 24, i ≠ j → ty i j = 1 → (A : ℝ) ≤ 1000 * tt Y i j ∧ 1000 * tt Y i j ≤ B)
    (h2 : ∀ i j, i ≠ j → tt Y i j ≤ 0.811) (hd : 2 * m ≤ tt Y 0 1 + tt Y 2 3)
    (hg : 0 ≤ Arc.penalty p c (tt Y 0 2) + Arc.penalty p c (tt Y 0 3) + Arc.penalty p c (tt Y 1 2) + Arc.penalty p c (tt Y 1 3) -
      lam * (tt Y 0 1 + tt Y 2 3 - 2 * m)) : U ≤ energy Y := by
  let b : Fin 24 → Fin 24 → Bool := fun i j => decide (0.45 < tt Y i j)
  let st : Fin 24 → Fin 24 → ℕ := fun i j => stN (ty i j) (b i j)
  let sh : Fin 24 → Fin 24 → ℝ := fun i j => ev (shl s0 s1 (st i j)) (loc (T.hf (st i j) (ro i)) (tt Y i j)) / 2^60
  have bs : ∀ i j, b j i = b i j := fun i j => by simp only [b, tt_symm (Y := Y) i j]
  have ts : ∀ i j : Fin 24, ty j i = ty i j := typing.tsymm
  have ss : ∀ i j, st j i = st i j := fun i j => by simp only [st, bs i j, ts i j]
  have mem : ∀ i j : Fin 24, i ≠ j → (st i j, ro i, ro j, ty i j) ∈ prs := fun i j h => prs_all i j h (b i j)
  have mem' : ∀ i j : Fin 24, i ≠ j → (st i j, ro j, ro i, ty i j) ∈ prs := fun i j h => by
    have := mem j i h.symm; rwa [ss i j, ts i j] at this
  have hl : ∀ i j : Fin 24, i ≠ j → (T.hf (st i j) (ro j)).l = (T.hf (st i j) (ro i)).l ∧ (T.hf (st i j) (ro j)).w = (T.hf (st i j) (ro i)).w := fun i j h => by
    have a := C.band _ (mem i j h); have a' := C.band _ (mem' i j h)
    simp only at a a'
    exact ⟨a'.1.trans a.1.symm, by linarith [a.1, a.2, a'.1, a'.2]⟩
  have low : ∀ i j, -1 ≤ tt Y i j := fun i j => by
    have := abs_real_inner_le_norm (Y i) (Y j)
    rw [ha.2 i, ha.2 j, one_mul] at this
    exact (abs_le.mp this).1
  have hb : ∀ i j : Fin 24, i ≠ j → InBand (T.hf (st i j) (ro i)) (tt Y i j) := fun i j h => by
    have a := C.band _ (mem i j h)
    simp only at a
    have t3 : ty i j < 4 := typing.ty_lt i j h
    have e : (lo S A (st i j) : ℝ) ≤ 1000 * tt Y i j ∧ 1000 * tt Y i j ≤ (hi B (st i j) : ℝ) := by
      have l := low i j; have u := h2 i j h
      have cs : ty i j = 0 ∨ ty i j = 1 ∨ ty i j = 2 ∨ ty i j = 3 := by omega
      rcases cs with e | e | e | e
      · simp only [st, e]
        exact ⟨h0 i j e, by show _ ≤ (((811:ℤ)):ℝ); push_cast; linarith⟩
      · simp only [st, e]
        exact h1 i j h e
      · simp only [st, e]
        by_cases g : 0.45 < tt Y i j
        · rw [show b i j = true from decide_eq_true g]
          exact ⟨by show (((450:ℤ)):ℝ) ≤ _; push_cast; linarith, by show _ ≤ (((811:ℤ)):ℝ); push_cast; linarith⟩
        · rw [show b i j = false from decide_eq_false g]
          exact ⟨by show (((-1000:ℤ)):ℝ) ≤ _; push_cast; linarith, by show _ ≤ (((450:ℤ)):ℝ); push_cast; linarith⟩
      · simp only [st, e]
        by_cases g : 0.45 < tt Y i j
        · rw [show b i j = true from decide_eq_true g]
          exact ⟨by show (((450:ℤ)):ℝ) ≤ _; push_cast; linarith, by show _ ≤ (((811:ℤ)):ℝ); push_cast; linarith⟩
        · rw [show b i j = false from decide_eq_false g]
          exact ⟨by show (((-1000:ℤ)):ℝ) ≤ _; push_cast; linarith, by show _ ≤ (((450:ℤ)):ℝ); push_cast; linarith⟩
    refine ⟨by rw [a.1]; exact e.1, ?_⟩
    have := a.2
    have : ((T.hf (st i j) (ro i)).l : ℝ) + (T.hf (st i j) (ro i)).w = hi B (st i j) := by exact_mod_cast this
    rw [this]; exact e.2
  have main := typed ha hs T typing rows Ck st sh ss (fun i j h => C.half _ (mem i j h)) hb hl
    (fun i j k x y z u v => C.cell _ (cells_all x y z (b i j) (b j k) (b k i) u v))
    (fun i j h => by
      have k := C.pair _ (mem i j h) (tt Y i j) (tt_lt ha h) (hb i j h)
      refine le_trans (le_of_eq ?_) k
      simp only [Plan.ev_add, add_div, sh])
  have ssh : ∀ i j, sh j i = sh i j := fun i j => by
    by_cases h : i = j
    · rw [h]
    · simp only [sh, ss i j, tt_symm (Y := Y) i j]
      rw [loc_same (hl i j h)]
  have zero : ∀ i j : Fin 24, i ≠ j → 2 ≤ ty i j → sh i j = 0 := fun i j h e => by
    have t3 : ty i j < 4 := typing.ty_lt i j h
    have cs : ty i j = 2 ∨ ty i j = 3 := by omega
    have : 2 ≤ st i j := by
      rcases cs with e | e <;> simp only [st, e] <;> cases b i j <;> decide
    have k : shl s0 s1 (st i j) = [] := by
      obtain ⟨n, hn⟩ : ∃ n, st i j = n + 2 := ⟨st i j - 2, by omega⟩
      rw [hn]; rfl
    simp only [sh]; rw [k]; simp
  have sN : ∀ i j : Fin 24, st i j = 0 → ro i = 0 → sh i j = N * (4 * c * (tt Y i j - p) + (tt Y i j - p)^2) / 2^60 := fun i j e r => by
    simp only [sh]; rw [e, r]; exact congrArg (· / 2^60) (C.sh0 _)
  have sM : ∀ i j : Fin 24, st i j = 1 → ro i = 0 → sh i j = (M - N * (4 * c) * lam) * (tt Y i j - m) / 2^60 := fun i j e r => by
    simp only [sh]; rw [e, r]; exact congrArg (· / 2^60) (C.sh1 _)
  have pos : 0 ≤ S2 sh := by
    rw [S2_mark sh zero ssh, sN 0 2 rfl rfl, sN 0 3 rfl rfl, sN 1 2 rfl rfl, sN 1 3 rfl rfl, sM 0 1 rfl rfl, sM 2 3 rfl rfl]
    have c0 := C.c0
    have pen : ∀ t, 4 * c * (t - p) + (t - p)^2 = 4 * c * Arc.penalty p c t := fun t => by
      unfold Arc.penalty; field_simp
    rw [pen, pen, pen, pen]
    have x := mul_nonneg (mul_nonneg C.N0 (by linarith : 0 ≤ 4 * c)) hg
    have y := mul_nonneg C.M0 (sub_nonneg.mpr hd)
    have : 0 ≤ (N * (4 * c) * (Arc.penalty p c (tt Y 0 2) + Arc.penalty p c (tt Y 0 3) + Arc.penalty p c (tt Y 1 2) + Arc.penalty p c (tt Y 1 3) -
      lam * (tt Y 0 1 + tt Y 2 3 - 2 * m)) + M * (tt Y 0 1 + tt Y 2 3 - 2 * m)) / 2^60 := div_nonneg (add_nonneg x y) (by positivity)
    linarith
  rw [sum_ro (fun r => ((hp rows r r).sum : ℝ))] at main
  have f := C.fin
  have f' : (6 * 223347074052 * 2^60 : ℝ) ≤ 10^9 * (((∑ t ∈ range 4, (Sep.Cross.N t : ℤ) * ∑ c ∈ range 5, (mul t c : ℤ) * Ck c : ℤ) : ℝ) -
    3 * (4 * ((hp rows 0 0).sum : ℝ) + 20 * ((hp rows 1 1).sum : ℝ))) := by exact_mod_cast f
  unfold U
  have g : (6 * 223347074052 / 10^9 : ℝ) ≤ (((∑ t ∈ range 4, (Sep.Cross.N t : ℤ) * ∑ c ∈ range 5, (mul t c : ℤ) * Ck c : ℤ) : ℝ) -
    3 * (4 * ((hp rows 0 0).sum : ℝ) + 20 * ((hp rows 1 1).sum : ℝ))) / 2^60 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [sub_div] at g
  norm_num at g ⊢
  norm_num at main
  linarith
end

end
end P24.Cross
