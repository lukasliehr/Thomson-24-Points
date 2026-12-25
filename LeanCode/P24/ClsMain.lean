import P24.ClsLab
import P24.ClsVert
import P24.WalkDel
import P24.WalkPerm
import T24.Classes
/-! # Two or more vertices of degree 7 (A34) -/
namespace P24.Class
open Finset P24.Walk P24.Hull24
noncomputable section
theorem and_ne {x y : ℕ} (h : T24.ifz x 0 y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := ifz_ne' h
/-! ### No forbidden window -/
section
variable {T : AdjTable} (A : Adm T) (nl : ¬Listed T) {c : T24.Cls} (hM : c.M = pats T) {a : Vertex → ℕ} (L : Lab T c a)
include A nl hM L
theorem clean_of (nz : ∀ i, T24.nd c.n4 c.n7 (dgr T i) ≠ 0) (v b p q : Vertex) (vb : T v b = true) (pq : p ≠ q) (com : hood T v ∩ hood T b = {p, q}) :
    Clean c (a v) (a p) (a b) (a q) := by
  have m := A.mesh
  have hp : p ∈ hood T v ∩ hood T b := by rw [com]; simp
  have hq : q ∈ hood T v ∩ hood T b := by rw [com]; simp
  rw [mem_inter, hood_mem, hood_mem] at hp hq
  have o := L.one v; have o' := L.one b
  unfold Clean T24.bad1
  rw [L.dg, L.dg, L.dg, L.dg, ifz_ite, if_neg (nz b)]
  simp only [eqn_val, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  have four (x y : Vertex) (h : T x y = true) (h4 : dgr T x = 4) : dgr T y ≠ 4 := A.four x y h h4
  have e1 : (if dgr T b = 4 then 1 else 0) * ((if dgr T v = 4 then 1 else 0) + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) = 0 := by
    by_cases h : dgr T b = 4
    · rw [if_neg (four b v ((m.sym _ _).trans vb) h), if_neg (four b p hp.2 h), if_neg (four b q hq.2 h)]; simp
    · rw [if_neg h, zero_mul]
  have e2 : (if T24.nib4 c.fls (a v) = 1 then 1 else 0) * (if dgr T b = 7 then 1 else 0) = 0 := by
    by_cases h : T24.nib4 c.fls (a v) = 1
    · rw [if_neg (o h b vb), mul_zero]
    · rw [if_neg h, zero_mul]
  have e3 : (if T24.nib4 c.fls (a b) = 1 then 1 else 0) * ((if dgr T v = 7 then 1 else 0) + ((if dgr T p = 7 then 1 else 0) + if dgr T q = 7 then 1 else 0)) = 0 := by
    by_cases h : T24.nib4 c.fls (a b) = 1
    · rw [if_neg (o' h v ((m.sym _ _).trans vb)), if_neg (o' h p hp.2), if_neg (o' h q hq.2)]; simp
    · rw [if_neg h, zero_mul]
  have e4 : (if dgr T v = 5 then 1 else 0) * (if dgr T b = 5 then 1 else 0) * T24.has c.M (36 + T24.prd (dgr T p) (dgr T q)) = 0 := by
    by_cases h : dgr T v = 5
    · by_cases k : dgr T b = 5
      · have : T24.has c.M (36 + T24.prd (dgr T p) (dgr T q)) = 0 := by
          by_contra no; rw [hM] at no
          exact nl (.inr (.inl ⟨v, b, p, q, vb, h, k, pq, com, no⟩))
        rw [this, mul_zero]
      · rw [if_neg k, mul_zero, zero_mul]
    · rw [if_neg h, zero_mul, zero_mul]
  have e5 : (if dgr T v = 7 then 1 else 0) * (if dgr T b = 7 then 1 else 0) * T24.ifz ((dgr T p - 5) + (dgr T q - 5)) 1 0 *
      T24.has c.M (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) = 0 := by
    by_cases h : dgr T v = 7
    · by_cases k : dgr T b = 7
      · rw [ifz_ite]
        by_cases l : (dgr T p - 5) + (dgr T q - 5) = 0
        · have : T24.has c.M (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) = 0 := by
            by_contra no; rw [hM] at no
            exact nl (.inr (.inr ⟨v, b, p, q, vb, h, k, pq, com, by change dgr T p ≤ 5; omega, by change dgr T q ≤ 5; omega, no⟩))
          rw [this, mul_zero]
        · rw [if_neg l, mul_zero, zero_mul]
      · rw [if_neg k, mul_zero, zero_mul, zero_mul]
    · rw [if_neg h, zero_mul, zero_mul, zero_mul]
  rw [e1, e2, e3, e4, e5]
omit A L in
theorem del_of (v : Vertex) (f : Fin 4 → Vertex) (C : Cyc T v 4 f) (dv : dgr T v = 4) :
    T24.has c.M (6 * T24.prd (dgr T (f 0)) (dgr T (f 2)) + T24.prd (dgr T (f 1)) (dgr T (f 3))) = 0 ∧
    T24.has c.M (6 * T24.prd (dgr T (f 1)) (dgr T (f 3)) + T24.prd (dgr T (f 0)) (dgr T (f 2))) = 0 := by
  have n (i j : Fin 4) (h : ¬(j = i - 1 ∨ j = i + 1)) : T (f i) (f j) = false := by rw [← Bool.not_eq_true, C.adj]; exact h
  have ne (i j : Fin 4) (h : i ≠ j) : f i ≠ f j := fun e => h (C.inj e)
  have im : hood T v = {f 0, f 2, f 1, f 3} := by
    rw [C.hood_eq]; ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Fin.exists_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i; exacts [.inl rfl, .inr (.inr (.inl rfl)), .inr (.inl rfl), .inr (.inr (.inr rfl))]
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
  have im' : hood T v = {f 1, f 3, f 0, f 2} := by rw [im]; ext x; simp only [mem_insert, mem_singleton]; tauto
  rw [hM]
  constructor
  · by_contra no
    exact nl (.inl ⟨v, f 0, f 2, f 1, f 3, im, dv, ne _ _ (by decide), ne _ _ (by decide), n _ _ (by decide), n _ _ (by decide), no⟩)
  · by_contra no
    exact nl (.inl ⟨v, f 1, f 3, f 0, f 2, im', dv, ne _ _ (by decide), ne _ _ (by decide), n _ _ (by decide), n _ _ (by decide), no⟩)
end
/-! ### The sum over the vertices -/
theorem qq_sum {T : AdjTable} (m : Mesh T) (c : T24.Cls) (a : Vertex → ℕ) : ∑ v, ∑ b ∈ hood T v, QQ T c a v b = 0 := by
  have an (v b : Vertex) : QQ T c a v b = -QQ T c a b v := by
    unfold QQ; rw [inter_comm (hood T v), ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    split
    · rfl
    · exact pot_anti _ _ _ _ _
  have on (v : Vertex) (f : Vertex → ℤ) : ∑ b ∈ hood T v, f b = ∑ b, if T v b = true then f b else 0 := by
    rw [← sum_filter]; rfl
  have h : ∑ v, ∑ b ∈ hood T v, QQ T c a v b = -∑ v, ∑ b ∈ hood T v, QQ T c a v b := by
    simp only [on]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [m.sym b v, an b v]; split <;> simp
  linarith
theorem s77_sum {T : AdjTable} (m : Mesh T) {c : T24.Cls} {a : Vertex → ℕ} (dg : ∀ i, T24.nib4 c.dgs (a i) = dgr T i) :
    ∑ v, ∑ b ∈ hood T v, (s77 c (a v) (a b) : ℤ) = 2 * e77 T := by
  have h := e77_two m.sym m.loop
  have : ∑ v, ∑ b ∈ hood T v, s77 c (a v) (a b) = (p77 T).card := by
    unfold p77
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    unfold hood; rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    unfold s77; rw [dg, dg]
    by_cases h : T v b = true <;> simp [h]
  rw [h] at this
  exact_mod_cast this
/-- the score of a graph without a pattern is at least the threshold -/
theorem total_ge {T : AdjTable} (A : Adm T) {c : T24.Cls} {a : Vertex → ℕ} (L : Lab T c a) (H : Fit T c a) (h4 : c.n4 = num T 4) (h7 : c.n7 = num T 7)
    (he : (2 * (e77 T : ℤ)) * ((c.em : ℤ) - c.ep) = 2 * c.e * ((c.em : ℤ) - c.ep)) : (c.th : ℤ) ≤ total T (PP c a) (FF c a) := by
  have m := A.mesh
  have t := total_share A (PP c a) (FF c a)
  have s : ∑ v, (2 * ((T24.l48 c.dl (dgr T v - 4) : ℤ) - T24.l48 c.sl (a v))) ≤ ∑ v, rhs T c a v := sum_le_sum fun v _ => H.all A v
  have r : ∑ v, rhs T c a v = ∑ v, share T (PP c a) (FF c a) v + 2 * (2 * c.e * ((c.em : ℤ) - c.ep)) := by
    unfold rhs
    rw [sum_add_distrib, sum_add_distrib, qq_sum m, ← mul_sum, s77_sum m L.dg, ← he]; ring
  obtain ⟨N, hN, cn⟩ := L.cnt
  have mr (i : Vertex) : a i ∈ range c.n := mem_range.mpr (L.lt i)
  have fb (g : ℕ → ℤ) : ∑ i, g (a i) = ∑ x ∈ range c.n, (N x : ℤ) * g x := by
    rw [fiber (range c.n) mr g]; exact sum_congr rfl fun x hx => by rw [cn x (mem_range.mp hx)]
  have dl : ∑ v, (T24.l48 c.dl (dgr T v - 4) : ℤ) = ∑ i ∈ range 4, (T24.l48 c.dl i : ℤ) * T24.nd c.n4 c.n7 (4 + i) := by
    rw [fiber (Icc 4 7) (dg_mem A) fun d => (T24.l48 c.dl (d - 4) : ℤ), show Icc 4 7 = (range 4).image (4 + ·) by decide, sum_image fun _ _ _ _ h => Nat.add_left_cancel h]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [h4, h7, nd_num A (by omega) (by omega), Nat.add_sub_cancel_left, mul_comm]; rfl
  have p0 : ∑ i, ∑ j, PP c a 0 i j = ∑ x ∈ range c.n, (N x : ℤ) * ∑ y ∈ range c.n, (N y : ℤ) * T24.ent c 0 x y := by
    unfold PP
    rw [← fb fun x => ∑ y ∈ range c.n, (N y : ℤ) * T24.ent c 0 x y]
    exact sum_congr rfl fun i _ => fb fun y => (T24.ent c 0 (a i) y : ℤ)
  have p1 : ∑ i, PP c a 0 i i + ∑ i, (T24.l48 c.sl (a i) : ℤ) = ∑ x ∈ range c.n, (N x : ℤ) * ((T24.ent c 0 x x : ℤ) + T24.l48 c.sl x) := by
    rw [← sum_add_distrib, ← fb fun x => (T24.ent c 0 x x : ℤ) + T24.l48 c.sl x]; rfl
  -- the stored comparison
  unfold T24.value at hN
  rw [ifz_ite] at hN
  split_ifs at hN with k
  · have k : c.th + 2 * c.e * c.em + T24.sumN c.n (fun x => N x * (T24.ent c 0 x x + T24.l48 c.sl x)) -
        (T24.sumN c.n (fun x => N x * T24.sumN c.n (fun y => N y * T24.ent c 0 x y)) + 2 * c.e * c.ep + T24.sumN 4 (fun i => T24.l48 c.dl i * T24.nd c.n4 c.n7 (4 + i))) = 0 := k
    rw [Nat.sub_eq_zero_iff_le] at k
    simp only [sumN_eq] at k
    have k' := Nat.cast_le (α := ℤ) |>.mpr k
    push_cast at k'
    rw [← mul_sum, sum_sub_distrib, r, dl] at s
    rw [p0] at t
    linarith
  · exact absurd rfl hN
theorem nth_eq (l : List ℕ) (i : ℕ) : T24.Price.nth l i = T24.nth l i := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i
theorem lnC_eq (c : T24.Cls) (t x y : ℕ) : T24.Price.lnC c t x y = T24.ent c t x y := by
  change (T24.Price.nth c.B t >>> (40 * (x * c.n + y))) &&& 1099511627775 = (T24.nth c.B t >>> ((x * c.n + y) * 40)) &&& 1099511627775
  rw [nth_eq, mul_comm 40]
theorem val_total (T : AdjTable) (c : T24.Cls) (a : Vertex → ℕ) : ((classScore c).val T a : ℤ) = total T (PP c a) (FF c a) := by
  unfold Score.val total PP FF
  rw [Nat.cast_sum]; refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]; refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]
    by_cases k : T i j = true
    · rw [if_pos k, if_pos k, Nat.cast_sum]
      exact sum_congr rfl fun k _ => by change ((T24.Price.lnC c _ _ _ : ℕ) : ℤ) = _; rw [lnC_eq]
    · rw [if_neg k, if_neg k]; change ((T24.Price.lnC c _ _ _ : ℕ) : ℤ) = _; rw [lnC_eq]; rfl
/-- **A34.** An admissible table below the thresholds of the class certificates with at least two vertices of degree 7 has a listed reduction. -/
theorem s34 : S34 := by
  intro T A below two
  by_contra nl
  have m := A.mesh
  obtain ⟨n1, n2⟩ := nums A
  have e2 := e77_two m.sym m.loop
  have he : 2 * e77 T ≤ num T 7 * (num T 7 - 1) := by
    rw [← e2, Nat.mul_sub_one, num_dset, ← offDiag_card]
    refine card_le_card fun p hp => ?_
    simp only [p77, mem_filter, mem_univ, true_and] at hp
    rw [mem_offDiag, mem_dset, mem_dset]
    exact ⟨hp.2.1, hp.2.2, m.distinct hp.1⟩
  obtain ⟨c, hc, ok, h4, h7, cl, op⟩ := T24.classes_of T24.classes_ok T24.classes_complete (num T 4) (num T 7) (e77 T) two (by omega) (by omega) he
  obtain ⟨ep, em, sh⟩ := cls_shape c hc
  unfold T24.clsOK at ok
  obtain ⟨hM, ok⟩ := and_ne ok
  obtain ⟨sy, ok⟩ := and_ne ok
  obtain ⟨va, ok⟩ := and_ne ok
  have hM : c.M = T24.isOpen c.n4 c.n7 * T24.cls c.n4 c.n7 c.e := eqn_ne.mp hM
  have hM : c.M = pats T := by
    rw [hM, h4, h7]; unfold pats
    by_cases o : T24.isOpen (num T 4) (num T 7) = 0
    · rw [o, zero_mul, zero_mul]
    · rw [op o]
  have hE : (2 * (e77 T : ℤ)) * ((c.em : ℤ) - c.ep) = 2 * c.e * ((c.em : ℤ) - c.ep) := by
    by_cases o : T24.isOpen (num T 4) (num T 7) = 0
    · rw [(cl o).1, (cl o).2]; simp
    · rw [op o]
  obtain ⟨a, L⟩ := lab_exists A sh h4 h7 va
  have nz (i : Vertex) : T24.nd c.n4 c.n7 (dgr T i) ≠ 0 := by
    rw [h4, h7, nd_num A (d := dgr T i) (A.low i) (A.high i)]
    have hi : i ∈ dset T (dgr T i) := mem_dset.mpr rfl
    rw [num_dset]; exact (card_pos.mpr ⟨i, hi⟩).ne'
  have H : Fit T c a := {
    ep := ep
    em := em
    sy := fun t ht x hx y hy => eqn_ne.mp (allN_spec (allN_spec (allN_spec sy t (Nat.zero_le _) ht) x (Nat.zero_le _) hx) y (Nat.zero_le _) hy)
    lt := L.lt
    dg := L.dg
    two := L.two
    clean := clean_of A nl hM L nz
    del := del_of nl hM
    nz := nz
    vert := fun x hx => allN_spec ok x (Nat.zero_le _) hx }
  have ge := total_ge A L H h4 h7 hE
  have lt := below c hc h4.symm a fun i => ⟨L.lt i, L.dg i⟩
  rw [← val_total] at ge
  have : c.th ≤ (classScore c).val T a := by exact_mod_cast ge
  omega
end
end P24.Class
