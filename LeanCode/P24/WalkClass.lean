import P24.WalkPlay
import P24.WalkNode
/-! # Moves from order 23 to classes with several vertices of degree 7, and flips: what the programs compare -/
namespace P24.Walk
open Finset Hull24
section
variable {R : AdjTable} {N u a b c d x y : Vertex}
theorem tins_sound (loop : ∀ i, R i i = false) (h : Off R N) (hN : N.val = 23) (ab : R a b = true) (cd : c ≠ d)
    (com : hood R a ∩ hood R b = {c, d}) (hG : ∀ i, dgr R i ≤ 7) (hH : ∀ i, dgr (insT R N a b ({a, b} ∪ {c, d})) i ≤ 7) {S4 S6 X : Finset Vertex} {n4 n7 H : ℕ}
    (k : T24.tins T24.keyAt (nb R) (word R) (dw R) (wd S4) (wd S6) (wd X) n4 n7 (32 * a.val + b.val) H ≠ 0) :
    let T := insT R N a b ({a, b} ∪ {c, d})
    ∃ H', T24.tact T24.keyAt (T24.cls (n4 + 1 - ((({c, d} : Finset Vertex) ∩ S4).card)) (n7 + (({c, d} : Finset Vertex) ∩ S6).card) (({c, d} : Finset Vertex) ∩ (S6 ∩ X)).card)
      (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) (r1 T N) (r2 T N) (word T) (dw T) (nb T) H' ≠ 0 := by
  intro T
  have ne : a ≠ b := fun e => by rw [e, loop] at ab; exact Bool.noConfusion ab
  obtain ⟨x, y, xy, xe, xo, i1, i2, _⟩ := pair_low cd
  have com' : hood R a ∩ hood R b = {x, y} := by rw [xe]; exact com
  have T' : insT R N a b ({a, b} ∪ {x, y}) = T := by rw [xe]
  obtain ⟨s1, s2, s3⟩ := ins_state h ab xy com' hG (by rw [T']; exact hH)
  rw [T'] at s1 s2 s3
  have le2 (K : Finset Vertex) : (({c, d} : Finset Vertex) ∩ K).card ≤ 2 := (card_le_card inter_subset_left).trans card_le_two
  unfold T24.tins at k
  rw [show Nat.shiftRight (32 * a.val + b.val) 5 = a.val from (edge_num a b).1, show Nat.land (32 * a.val + b.val) 31 = b.val from (edge_num a b).2] at k
  rw [show Nat.land (T24.row (word R) a.val) (T24.row (word R) b.val) = wd {c, d} by
    change T24.row (word R) a.val &&& T24.row (word R) b.val = _; rw [row_word, row_word, wd_and, com]] at k
  unfold T24.tin1 at k
  rw [show Nat.land (wd {c, d}) (wd S4) = wd (({c, d} : Finset Vertex) ∩ S4) from wd_and _ _, show Nat.land (wd {c, d}) (wd S6) = wd (({c, d} : Finset Vertex) ∩ S6) from wd_and _ _,
    show Nat.land (wd {c, d}) (Nat.land (wd S6) (wd X)) = wd (({c, d} : Finset Vertex) ∩ (S6 ∩ X)) by
      rw [show Nat.land (wd S6) (wd X) = wd (S6 ∩ X) from wd_and _ _]; exact wd_and _ _,
    pc2_wd (le2 _), pc2_wd (le2 _), pc2_wd (le2 _)] at k
  set M := T24.cls (n4 + 1 - ((({c, d} : Finset Vertex) ∩ S4).card)) (n7 + (({c, d} : Finset Vertex) ∩ S6).card) (({c, d} : Finset Vertex) ∩ (S6 ∩ X)).card with hM
  have k : T24.tin2 T24.keyAt (nb R) (word R) (dw R) M a.val b.val (wd {c, d}) (T24.ix (T24.low (wd {c, d}))) H ≠ 0 := k
  have k : T24.tin3 T24.keyAt (nb R) (word R) (dw R) M (T24.ix (T24.low (wd {c, d}))) (T24.ix (wd {c, d} - 1 <<< (T24.ix (T24.low (wd {c, d})))))  a.val b.val
    (T24.insA (word R) 23 a.val b.val ((1 <<< a.val + 1 <<< b.val) + wd {c, d})) (T24.insD (dw R) 23 (wd {c, d})) H ≠ 0 := k
  have dis : Disjoint ({a, b} : Finset Vertex) {c, d} := by
    rw [← com, disjoint_left]; intro z hz hz'
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_inter, hood_mem] at hz'
    rcases hz with rfl | rfl
    · rw [loop] at hz'; exact Bool.noConfusion hz'.1
    · rw [loop] at hz'; exact Bool.noConfusion hz'.2
  rw [i1, i2, two_shl ne, wd_add dis, ← xe, ← hN, s1, s2] at k
  unfold T24.tin3 at k
  rw [← hN, s3, pr_word, pr_word, kS_word T hH, kT_word] at k
  have eq : Nat.add (Nat.mul (T24.prd (dgr T a) (dgr T b)) 6) (T24.prd (dgr T x) (dgr T y)) = 6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d) := by
    change T24.prd (dgr T a) (dgr T b) * 6 + _ = _
    rw [mul_comm]
    rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [prd_comm (dgr T x)]
  rw [eq] at k
  exact ⟨H, k⟩
theorem tspl_sound {j k : Vertex} (loop : ∀ i, R i i = false) (h : Off R N) (hN : N.val = 23) (hG : ∀ i, dgr R i ≤ 7) (xy : x ≠ y) (jk : j ≠ k)
    (ne : x ≠ j ∧ x ≠ k ∧ y ≠ j ∧ y ≠ k) (ux : R u x = true) (uy : R u y = true) (uj : R u j = true) (uk : R u k = true)
    (o1 : T24.opp (word R) u.val x.val = y.val) (o2 : T24.mov (word R) u.val x.val = wd {j, k})
    (hH : ∀ i, dgr (splT R N u (insert u ({x, y} ∪ {j, k})) {j, k}) i ≤ 7) {S4 S6 X I O CI CO : Finset Vertex} {n4 n7 H : ℕ}
    (u6 : u ∈ S6) (dIO : Disjoint I O) (xIO : x ∈ I ∪ O) (yC : y ∈ if x ∈ I then CI else CO) (ord : y ∈ S6 → y.val < x.val)
    (p : T24.tspl T24.keyAt (nb R) (word R) (dw R) (wd S4) (wd S6) (wd X) n4 n7 (wd I) (wd O) (wd CI) (wd CO) H ≠ 0) :
    let T := splT R N u (insert u ({x, y} ∪ {j, k})) {j, k}
    ∃ H', T24.tact T24.keyAt (T24.cls (n4 - ((({x, y} : Finset Vertex) ∩ S4).card)) (n7 + (({x, y} : Finset Vertex) ∩ S6).card) (({x, y} : Finset Vertex) ∩ (S6 ∩ X)).card)
      (T24.epat (word T) (dw T) u.val N.val) (r1 T u + r1 T N) (r2 T u + r2 T N) (word T) (dw T) (nb T) H' ≠ 0 := by
  intro T
  obtain ⟨xj, xk, yj, yk⟩ := ne
  obtain ⟨H1, p⟩ := (run_wd p).2 u u6
  -- the run over the first vertex
  have inner : ∃ E, x ∈ E ∧ Nat.add (T24.ifz (Nat.land (T24.row (word R) u.val) (wd CI)) 0 (Nat.land (T24.row (word R) u.val) (wd I)))
      (T24.ifz (Nat.land (T24.row (word R) u.val) (wd CO)) 0 (Nat.land (T24.row (word R) u.val) (wd O))) = wd E := by
    have e1 (K : Finset Vertex) : Nat.land (T24.row (word R) u.val) (wd K) = wd (hood R u ∩ K) := by rw [row_word]; exact wd_and _ _
    have e2 (K L : Finset Vertex) : T24.ifz (wd K) 0 (wd L) = wd (if K = ∅ then ∅ else L) := by
      rw [ifz_ite]; by_cases e : K = ∅
      · rw [if_pos e, if_pos (wd_zero.mpr e)]; rfl
      · rw [if_neg e, if_neg (fun z => e (wd_zero.mp z))]
    rw [e1, e1, e1, e1, e2, e2]
    refine ⟨_, ?_, wd_add (disjoint_left.mpr fun z hz hz' => ?_)⟩
    · have ne (K : Finset Vertex) (h : y ∈ K) : hood R u ∩ K ≠ ∅ := by
        rw [Ne, ← not_nonempty_iff_eq_empty, not_not]; exact ⟨y, by simp [uy, h]⟩
      by_cases xI : x ∈ I
      · rw [if_pos xI] at yC; rw [if_neg (ne _ yC)]; simp [ux, xI]
      · rw [if_neg xI] at yC; rw [mem_union, if_neg (ne _ yC)]; right; simp [ux, (mem_union.mp xIO).resolve_left xI]
    · have k1 : z ∈ hood R u ∩ I := by split_ifs at hz with e; exacts [absurd hz (notMem_empty _), hz]
      have k2 : z ∈ hood R u ∩ O := by split_ifs at hz' with e; exacts [absurd hz' (notMem_empty _), hz']
      exact disjoint_left.mp dIO (mem_inter.mp k1).2 (mem_inter.mp k2).2
  obtain ⟨E, xE, eE⟩ := inner
  have p : T24.run (fun a H => T24.tsp0 T24.keyAt (nb R) (word R) (dw R) (wd S4) (wd S6) (wd X) n4 n7 u.val a (T24.opp (word R) u.val a)
      (T24.ifz (Nat.land (Nat.shiftRight (wd I) a) 1) (wd CO) (wd CI)) H)
    (Nat.add (T24.ifz (Nat.land (T24.row (word R) u.val) (wd CI)) 0 (Nat.land (T24.row (word R) u.val) (wd I)))
      (T24.ifz (Nat.land (T24.row (word R) u.val) (wd CO)) 0 (Nat.land (T24.row (word R) u.val) (wd O)))) H1 ≠ 0 := p
  rw [eE] at p
  obtain ⟨H2, p⟩ := (run_wd p).2 x xE
  beta_reduce at p
  have eC : T24.ifz (Nat.land (Nat.shiftRight (wd I) x.val) 1) (wd CO) (wd CI) = wd (if x ∈ I then CI else CO) := by
    rw [show Nat.land (Nat.shiftRight (wd I) x.val) 1 = if x ∈ I then 1 else 0 from bit_and_one _ _]
    by_cases e : x ∈ I
    · rw [if_pos e, if_pos e]; rfl
    · rw [if_neg e, if_neg e]; rfl
  rw [eC, o1] at p
  unfold T24.tsp0 at p
  rw [show Nat.land (Nat.shiftRight (wd (if x ∈ I then CI else CO)) y.val) 1 = if y ∈ (if x ∈ I then CI else CO) then 1 else 0 from bit_and_one _ _, if_pos yC,
    ifz_pos one_ne_zero, show Nat.add (Nat.shiftLeft 1 x.val) (Nat.shiftLeft 1 y.val) = wd {x, y} from two_shl xy] at p
  unfold T24.tsp1 at p
  have z : Nat.mul (Nat.land (Nat.shiftRight (wd S6) y.val) 1) (Nat.sub y.val x.val) = 0 := by
    rw [show Nat.land (Nat.shiftRight (wd S6) y.val) 1 = if y ∈ S6 then 1 else 0 from bit_and_one _ _]
    split_ifs with e
    · have := ord e; change 1 * (y.val - x.val) = 0; omega
    · exact Nat.zero_mul _
  have le2 (K : Finset Vertex) : (({x, y} : Finset Vertex) ∩ K).card ≤ 2 := (card_le_card inter_subset_left).trans card_le_two
  rw [z, ifz_zero, o2, show Nat.land (wd {x, y}) (wd S4) = wd (({x, y} : Finset Vertex) ∩ S4) from wd_and _ _, show Nat.land (wd {x, y}) (wd S6) = wd (({x, y} : Finset Vertex) ∩ S6) from wd_and _ _,
    show Nat.land (wd {x, y}) (Nat.land (wd S6) (wd X)) = wd (({x, y} : Finset Vertex) ∩ (S6 ∩ X)) by
      rw [show Nat.land (wd S6) (wd X) = wd (S6 ∩ X) from wd_and _ _]; exact wd_and _ _,
    pc2_wd (le2 _), pc2_wd (le2 _), pc2_wd (le2 _)] at p
  set M := T24.cls (n4 - ((({x, y} : Finset Vertex) ∩ S4).card)) (n7 + (({x, y} : Finset Vertex) ∩ S6).card) (({x, y} : Finset Vertex) ∩ (S6 ∩ X)).card with hM
  -- the state after the split
  have un := (h.ne ux).1
  obtain ⟨f, g, fg, fe, fo, i1, i2, _⟩ := pair_low jk
  have T' : splT R N u (insert u ({x, y} ∪ {f, g})) {f, g} = T := by rw [fe]
  have facts : R u f = true ∧ R u g = true ∧ x ≠ f ∧ x ≠ g ∧ y ≠ f ∧ y ≠ g := by
    rcases fo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨uj, uk, xj, xk, yj, yk⟩
    · exact ⟨uk, uj, xk, xj, yk, yj⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts
  obtain ⟨s1, s2, s3⟩ := spl_state h un xy fg ux uy f1 f2 f3 f4 f5 f6 hG (by rw [T']; exact hH)
  rw [T'] at s1 s2 s3; rw [fe] at s1
  have dis : Disjoint ({x, y} : Finset Vertex) {j, k} := by
    rw [disjoint_left]; intro z hz hz'; simp only [mem_insert, mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    exacts [xj h, xk h, yj h, yk h]
  have nu {z : Vertex} (hz : R u z = true) : u ≠ z := fun e => by rw [← e, loop] at hz; exact Bool.noConfusion hz
  have word_eq : ((1 <<< u.val) + wd {x, y}) + wd {j, k} = wd (insert u ({x, y} ∪ {j, k})) := by
    rw [one_shl, wd_add (by simp [nu ux, nu uy]), wd_add (by
      rw [disjoint_union_left]; exact ⟨by simp [nu uj, nu uk], dis⟩), union_assoc]; rfl
  have p : T24.tsp3 T24.keyAt (nb R) (word R) (dw R) M u.val x.val y.val (wd {j, k}) (T24.splA (word R) 23 u.val (((1 <<< u.val) + wd {x, y}) + wd {j, k}) (wd {j, k})) (T24.splD (dw R) 23 u.val (wd {x, y})) H2 ≠ 0 := p
  rw [word_eq, ← hN, s1, s2] at p
  have p : T24.tact T24.keyAt M (T24.epat (word T) (dw T) u.val 23) (T24.kS (word T) (dw T) u.val + T24.kS (word T) (dw T) 23) (T24.kT (word T) (dw T) u.val + T24.kT (word T) (dw T) 23)
    (word T) (dw T) (T24.upd5 (nb R) (word R) (dw R) 23 u.val x.val y.val (T24.ix (T24.low (wd {j, k}))) (T24.ix (wd {j, k} - 1 <<< (T24.ix (T24.low (wd {j, k}))))) (word T) (dw T)) H2 ≠ 0 := p
  rw [i1, i2, ← hN, s3, kS_word T hH, kS_word T hH, kT_word, kT_word] at p
  exact ⟨H2, p⟩
theorem tflp_sound (sym : ∀ i j, R i j = R j i) (loop : ∀ i, R i i = false) (ab : R a b = true) (cd : c ≠ d) (ncd : R c d = false)
    (com : hood R a ∩ hood R b = {c, d}) (hG : ∀ i, dgr R i ≤ 7) (hH : ∀ i, dgr (flpT R a b c d) i ≤ 7) {S5 X : Finset Vertex} {n4 H : ℕ}
    (c7 : dgr (flpT R a b c d) c = 7) (d7 : dgr (flpT R a b c d) d = 7) (e : flpT R a b c d c d = true) (com' : hood (flpT R a b c d) c ∩ hood (flpT R a b c d) d = {a, b})
    (k : T24.tflp T24.keyAt (nb R) (word R) (dw R) (wd S5) (wd X) n4 (32 * a.val + b.val) H ≠ 0) :
    let T := flpT R a b c d
    ∃ H', T24.tact T24.keyAt (T24.cls (n4 + (({a, b} : Finset Vertex) ∩ S5).card) 3 ((({c, d} : Finset Vertex) ∩ X).card + 1))
      (T24.fpat (dgr T a) (dgr T b)) (r1 T c + r1 T d) (r2 T c + r2 T d) (word T) (dw T) (nb T) H' ≠ 0 := by
  intro T
  have ne : a ≠ b := fun e => by rw [e, loop] at ab; exact Bool.noConfusion ab
  have hc : c ∈ hood R a ∩ hood R b := by rw [com]; simp
  have hd : d ∈ hood R a ∩ hood R b := by rw [com]; simp
  rw [mem_inter, hood_mem, hood_mem] at hc hd
  have nn {i j : Vertex} (h : R i j = true) : j ≠ i := fun e => by rw [e, loop] at h; exact Bool.noConfusion h
  obtain ⟨x, y, xy, xe, xo, i1, i2, _⟩ := pair_low cd
  have T' : flpT R a b x y = T := by
    rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · funext i j; unfold T flpT; split_ifs <;> first | rfl | (exfalso; tauto)
  have facts : R x y = false ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
    rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ncd, nn hc.1, nn hc.2, nn hd.1, nn hd.2⟩
    · exact ⟨(sym _ _).trans ncd, nn hd.1, nn hd.2, nn hc.1, nn hc.2⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := facts
  obtain ⟨s1, s2, s3⟩ := flp_state sym loop ab f1 xy f2 f3 f4 f5 hG (by rw [T']; exact hH)
  rw [T'] at s1 s2 s3
  have le2 (p q : Vertex) (K : Finset Vertex) : (({p, q} : Finset Vertex) ∩ K).card ≤ 2 := (card_le_card inter_subset_left).trans card_le_two
  unfold T24.tflp at k
  rw [show Nat.shiftRight (32 * a.val + b.val) 5 = a.val from (edge_num a b).1, show Nat.land (32 * a.val + b.val) 31 = b.val from (edge_num a b).2] at k
  rw [show Nat.land (T24.row (word R) a.val) (T24.row (word R) b.val) = wd {c, d} by
    change T24.row (word R) a.val &&& T24.row (word R) b.val = _; rw [row_word, row_word, wd_and, com]] at k
  unfold T24.tfl0 T24.tfl1 at k
  rw [show Nat.add (Nat.shiftLeft 1 a.val) (Nat.shiftLeft 1 b.val) = wd {a, b} from two_shl ne, show Nat.land (wd {a, b}) (wd S5) = wd (({a, b} : Finset Vertex) ∩ S5) from wd_and _ _,
    show Nat.land (wd {c, d}) (wd X) = wd (({c, d} : Finset Vertex) ∩ X) from wd_and _ _, pc2_wd (le2 _ _ _), pc2_wd (le2 _ _ _)] at k
  set M := T24.cls (n4 + (({a, b} : Finset Vertex) ∩ S5).card) 3 ((({c, d} : Finset Vertex) ∩ X).card + 1) with hM
  have k : T24.tfl3 T24.keyAt (nb R) (word R) (dw R) M a.val b.val (T24.ix (T24.low (wd {c, d}))) (T24.ix (wd {c, d} - 1 <<< (T24.ix (T24.low (wd {c, d})))))
    (T24.flpA (word R) a.val b.val (T24.ix (T24.low (wd {c, d}))) (T24.ix (wd {c, d} - 1 <<< (T24.ix (T24.low (wd {c, d}))))))
    (T24.flpD (dw R) a.val b.val (wd {c, d})) H ≠ 0 := k
  rw [i1, i2, ← xe, s1, s2] at k
  unfold T24.tfl3 at k
  rw [s3, kS_word T hH, kS_word T hH, kT_word, kT_word] at k
  rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [epat_seven hH e c7 d7 ne com'] at k
    exact ⟨H, k⟩
  · have e' : T x y = true := by
      rw [← T']; unfold flpT
      rw [if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [f2 h, f3 h]), if_pos (.inl ⟨rfl, rfl⟩)]
    rw [epat_seven hH e' d7 c7 ne (by rw [inter_comm]; exact com')] at k
    refine ⟨H, ?_⟩
    rw [add_comm (r1 T y), add_comm (r2 T y)]; exact k
end
end P24.Walk
