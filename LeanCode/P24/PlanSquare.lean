import P24.PlanArc
import P24.PlanMesh

/-! A cycle of four vertices without a diagonal has a centre (S22). -/

namespace P24.Plan
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace
noncomputable section

/-! ### The angle sum of a face -/

theorem excess_real {u v w su sv sw d α β γ : ℝ} (hu : su ^ 2 = 1 - u ^ 2) (hv : sv ^ 2 = 1 - v ^ 2) (hw : sw ^ 2 = 1 - w ^ 2)
    (su0 : 0 < su) (sv0 : 0 < sv) (sw0 : 0 < sw) (d0 : 0 < d) (u1 : u < 1)
    (hd : d ^ 2 = 1 - u ^ 2 - v ^ 2 - w ^ 2 + 2 * u * v * w)
    (a0 : 0 < α) (b0 : 0 < β) (g0 : 0 < γ) (gp : γ < Real.pi)
    (ca : w = u * v + su * sv * Real.cos α) (sa : d = su * sv * Real.sin α)
    (cb : v = u * w + su * sw * Real.cos β) (sb : d = su * sw * Real.sin β)
    (cg : u = v * w + sv * sw * Real.cos γ) : Real.pi < α + β + γ := by
  by_contra! h
  have key : (su ^ 2 * sv * sw) * (Real.cos γ + Real.cos α * Real.cos β - Real.sin α * Real.sin β * u) = 0 := by
    have e : (su ^ 2 * sv * sw) * (Real.cos γ + Real.cos α * Real.cos β - Real.sin α * Real.sin β * u) =
        su ^ 2 * (sv * sw * Real.cos γ) + (su * sv * Real.cos α) * (su * sw * Real.cos β) -
          (su * sv * Real.sin α) * (su * sw * Real.sin β) * u := by ring
    rw [e, ← sa, ← sb, show sv * sw * Real.cos γ = u - v * w by linarith, show su * sv * Real.cos α = w - u * v by linarith,
      show su * sw * Real.cos β = v - u * w by linarith, hu]
    linear_combination (-u) * hd
  have key' : Real.cos γ + Real.cos α * Real.cos β - Real.sin α * Real.sin β * u = 0 :=
    (mul_eq_zero.mp key).resolve_left (by positivity)
  have p1 : 0 < Real.sin α := by
    by_contra! n; have := mul_nonpos_of_nonneg_of_nonpos (mul_pos su0 sv0).le n; linarith
  have p2 : 0 < Real.sin β := by
    by_contra! n; have := mul_nonpos_of_nonneg_of_nonpos (mul_pos su0 sw0).le n; linarith
  have lt : Real.cos γ < Real.cos (Real.pi - (α + β)) := by
    rw [Real.cos_pi_sub, Real.cos_add]
    nlinarith [mul_pos p1 p2]
  have := Real.cos_le_cos_of_nonneg_of_le_pi g0.le (by linarith) (show γ ≤ Real.pi - (α + β) by linarith)
  linarith

variable {Y : Config} {A : Faceted Y} (K : Known A)
namespace Known
include K

theorem root_pos {i a : Label} (e : A.tab i a = true) :
    0 < Real.sqrt (1 - prod Y i a ^ 2) ∧ Real.sqrt (1 - prod Y i a ^ 2) ^ 2 = 1 - prod Y i a ^ 2 := by
  have h1 := K.low _ _ e
  have h2 := K.sep _ _ (K.ne e)
  have p : 0 < 1 - prod Y i a ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.mpr p, Real.sq_sqrt p.le⟩

omit K in
theorem _root_.P24.Plan.fac_mul (i a b : Label) (h : 0 ≤ 1 - prod Y i a ^ 2) :
    P24.Plan.fac Y i a b = Real.sqrt (1 - prod Y i a ^ 2) * Real.sqrt (1 - prod Y i b ^ 2) := Real.sqrt_mul h _

theorem excess {i a b : Label} (h : nx A i a b) :
    Real.pi < tu K.hy i a b + tu K.hy a b i + tu K.hy b i a := by
  have h2 := K.nx_rot h
  have h3 := K.nx_rot h2
  obtain ⟨ea, eab, eb⟩ := K.nx_e h
  obtain ⟨p1, q1⟩ := K.root_pos ea
  obtain ⟨p2, q2⟩ := K.root_pos eb
  obtain ⟨p3, q3⟩ := K.root_pos eab
  have f1 := fac_mul i a b (q1 ▸ sq_nonneg _)
  have f2 := fac_mul a b i (q3 ▸ sq_nonneg _)
  have f3 := fac_mul b i a (by rw [prod_comm Y b i]; exact q2 ▸ sq_nonneg _)
  rw [prod_comm Y a i] at f2
  rw [prod_comm Y b i, prod_comm Y b a] at f3
  have c1 := tu_cos K.hy i a b
  have c2 := tu_cos K.hy a b i
  have c3 := tu_cos K.hy b i a
  have s1 := tu_sin K.hy i a b
  have s2 := tu_sin K.hy a b i
  rw [side_cyclic] at s2
  rw [f1] at c1 s1; rw [f2] at c2 s2; rw [f3] at c3
  rw [prod_comm Y b i, prod_comm Y a i] at c2
  rw [prod_comm Y b i, prod_comm Y b a] at c3
  have sq := PhysicalFace.oriented_sq (Y i) (Y a) (Y b) (K.hy.2 _) (K.hy.2 _) (K.hy.2 _)
  have pos {i a b} (h : nx A i a b) := (tu_pos K.hy A K.cap (K.nx_e h).1 (K.nx_e h).2.2 h.1.2.1).1
  refine excess_real q1 q2 q3 p1 p2 p3 h.2 (by linarith [K.sep _ _ (K.ne ea)]) ?_ (pos h) (pos h2) (pos h3) (K.nx_lt h3)
    c1 s1 ?_ ?_ ?_
  · exact sq
  · linarith
  · linarith
  · linarith

/-! ### The link of a vertex with four neighbours in a cycle -/

theorem closed_link {x a b c d : Label} (m : Mesh A.tab) (xa : A.tab x a = true) (xb : A.tab x b = true) (xc : A.tab x c = true)
    (xd : A.tab x d = true) (ab : A.tab a b = true) (bc : A.tab b c = true) (cd : A.tab c d = true) (da : A.tab d a = true)
    (ac : a ≠ c) (bd : b ≠ d) : hood A.tab x = {a, b, c, d} := by
  have mem {p q : Label} : q ∈ hood A.tab p ↔ A.tab p q = true := ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have two {p q r y : Label} (xp : A.tab x p = true) (xq : A.tab x q = true) (xr : A.tab x r = true) (pq : A.tab p q = true)
      (pr : A.tab p r = true) (qr : q ≠ r) (xy : A.tab x y = true) (py : A.tab p y = true) : y = q ∨ y = r := by
    have c := m.adj x p xp
    have s : ({q, r} : Finset Label) ⊆ hood A.tab x ∩ hood A.tab p := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨mem.mpr xq, mem.mpr pq⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨mem.mpr xr, mem.mpr pr⟩
    have e := eq_of_subset_of_card_le s (by rw [c, card_pair qr])
    have : y ∈ ({q, r} : Finset Label) := e ▸ mem_inter.mpr ⟨mem.mpr xy, mem.mpr py⟩
    simpa using this
  apply subset_antisymm
  · intro y hy
    refine m.link x (fun y => y ∈ ({a, b, c, d} : Finset Label)) ?_ a (mem.mpr xa) (by simp) y hy
    intro p y hp hy' e hp'
    have xy := mem.mp hy'
    simp only [mem_insert, mem_singleton] at hp' ⊢
    rcases hp' with rfl | rfl | rfl | rfl
    · rcases two xa xb xd ab (K.sym da) bd xy e with h | h <;> simp [h]
    · rcases two xb xa xc (K.sym ab) bc ac xy e with h | h <;> simp [h]
    · rcases two xc xb xd (K.sym bc) cd bd xy e with h | h <;> simp [h]
    · rcases two xd xc xa (K.sym cd) da ac.symm xy e with h | h <;> simp [h]
  · intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact mem.mpr ‹_›

end Known

/-! ### Signs at the corners -/

/-- the four sides are edges, the diagonals are not -/
structure Sq (A : Faceted Y) (a b c d : Label) : Prop where
  ab : A.tab a b = true
  bc : A.tab b c = true
  cd : A.tab c d = true
  da : A.tab d a = true
  ac : a ≠ c
  bd : b ≠ d
  nac : A.tab a c = false
  nbd : A.tab b d = false

/-- the sign of the corner `b` between `a` and `c` -/
def cor (Y : Config) (a b c : Label) : ℝ := sideMap (Y a) (Y b) (Y c)

theorem relation4 (Y : Config) (a b c d : Label) :
    cor Y b c d • Y a + cor Y d a b • Y c = cor Y c d a • Y b + cor Y a b c • Y d := by
  apply ext_inner_left ℝ
  intro n
  simp only [inner_add_right, real_inner_smul_right]
  have e := PhysicalFace.four_vectors n (Y a) (Y b) (Y c) (Y d)
  have h1 : PhysicalFace.oriented (Y d) (Y b) (Y c) = cor Y b c d := (side_cyclic (Y d) (Y b) (Y c)).symm
  have h2 : PhysicalFace.oriented (Y a) (Y d) (Y c) = -cor Y c d a := by
    change sideMap (Y a) (Y d) (Y c) = -sideMap (Y c) (Y d) (Y a); rw [side_reverse]
  have h3 : PhysicalFace.oriented (Y a) (Y b) (Y d) = cor Y d a b := (side_cyclic (Y d) (Y a) (Y b))
  have h4 : PhysicalFace.oriented (Y a) (Y b) (Y c) = cor Y a b c := rfl
  rw [h1, h2, h3, h4] at e
  linarith

namespace Sq
variable {a b c d : Label}

theorem rot (K : Known A) (q : Sq A a b c d) : Sq A b c d a :=
  ⟨q.bc, q.cd, q.da, q.ab, q.bd, q.ac.symm, q.nbd, by rw [← q.nac]; exact A.mask_sym ..⟩

theorem rev (K : Known A) (q : Sq A a b c d) : Sq A a d c b :=
  ⟨K.sym q.da, K.sym q.cd, K.sym q.bc, K.sym q.ab, q.ac, q.bd.symm, q.nac, by rw [← q.nbd]; exact A.mask_sym ..⟩

/-- the left angle at `b` is less than `π` -/
theorem lt_iff (K : Known A) (q : Sq A a b c d) : tu K.hy b c a < Real.pi ↔ 0 < cor Y a b c := by
  rw [tu_lt K.hy A K.cap q.bc (K.sym q.ab) q.ac.symm]
  unfold cor; rw [side_cyclic]

theorem unit_ne (K : Known A) {p q r : Label} (e : 0 < ⟪Y p, Y q⟫) (f : 0 < ⟪Y p, Y r⟫) (qr : q ≠ r) {s t : ℝ}
    (h : s • Y q = t • Y r) : s = 0 ∧ t = 0 := by
  have h1 := congrArg (fun x => ⟪Y p, x⟫) h
  have n := congrArg norm h
  simp only [real_inner_smul_right] at h1
  rw [norm_smul, norm_smul, K.hy.2, K.hy.2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at n
  have p1 := e
  have p2 := f
  rcases abs_eq_abs.mp n with n | n
  · by_cases s0 : s = 0
    · exact ⟨s0, by rw [← n, s0]⟩
    · rw [← n] at h
      exact absurd (K.hy.1 (smul_right_injective _ s0 h)) qr
  · rw [n] at h1
    have : t * (⟪Y p, Y q⟫ + ⟪Y p, Y r⟫) = 0 := by linarith
    have t0 := (mul_eq_zero.mp this).resolve_right (by linarith)
    exact ⟨by rw [n, t0, neg_zero], t0⟩

/-- Two opposite corners are not both reflex. -/
theorem opp (K : Known A) (q : Sq A a b c d) (ha : cor Y d a b ≤ 0) (hc : cor Y b c d ≤ 0) (hb : 0 < cor Y a b c)
    (hd : 0 < cor Y c d a) : False := by
  have r := relation4 Y a b c d
  set p := cor Y b c d; set p' := cor Y d a b; set s := cor Y c d a; set s' := cor Y a b c
  have h := congrArg (fun x => ⟪Y a, x⟫) r
  have g := congrArg (fun x => ⟪Y c, x⟫) r
  simp only [inner_add_right, real_inner_smul_right] at h g
  have u (i : Label) : ⟪Y i, Y i⟫ = 1 := self_one (K.hy.2 i)
  have e1 : 0 < ⟪Y a, Y b⟫ := by have := K.low _ _ q.ab; unfold prod at this; linarith
  have e2 : 0 < ⟪Y a, Y d⟫ := by have := K.low _ _ (K.sym q.da); unfold prod at this; linarith
  have e3 : 0 < ⟪Y c, Y b⟫ := by have := K.low _ _ (K.sym q.bc); unfold prod at this; linarith
  have e4 : 0 < ⟪Y c, Y d⟫ := by have := K.low _ _ q.cd; unfold prod at this; linarith
  have k : -1 ≤ ⟪Y a, Y c⟫ := by
    have := abs_real_inner_le_norm (Y a) (Y c); rw [K.hy.2, K.hy.2, mul_one] at this; exact (abs_le.mp this).1
  rw [u a] at h
  rw [u c, real_inner_comm (Y a) (Y c)] at g
  have r1 : 0 < s * ⟪Y a, Y b⟫ + s' * ⟪Y a, Y d⟫ := by positivity
  have r2 : 0 < s * ⟪Y c, Y b⟫ + s' * ⟪Y c, Y d⟫ := by positivity
  have x : (p + p') * (1 + ⟪Y a, Y c⟫) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith

/-- Two adjacent corners are not both reflex. -/
theorem adj (K : Known A) (q : Sq A a b c d) (ha : cor Y d a b ≤ 0) (hb : cor Y a b c ≤ 0) (hc : 0 < cor Y b c d)
    (hd : 0 < cor Y c d a) : False := by
  have hh : (0:ℝ) ≤ 0.84 := by norm_num
  have r := relation4 Y a b c d
  set p := cor Y b c d; set p' := cor Y d a b; set s := cor Y c d a; set s' := cor Y a b c
  have r' : p • Y a + (-s') • Y d = s • Y b + (-p') • Y c := by
    rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]; exact r
  have ad := K.ne (K.sym q.da)
  have bc := K.ne q.bc
  have ab := K.ne q.ab
  have cd := K.ne q.cd
  rcases ha.lt_or_eq with ha | ha <;> rcases hb.lt_or_eq with hb | hb
  · exact A.no_crossing_edges K.hy hh K.cap (K.sym q.da) q.bc ab q.ac q.bd.symm cd.symm hc (neg_pos.mpr hb) hd (neg_pos.mpr ha) r'
  · rw [hb, neg_zero, zero_smul, add_zero] at r'
    refine A.not_edge_cone K.hy hh K.cap q.bc ab q.ac (div_pos hd hc) (div_pos (neg_pos.mpr ha) hc) (?_ : Y a = _)
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← r', smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · rw [ha, neg_zero, zero_smul, add_zero] at r'
    refine A.not_edge_cone K.hy hh K.cap (K.sym q.da) ab.symm q.bd (div_pos hc hd) (div_pos (neg_pos.mpr hb) hd) (?_ : Y b = _)
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, r', smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  · rw [ha, hb, neg_zero, zero_smul, zero_smul, add_zero, add_zero] at r'
    -- `p • a = s • b`, both adjacent to a common vertex is not needed: use the norms
    have n := congrArg norm r'
    rw [norm_smul, norm_smul, K.hy.2, K.hy.2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hd] at n
    rw [← n] at r'
    exact ab (K.hy.1 (smul_right_injective _ hc.ne' r'))

/-- at most one reflex corner -/
def Good (Y : Config) (a b c d : Label) : Prop :=
  (0 < cor Y a b c ∧ 0 < cor Y b c d ∧ 0 < cor Y c d a) ∨ (0 < cor Y d a b ∧ 0 < cor Y b c d ∧ 0 < cor Y c d a) ∨
  (0 < cor Y d a b ∧ 0 < cor Y a b c ∧ 0 < cor Y c d a) ∨ (0 < cor Y d a b ∧ 0 < cor Y a b c ∧ 0 < cor Y b c d)

theorem good_rot (h : Good Y a b c d) : Good Y b c d a := by unfold Good at *; tauto

/-- Two corners less than `π` are enough. -/
theorem two_good (K : Known A) (q : Sq A a b c d) (h : (0 < cor Y d a b ∧ 0 < cor Y a b c) ∨ (0 < cor Y a b c ∧ 0 < cor Y b c d) ∨
    (0 < cor Y b c d ∧ 0 < cor Y c d a) ∨ (0 < cor Y c d a ∧ 0 < cor Y d a b) ∨ (0 < cor Y d a b ∧ 0 < cor Y b c d) ∨
    (0 < cor Y a b c ∧ 0 < cor Y c d a)) : Good Y a b c d := by
  have q1 := q.rot K
  have q2 := q1.rot K
  have q3 := q2.rot K
  have o1 := q.opp K
  have o2 := q1.opp K
  have a0 := q.adj K
  have a1 := q1.adj K
  have a2 := q2.adj K
  have a3 := q3.adj K
  have nn {x : ℝ} (h : ¬0 < x) : x ≤ 0 := not_lt.mp h
  unfold Good
  by_cases ha : 0 < cor Y d a b <;> by_cases hb : 0 < cor Y a b c <;> by_cases hc : 0 < cor Y b c d <;>
    by_cases hd : 0 < cor Y c d a <;> simp only [ha, hb, hc, hd, and_self, and_true, true_and, or_true, true_or, and_false, false_and,
      or_false, or_self] at h ⊢ <;> first
    | exact o1 (nn ha) (nn hc) hb hd | exact o2 (nn hb) (nn hd) hc ha | exact a0 (nn ha) (nn hb) hc hd | exact a1 (nn hb) (nn hc) hd ha
    | exact a2 (nn hc) (nn hd) ha hb
    | exact a3 (nn hd) (nn ha) hb hc

end Sq
end
end P24.Plan
