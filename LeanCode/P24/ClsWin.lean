import P24.ClassNum
/-! # The windows of the class certificates in integers -/
namespace P24.Class
open Finset P24.Walk
noncomputable section
theorem l40_lt (x i : ℕ) : T24.l40 x i < 2^40 := Nat.and_lt_two_pow _ (by decide)
theorem ent_lt (c : T24.Cls) (t x y : ℕ) : T24.ent c t x y < 2^40 := l40_lt _ _
theorem sub_z {a b : ℕ} (h : a ≤ b) : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le h
theorem sub_p {a b : ℕ} (h : b < a) : Nat.sub a b ≠ 0 := (Nat.sub_pos_of_lt h).ne'
theorem potP_le (c : T24.Cls) (a b p q : ℕ) : T24.potP c a b p q ≤ 2^40 := by
  unfold T24.potP; rw [ifz_ite, ifz_ite]
  split_ifs
  · exact Nat.zero_le _
  · exact (l40_lt _ _).le
  · norm_num
theorem potM_le (c : T24.Cls) (a b p q : ℕ) : T24.potM c a b p q ≤ 2^40 := by
  unfold T24.potM; rw [ifz_ite, ifz_ite]
  split_ifs
  · exact Nat.zero_le _
  · norm_num
  · exact (l40_lt _ _).le
theorem pidx_comm (n p q : ℕ) : T24.pidx n p q = T24.pidx n q p := by
  unfold T24.pidx; rw [ifz_ite, ifz_ite]
  rcases lt_trichotomy p q with h | h | h
  · rw [if_pos (sub_z h.le), if_neg (sub_p h)]
  · rw [h]
  · rw [if_pos (sub_z h.le), if_neg (sub_p h)]
/-- the potential of an edge -/
def pot (c : T24.Cls) (a b p q : ℕ) : ℤ := (T24.potP c a b p q : ℤ) - T24.potM c a b p q
theorem pot_comm (c : T24.Cls) (a b p q : ℕ) : pot c a b p q = pot c a b q p := by
  unfold pot T24.potP T24.potM; rw [pidx_comm c.n p q]
theorem pot_anti (c : T24.Cls) (a b p q : ℕ) : pot c a b p q = -pot c b a p q := by
  unfold pot T24.potP T24.potM
  simp only [ifz_ite]
  rcases lt_trichotomy a b with h | h | h
  · rw [if_neg (sub_p h), if_neg (sub_p h), if_pos (sub_z h.le), if_neg (sub_p h), if_pos (sub_z h.le), if_neg (sub_p h)]; ring
  · subst h; rw [if_pos (sub_z le_rfl), if_pos (sub_z le_rfl), if_pos (sub_z le_rfl)]; simp
  · rw [if_neg (sub_p h), if_neg (sub_p h), if_pos (sub_z h.le), if_neg (sub_p h), if_pos (sub_z h.le), if_neg (sub_p h)]; ring
/-- the value of a window -/
def wz (c : T24.Cls) (a p b q m2 m0 s7 : ℕ) : ℤ :=
  (T24.ent c (4+a) p b : ℤ) + T24.ent c (4+a) b q + T24.ent c m2 p q - T24.ent c m0 p q - T24.ent c 0 a b + pot c a b p q + s7 * ((c.em : ℤ) - c.ep)
theorem win2_val {c : T24.Cls} (hp : c.ep < 2^40) (hm : c.em < 2^40) (a p b q m2 m0 : ℕ) {s7 : ℕ} (h : s7 ≤ 1) :
    (T24.win2 c a p b q m2 m0 s7 : ℤ) = 2^44 + wz c a p b q m2 m0 s7 ∧ T24.win2 c a p b q m2 m0 s7 < 2^50 := by
  unfold T24.win2 wz pot
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  have h1 := ent_lt c (4+a) p b; have h2 := ent_lt c (4+a) b q; have h3 := ent_lt c m2 p q; have h4 := ent_lt c m0 p q; have h5 := ent_lt c 0 a b
  have h6 := potP_le c a b p q; have h7 := potM_le c a b p q
  generalize T24.ent c (4+a) p b = x1 at *; generalize T24.ent c (4+a) b q = x2 at *; generalize T24.ent c m2 p q = x3 at *; generalize T24.ent c m0 p q = x4 at *
  generalize T24.ent c 0 a b = x5 at *; generalize T24.potP c a b p q = x6 at *; generalize T24.potM c a b p q = x7 at *
  generalize c.ep = e1 at *; generalize c.em = e2 at *
  norm_num at h1 h2 h3 h4 h5 h6 h7 hp hm
  rcases (show s7 = 0 ∨ s7 = 1 by omega) with rfl | rfl
  · constructor
    · push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
    · norm_num; omega
  · constructor
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
    · norm_num; omega
/-- the window at `a` does not show a forbidden pattern -/
def Clean (c : T24.Cls) (a p b q : ℕ) : Prop :=
  T24.bad1 c.M (T24.nd c.n4 c.n7 (T24.nib4 c.dgs b)) (T24.nib4 c.dgs a) (T24.nib4 c.dgs p) (T24.nib4 c.dgs b) (T24.nib4 c.dgs q) (T24.nib4 c.fls a) (T24.nib4 c.fls b) = 0
def s77 (c : T24.Cls) (a b : ℕ) : ℕ := if T24.nib4 c.dgs a = 7 ∧ T24.nib4 c.dgs b = 7 then 1 else 0
def hiC (c : T24.Cls) (a : ℕ) : ℕ := if T24.nib4 c.dgs a = 4 then 3 else 2
def loC (c : T24.Cls) (a : ℕ) : ℕ := if T24.nib4 c.dgs a = 4 then 2 else 0
theorem s77_eq (c : T24.Cls) (a b : ℕ) : Nat.mul (T24.eqn (T24.nib4 c.dgs a) 7) (T24.eqn (T24.nib4 c.dgs b) 7) = s77 c a b := by
  rw [eqn_val, eqn_val]; unfold s77
  by_cases h : T24.nib4 c.dgs a = 7 <;> by_cases k : T24.nib4 c.dgs b = 7 <;> simp [h, k]
theorem s77_le (c : T24.Cls) (a b : ℕ) : s77 c a b ≤ 1 := by unfold s77; split <;> decide
theorem win_clean {c : T24.Cls} (hp : c.ep < 2^40) (hm : c.em < 2^40) {a p b q : ℕ} (h4 : 4 ≤ T24.nib4 c.dgs a) (h : Clean c a p b q) :
    (T24.win c a p b q : ℤ) = 2^44 + wz c a p b q (hiC c a) (loC c a) (s77 c a b) ∧ T24.win c a p b q < 2^50 := by
  have e : T24.win c a p b q = T24.win2 c a p b q (hiC c a) (loC c a) (s77 c a b) := by
    unfold T24.win T24.win1
    unfold Clean at h
    rw [h, ifz_zero, s77_eq, ifz_ite, ifz_ite]
    have : Nat.sub (T24.nib4 c.dgs a) 4 = 0 ↔ T24.nib4 c.dgs a = 4 := by change T24.nib4 c.dgs a - 4 = 0 ↔ _; omega
    simp only [this]; rfl
  rw [e]; exact win2_val hp hm _ _ _ _ _ _ (s77_le c a b)
theorem win_le {c : T24.Cls} (hp : c.ep < 2^40) (hm : c.em < 2^40) (a p b q : ℕ) : T24.win c a p b q ≤ 2^60 := by
  unfold T24.win T24.win1
  rw [ifz_ite, s77_eq]; split_ifs
  · exact ((win2_val hp hm _ _ _ _ _ _ (s77_le c a b)).2.trans (by norm_num)).le
  · norm_num
/-- the value of a pair of distance 3 -/
def phi (c : T24.Cls) (p q : ℕ) : ℕ := (17592186044416 + (T24.ent c 1 p q <<< 1)) - (T24.ent c 0 p q <<< 1)
theorem phi_val (c : T24.Cls) (p q : ℕ) : (phi c p q : ℤ) = 2^44 + 2 * ((T24.ent c 1 p q : ℤ) - T24.ent c 0 p q) ∧ phi c p q ≤ 2^46 := by
  unfold phi
  have h1 := ent_lt c 1 p q; have h2 := ent_lt c 0 p q
  generalize T24.ent c 1 p q = x at *; generalize T24.ent c 0 p q = y at *
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  norm_num at h1 h2
  constructor
  · rw [Nat.cast_sub (by omega)]; push_cast; ring
  · norm_num; omega
/-! ### The packed windows -/
theorem idx_inj {n x y x' y' : ℕ} (hy : y < n) (hy' : y' < n) (h : x * n + y = x' * n + y') : x = x' ∧ y = y' := by
  have n0 : 0 < n := by omega
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  simp only [Nat.mul_comm _ n, Nat.mul_add_div n0, Nat.mul_add_mod, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hy', Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy', Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩
def e3 (n : ℕ) (x : Fin n × Fin n × Fin n) : ℕ := (x.1.val * n + x.2.1.val) * n + x.2.2.val
def e2 (n : ℕ) (x : Fin n × Fin n) : ℕ := x.1.val * n + x.2.val
theorem e3_inj (n : ℕ) : Function.Injective (e3 n) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  obtain ⟨h1, h2⟩ := idx_inj z.isLt z'.isLt h
  obtain ⟨h3, h4⟩ := idx_inj y.isLt y'.isLt h1
  exact Prod.ext (Fin.ext h3) (Prod.ext (Fin.ext h4) (Fin.ext h2))
theorem e2_inj (n : ℕ) : Function.Injective (e2 n) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨h1, h2⟩ := idx_inj y.isLt y'.isLt h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
theorem pl3 (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :
    T24.sumN n (fun p => T24.sumN n fun b => T24.sumN n fun q => Nat.shiftLeft (g p b q) (Nat.shiftLeft (Nat.add (Nat.mul (Nat.add (Nat.mul p n) b) n) q) 6)) =
      pl 64 (e3 n) fun x => g x.1 x.2.1 x.2.2 := by
  simp only [sumN_eq, Finset.sum_range, pl, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun b _ => sum_congr rfl fun q _ => ?_
  change g p b q <<< (((p.val * n + b.val) * n + q.val) <<< 6) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm _ (2^6)]; rfl
theorem pl3b (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :
    T24.sumN n (fun p => T24.sumN n fun b => T24.sumN n fun q => Nat.shiftLeft (g p b q) (Nat.shiftLeft (Nat.add (Nat.mul (Nat.add (Nat.mul p n) q) n) b) 6)) =
      pl 64 (e3 n) fun x => g x.1 x.2.2 x.2.1 := by
  simp only [sumN_eq, Finset.sum_range, pl, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun b _ => ?_
  change g p b q <<< (((p.val * n + q.val) * n + b.val) <<< 6) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm _ (2^6)]; rfl
theorem pl2 (n : ℕ) (g : ℕ → ℕ → ℕ) :
    T24.sumN n (fun p => T24.sumN n fun q => Nat.shiftLeft (g p q) (Nat.shiftLeft (Nat.add (Nat.mul p n) q) 6)) = pl 64 (e2 n) fun x => g x.1 x.2 := by
  simp only [sumN_eq, Finset.sum_range, pl, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  change g p q <<< ((p.val * n + q.val) <<< 6) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm _ (2^6)]; rfl
theorem winEnc {c : T24.Cls} (hp : c.ep < 2^40) (hm : c.em < 2^40) (a : ℕ) :
    Enc c.n (T24.winA c a) (T24.winB c a) (T24.farA c) (T24.win c a) (phi c) := by
  have w64 (p b q : ℕ) : T24.win c a p b q < 2^64 := (win_le hp hm a p b q).trans_lt (by norm_num)
  have f64 (p q : ℕ) : phi c p q < 2^64 := (phi_val c p q).2.trans_lt (by norm_num)
  have eA : T24.winA c a = pl 64 (e3 c.n) fun x => T24.win c a x.1 x.2.1 x.2.2 := pl3 c.n fun p b q => T24.win c a p b q
  have eB : T24.winB c a = pl 64 (e3 c.n) fun x => T24.win c a x.1 x.2.2 x.2.1 := pl3b c.n fun p b q => T24.win c a p b q
  have eF : T24.farA c = pl 64 (e2 c.n) fun x => phi c x.1 x.2 := pl2 c.n fun p q => phi c p q
  constructor
  · intro p b q h1 h2 h3
    rw [eA]; exact lane_pl (e3_inj _) (fun _ => w64 _ _ _) (⟨p, h1⟩, ⟨b, h2⟩, ⟨q, h3⟩)
  · intro p b h1 h2
    rw [eA]; exact rowL_pl (e3_inj _) (fun _ => w64 _ _ _) _ _ (fun _ => w64 _ _ _) fun j => ⟨(⟨p, h1⟩, ⟨b, h2⟩, j), rfl, rfl⟩
  · intro p q h1 h2
    rw [eB]; exact rowL_pl (e3_inj _) (fun _ => w64 _ _ _) _ _ (fun _ => w64 _ _ _) fun j => ⟨(⟨p, h1⟩, ⟨q, h2⟩, j), rfl, rfl⟩
  · intro p q h1 h2
    rw [eF]; exact lane_pl (e2_inj _) (fun _ => f64 _ _) (⟨p, h1⟩, ⟨q, h2⟩)
  · intro p h1
    rw [eF]; exact rowL_pl (e2_inj _) (fun _ => f64 _ _) _ _ (fun _ => f64 _ _) fun j => ⟨(⟨p, h1⟩, j), rfl, rfl⟩
  · exact win_le hp hm a
  · exact fun p q => (phi_val c p q).2
/-! ### Degree 4, first letters -/
theorem word4_spec {c : T24.Cls} {A B F : ℕ} {α : ℕ → ℕ → ℕ → ℕ} {φ : ℕ → ℕ → ℕ} (E : Enc c.n A B F α φ) {th s t1 t2 t3 : ℕ} (h : T24.word4 c A th s ≠ 0)
    (hs : s < c.n) (h1 : t1 < c.n) (h2 : t2 < c.n) (h3 : t3 < c.n) (l1 : s ≤ t1) (l2 : s ≤ t2) (l3 : s ≤ t3)
    (n1 : T24.has c.M (6 * T24.prd (T24.nib4 c.dgs s) (T24.nib4 c.dgs t2) + T24.prd (T24.nib4 c.dgs t1) (T24.nib4 c.dgs t3)) = 0)
    (n2 : T24.has c.M (6 * T24.prd (T24.nib4 c.dgs t1) (T24.nib4 c.dgs t3) + T24.prd (T24.nib4 c.dgs s) (T24.nib4 c.dgs t2)) = 0) :
    th ≤ α s t1 t2 + α t1 t2 t3 + α t2 t3 s + α t3 s t1 := by
  unfold T24.word4 at h
  have h := allN_spec (allN_spec (allN_spec h t1 l1 h1) t2 l2 h2) t3 l3 h3
  unfold T24.word4a at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  rw [mul_comm _ 6, mul_comm _ 6, n1, n2, Nat.add_zero, ifz_zero, E.a s t1 t2 hs h1 h2, E.a t1 t2 t3 h1 h2 h3, E.a t2 t3 s h2 h3 hs, E.a t3 s t1 h3 hs h1, ifz_ite] at h
  split_ifs at h with k
  · have k : th - (α s t1 t2 + α t1 t2 t3 + (α t2 t3 s + α t3 s t1)) = 0 := k
    omega
  · exact absurd rfl h
/-- a first letter `t i0` and a lower bound `lo` of all letters, for which the program has checked the words -/
theorem starts_spec {c : T24.Cls} {a : ℕ} {g : ℕ → ℕ → ℕ} (h : T24.starts c a g ≠ 0) {ι : Type*} [Finite ι] [Nonempty ι] (t : ι → ℕ) (ht : ∀ i, t i < c.n)
    (h7 : T24.nib4 c.fls a = 2 → ∃ i, T24.nib4 c.dgs (t i) = 7) : ∃ i0 lo, (∀ i, lo ≤ t i) ∧ g (t i0) lo ≠ 0 := by
  unfold T24.starts at h
  rw [ifz_ite] at h
  split_ifs at h with k
  · obtain ⟨i, hi⟩ := h7 (Nat.xor_eq_zero_iff.mp k)
    have := allN_spec h (t i) (Nat.zero_le _) (ht i)
    rw [ifz_ite, if_neg (eqn_ne.mpr hi)] at this
    exact ⟨i, 0, fun _ => Nat.zero_le _, this⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min t
    exact ⟨i, t i, hi, allN_spec h (t i) (Nat.zero_le _) (ht i)⟩
section
variable {c : T24.Cls} {a : ℕ} (h : T24.vert c a ≠ 0) (z : T24.nd c.n4 c.n7 (T24.nib4 c.dgs a) ≠ 0)
include h z
theorem vert_two : T24.vert2 c a (T24.nib4 c.dgs a) (T24.winA c a) (T24.winB c a) (T24.farA c) ≠ 0 := by
  unfold T24.vert T24.vert1 at h; rwa [ifz_ite, if_neg z] at h
theorem vert_4 (d : T24.nib4 c.dgs a = 4) : ∀ s < c.n, T24.word4 c (T24.winA c a) (T24.thr c a 4 4) s ≠ 0 := by
  have := vert_two h z
  rw [d] at this; unfold T24.vert2 at this
  exact fun s hs => allN_spec this s (Nat.zero_le _) hs
theorem vert_5 (d : T24.nib4 c.dgs a = 5) :
    T24.starts c a (fun s lo => T24.word5 c.n (T24.ones c.n) (T24.winA c a) (T24.winB c a) (T24.thr c a 5 5) s lo) ≠ 0 := by
  have := vert_two h z
  rw [d] at this; unfold T24.vert2 at this; exact this
theorem vert_6 (d : T24.nib4 c.dgs a = 6) :
    T24.starts c a (fun s lo => T24.word6 c.n (T24.ones c.n) (T24.winA c a) (T24.winB c a) (T24.farA c) (T24.thr c a 6 9) s lo) ≠ 0 := by
  have := vert_two h z
  rw [d] at this; unfold T24.vert2 at this; exact this
theorem vert_7 (d : T24.nib4 c.dgs a = 7) :
    T24.starts c a (fun s lo => T24.word7 c.n (T24.ones c.n) (T24.winA c a) (T24.winB c a) (T24.farA c) (T24.thr c a 7 14) s lo) ≠ 0 := by
  have := vert_two h z
  rw [d] at this; unfold T24.vert2 at this; exact this
end
theorem l48_lt (x i : ℕ) : T24.l48 x i < 2^48 := Nat.and_lt_two_pow _ (by decide)
theorem thr_val (c : T24.Cls) (a d k : ℕ) (hk : k ≤ 14) :
    T24.thr c a d k ≤ 2^62 ∧ (k : ℤ) * 2^44 + T24.l48 c.dl (d - 4) - T24.l48 c.sl a ≤ T24.thr c a d k := by
  unfold T24.thr
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  have := l48_lt c.dl (d - 4)
  generalize T24.l48 c.dl (d - 4) = x at *; generalize T24.l48 c.sl a = y at *
  norm_num at this ⊢
  constructor <;> omega
end
end P24.Class
