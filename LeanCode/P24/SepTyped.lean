import P24.SepProg

/-! Programs whose data depend on the states of the pairs and on the classes of the points. -/
noncomputable section
namespace P24.Sep
open Finset
open Plan (Poly ev hp cf add smul lin)

theorem sort3 {P : Fin 24 → Fin 24 → Fin 24 → Prop} (r : ∀ i j k, P i j k → P j k i)
    (s : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → P i j k → P j i k) {κ : Type} [LinearOrder κ] (f : Fin 24 → Fin 24 → κ) (hf : ∀ i j, f i j = f j i)
    (h : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → f i j ≤ f j k → f j k ≤ f k i → P i j k) (i j k : Fin 24) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i) : P i j k := by
  have r2 : ∀ i j k, P j k i → P i j k := fun i j k a => r _ _ _ (r _ _ _ a)
  have r1 : ∀ i j k, P k i j → P i j k := fun i j k a => r _ _ _ a
  have sw : P j i k → P i j k := s j i k h1.symm h3.symm h2.symm
  rcases le_total (f i j) (f j k) with a | a <;> rcases le_total (f j k) (f k i) with b | b <;> rcases le_total (f i j) (f k i) with c | c
  · exact h i j k h1 h2 h3 a b
  · exact h i j k h1 h2 h3 a b
  · exact sw (h j i k h1.symm h3.symm h2.symm (by rwa [hf j i, hf i k]) (by rwa [hf i k, hf k j]))
  · exact r1 _ _ _ (h k i j h3 h1 h2 c a)
  · exact sw (r2 _ _ _ (r2 _ _ _ (h k j i h2.symm h1.symm h3.symm (by rwa [hf k j, hf j i]) (by rwa [hf j i, hf i k]))))
  · exact r2 _ _ _ (h j k i h2 h3 h1 b c)
  · exact sw (r2 _ _ _ (h i k j h3.symm h2.symm h1.symm (by rw [hf i k, hf k j]; exact b) (by rw [hf k j, hf j i]; exact a)))
  · exact sw (r2 _ _ _ (h i k j h3.symm h2.symm h1.symm (by rw [hf i k, hf k j]; exact b) (by rw [hf k j, hf j i]; exact a)))

structure Table where
  K : ℕ
  R : ℕ
  /-- the half of a pair by the state of the pair and the class of the root -/
  hf : ℕ → ℕ → Half
  /-- the share of a pair by its state and the kind of the triple -/
  al : ℕ → ℕ → List ℤ

/-- The inequality of the triples with the states `s1, s2, s3`. -/
def KeyOk (T : Table) (κ ri rj rk s1 s2 s3 : ℕ) (C : ℤ) : Prop := ∀ u v w : ℝ,
  InBand (T.hf s1 ri) u → InBand (T.hf s2 rj) v → InBand (T.hf s3 rk) w → (s1 = s2 → u ≤ v) → (s2 = s3 → v ≤ w) →
  0 ≤ 1 + 2*u*v*w - u^2 - v^2 - w^2 →
  ((C + (errR (T.hf s1 rj) (T.hf s2 rj) + errR (T.hf s2 rk) (T.hf s3 rk) + errR (T.hf s3 ri) (T.hf s1 ri)) : ℤ) : ℝ) / 2^60 ≤
    (ev (T.al s1 κ) (loc (T.hf s1 ri) u) + ev (T.al s2 κ) (loc (T.hf s2 rj) v) + ev (T.al s3 κ) (loc (T.hf s3 rk) w)) / 2^60 +
    (rootR T.K T.R (T.hf s1 rj) (T.hf s2 rj) u v w + rootR T.K T.R (T.hf s2 rk) (T.hf s3 rk) v w u + rootR T.K T.R (T.hf s3 ri) (T.hf s1 ri) w u v)

def sameB (h k : Half) : Bool := decide (k.l = h.l) && decide (k.w = h.w)

def keyB (T : Table) (κ ri rj rk s1 s2 s3 : ℕ) (C : ℤ) (z : Siz) (tr : Tri) : Bool :=
  decide (0 ≤ z.m) && Nat.ble 1 T.K &&
  (shapeOk T.K T.R (T.hf s1 ri) && shapeOk T.K T.R (T.hf s1 rj) && shapeOk T.K T.R (T.hf s2 rj) && shapeOk T.K T.R (T.hf s2 rk) &&
    shapeOk T.K T.R (T.hf s3 rk) && shapeOk T.K T.R (T.hf s3 ri)) &&
  (sameB (T.hf s1 ri) (T.hf s1 rj) && sameB (T.hf s2 rj) (T.hf s2 rk) && sameB (T.hf s3 rk) (T.hf s3 ri)) &&
  cellOk z (Nat.beq s1 s2) (Nat.beq s2 s3) (mkCell T.K (T.hf s1 ri) (T.hf s1 rj) (T.hf s2 rj) (T.hf s2 rk) (T.hf s3 rk) (T.hf s3 ri) (T.al s1 κ) (T.al s2 κ) (T.al s3 κ) C) tr

theorem loc_mono {K R : ℕ} {h : Half} (hs : shapeOk K R h = true) {u v : ℝ} (a : u ≤ v) : loc h u ≤ loc h v := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  have : (0:ℝ) < h.w := by exact_mod_cast hs.2
  unfold loc
  exact div_le_div_of_nonneg_right (by linarith) this.le

theorem loc_same {h k : Half} (e : k.l = h.l ∧ k.w = h.w) (t : ℝ) : loc k t = loc h t := by unfold loc; rw [e.1, e.2]

theorem key_ok {T : Table} {κ ri rj rk s1 s2 s3 : ℕ} {C : ℤ} {z : Siz} {tr : Tri} (h : keyB T κ ri rj rk s1 s2 s3 C z tr = true) :
    KeyOk T κ ri rj rk s1 s2 s3 C := by
  intro u v w hu hv hw o1 o2 hd
  unfold keyB sameB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨m0, k1⟩, hs⟩, hb⟩, hc⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨b1, b2⟩, b3⟩ := hb
  have hs' := hs
  simp only [Bool.and_eq_true] at hs'
  refine cell_real (Nat.le_of_ble_eq_true k1) hc (by simpa using m0) hs b1 b2 b3 hu hv hw (fun e => ?_) (fun e => ?_) hd
  · have e := Nat.eq_of_beq_eq_true e
    subst e
    rw [loc_same b1]
    exact loc_mono hs'.1.1.1.1.1 (o1 rfl)
  · have e := Nat.eq_of_beq_eq_true e
    subst e
    rw [loc_same b2]
    exact loc_mono hs'.1.1.1.2 (o2 rfl)

/-! ### Sums over the third index -/
def cnt (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => cnt f n + (bif f n then 1 else 0)

theorem cnt_eq (f : ℕ → Bool) (n : ℕ) : cnt f n = ((range n).filter fun k => f k = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cnt, ih, range_add_one, filter_insert]
    cases h : f n <;> simp

theorem beq_t (a b : ℕ) : (Nat.beq a b = true) = (a = b) := propext ⟨Nat.eq_of_beq_eq_true, fun e => by subst e; exact Nat.beq_refl a⟩
theorem beq_f (a b : ℕ) : (Nat.beq a b = false) = (a ≠ b) := by
  refine propext ⟨fun h e => ?_, fun h => ?_⟩
  · subst e; rw [Nat.beq_refl] at h; cases h
  · cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- The number of third points of kind `c`. -/
def thirds (kd : ℕ → ℕ → ℕ → ℕ) (i j c : ℕ) : ℕ := cnt (fun k => !(Nat.beq k i) && (!(Nat.beq k j) && Nat.beq (kd i j k) c)) 24

theorem T1_kind (kd : ℕ → ℕ → ℕ → ℕ) (n : ℕ) (i j : Fin 24) (hk : ∀ k : Fin 24, k ≠ i → k ≠ j → kd i j k < n) (g : ℕ → ℝ) :
    T1 (fun k => g (kd i j k)) i j = ∑ c ∈ range n, (thirds kd i j c : ℝ) * g c := by
  unfold T1
  have a : ∀ k : Fin 24, (if k ≠ i ∧ k ≠ j then g (kd i j k) else 0) = ∑ c ∈ range n, (if k ≠ i ∧ k ≠ j ∧ kd i j k = c then g c else 0) := fun k => by
    by_cases h : k ≠ i ∧ k ≠ j
    · rw [if_pos h, sum_eq_single (kd i j k)]
      · rw [if_pos ⟨h.1, h.2, rfl⟩]
      · exact fun c _ hc => if_neg fun e => hc e.2.2.symm
      · exact fun hc => absurd (mem_range.mpr (hk k h.1 h.2)) hc
    · rw [if_neg h, sum_eq_zero fun c _ => if_neg fun e => h ⟨e.1, e.2.1⟩]
  rw [sum_congr rfl fun k _ => a k, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [thirds, cnt_eq]
  refine card_bij (fun k _ => k.val) (fun k hk => ?_) (fun k _ k' _ e => Fin.ext e) (fun k hk => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_t, beq_f] at hk ⊢
    exact ⟨k.isLt, fun e => hk.1 (Fin.ext e), fun e => hk.2.1 (Fin.ext e), hk.2.2⟩
  · simp only [mem_filter, mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_t, beq_f] at hk
    refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e => hk.2.1 (congrArg Fin.val e), fun e => hk.2.2.1 (congrArg Fin.val e), hk.2.2.2⟩

/-- `∑ m_c a_c`. -/
def mix (m : ℕ → ℕ) (a : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 => add (mix m a n) (smul (Int.ofNat (m n)) (a n))

theorem ev_mix (m : ℕ → ℕ) (a : ℕ → List ℤ) (n : ℕ) (x : ℝ) : ev (mix m a n) x = ∑ c ∈ range n, (m c : ℝ) * ev (a c) x := by
  induction n with
  | zero => simp [mix]
  | succ n ih => rw [mix, Plan.ev_add, Plan.ev_smul, ih, sum_range_succ]; simp

theorem S2_kind (ty : ℕ → ℕ → ℕ) (n : ℕ) (N : ℕ → ℕ) (hN : ∀ c, c < n → ∑ i : Fin 24, cnt (fun j => !(Nat.beq j i) && Nat.beq (ty i j) c) 24 = N c)
    (ht : ∀ i j : Fin 24, i ≠ j → ty i j < n) (g : ℕ → ℝ) : S2 (fun i j : Fin 24 => g (ty i j)) = ∑ c ∈ range n, (N c : ℝ) * g c := by
  unfold S2
  have a : ∀ i j : Fin 24, (if i ≠ j then g (ty i j) else 0) = ∑ c ∈ range n, (if j ≠ i ∧ ty i j = c then g c else 0) := fun i j => by
    by_cases h : i ≠ j
    · rw [if_pos h, sum_eq_single (ty i j)]
      · rw [if_pos ⟨h.symm, rfl⟩]
      · exact fun c _ hc => if_neg fun e => hc e.2.symm
      · exact fun hc => absurd (mem_range.mpr (ht i j h)) hc
    · rw [if_neg h, sum_eq_zero fun c _ => if_neg fun e => h (Ne.symm e.1)]
  have b : ∀ i : Fin 24, ∑ j : Fin 24, (if i ≠ j then g (ty i j) else 0) = ∑ c ∈ range n, ((cnt (fun j => !(Nat.beq j i) && Nat.beq (ty i j) c) 24 : ℕ) : ℝ) * g c := fun i => by
    rw [sum_congr rfl fun j _ => a i j, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    rw [cnt_eq]
    refine card_bij (fun k _ => k.val) (fun k hk => ?_) (fun k _ k' _ e => Fin.ext e) (fun k hk => ?_)
    · simp only [mem_filter, mem_univ, true_and, mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_t, beq_f] at hk ⊢
      exact ⟨k.isLt, fun e => hk.1 (Fin.ext e), hk.2⟩
    · simp only [mem_filter, mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_t, beq_f] at hk
      refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun e => hk.2.1 (congrArg Fin.val e), hk.2.2⟩
  rw [sum_congr rfl fun i _ => b i, sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [← sum_mul, ← hN c (mem_range.mp hc)]
  push_cast; rfl

/-- What a program needs from the types of pairs, the classes of points and the kinds of triples, which are functions of the labels. -/
structure Typing (ty : ℕ → ℕ → ℕ) (ro : ℕ → ℕ) (kd : ℕ → ℕ → ℕ → ℕ) (nt nk : ℕ) (mul : ℕ → ℕ → ℕ) (N : ℕ → ℕ) : Prop where
  rot : ∀ i j k : Fin 24, kd j k i = kd i j k
  swap : ∀ i j k : Fin 24, kd j i k = kd i j k
  tsymm : ∀ i j : Fin 24, ty j i = ty i j
  kd_lt : ∀ i j k : Fin 24, i ≠ j → k ≠ i → k ≠ j → kd i j k < nk
  ty_lt : ∀ i j : Fin 24, i ≠ j → ty i j < nt
  thirds : ∀ i j : Fin 24, i ≠ j → ∀ c, c < nk → thirds kd i j c = mul (ty i j) c
  count : ∀ c, c < nt → ∑ i : Fin 24, cnt (fun j => !(Nat.beq j i) && Nat.beq (ty i j) c) 24 = N c

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN f n && f n
theorem allN_ok {f : ℕ → Bool} : ∀ {n : ℕ}, allN f n = true → ∀ k, k < n → f k = true
  | n+1, h, k, hk => by
    rw [allN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with g | g
    · exact allN_ok h.1 k g
    · exact g ▸ h.2
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (sumN f n) (f n)
theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

def typB1 (ty : ℕ → ℕ → ℕ) (kd : ℕ → ℕ → ℕ → ℕ) (nt nk : ℕ) : Bool :=
  allN (fun i => allN (fun j => Nat.beq (ty j i) (ty i j) && Nat.blt (ty i j) nt &&
    allN (fun k => Nat.beq (kd j k i) (kd i j k) && Nat.beq (kd j i k) (kd i j k) && Nat.blt (kd i j k) nk) 24) 24) 24
/-- The numbers of the third points of all kinds in one number. -/
def pk (f : ℕ → ℕ) (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bif p n then Nat.add (pk f p n) (Nat.shiftLeft 1 (Nat.mul 8 (f n))) else pk f p n
def typB2 (ty : ℕ → ℕ → ℕ) (kd : ℕ → ℕ → ℕ → ℕ) (nk : ℕ) (mul : ℕ → ℕ → ℕ) : Bool :=
  allN (fun t => allN (fun c => Nat.blt (mul t c) 256) nk) 24 && allN (fun i => allN (fun j => Nat.beq i j || (Nat.blt (ty i j) 24 &&
    Nat.beq (pk (kd i j) (fun k => !(Nat.beq k i) && !(Nat.beq k j)) 24) (sumN (fun c => Nat.shiftLeft (mul (ty i j) c) (Nat.mul 8 c)) nk))) 24) 24

theorem pk_eq (f : ℕ → ℕ) (p : ℕ → Bool) (m : ℕ) : ∀ n, (∀ k, k < n → f k < m) →
    pk f p n = CAP.packSum 8 m (fun c => cnt (fun k => p k && Nat.beq (f k) c) n)
  | 0, _ => by simp [pk, CAP.packSum, cnt]
  | n+1, h => by
    have ih := pk_eq f p m n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have fm := h n (Nat.lt_succ_self n)
    cases e : p n
    · simp only [pk, e, cond_false, cnt, Bool.false_and, add_zero]; exact ih
    · simp only [pk, e, cond_true, cnt, Bool.true_and]
      show pk f p n + 1 <<< (8 * f n) = _
      rw [ih, Nat.one_shiftLeft]
      simp only [CAP.packSum, add_mul, sum_add_distrib]
      congr 1
      rw [sum_eq_single_of_mem (f n) (mem_range.mpr fm)]
      · simp [beq_t]
      · intro c _ hc
        rw [(beq_f _ _).mpr hc.symm]; simp

theorem cnt_le (f : ℕ → Bool) (n : ℕ) : cnt f n ≤ n := by
  rw [cnt_eq]; exact (card_filter_le _ _).trans_eq (card_range n)

def typB3 (ty : ℕ → ℕ → ℕ) (nt : ℕ) (N : ℕ → ℕ) : Bool :=
  allN (fun c => Nat.beq (sumN (fun i => cnt (fun j => !(Nat.beq j i) && Nat.beq (ty i j) c) 24) 24) (N c)) nt

theorem typing_of {ty : ℕ → ℕ → ℕ} {ro : ℕ → ℕ} {kd : ℕ → ℕ → ℕ → ℕ} {nt nk : ℕ} {mul : ℕ → ℕ → ℕ} {N : ℕ → ℕ}
    (h1 : typB1 ty kd nt nk = true) (h2 : typB2 ty kd nk mul = true) (h3 : typB3 ty nt N = true) : Typing ty ro kd nt nk mul N := by
  have a : ∀ i j : Fin 24, _ := fun i j => allN_ok (allN_ok h1 i i.isLt) j j.isLt
  simp only [Bool.and_eq_true, beq_t, Nat.blt_eq] at a
  have b : ∀ i j k : Fin 24, _ := fun i j k => allN_ok (a i j).2 k k.isLt
  simp only [Bool.and_eq_true, beq_t, Nat.blt_eq] at b
  refine ⟨fun i j k => (b i j k).1.1, fun i j k => (b i j k).1.2, fun i j => (a i j).1.1, fun i j k _ _ _ => (b i j k).2, fun i j _ => (a i j).1.2, fun i j h c hc => ?_, fun c hc => ?_⟩
  · rw [typB2, Bool.and_eq_true] at h2
    have d := allN_ok (allN_ok h2.2 i i.isLt) j j.isLt
    rw [Bool.or_eq_true, beq_t, Bool.and_eq_true, Nat.blt_eq, beq_t, pk_eq (kd i j) _ nk 24 (fun k hk => (b i j ⟨k, hk⟩).2), sumN_eq] at d
    rcases d with d | ⟨t24, d⟩
    · exact absurd (Fin.ext d) h
    · have m := fun c hc => allN_ok (allN_ok h2.1 _ t24) c hc
      simp only [Nat.blt_eq] at m
      have e1 := CAP.slot_packSum 8 nk (fun c => cnt (fun k => (!(Nat.beq k i) && !(Nat.beq k j)) && Nat.beq (kd i j k) c) 24) (fun c _ => (cnt_le _ _).trans_lt (by norm_num)) c hc
      have e2 := CAP.slot_packSum 8 nk (fun c => mul (ty i j) c) (fun c hc => m c hc) c hc
      rw [d] at e1
      have e3 : (∑ c ∈ range nk, Nat.shiftLeft (mul (ty i j) c) (Nat.mul 8 c)) = CAP.packSum 8 nk (fun c => mul (ty i j) c) :=
        sum_congr rfl fun c _ => Nat.shiftLeft_eq _ _
      rw [e3, e2] at e1
      rw [thirds, e1]
      congr 1; funext k; rw [Bool.and_assoc]
  · have d := allN_ok h3 c hc
    rw [beq_t, sumN_eq] at d
    rw [← d, Finset.sum_range]

theorem typed {Y : Config} (ha : admissible Y) (hs : stationary Y) (T : Table) {ty : ℕ → ℕ → ℕ} {ro : ℕ → ℕ} {kd : ℕ → ℕ → ℕ → ℕ} {nt nk : ℕ} {mul : ℕ → ℕ → ℕ} {N : ℕ → ℕ}
    (Ty : Typing ty ro kd nt nk mul N) (rows : List (List (List ℤ))) (Ck : ℕ → ℤ) (st : Fin 24 → Fin 24 → ℕ) (sh : Fin 24 → Fin 24 → ℝ)
    (ss : ∀ i j, st j i = st i j) (hg : ∀ i j, i ≠ j → HalfGood T.K T.R (T.hf (st i j) (ro i)))
    (hb : ∀ i j, i ≠ j → InBand (T.hf (st i j) (ro i)) (tt Y i j))
    (hl : ∀ i j, i ≠ j → (T.hf (st i j) (ro j)).l = (T.hf (st i j) (ro i)).l ∧ (T.hf (st i j) (ro j)).w = (T.hf (st i j) (ro i)).w)
    (hkey : ∀ i j k : Fin 24, i ≠ j → j ≠ k → k ≠ i → st i j ≤ st j k → st j k ≤ st k i →
      KeyOk T (kd i j k) (ro i) (ro j) (ro k) (st i j) (st j k) (st k i) (Ck (kd i j k)))
    (hpair : ∀ i j : Fin 24, i ≠ j → ev (mix (mul (ty i j)) (T.al (st i j)) nk) (loc (T.hf (st i j) (ro i)) (tt Y i j)) / 2^60 + sh i j ≤
      cf (tt Y i j) + (1 + tt Y i j) * cf (tt Y i j) * (Fv (T.hf (st i j) (ro i)) (tt Y i j) + Fv (T.hf (st i j) (ro j)) (tt Y i j)) / 2 -
        (diagR T.K T.R (T.hf (st i j) (ro i)) (tt Y i j) + diagR T.K T.R (T.hf (st i j) (ro j)) (tt Y i j)) / 2 - ev (hp rows (ro i) (ro j)) (tt Y i j) / 2^60) :
    ((∑ t ∈ range nt, (N t : ℤ) * ∑ c ∈ range nk, (mul t c : ℤ) * Ck c : ℤ) : ℝ) / 2^60 - 3 * (∑ i : Fin 24, ((hp rows (ro i) (ro i)).sum : ℝ)) / 2^60 + 3 * S2 sh ≤ 6 * energy Y := by
  let H : Fin 24 → Fin 24 → Half := fun i j => T.hf (st i j) (ro i)
  let Al : Fin 24 → Fin 24 → Fin 24 → Poly := fun i j k => T.al (st i j) (kd i j k)
  let C : Fin 24 → Fin 24 → Fin 24 → ℤ := fun i j k => Ck (kd i j k)
  have hl' : ∀ i j, i ≠ j → (H j i).l = (H i j).l ∧ (H j i).w = (H i j).w := fun i j h => by
    simp only [H]; rw [ss i j]; exact hl i j h
  have hC : ∀ i j k, C j k i = C i j k := fun i j k => by simp only [C]; rw [Ty.rot]
  have cell : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → Cel Y T.K T.R H Al C i j k := by
    refine sort3 (P := fun i j k => Cel Y T.K T.R H Al C i j k) (fun i j k h => h.rot hC)
      (fun i j k h1 h2 h3 h => h.swap (fun i j k => by simp only [C]; rw [Ty.swap]) (fun i j k => by simp only [Al]; rw [Ty.swap, ss i j]) hl' h1 h2 h3)
      (κ := ℕ ×ₗ ℝ) (fun i j => toLex (st i j, tt Y i j)) (fun i j => by simp only [ss i j, tt_symm (Y := Y) i j]) (fun i j k h1 h2 h3 a b => ?_)
    have a' := Prod.Lex.toLex_le_toLex.mp a
    have b' := Prod.Lex.toLex_le_toLex.mp b
    simp only at a' b'
    have k1 := hkey i j k h1 h2 h3 (by rcases a' with h | h <;> omega) (by rcases b' with h | h <;> omega)
      (tt Y i j) (tt Y j k) (tt Y k i) (hb i j h1) (hb j k h2) (hb k i h3)
      (fun e => by rcases a' with h | h <;> [omega; exact h.2]) (fun e => by rcases b' with h | h <;> [omega; exact h.2]) (gram ha i j k)
    unfold Cel
    simp only [H, Al, C]
    rw [ss i j, ss j k, ss k i, Ty.rot i j k, ← Ty.rot k i j]
    exact k1
  have p := prog ha hs rows (fun i => ro i) sh (H := H) (Al := Al) (C := C) hg hb cell (fun i j h => by
    have e := T1_kind kd nk i j (fun k h1 h2 => Ty.kd_lt i j k h h1 h2) (fun c => ev (T.al (st i j) c) (loc (T.hf (st i j) (ro i)) (tt Y i j)) / 2^60)
    have q := hpair i j h
    rw [ev_mix, sum_div] at q
    simp only [H, Al]
    rw [e, ss i j]
    refine le_trans (le_of_eq ?_) q
    congr 1
    refine sum_congr rfl fun c hc => ?_
    rw [Ty.thirds i j h c (mem_range.mp hc)]; ring)
  have sC : S3 (fun i j k => (C i j k : ℝ)) = ((∑ t ∈ range nt, (N t : ℤ) * ∑ c ∈ range nk, (mul t c : ℤ) * Ck c : ℤ) : ℝ) := by
    rw [S3_pairs]
    have a : S2 (fun i j => T1 (fun k => (C i j k : ℝ)) i j) = S2 (fun i j : Fin 24 => (fun t => ∑ c ∈ range nk, (mul t c : ℝ) * (Ck c : ℝ)) (ty i j)) := by
      unfold S2
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i ≠ j
      · rw [if_pos h, if_pos h]
        show T1 (fun k : Fin 24 => (Ck (kd i j k) : ℝ)) i j = ∑ c ∈ range nk, (mul (ty i j) c : ℝ) * (Ck c : ℝ)
        rw [T1_kind kd nk i j (fun k h1 h2 => Ty.kd_lt i j k h h1 h2) (fun c => (Ck c : ℝ))]
        exact sum_congr rfl fun c hc => by rw [Ty.thirds i j h c (mem_range.mp hc)]
      · rw [if_neg h, if_neg h]
    rw [a]
    refine (S2_kind ty nt N Ty.count Ty.ty_lt (fun t => ∑ c ∈ range nk, (mul t c : ℝ) * (Ck c : ℝ))).trans ?_
    push_cast; rfl
  rw [sC] at p
  exact p

end P24.Sep
