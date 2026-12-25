import P24.AngPairDef
import P24.AngTri

/-! # The marked pairs: lists of codes, and the pairs opposite across a weak edge -/
namespace P24.Ang
open P24 CaseGeometry Finset
noncomputable section

/-- the bits outside the diagonal lanes are lowest bits of lanes with the property `T` -/
def Bitm (X : ℕ) (T : Label → Label → Prop) : Prop :=
  ∀ i j : Label, i ≠ j → ∀ r < 36, X.testBit (36 * (24 * i.val + j.val) + r) = true → r = 0 ∧ T i j
theorem Bitm.marks {X : ℕ} {T : Label → Label → Prop} (h : Bitm X T) : Marks X T := by
  intro i j hij
  have k := h i j hij
  have e : lan X (24 * i + j) = if X.testBit (36 * (24 * i.val + j.val)) = true then 1 else 0 := by
    refine Nat.eq_of_testBit_eq fun r => ?_
    unfold lan
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hr : r < 36
    · rw [decide_eq_true hr, Bool.true_and]
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [Nat.add_zero]; split_ifs with b <;> simp [b]
      · have : X.testBit (36 * (24 * i.val + j.val) + r) = false := Bool.eq_false_iff.mpr fun b => by have := (k r hr b).1; omega
        rw [this]
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        split_ifs <;> simp [Nat.testBit_succ]
    · rw [decide_eq_false hr, Bool.false_and]
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      split_ifs <;> simp [Nat.testBit_succ]
  refine ⟨by rw [e]; split_ifs <;> omega, fun h0 => ?_⟩
  rw [e] at h0
  by_cases b : X.testBit (36 * (24 * i.val + j.val)) = true
  · exact (k 0 (by norm_num) (by rw [Nat.add_zero]; exact b)).2
  · rw [if_neg b] at h0; exact absurd rfl h0
theorem Bitm.zero (T : Label → Label → Prop) : Bitm 0 T := fun i j _ r _ h => by simp at h
theorem Bitm.or {X X' : ℕ} {T : Label → Label → Prop} (h : Bitm X T) (h' : Bitm X' T) : Bitm (Nat.lor X X') T := by
  intro i j hij r hr b
  have b : (X ||| X').testBit _ = true := b
  rw [Nat.testBit_or, Bool.or_eq_true] at b
  exact b.elim (h i j hij r hr) (h' i j hij r hr)
/-- both lanes of one pair; a pair of equal labels only touches its diagonal lane -/
theorem Bitm.pair {T : Label → Label → Prop} (hT : ∀ i j, T i j → T j i) {x y : ℕ} (hx : x < 24) (hy : y < 24) (h : x ≠ y → T (vx x) (vx y)) :
    Bitm (2 ^ (36 * (24 * x + y)) + 2 ^ (36 * (24 * y + x))) T := by
  intro i j hij r hr b
  have hi := i.isLt; have hj := j.isLt
  have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
  by_cases hxy : x = y
  · subst hxy
    rw [← two_mul, ← pow_succ', Nat.testBit_two_pow, decide_eq_true_iff] at b
    omega
  · have e : 2 ^ (36 * (24 * x + y)) + 2 ^ (36 * (24 * y + x)) = ∑ d ∈ ({36 * (24 * x + y), 36 * (24 * y + x)} : Finset ℕ), 2 ^ d := by
      rw [sum_pair (by omega)]
    rw [e, P24.Walk.testBit_sum, decide_eq_true_iff, mem_insert, mem_singleton] at b
    rcases b with b | b
    · obtain ⟨rfl, u, v⟩ : r = 0 ∧ i.val = x ∧ j.val = y := by omega
      have := h hxy
      rw [← u, ← v, vx_fin, vx_fin] at this
      exact ⟨rfl, this⟩
    · obtain ⟨rfl, u, v⟩ : r = 0 ∧ i.val = y ∧ j.val = x := by omega
      have := h hxy
      rw [← u, ← v, vx_fin, vx_fin] at this
      exact ⟨rfl, hT _ _ this⟩
theorem pairsL_cons (p : ℕ) (l : List ℕ) : T24.Ang.pairsL (p :: l) =
    Nat.lor (2 ^ (36 * (24 * (p / 32) + p % 32)) + 2 ^ (36 * (24 * (p % 32) + p / 32))) (T24.Ang.pairsL l) := by
  show Nat.lor (1 <<< (36 * (24 * (p >>> 5) + Nat.land p (2 ^ 5 - 1))) + 1 <<< (36 * (24 * Nat.land p (2 ^ 5 - 1) + p >>> 5))) (T24.Ang.pairsL l) = _
  rw [land_ones, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, show (2:ℕ) ^ 5 = 32 from rfl]
theorem list_bitm {T : Label → Label → Prop} (hT : ∀ i j, T i j → T j i) (l : List ℕ)
    (h : ∀ p ∈ l, p / 32 < 24 ∧ p % 32 < 24 ∧ (p / 32 ≠ p % 32 → T (vx (p / 32)) (vx (p % 32)))) : Bitm (T24.Ang.pairsL l) T := by
  induction l with
  | nil => exact Bitm.zero T
  | cons p l ih =>
    rw [pairsL_cons]
    obtain ⟨a, b, c⟩ := h p List.mem_cons_self
    exact (Bitm.pair hT a b c).or (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
/-- **The pairs of a list.** -/
theorem list_marks : ListMarks := fun l _ hT h => (list_bitm hT l fun p hp => ⟨(h p hp).1, (h p hp).2.1, fun _ => (h p hp).2.2⟩).marks

/-! ### The vertices opposite to an edge -/
/-- one face in the program `opp` -/
def ost (F e f q : ℕ) : ℕ := if fe F f 0 = e then 32 * q + fv F f 0 else if fe F f 1 = e then 32 * q + fv F f 1 else if fe F f 2 = e then 32 * q + fv F f 2 else q
def oStep (F e f : ℕ) (ih : ℕ → ℕ) (q : ℕ) : ℕ :=
  T24.Ang.ifz (Nat.add (Nat.sub (fe F f 0) e) (Nat.sub e (fe F f 0))) (ih (Nat.lor (Nat.shiftLeft q 5) (fv F f 0)))
    (T24.Ang.ifz (Nat.add (Nat.sub (fe F f 1) e) (Nat.sub e (fe F f 1))) (ih (Nat.lor (Nat.shiftLeft q 5) (fv F f 1)))
      (T24.Ang.ifz (Nat.add (Nat.sub (fe F f 2) e) (Nat.sub e (fe F f 2))) (ih (Nat.lor (Nat.shiftLeft q 5) (fv F f 2))) (ih q)))
def opN (F e n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun q => q) (oStep F e) n
theorem oStep_eq (F e : ℕ) : (fun (f : ℕ) (ih : ℕ → ℕ) (q : ℕ) => (fun g =>
    T24.Ang.ifz (Nat.add (Nat.sub (T24.Ang.bits g 15 7) e) (Nat.sub e (T24.Ang.bits g 15 7))) (ih (Nat.lor (Nat.shiftLeft q 5) (T24.Ang.bits g 0 5)))
    (T24.Ang.ifz (Nat.add (Nat.sub (T24.Ang.bits g 22 7) e) (Nat.sub e (T24.Ang.bits g 22 7))) (ih (Nat.lor (Nat.shiftLeft q 5) (T24.Ang.bits g 5 5)))
    (T24.Ang.ifz (Nat.add (Nat.sub (T24.Ang.bits g 29 7) e) (Nat.sub e (T24.Ang.bits g 29 7))) (ih (Nat.lor (Nat.shiftLeft q 5) (T24.Ang.bits g 10 5))) (ih q))))
    (T24.Ang.bits F (Nat.mul 40 f) 40)) = oStep F e := by
  funext f ih q
  have a0 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 15 7 = fe F f 0 := rfl
  have a1 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 22 7 = fe F f 1 := rfl
  have a2 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 29 7 = fe F f 2 := rfl
  have b0 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 0 5 = fv F f 0 := rfl
  have b1 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 5 5 = fv F f 1 := rfl
  have b2 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 10 5 = fv F f 2 := rfl
  beta_reduce
  rw [a0, a1, a2, b0, b1, b2]
  unfold oStep
  with_reducible rfl
theorem opp_eq (F e : ℕ) : T24.Ang.opp F e = opN F e 44 0 := by
  unfold T24.Ang.opp opN
  rw [oStep_eq]
theorem opN_succ (F e n q : ℕ) : opN F e (n + 1) q = opN F e n (ost F e n q) := by
  show oStep F e n (opN F e n) q = _
  have l (i : ℕ) : Nat.lor (Nat.shiftLeft q 5) (fv F n i) = 32 * q + fv F n i := by
    have : fv F n i < 2 ^ 5 := bits_lt _ _ 5
    show q <<< 5 ||| _ = _
    rw [← Nat.shiftLeft_add_eq_or_of_lt this, Nat.shiftLeft_eq]; ring
  unfold oStep ost
  rw [ifz_eq, ifz_eq, ifz_eq, l, l, l]
  split_ifs <;> rfl
theorem opN_none {F e : ℕ} : ∀ n, (∀ f < n, ∀ q, ost F e f q = q) → ∀ q, opN F e n q = q := by
  intro n
  induction n with
  | zero => intro _ q; rfl
  | succ n ih => intro h q; rw [opN_succ, h n (by omega), ih fun f hf => h f (by omega)]
theorem opN_one {F e f0 : ℕ} : ∀ n, f0 < n → (∀ f < n, f ≠ f0 → ∀ q, ost F e f q = q) → ∀ q, opN F e n q = ost F e f0 q := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h0 h q
    rw [opN_succ]
    by_cases hn : n = f0
    · subst hn; exact opN_none n (fun f hf => h f (by omega) (by omega)) _
    · rw [h n (by omega) hn]; exact ih (by omega) (fun f hf => h f (by omega)) q
theorem opN_two {F e f0 f1 : ℕ} (h01 : f0 < f1) : ∀ n, f1 < n → (∀ f < n, f ≠ f0 → f ≠ f1 → ∀ q, ost F e f q = q) → ∀ q, opN F e n q = ost F e f0 (ost F e f1 q) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h0 h q
    rw [opN_succ]
    by_cases hn : n = f1
    · subst hn; exact opN_one n h01 (fun f hf hf' => h f (by omega) hf' (by omega)) _
    · rw [h n (by omega) (by omega) hn]; exact ih (by omega) (fun f hf => h f (by omega)) q

/-- the three sides of a face are different edges -/
theorem FaceOK.side_inj {F E f : ℕ} (o : FaceOK F E f) {s s' : ℕ} (hs : s < 3) (hs' : s' < 3) (h : fe F f s = fe F f s') : s = s' := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
  have p := o.v01; have q := o.v12
  interval_cases s <;> interval_cases s' <;> first | rfl | (exfalso; rw [h] at a0 b0; omega) | (exfalso; rw [h] at a1 b1; omega) | (exfalso; rw [h] at a2 b2; omega)
theorem ost_side {F E e f s : ℕ} (o : FaceOK F E f) (hs : s < 3) (h : fe F f s = e) (q : ℕ) : ost F e f q = 32 * q + fv F f s := by
  have k {s'} (hs' : s' < 3) (h' : fe F f s' = e) := o.side_inj hs' hs (h'.trans h.symm)
  unfold ost
  split_ifs with a b c
  · rw [k (by norm_num) a]
  · rw [k (by norm_num) b]
  · rw [k (by norm_num) c]
  · interval_cases s <;> contradiction
theorem ost_none {F e f : ℕ} (h : ∀ s < 3, fe F f s ≠ e) (q : ℕ) : ost F e f q = q := by
  unfold ost
  rw [if_neg (h 0 (by norm_num)), if_neg (h 1 (by norm_num)), if_neg (h 2 (by norm_num))]

/-! ### The four other sides -/
theorem le_raise (L e c : ℕ) : L ≤ T24.Ang.raise L e c := Nat.le_add_right _ _
theorem raise_fix {L e c : ℕ} (h : T24.Ang.raise L e c ≤ L) : c ≤ rg L e := by
  have h : L + (c - T24.Ang.rng L e) <<< (8 * e) ≤ L := h
  rw [rng_rg, Nat.shiftLeft_eq] at h
  have h0 : (c - rg L e) * 2 ^ (8 * e) = 0 := by omega
  rcases Nat.mul_eq_zero.mp h0 with h | h
  · omega
  · exact absurd h (Nat.pow_pos (by norm_num)).ne'
theorem le_rExt (F e : ℕ) : ∀ n L, L ≤ rExt F e n L := by
  intro n
  induction n with
  | zero => intro L; exact le_rfl
  | succ n ih =>
    intro L
    show L ≤ rStep F e n (rExt F e n) L
    unfold rStep
    rw [ifz_eq, ifz_eq, ifz_eq]
    split_ifs
    · exact ((le_raise _ _ _).trans (le_raise _ _ _)).trans (ih _)
    · exact ((le_raise _ _ _).trans (le_raise _ _ _)).trans (ih _)
    · exact ((le_raise _ _ _).trans (le_raise _ _ _)).trans (ih _)
    · exact ih _
/-- if `raiseExt` changes nothing then the other sides of the faces at `e` have a lower end of at least 8 -/
theorem rExt_fix {F E e : ℕ} : ∀ n, (∀ f < n, FaceOK F E f) → ∀ L, rExt F e n L ≤ L → ∀ f < n, ∀ s < 3, ∀ s' < 3, s ≠ s' → fe F f s = e → 8 ≤ rg L (fe F f s') := by
  intro n
  induction n with
  | zero => intro _ L _ f hf; omega
  | succ n ih =>
    intro fo L h f hf s hs s' hs' hss hfe
    have ih := ih fun f hf => fo f (by omega)
    have h : rStep F e n (rExt F e n) L ≤ L := h
    have two {a b : ℕ} (h : rExt F e n (T24.Ang.raise (T24.Ang.raise L a 8) b 8) ≤ L) : rExt F e n L ≤ L ∧ 8 ≤ rg L a ∧ 8 ≤ rg L b := by
      have h1 := le_raise L a 8
      have h2 := le_raise (T24.Ang.raise L a 8) b 8
      have h3 := le_rExt F e n (T24.Ang.raise (T24.Ang.raise L a 8) b 8)
      have e1 : T24.Ang.raise L a 8 = L := by omega
      rw [e1] at h h2 h3
      have e2 : T24.Ang.raise L b 8 = L := by omega
      rw [e2] at h
      exact ⟨h, raise_fix e1.le, raise_fix e2.le⟩
    have o := fo n (by omega)
    have three {t : ℕ} (ht : t < 3) (h : fe F n t = e) (hn : f = n) : s = t := by
      subst hn; exact o.side_inj hs ht (hfe.trans h.symm)
    unfold rStep at h
    rw [ifz_eq, ifz_eq, ifz_eq] at h
    split_ifs at h with a b c
    · obtain ⟨k0, k1, k2⟩ := two h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | hf
      · exact ih L k0 f hf s hs s' hs' hss hfe
      · have := three (by norm_num) a hf; subst this; subst hf
        interval_cases s'
        · exact absurd rfl hss
        · exact k1
        · exact k2
    · obtain ⟨k0, k1, k2⟩ := two h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | hf
      · exact ih L k0 f hf s hs s' hs' hss hfe
      · have := three (by norm_num) b hf; subst this; subst hf
        interval_cases s'
        · exact k1
        · exact absurd rfl hss
        · exact k2
    · obtain ⟨k0, k1, k2⟩ := two h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | hf
      · exact ih L k0 f hf s hs s' hs' hss hfe
      · have := three (by norm_num) c hf; subst this; subst hf
        interval_cases s'
        · exact k1
        · exact k2
        · exact absurd rfl hss
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | hf
      · exact ih L h f hf s hs s' hs' hss hfe
      · subst hf; exfalso; interval_cases s <;> contradiction

section
variable {Y : Config} {A : Faceted Y} {M E F : ℕ} {σ : Equiv.Perm Label}
/-- the triangle of a face, seen from its side `s`; the products of the two other sides -/
theorem face_side (h16 : S16) (hY : Low Y) (hσ : Num A M σ) (hE : edgOK M E = true) (top : E < 2 ^ 660) {f s : ℕ} (o : FaceOK F E f) (hs : s < 3) :
    fv F f s < 24 ∧ Tri A (σ (vx (ea E (fe F f s)))) (σ (vx (eb E (fe F f s)))) (σ (vx (fv F f s))) ∧
    ((∀ s' < 3, s ≠ s' → 0.54 ≤ ed E (fun i => Y (σ i)) (fe F f s')) → 0.54 ≤ prod Y (σ (vx (ea E (fe F f s)))) (σ (vx (fv F f s))) ∧
      0.54 ≤ prod Y (σ (vx (eb E (fe F f s)))) (σ (vx (fv F f s)))) := by
  obtain ⟨lt, t01, t02, t12⟩ := face_adj hE top o
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
  have h1 := o.v01; have h2 := o.v12
  have sy (a b : Label) : A.tab a b = A.tab b a := A.mask_sym a b
  have lp (a : Label) : A.tab a a = false := A.mask_loop a
  have ne {a b : Label} (h : A.tab a b = true) : a ≠ b := fun e => by rw [e, lp] at h; exact absurd h (by decide)
  rw [← hσ] at t01 t02 t12
  have tri {a b c : Label} (ab : A.tab a b = true) (bc : A.tab b c = true) (ca : A.tab c a = true) : Tri A a b c :=
    ⟨ne ab, ne bc, ne ca, h16 Y hY A (triangle_in_faces A.mask_sym ⟨ne ab, ne bc, ne ca, ab, bc, ca⟩)⟩
  have t10 := (sy _ _).trans t01; have t20 := (sy _ _).trans t02; have t21 := (sy _ _).trans t12
  have p0 : ed E (fun i => Y (σ i)) (fe F f 0) = prod Y (σ (vx (fv F f 1))) (σ (vx (fv F f 2))) := by unfold ed; rw [a0, b0]; rfl
  have p1 : ed E (fun i => Y (σ i)) (fe F f 1) = prod Y (σ (vx (fv F f 0))) (σ (vx (fv F f 2))) := by unfold ed; rw [a1, b1]; rfl
  have p2 : ed E (fun i => Y (σ i)) (fe F f 2) = prod Y (σ (vx (fv F f 0))) (σ (vx (fv F f 1))) := by unfold ed; rw [a2, b2]; rfl
  interval_cases s
  · rw [a0, b0]
    refine ⟨by omega, tri t12 t20 t01, fun k => ⟨?_, ?_⟩⟩
    · rw [prod_comm, ← p2]; exact k 2 (by norm_num) (by norm_num)
    · rw [prod_comm, ← p1]; exact k 1 (by norm_num) (by norm_num)
  · rw [a1, b1]
    refine ⟨by omega, tri t02 t21 t10, fun k => ⟨?_, ?_⟩⟩
    · rw [← p2]; exact k 2 (by norm_num) (by norm_num)
    · rw [prod_comm, ← p0]; exact k 0 (by norm_num) (by norm_num)
  · rw [a2, b2]
    refine ⟨by omega, tri t01 t12 t20, fun k => ⟨?_, ?_⟩⟩
    · rw [← p1]; exact k 1 (by norm_num) (by norm_num)
    · rw [← p0]; exact k 0 (by norm_num) (by norm_num)

/-- the code of the pair opposite to a weak edge with strong neighbours -/
theorem opp_spec (h16 : S16) (h24 : S24) (hY : Low Y) (hσ : Num A M σ) (he : T24.Ang.edgesOK E = true) (hf : T24.Ang.facesOK F E M = true) (hE : edgOK M E = true)
    {LO HI e : ℕ} (r : Rge E (fun i => Y (σ i)) LO HI) (h7 : rg HI e ≤ 7) (h8 : T24.Ang.raiseExt F e LO ≤ LO) :
    T24.Ang.opp F e / 32 < 24 ∧ T24.Ang.opp F e % 32 < 24 ∧ (T24.Ang.opp F e / 32 ≠ T24.Ang.opp F e % 32 →
      -0.243 < prod (fun i => Y (σ i)) (vx (T24.Ang.opp F e / 32)) (vx (T24.Ang.opp F e % 32))) := by
  obtain ⟨fo, -⟩ := faces_spec hf
  have top := edges_top he
  obtain ⟨-, inj, sur⟩ := sides he hf hE
  rw [opp_eq]
  by_cases h66 : e < 66
  · obtain ⟨f0, i0, s0, j0, q0, r0⟩ := sur e h66 0 (by norm_num)
    obtain ⟨f1, i1, s1, j1, q1, r1⟩ := sur e h66 1 (by norm_num)
    have o0 := fo f0 i0; have o1 := fo f1 i1
    have ne : f0 ≠ f1 := fun h => by
      subst h
      have := o0.side_inj j0 j1 (q0.trans q1.symm); subst this
      rw [r0] at r1; exact absurd r1 (by norm_num)
    have rest : ∀ f < 44, f ≠ f0 → f ≠ f1 → ∀ q, ost F e f q = q := by
      intro f hf4 n0 n1
      refine ost_none fun s hs h => ?_
      have := sgn_lt F f s
      rcases (by omega : sgn F f s = 0 ∨ sgn F f s = 1) with g | g
      · exact n0 (inj f hf4 s hs f0 i0 s0 j0 (h.trans q0.symm) (g.trans r0.symm)).1
      · exact n1 (inj f hf4 s hs f1 i1 s1 j1 (h.trans q1.symm) (g.trans r1.symm)).1
    -- the geometry
    obtain ⟨l0, t0, u0⟩ := face_side h16 hY hσ hE top o0 j0
    obtain ⟨l1, t1, u1⟩ := face_side h16 hY hσ hE top o1 j1
    have strong {f s : ℕ} (hf4 : f < 44) (hs : s < 3) (h : fe F f s = e) : ∀ s' < 3, s ≠ s' → 0.54 ≤ ed E (fun i => Y (σ i)) (fe F f s') := by
      intro s' hs' hss
      have l := (fo f hf4).lt top hs'
      have a := rExt_fix 44 fo LO (by rw [← rExt_eq]; exact h8) f hf4 s hs s' hs' hss h
      have b := node_mono a (r.grid _ l).1
      rw [node_8] at b
      exact b.trans (r.edge _ l).1
    obtain ⟨x0, y0⟩ := u0 (strong i0 j0 q0)
    obtain ⟨x1, y1⟩ := u1 (strong i1 j1 q1)
    have weak : ed E (fun i => Y (σ i)) e ≤ 0.54 := by
      have a := node_mono h7 (by norm_num); rw [node_7] at a
      exact (r.edge e h66).2.trans a
    have kl : σ (vx (fv F f0 s0)) ≠ σ (vx (fv F f1 s1)) := fun k => by
      have k := congrArg Fin.val (σ.injective k)
      rw [vx_val l0, vx_val l1] at k
      exact ne (corner_inj hf i0 i1 j0 j1 k (by rw [q0, q1]) (by rw [q0, q1])).1
    rw [q0] at t0 x0 y0; rw [q1] at t1 x1 y1
    have main : -0.243 < prod (fun i => Y (σ i)) (vx (fv F f0 s0)) (vx (fv F f1 s1)) :=
      (h24 Y hY A).2 _ _ _ _ kl t0 t1 weak x0 y0 x1 y1
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have v : opN F e 44 0 = 32 * fv F f1 s1 + fv F f0 s0 := by
        rw [opN_two lt 44 i1 rest, ost_side o0 j0 q0, ost_side o1 j1 q1]; ring
      rw [v, show (32 * fv F f1 s1 + fv F f0 s0) / 32 = fv F f1 s1 by omega, show (32 * fv F f1 s1 + fv F f0 s0) % 32 = fv F f0 s0 by omega]
      exact ⟨l1, l0, fun _ => by rw [prod_comm]; exact main⟩
    · have v : opN F e 44 0 = 32 * fv F f0 s0 + fv F f1 s1 := by
        rw [opN_two lt 44 i0 (fun f h a b => rest f h b a), ost_side o0 j0 q0, ost_side o1 j1 q1]; ring
      rw [v, show (32 * fv F f0 s0 + fv F f1 s1) / 32 = fv F f0 s0 by omega, show (32 * fv F f0 s0 + fv F f1 s1) % 32 = fv F f1 s1 by omega]
      exact ⟨l0, l1, fun _ => main⟩
  · have v : opN F e 44 0 = 0 := opN_none 44 (fun f hf4 => ost_none fun s hs h => h66 (by have := (fo f hf4).lt top hs; rwa [h] at this)) 0
    rw [v]
    exact ⟨by norm_num, by norm_num, fun h => absurd rfl h⟩
end

/-- the test for two inequalities -/
theorem ifz_le {α : Type} (a b c d : ℕ) (x y : α) : T24.Ang.ifz (Nat.add (Nat.sub a b) (Nat.sub c d)) x y = if a ≤ b ∧ c ≤ d then x else y := by
  split_ifs with h
  · have : Nat.add (Nat.sub a b) (Nat.sub c d) = 0 := by show (a - b) + (c - d) = 0; omega
    rw [this]; rfl
  · refine ifz_pos ?_ _ _
    show (a - b) + (c - d) ≠ 0; omega
theorem raised_cons (F LO HI e : ℕ) (rs : List ℕ) : T24.Ang.raised F LO HI (e :: rs) =
    Nat.lor (T24.Ang.ifz (Nat.add (Nat.sub (T24.Ang.rng HI e) 7) (Nat.sub (T24.Ang.raiseExt F e LO) LO)) (T24.Ang.pairsL [T24.Ang.opp F e]) 0) (T24.Ang.raised F LO HI rs) := by
  unfold T24.Ang.raised; with_reducible rfl
/-- **The pairs opposite across a weak edge.** -/
theorem raised_marks (h16 : S16) (h24 : S24) : RaisedMarks := by
  intro F M E LO HI rs he hf hE Y hY A σ hσ r
  refine Bitm.marks ?_
  induction rs with
  | nil => exact Bitm.zero _
  | cons e rs ih =>
    rw [raised_cons, ifz_le, rng_rg]
    refine Bitm.or ?_ ih
    split_ifs with h
    · refine list_bitm (fun i j h => by rw [prod_comm]; exact h) _ fun p hp => ?_
      rw [List.mem_singleton.mp hp]
      exact opp_spec h16 h24 hY hσ he hf hE r h.1 h.2
    · exact Bitm.zero _
end
end P24.Ang
