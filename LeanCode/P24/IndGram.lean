import P24.IndRows
import P24.AngGramLane

/-! # The packed Gram matrices of one graph -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ind
open Finset P24.Walk
open P24.CaseGeometry
open P24.Ang (ep rep_pl rep_mask and_lanes transpose)
/-- not usable as definitional equalities (otherwise long sums are unfolded) -/
theorem oan (a b : ℕ) : Nat.add a b = a + b := by rw [Nat.add_comm a b]; exact Nat.add_comm a b
theorem oln (a b : ℕ) : Nat.shiftLeft a b = a * 2^b := Nat.shiftLeft_eq a b
open T24.Ind (GAM a12 a9 F12 O12 C12 P12 F9 O9 C9 P9 JJ)

/-- entry `i` of the row at the offset `o` with fields of `s` bits -/
def en (s B o : ℕ) (i : Label) : ℤ := if i = 23 then (((B >>> (o + 36 * i)) % 2^s : ℕ) : ℤ) + 1 else (((B >>> (o + 36 * i)) % 2^s : ℕ) : ℤ) - 2^(s-1)
theorem row_int {f : Fin 24 → ℕ} {w s O : ℕ} (hO : O + T24.Ang.rep w 23 * 2^(s-1) = 2^(w * 23)) (hw : 0 < w) :
    ((pl w (Fin.val : Fin 24 → ℕ) f + O : ℕ) : ℤ) = ∑ i : Fin 24, (if i = 23 then (f i : ℤ) + 1 else (f i : ℤ) - 2^(s-1)) * 2^(w * (i : ℕ)) := by
  rw [rep_pl w 23 hw, pl_mul] at hO
  have hO := congrArg (Nat.cast (R := ℤ)) hO
  unfold pl at hO ⊢
  rw [Fin.sum_univ_castSucc (n := 23), Fin.sum_univ_castSucc (n := 23)] at *
  have ne (i : Fin 23) : (Fin.castSucc i : Fin 24) ≠ 23 := fun h => by
    have := congrArg Fin.val h
    have : (i : ℕ) = 23 := this
    omega
  have e (i : Fin 23) : (if (Fin.castSucc i : Fin 24) = 23 then (f (Fin.castSucc i) : ℤ) + 1 else (f (Fin.castSucc i) : ℤ) - 2^(s-1)) * 2^(w * ((Fin.castSucc i : Fin 24) : ℕ)) =
      (f (Fin.castSucc i) : ℤ) * 2^(w * (i : ℕ)) - 2^(s-1) * 2^(w * (i : ℕ)) := by
    rw [if_neg (ne i), Fin.val_castSucc]; ring
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib]
  have l : (Fin.last 23 : Fin 24) = 23 := rfl
  rw [if_pos l, Fin.val_last]
  push_cast at hO ⊢
  simp only [one_mul, Fin.val_castSucc] at hO ⊢
  linear_combination hO
theorem outer {s O Q : ℕ} (hs : s ≤ 18) (hO : O + T24.Ang.rep 36 23 * 2^(s-1) = 2^(36*23)) (hQ : Q + T24.Ang.rep 864 23 * 2^(s-1) = 2^(864*23)) (B o : ℕ) :
    ((((B >>> o) &&& (T24.Ang.rep 36 24 * (2^s - 1))) + O) * ((((((B >>> o) &&& (T24.Ang.rep 36 24 * (2^s - 1))) * T24.Ang.JJ) &&& (T24.Ang.rep 864 24 * (2^s - 1)))) + Q) : ℕ) =
      ∑ p : Label × Label, en s B o p.1 * en s B o p.2 * (2:ℤ)^(36 * ep p) := by
  rw [rep_mask 36 s 24 (by decide), and_lanes _ (by omega) 24, transpose hs (fun i => Nat.mod_lt _ (Nat.two_pow_pos s))]
  push_cast [row_int hO (by decide), row_int hQ (by decide)]
  rw [mul_comm, sum_mul_sum, ← sum_product', univ_product_univ]
  refine sum_congr rfl fun p _ => ?_
  have e (i : Label) : (if i = 23 then ((B >>> o >>> (36 * (i : ℕ)) % 2^s : ℕ) : ℤ) + 1 else ((B >>> o >>> (36 * (i : ℕ)) % 2^s : ℕ) : ℤ) - 2^(s-1)) = en s B o i := by
    unfold en; rw [Nat.shiftRight_add]
  have e1 := e p.1; have e2 := e p.2
  push_cast at e1 e2
  rw [e1, e2, show 36 * ep p = 864 * p.1 + 36 * p.2 by unfold ep; ring, pow_add]; ring
theorem list_int (l : List ℕ) (a : ℕ → ℕ) (F : ℕ → Label × Label → ℤ) (h : ∀ o, ((a o : ℕ) : ℤ) = ∑ p, F o p * (2:ℤ)^(36 * ep p)) :
    (((l.map a).sum : ℕ) : ℤ) = ∑ p, (l.map fun o => F o p).sum * (2:ℤ)^(36 * ep p) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.map_cons, List.sum_cons]; rw [Nat.cast_add, h, ih, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
theorem GAM_int : ((GAM : ℕ) : ℤ) = ∑ p : Label × Label, (2^27 : ℤ) * 2^(36 * ep p) := by
  have e : GAM = L 36 576 fun _ => 2^27 := by
    unfold GAM; rw [ol, rep_L 36 576 (by decide), L_shl]; exact L_congr fun _ _ => one_mul _
  rw [e, show 576 = 24 * 24 from rfl, ← L_reg 36 24 24, Fintype.sum_prod_type]
  unfold L
  rw [Finset.sum_range (n := 24), Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range (n := 24), Nat.cast_mul, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, show 36 * ep (i, j) = 36 * j + 36 * 24 * i by unfold ep; ring, pow_add]; push_cast; ring

/-! ### One row -/
theorem rep_same : T24.Ind.rep = T24.Ang.rep := rfl
theorem JJ_same : T24.Ind.JJ = T24.Ang.JJ := by unfold T24.Ind.JJ T24.Ang.JJ; rw [rep_same]
theorem F12' : F12 = T24.Ang.rep 36 24 * (2^12 - 1) := by unfold F12 T24.Ind.fld; rw [rep_same]; simp only [om, op, os]
theorem C12' : C12 = T24.Ang.rep 864 24 * (2^12 - 1) := by unfold C12 T24.Ind.fldC; rw [rep_same]; simp only [om, op, os]
theorem F9' : F9 = T24.Ang.rep 36 24 * (2^9 - 1) := by unfold F9 T24.Ind.fld; rw [rep_same]; simp only [om, op, os]
theorem C9' : C9 = T24.Ang.rep 864 24 * (2^9 - 1) := by unfold C9 T24.Ind.fldC; rw [rep_same]; simp only [om, op, os]
theorem O12' : O12 + T24.Ang.rep 36 23 * 2^(12-1) = 2^(36*23) := by decide +kernel
theorem P12' : P12 + T24.Ang.rep 864 23 * 2^(12-1) = 2^(864*23) := by decide +kernel
theorem O9' : O9 + T24.Ang.rep 36 23 * 2^(9-1) = 2^(36*23) := by decide +kernel
theorem P9' : P9 + T24.Ang.rep 864 23 * 2^(9-1) = 2^(864*23) := by decide +kernel
theorem a12_eq (B o : ℕ) : a12 B o = ((B >>> o &&& F12) + O12) * (((B >>> o &&& F12) * JJ &&& C12) + P12) := by
  unfold a12; generalize F12 = f; generalize O12 = g; generalize JJ = j; generalize C12 = c; generalize P12 = p; rfl
theorem a9_eq (B o : ℕ) : a9 B o = ((B >>> o &&& F9) + O9) * (((B >>> o &&& F9) * JJ &&& C9) + P9) := by
  unfold a9; generalize F9 = f; generalize O9 = g; generalize JJ = j; generalize C9 = c; generalize P9 = p; rfl
theorem a12_int (B o : ℕ) : ((a12 B o : ℕ) : ℤ) = ∑ p : Label × Label, en 12 B o p.1 * en 12 B o p.2 * (2:ℤ)^(36 * ep p) := by
  rw [a12_eq, F12', C12', JJ_same]; exact outer (by decide) O12' P12' B o
theorem a9_int (B o : ℕ) : ((a9 B o : ℕ) : ℤ) = ∑ p : Label × Label, en 9 B o p.1 * en 9 B o p.2 * (2:ℤ)^(36 * ep p) := by
  rw [a9_eq, F9', C9', JJ_same]; exact outer (by decide) O9' P9' B o

/-- the matrix `Σ v v^T` of a list of rows -/
def GS (vs : List (Label → ℤ)) (i j : Label) : ℤ := (vs.map fun v => v i * v j).sum
/-- the rows of a certificate of format 1 and 2, in units `2^-11` -/
def V1 (l D : ℕ) : List (Label → ℤ) := en 12 D (o1 l) :: (O1 l).map fun o i => 4 * en 9 D o i
def V2 (l D : ℕ) : List (Label → ℤ) := (O2 l).map (en 12 D)
/-- at most 13 rows with short entries -/
structure Short (vs : List (Label → ℤ)) : Prop where
  len : vs.length ≤ 13
  ab : ∀ v ∈ vs, ∀ i : Label, |v i| ≤ if i = 23 then 2^12 else 2^11
theorem en_ab {s : ℕ} (hs : 0 < s) (B o : ℕ) (i : Label) : |en s B o i| ≤ if i = 23 then 2^s else 2^(s-1) := by
  have h : (((B >>> (o + 36 * i)) % 2^s : ℕ) : ℤ) < 2^s := by exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos s)
  have h0 : (0:ℤ) ≤ (((B >>> (o + 36 * i)) % 2^s : ℕ) : ℤ) := Int.natCast_nonneg _
  have e : (2:ℤ)^s = 2 * 2^(s-1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
  unfold en; split_ifs
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
theorem short1 (D : ℕ) : ∀ l < 6, Short (V1 l D) := by
  intro l hl
  refine ⟨?_, fun v hv i => ?_⟩
  · unfold V1; rw [List.length_cons, List.length_map]; interval_cases l <;> decide
  · unfold V1 at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact en_ab (by norm_num) D _ i
    · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hv
      have := en_ab (s := 9) (by norm_num) D o i
      show |4 * en 9 D o i| ≤ _
      rw [abs_mul, show |(4:ℤ)| = 4 from rfl]
      split_ifs at * <;> norm_num at * <;> linarith
theorem short2 (D : ℕ) : ∀ l < 6, Short (V2 l D) := by
  intro l hl
  refine ⟨?_, fun v hv i => ?_⟩
  · unfold V2; rw [List.length_map]; interval_cases l <;> decide
  · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hv
    exact en_ab (by norm_num) D _ i
theorem GS_ab {vs : List (Label → ℤ)} (h : Short vs) (i j : Label) : |GS vs i j| ≤ 13 * 2^24 ∧ (i ≠ j → |GS vs i j| ≤ 13 * 2^23) := by
  have key (c : ℤ) (c0 : 0 ≤ c) : ∀ ws : List (Label → ℤ), (∀ v ∈ ws, |v i * v j| ≤ c) → |GS ws i j| ≤ ws.length * c := by
    intro ws; induction ws with
    | nil => intro _; simp [GS]
    | cons v ws ih =>
      intro hw
      have a := ih fun w hw' => hw w (List.mem_cons_of_mem _ hw')
      have b := hw v List.mem_cons_self
      have e : GS (v :: ws) i j = v i * v j + GS ws i j := by simp [GS]
      rw [e, List.length_cons]; push_cast
      linarith [abs_add_le (v i * v j) (GS ws i j)]
  have l : (vs.length : ℤ) ≤ 13 := by exact_mod_cast h.len
  constructor
  · refine (key (2^24) (by norm_num) vs fun v hv => ?_).trans (by nlinarith)
    rw [abs_mul]
    have a := h.ab v hv i; have b := h.ab v hv j
    have a' : |v i| ≤ 2^12 := a.trans (by split_ifs <;> norm_num)
    have b' : |v j| ≤ 2^12 := b.trans (by split_ifs <;> norm_num)
    calc _ ≤ (2:ℤ)^12 * 2^12 := mul_le_mul a' b' (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  · intro ij
    refine (key (2^23) (by norm_num) vs fun v hv => ?_).trans (by nlinarith)
    rw [abs_mul]
    have a := h.ab v hv i; have b := h.ab v hv j
    by_cases hi : i = 23
    · have hj : j ≠ 23 := fun e => ij (hi.trans e.symm)
      rw [if_pos hi] at a; rw [if_neg hj] at b
      calc _ ≤ (2:ℤ)^12 * 2^11 := mul_le_mul a b (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    · rw [if_neg hi] at a
      have b' : |v j| ≤ 2^12 := b.trans (by split_ifs <;> norm_num)
      calc _ ≤ (2:ℤ)^11 * 2^12 := mul_le_mul a b' (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num

/-- the vertex with the number `k` -/
def vx (k : ℕ) : Label := ⟨k % 24, Nat.mod_lt _ (by norm_num)⟩
/-- the lane number `k` of a matrix -/
def ent (vs : List (Label → ℤ)) (k : ℕ) : ℕ := (2^27 + GS vs (vx (k / 24)) (vx (k % 24))).toNat
theorem ent_int {vs : List (Label → ℤ)} (h : Short vs) (k : ℕ) : (ent vs k : ℤ) = 2^27 + GS vs (vx (k / 24)) (vx (k % 24)) := by
  refine Int.toNat_of_nonneg ?_
  have a := GS_ab h (vx (k/24)) (vx (k%24))
  by_cases e : vx (k/24) = vx (k%24)
  · rw [e]
    have : 0 ≤ GS vs (vx (k%24)) (vx (k%24)) := by
      unfold GS; refine List.sum_nonneg fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact mul_self_nonneg _
    linarith
  · have := (abs_le.mp (a.2 e)).1; norm_num at this ⊢; linarith
theorem ent_lt {vs : List (Label → ℤ)} (h : Short vs) (k : ℕ) : ent vs k < 2^29 := by
  have e := ent_int h k
  have a := (abs_le.mp (GS_ab h (vx (k/24)) (vx (k%24))).1).2
  have : (ent vs k : ℤ) < 2^29 := by rw [e]; norm_num at a ⊢; linarith
  exact_mod_cast this
theorem ent_lt' {vs : List (Label → ℤ)} (h : Short vs) {k : ℕ} (hk : vx (k / 24) ≠ vx (k % 24)) : ent vs k < 2^28 := by
  have e := ent_int h k
  have a := (abs_le.mp ((GS_ab h (vx (k/24)) (vx (k%24))).2 hk)).2
  have : (ent vs k : ℤ) < 2^28 := by rw [e]; norm_num at a ⊢; linarith
  exact_mod_cast this

/-- a matrix as lanes -/
theorem to_lanes {vs : List (Label → ℤ)} (h : Short vs) {X : ℕ} (e : (X : ℤ) = ∑ p : Label × Label, (2^27 + GS vs p.1 p.2) * (2:ℤ)^(36 * ep p)) : X = L 36 576 (ent vs) := by
  have : (X : ℤ) = ((L 36 576 (ent vs) : ℕ) : ℤ) := by
    rw [e, show 576 = 24 * 24 from rfl, ← L_reg 36 24 24, Fintype.sum_prod_type]
    unfold L
    rw [Finset.sum_range (n := 24), Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    show _ = (((∑ k ∈ range 24, ent vs (24 * (i:ℕ) + k) * 2^(36 * k)) * 2^(36 * 24 * (i:ℕ)) : ℕ) : ℤ)
    rw [Finset.sum_range (n := 24), Nat.cast_mul, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, ent_int h]
    have hi := i.isLt; have hj := j.isLt
    have e1 : vx ((24 * (i:ℕ) + j) / 24) = i := Fin.ext (by show ((24 * (i:ℕ) + j) / 24) % 24 = i; omega)
    have e2 : vx ((24 * (i:ℕ) + j) % 24) = j := Fin.ext (by show ((24 * (i:ℕ) + j) % 24) % 24 = j; omega)
    rw [e1, e2, show 36 * ep (i, j) = 36 * j + 36 * 24 * i by unfold ep; ring, pow_add]; push_cast; ring
  exact_mod_cast this
theorem G1_lanes (D : ℕ) : ∀ l < 6, G1 l D = L 36 576 (ent (V1 l D)) := by
  intro l hl
  refine to_lanes (short1 D l hl) ?_
  rw [G1_sum D l hl, Nat.cast_add, Nat.cast_add, Nat.cast_mul, GAM_int, a12_int, list_int _ _ _ (a9_int D)]
  push_cast
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have : GS (V1 l D) p.1 p.2 = en 12 D (o1 l) p.1 * en 12 D (o1 l) p.2 + 16 * ((O1 l).map fun o => en 9 D o p.1 * en 9 D o p.2).sum := by
    unfold GS V1
    rw [List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun o _ => ?_
    show 4 * en 9 D o p.1 * (4 * en 9 D o p.2) = _; ring
  rw [this]; ring
theorem G2_lanes (D : ℕ) : ∀ l < 6, G2 l D = L 36 576 (ent (V2 l D)) := by
  intro l hl
  refine to_lanes (short2 D l hl) ?_
  rw [G2_sum D l hl, Nat.cast_add, GAM_int, list_int _ _ _ (a12_int D), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have : GS (V2 l D) p.1 p.2 = ((O2 l).map fun o => en 12 D o p.1 * en 12 D o p.2).sum := by
    unfold GS V2; rw [List.map_map]; rfl
  rw [this]; ring
end P24.Ind
namespace P24.Ind
open P24.CaseGeometry
theorem ent_le {vs : List (Label → ℤ)} (h : Short vs) (k : ℕ) : ent vs k ≤ 352321536 := by
  have e := ent_int h k
  have a := (abs_le.mp (GS_ab h (vx (k/24)) (vx (k%24))).1).2
  have : (ent vs k : ℤ) ≤ 352321536 := by rw [e]; norm_num at a ⊢; linarith
  exact_mod_cast this
end P24.Ind
