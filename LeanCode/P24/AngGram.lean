import P24.AngGramLane
import P24.AngGramSum
import P24.AngParts
import P24.TermLeg

/-! # The packed Gram matrices of a certificate -/
namespace P24.Ang
open P24.Walk
open Finset
open T24.Ang (F18 O18 C18 P18 F12 O12 C12 P12 JJ a18 a12 GAM)

/-- entry `i` of the row at the offset `o` with fields of `s` bits -/
def ent (s B o : ℕ) (i : Label) : ℤ := if i = 23 then (((B >>> (o + 36 * i)) % 2^s : ℕ) : ℤ) + 1 else (((B >>> (o + 36 * i)) % 2^s : ℕ) : ℤ) - 2^(s-1)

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

theorem O18_eq : O18 + T24.Ang.rep 36 23 * 2^(18-1) = 2^(36*23) := by decide +kernel
theorem P18_eq : P18 + T24.Ang.rep 864 23 * 2^(18-1) = 2^(864*23) := by decide +kernel
theorem O12_eq : O12 + T24.Ang.rep 36 23 * 2^(12-1) = 2^(36*23) := by decide +kernel
theorem P12_eq : P12 + T24.Ang.rep 864 23 * 2^(12-1) = 2^(864*23) := by decide +kernel

theorem outer {s O Q : ℕ} (hs : s ≤ 18) (hO : O + T24.Ang.rep 36 23 * 2^(s-1) = 2^(36*23)) (hQ : Q + T24.Ang.rep 864 23 * 2^(s-1) = 2^(864*23)) (B o : ℕ) :
    ((((B >>> o) &&& (T24.Ang.rep 36 24 * (2^s - 1))) + O) * ((((((B >>> o) &&& (T24.Ang.rep 36 24 * (2^s - 1))) * JJ) &&& (T24.Ang.rep 864 24 * (2^s - 1)))) + Q) : ℕ) =
      ∑ p : Label × Label, ent s B o p.1 * ent s B o p.2 * (2:ℤ)^(36 * ep p) := by
  rw [rep_mask 36 s 24 (by decide), and_lanes _ (by omega) 24, transpose hs (fun i => Nat.mod_lt _ (Nat.two_pow_pos s))]
  push_cast [row_int hO (by decide), row_int hQ (by decide)]
  rw [mul_comm, sum_mul_sum, ← sum_product', univ_product_univ]
  refine sum_congr rfl fun p _ => ?_
  have e (i : Label) : (if i = 23 then ((B >>> o >>> (36 * (i : ℕ)) % 2^s : ℕ) : ℤ) + 1 else ((B >>> o >>> (36 * (i : ℕ)) % 2^s : ℕ) : ℤ) - 2^(s-1)) = ent s B o i := by
    unfold ent; rw [Nat.shiftRight_add]
  have e1 := e p.1; have e2 := e p.2
  push_cast at e1 e2
  rw [e1, e2, show 36 * ep p = 864 * p.1 + 36 * p.2 by unfold ep; ring, pow_add]; ring

theorem F18_eq : F18 = T24.Ang.rep 36 24 * (2^18 - 1) := by unfold F18 T24.Ang.fld T24.Ang.ones; simp only [om, op, os]
theorem C18_eq : C18 = T24.Ang.rep 864 24 * (2^18 - 1) := by unfold C18 T24.Ang.fldC T24.Ang.ones; simp only [om, op, os]
theorem F12_eq : F12 = T24.Ang.rep 36 24 * (2^12 - 1) := by unfold F12 T24.Ang.fld T24.Ang.ones; simp only [om, op, os]
theorem C12_eq : C12 = T24.Ang.rep 864 24 * (2^12 - 1) := by unfold C12 T24.Ang.fldC T24.Ang.ones; simp only [om, op, os]
theorem a18_eq (B o : ℕ) : a18 B o = ((B >>> o &&& F18) + O18) * (((B >>> o &&& F18) * JJ &&& C18) + P18) := by
  unfold a18; generalize F18 = f; generalize O18 = g; generalize JJ = j; generalize C18 = c; generalize P18 = p; rfl
theorem a12_eq (B o : ℕ) : a12 B o = ((B >>> o &&& F12) + O12) * (((B >>> o &&& F12) * JJ &&& C12) + P12) := by
  unfold a12; generalize F12 = f; generalize O12 = g; generalize JJ = j; generalize C12 = c; generalize P12 = p; rfl
theorem a18_int (B o : ℕ) : ((a18 B o : ℕ) : ℤ) = ∑ p : Label × Label, ent 18 B o p.1 * ent 18 B o p.2 * (2:ℤ)^(36 * ep p) := by
  rw [a18_eq, F18_eq, C18_eq]; exact outer (le_refl 18) O18_eq P18_eq B o
theorem a12_int (B o : ℕ) : ((a12 B o : ℕ) : ℤ) = ∑ p : Label × Label, ent 12 B o p.1 * ent 12 B o p.2 * (2:ℤ)^(36 * ep p) := by
  rw [a12_eq, F12_eq, C12_eq]; exact outer (by decide) O12_eq P12_eq B o

/-! ## The six matrices as lists of rows -/
def rl (l : ℕ) : List ℕ := if l = 0 then r1 else if l = 1 then r2 else if l = 2 then r3 else if l = 3 then r4 else if l = 4 then r5 else r6
def sl (l : ℕ) : List ℕ := if l = 0 then s1 else if l = 1 then s2 else if l = 2 then s3 else if l = 3 then s4 else if l = 4 then s5 else s6
/-- the rows of degree `l + 1` in units `2^-17` -/
def vs (B l : ℕ) : List (Label → ℤ) := (rl l).map (ent 18 B) ++ (sl l).map fun o i => 4 * ent 12 B o i
/-- the entry of the matrix in units `2^-34` -/
def SS (B l : ℕ) (i j : Label) : ℤ := ((vs B l).map fun v => v i * v j).sum

theorem gm_sum (B l : ℕ) : gm B l = GAM + ((rl l).map (a18 B)).sum + ((sl l).map (a12 B)).sum * 2^4 := by
  unfold gm rl sl
  split_ifs
  · rw [g1_eq, h1_eq]
  · rw [g2_eq, h2_eq]
  · rw [g3_eq, h3_eq]
  · rw [g4_eq, h4_eq]
  · rw [g5_eq, h5_eq]
  · rw [g6_eq, h6_eq]

theorem GAM_eq : GAM = pl 36 ep fun _ => 2^34 := by
  have e : T24.Ang.rep 36 576 = pl 36 ep fun _ => 1 := by
    rw [rep_pl 36 576 (by decide)]; unfold pl
    refine sum_nbij' (fun k : Fin 576 => ((⟨k / 24, by omega⟩, ⟨k % 24, by omega⟩) : Fin 24 × Fin 24)) (fun p => ⟨ep p, by unfold ep; omega⟩) (by simp) (by simp) ?_ ?_ ?_
    · intro k _; refine Fin.ext ?_; show 24 * ((k : ℕ) / 24) + (k : ℕ) % 24 = k; omega
    · rintro ⟨a, b⟩ -; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show (24 * (a : ℕ) + b) / 24 = a; omega
      · show (24 * (a : ℕ) + b) % 24 = b; omega
    · intro k _; show 1 * 2^(36 * (k : ℕ)) = 1 * 2^(36 * (24 * ((k : ℕ) / 24) + (k : ℕ) % 24))
      rw [Nat.div_add_mod]
  unfold T24.Ang.GAM; rw [ol, e, Nat.shiftLeft_eq, pl_mul]; exact congrArg _ (funext fun _ => one_mul _)

theorem list_int (l : List ℕ) (a : ℕ → ℕ) (F : ℕ → Label × Label → ℤ) (h : ∀ o, ((a o : ℕ) : ℤ) = ∑ p, F o p * (2:ℤ)^(36 * ep p)) :
    (((l.map a).sum : ℕ) : ℤ) = ∑ p, (l.map fun o => F o p).sum * (2:ℤ)^(36 * ep p) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.map_cons, List.sum_cons]; rw [Nat.cast_add, h, ih, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring

theorem gm_int (B l : ℕ) : ((gm B l : ℕ) : ℤ) = ∑ p : Label × Label, (2^34 + SS B l p.1 p.2) * (2:ℤ)^(36 * ep p) := by
  rw [gm_sum, Nat.cast_add, Nat.cast_add, Nat.cast_mul, list_int _ _ _ (a18_int B), list_int _ _ _ (a12_int B), GAM_eq]
  unfold pl
  push_cast
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have : SS B l p.1 p.2 = ((rl l).map fun o => ent 18 B o p.1 * ent 18 B o p.2).sum + 16 * ((sl l).map fun o => ent 12 B o p.1 * ent 12 B o p.2).sum := by
    unfold SS vs
    rw [List.map_append, List.sum_append, List.map_map, List.map_map, ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun o _ => ?_
    show 4 * ent 12 B o p.1 * (4 * ent 12 B o p.2) = _; ring
  rw [this]; ring
end P24.Ang
