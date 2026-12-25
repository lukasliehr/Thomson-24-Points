import P24.AngPairDef
import P24.AngGramLane
import P24.AngBits

/-! # The packed adjacency matrix and the packed numbers of common neighbours -/
set_option exponentiation.threshold 40000
namespace P24.Ang
open P24 CaseGeometry P24.Walk
open Finset
open T24.Ang (row24 adjL cntL JJ)

theorem bit_if (y k : ℕ) : (y >>> k) % 2^1 = if y.testBit k = true then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, pow_one]
  rcases Nat.mod_two_eq_zero_or_one (y / 2^k) with h|h <;> simp [h]

/-- entry of the matrix as a number -/
def en (M : ℕ) (i j : Label) : ℕ := if tabOf M i j = true then 1 else 0
theorem en_le (M : ℕ) (i j : Label) : en M i j ≤ 1 := by unfold en; split_ifs <;> decide

theorem row_lanes (M : ℕ) (i : Label) : row24 M i = pl 36 (Fin.val : Fin 24 → ℕ) (en M i) := by
  have o1 : T24.Ang.ones 24 = 2^24 - 1 := rfl
  have hx : (M >>> (32 * (i:ℕ))) &&& (2^24 - 1) < 2^35 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have e : row24 M i = (((M >>> (32 * (i:ℕ))) &&& (2^24-1)) * T24.Ang.rep 35 24) &&& (T24.Ang.rep 36 24 * (2^1 - 1)) := by
    rw [show (2^1 - 1 : ℕ) = 1 from rfl, mul_one, ← o1]; rfl
  rw [e, rep_mask 36 1 24 (by decide), and_lanes _ (by decide) 24]
  refine congrArg _ (funext fun j => ?_)
  have hj := j.isLt
  rw [bit_if, rep_pl 35 24 (by decide), mul_comm, pl_mul]
  have b := testBit_pl_at (w := 35) (fin_inj 24) (f := fun _ => 1 * ((M >>> (32 * (i:ℕ))) &&& (2^24 - 1))) (fun _ => by rw [one_mul]; exact hx) j (r := (j : ℕ)) (by omega)
  rw [show 35 * (j : ℕ) + j = 36 * j by ring] at b
  have c : tabOf M i j = (1 * ((M >>> (32 * (i:ℕ))) &&& (2^24 - 1))).testBit j := by
    rw [tab_adj, one_mul, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
    unfold adj; rw [bt_eq]; rfl
  unfold en; rw [b, c]

theorem rec_sum (g : ℕ → ℕ) : ∀ n : ℕ, (Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.add ih (g i)) n : ℕ) = ∑ i ∈ range n, g i
  | 0 => rfl
  | n+1 => by rw [sum_range_succ, ← rec_sum g n]; rfl

theorem adj_pl (M : ℕ) : adjL M = pl 36 ep fun p => en M p.1 p.2 := by
  have a : adjL M = ∑ i ∈ range 24, row24 M i <<< (864 * i) := by
    unfold adjL; exact rec_sum (fun i => Nat.shiftLeft (row24 M i) (Nat.mul 864 i)) 24
  rw [a, ← Fin.sum_univ_eq_sum_range (fun i => row24 M i <<< (864 * i)) 24]
  unfold pl
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [row_lanes, Nat.shiftLeft_eq, pl, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  show en M i j * 2^(36 * (j : ℕ)) * 2^(864 * (i : ℕ)) = en M i j * 2^(36 * (24 * (i : ℕ) + j))
  rw [show 36 * (24 * (i : ℕ) + j) = 36 * j + 864 * i by ring, pow_add]; ring

theorem cnt_pl (M : ℕ) : cntL M = pl 36 ep fun p => ∑ k, en M k p.1 * en M k p.2 := by
  have a : cntL M = ∑ i ∈ range 24, row24 M i * ((row24 M i * JJ) &&& T24.Ang.rep 864 24) :=
    by unfold cntL; exact rec_sum (fun i => Nat.mul (row24 M i) (Nat.land (Nat.mul (row24 M i) JJ) (T24.Ang.rep 864 24))) 24
  rw [a, ← Fin.sum_univ_eq_sum_range (fun i => row24 M i * ((row24 M i * JJ) &&& T24.Ang.rep 864 24)) 24]
  have b (i : Label) : row24 M i * ((row24 M i * JJ) &&& T24.Ang.rep 864 24) = pl 36 ep fun p => en M i p.1 * en M i p.2 := by
    have t := transpose (s := 1) (by decide) (f := en M i) fun j => lt_of_le_of_lt (en_le M i j) (by decide)
    rw [show (2^1 - 1 : ℕ) = 1 from rfl, mul_one] at t
    rw [row_lanes, t, prod_lanes]
  rw [sum_congr rfl fun i _ => b i]
  unfold pl
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [sum_mul]

theorem adj_lanes : AdjLanes := by
  intro M sym irr i j
  have rd (f : Fin 24 × Fin 24 → ℕ) (hf : ∀ p, f p < 2^36) : lan (pl 36 ep f) (24 * i + j) = f (i, j) := by
    have := pl_lane ep_inj hf (i, j) (c := 36) le_rfl
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf _)] at this
    exact this
  constructor
  · rw [adj_pl, rd _ fun p => lt_of_le_of_lt (en_le M _ _) (by decide)]; rfl
  · have v (p : Fin 24 × Fin 24) : (∑ k, en M k p.1 * en M k p.2) ≤ 24 := by
      calc _ ≤ ∑ _k : Label, 1 := sum_le_sum fun k _ => Nat.mul_le_mul (en_le M k _) (en_le M k _)
        _ = 24 := by simp
    rw [cnt_pl, rd _ fun p => lt_of_le_of_lt (v p) (by decide)]
    show (∑ k, en M k i * en M k j) = _
    have cs : com (tabOf M) i j = univ.filter fun k => tabOf M i k = true ∧ tabOf M j k = true := by
      ext k; simp [com]
    rw [cs, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold en; rw [sym k i, sym k j]
    by_cases h1 : tabOf M i k = true <;> by_cases h2 : tabOf M j k = true <;> simp [h1, h2]
end P24.Ang
