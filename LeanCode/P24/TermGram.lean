import P24.TermBound

/-! # Gram matrices

`gramCheck` compares a packed matrix `G`, row by row, with `Y Yᵀ`.  The columns of `Y` are packed with the width `z` of
the entries of `G`; their entries are smaller than `2 ^ rb` and have the offset `2 ^ (rb - 1)`. -/

noncomputable section
namespace P24.Term
open Finset Ex CAP

/-- `∑ c, (digit p of c) * c` and `∑ c, digit p of c`, for `s = z p` -/
def rowS (rb s : ℕ) : List ℕ → ℕ :=
  List.rec 0 (fun A _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight A s) (mask rb)) A) ih)
def digS (rb s : ℕ) : List ℕ → ℕ :=
  List.rec 0 (fun A _ ih => Nat.add (Nat.land (Nat.shiftRight A s) (mask rb)) ih)
def colS : List ℕ → ℕ := List.rec 0 (fun A _ ih => Nat.add A ih)
def small (M : ℕ) : List ℕ → Bool := List.rec true (fun A _ ih => Nat.beq (Nat.land A M) A && ih)

def rowsOk (z rb N r J U : ℕ) (cols : List ℕ) (G : ℕ) : ℕ → Bool :=
  Nat.rec true (fun p ih => Nat.beq (Nat.add (rowS rb (Nat.mul z p) cols) (Nat.mul (Nat.add (Nat.mul r (Nat.pow 4 (Nat.sub rb 1))) (Nat.pow 2 (Nat.sub z 1))) J))
      (Nat.add (Nat.land (Nat.shiftRight G (Nat.mul (Nat.mul z N) p)) (mask (Nat.mul z N)))
        (Nat.mul (Nat.pow 2 (Nat.sub rb 1)) (Nat.add U (Nat.mul (digS rb (Nat.mul z p) cols) J)))) && ih)
/-- `N + 1` rows and columns -/
def gramCheck (z rb N : ℕ) (cols : List ℕ) (G : ℕ) : Bool :=
  Nat.ble 1 rb && Nat.ble rb z && Nat.blt (Nat.mul cols.length (Nat.pow 4 (Nat.sub rb 1))) (Nat.pow 2 (Nat.sub z 1)) &&
    small (Nat.mul (mask rb) (Ex.ones z N)) cols &&
    rowsOk z rb (Nat.succ N) cols.length (Ex.ones z N) (colS cols) cols G (Nat.succ N)

def slt (w s A i : ℕ) : ℕ := (A >>> (s * i)) &&& mask w

theorem slt_lt (w s A i : ℕ) : slt w s A i < 2 ^ w := by
  have h : slt w s A i ≤ mask w := Nat.and_le_right
  rw [mask_eq] at h
  have := Nat.two_pow_pos w
  omega

/-- a number whose bits lie in the mask is the sum of its slots -/
theorem slots {z rb : ℕ} : ∀ (n A : ℕ), rb ≤ z → A &&& (mask rb * Ex.ones z n) = A →
    (A : ℤ) = ∑ i ∈ range (n + 1), (slt rb z A i : ℤ) * (2 ^ z) ^ i
  | 0, A, _, h => by
    simp only [Ex.ones, mul_one] at h
    simp [slt, h]
  | m + 1, A, hz, h => by
    have hM : Ex.ones z (m + 1) = 1 + 2 ^ z * Ex.ones z m := by
      have h1 := Ex.ones_eq z (m + 1)
      have h2 := Ex.ones_eq z m
      rw [sum_range_succ'] at h1
      have h3 : ((Ex.ones z (m + 1) : ℕ) : ℤ) = ((1 + 2 ^ z * Ex.ones z m : ℕ) : ℤ) := by
        rw [h1]; push_cast; rw [h2, mul_sum, add_comm, pow_zero]
        congr 1; exact sum_congr rfl fun i _ => by ring
      exact_mod_cast h3
    have hm : mask rb < 2 ^ z := by
      rw [mask_eq]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hz
      have := Nat.two_pow_pos rb
      omega
    have e1 : mask rb * Ex.ones z (m + 1) = mask rb + 2 ^ z * (mask rb * Ex.ones z m) := by rw [hM]; ring
    have m1 : (mask rb * Ex.ones z (m + 1)) % 2 ^ z = mask rb := by rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    have m2 : (mask rb * Ex.ones z (m + 1)) / 2 ^ z = mask rb * Ex.ones z m := by
      rw [e1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos z), Nat.div_eq_of_lt hm, zero_add]
    have a1 : A % 2 ^ z &&& mask rb = A % 2 ^ z := by
      have := congrArg (· % 2 ^ z) h
      simp only [Nat.and_mod_two_pow, m1] at this
      exact this
    have a2 : A / 2 ^ z &&& (mask rb * Ex.ones z m) = A / 2 ^ z := by
      have := congrArg (· / 2 ^ z) h
      simp only [Nat.and_div_two_pow, m2] at this
      exact this
    have ih := slots m (A / 2 ^ z) hz a2
    have s0 : slt rb z A 0 = A % 2 ^ z := by
      rw [← a1]
      unfold slt
      rw [Nat.mul_zero, Nat.shiftRight_zero]
      refine Nat.eq_of_testBit_eq fun j => ?_
      simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, mask_eq, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < rb
      · simp [hj, show j < z by omega]
      · simp [hj]
    have s1 : ∀ i, slt rb z A (i + 1) = slt rb z (A / 2 ^ z) i := by
      intro i
      unfold slt
      rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add]
      congr 2; ring
    rw [sum_range_succ']
    simp only [s1, s0]
    have e3 : ∑ i ∈ range (m + 1), (slt rb z (A / 2 ^ z) i : ℤ) * (2 ^ z) ^ (i + 1) = 2 ^ z * ((A / 2 ^ z : ℕ) : ℤ) := by
      rw [ih, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e3, pow_zero, mul_one]
    exact_mod_cast (Nat.div_add_mod A (2 ^ z)).symm

theorem rowS_eq (rb s : ℕ) (L : List ℕ) : rowS rb s L = (L.map fun A => (A >>> s &&& mask rb) * A).sum := by
  induction L with
  | nil => rfl
  | cons A L ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
theorem digS_eq (rb s : ℕ) (L : List ℕ) : digS rb s L = (L.map fun A => (A >>> s &&& mask rb)).sum := by
  induction L with
  | nil => rfl
  | cons A L ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
theorem colS_eq (L : List ℕ) : colS L = L.sum := by
  induction L with
  | nil => rfl
  | cons A L ih => rw [List.sum_cons, ← ih]; rfl
theorem small_spec {M : ℕ} {L : List ℕ} (h : small M L = true) : ∀ A ∈ L, A &&& M = A := by
  induction L with
  | nil => simp
  | cons A L ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact Nat.eq_of_beq_eq_true h1
    · exact ih h2 B hB
theorem rowsOk_spec {z rb N r J U G : ℕ} {cols : List ℕ} : ∀ {n : ℕ}, rowsOk z rb N r J U cols G n = true → ∀ p < n,
    rowS rb (z * p) cols + (r * 4 ^ (rb - 1) + 2 ^ (z - 1)) * J =
      (G >>> (z * N * p) &&& mask (z * N)) + 2 ^ (rb - 1) * (U + digS rb (z * p) cols * J)
  | 0, _ => fun p hp => absurd hp (Nat.not_lt_zero p)
  | m + 1, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    intro p hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
    · exact rowsOk_spec h2 p hp
    · exact Nat.eq_of_beq_eq_true h1

/-- **Soundness of the check of a Gram matrix.** -/
theorem gramCheck_sound {z rb N : ℕ} {cols : List ℕ} {G : ℕ} (h : gramCheck z rb N cols G = true) {i p : ℕ}
    (hi : i < N + 1) (hp : p < N + 1) :
    (slt z z G (i + (N + 1) * p) : ℤ) - 2 ^ (z - 1) = (cols.map fun A => ((slt rb z A i : ℤ) - 2 ^ (rb - 1)) * ((slt rb z A p : ℤ) - 2 ^ (rb - 1))).sum := by
  obtain ⟨h0, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h0, h4⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h0, h3⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
  replace h1 := Nat.le_of_ble_eq_true h1
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h3 : cols.length * 4 ^ (rb - 1) < 2 ^ (z - 1) := Nat.blt_eq.mp h3
  replace h4 := small_spec h4
  have hrow := rowsOk_spec h5 p hp
  set β : ℤ := 2 ^ (rb - 1) with hβ
  set γ : ℤ := 2 ^ (z - 1) with hγ
  have hrb : (2 : ℤ) ^ rb = β + β := by rw [hβ, ← two_mul, ← pow_succ']; congr 1; omega
  have hzz : (2 : ℤ) ^ z = γ + γ := by rw [hγ, ← two_mul, ← pow_succ']; congr 1; omega
  have hβ0 : 0 < β := by positivity
  have hγ0 : 0 < γ := by positivity
  have h4β : (4 : ℤ) ^ (rb - 1) = β * β := by rw [hβ, ← mul_pow]; norm_num
  -- the entries
  let Y : ℕ → ℕ → ℤ := fun A j => (slt rb z A j : ℤ) - β
  have hY : ∀ A j, |Y A j| ≤ β := by
    intro A j
    have := slt_lt rb z A j
    have h6 : ((slt rb z A j : ℕ) : ℤ) < β + β := by rw [← hrb]; exact_mod_cast this
    have h7 : (0 : ℤ) ≤ (slt rb z A j : ℕ) := Int.natCast_nonneg _
    rw [abs_le]; constructor <;> simp only [Y] <;> linarith
  let g : ℕ → ℤ := fun j => (cols.map fun A => Y A j * Y A p).sum
  have hg : ∀ j, |g j| ≤ cols.length * (β * β) := by
    intro j
    have : ∀ L : List ℕ, |(L.map fun A => Y A j * Y A p).sum| ≤ L.length * (β * β) := by
      intro L
      induction L with
      | nil => simp
      | cons A L ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have e := abs_add_le (Y A j * Y A p) (L.map fun A => Y A j * Y A p).sum
        rw [abs_mul] at e
        have := mul_le_mul (hY A j) (hY A p) (abs_nonneg _) hβ0.le
        push_cast; linarith
    exact this cols
  have hlen : (cols.length : ℤ) * (β * β) < γ := by rw [← h4β, hγ]; exact_mod_cast h3
  -- the row of `G`
  let B := G >>> (z * (N + 1) * p) &&& mask (z * (N + 1))
  have hB : (B : ℤ) = ∑ j ∈ range (N + 1), (slt z z B j : ℤ) * (2 ^ z) ^ j := by
    refine slots N B le_rfl ?_
    have e : mask z * Ex.ones z N = mask (z * (N + 1)) := by
      have h8 : ((mask z * Ex.ones z N : ℕ) : ℤ) = ((mask (z * (N + 1)) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Ex.ones_eq, mask_eq, mask_eq, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        rw [pow_mul]
        exact mul_geom_sum _ _
      exact_mod_cast h8
    rw [e]
    simp only [B, Nat.and_assoc, Nat.and_self]
  have hBs : ∀ j < N + 1, slt z z B j = slt z z G (j + (N + 1) * p) := by
    intro j hj
    refine Nat.eq_of_testBit_eq fun b => ?_
    simp only [slt, B, Nat.testBit_and, Nat.testBit_shiftRight, mask_eq, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < z
    · have : z * j + b < z * (N + 1) := by
        calc z * j + b < z * j + z := by omega
          _ = z * (j + 1) := by ring
          _ ≤ z * (N + 1) := Nat.mul_le_mul_left _ hj
      rw [show z * (N + 1) * p + (z * j + b) = z * (j + (N + 1) * p) + b by ring]
      simp [hb, this]
    · simp [hb]
  -- the identity of the rows
  have hJ := Ex.ones_eq z N
  have hcols : ∀ L : List ℕ, (∀ A ∈ L, A &&& (mask rb * Ex.ones z N) = A) →
      ((L.map fun A => (A >>> (z * p) &&& mask rb) * A).sum : ℤ) + L.length * (β * β) * ((Ex.ones z N : ℕ) : ℤ) =
      (∑ j ∈ range (N + 1), (L.map fun A => Y A j * Y A p).sum * (2 ^ z) ^ j) +
        β * ((L.sum : ℕ) + ((L.map fun A => (A >>> (z * p) &&& mask rb)).sum : ℕ) * ((Ex.ones z N : ℕ) : ℤ)) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons A L ih =>
      intro hL
      have ih' := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
      have hA := slots N A h2 (hL A List.mem_cons_self)
      have e : ((A >>> (z * p) &&& mask rb : ℕ) : ℤ) * A + β * β * ((Ex.ones z N : ℕ) : ℤ) =
          (∑ j ∈ range (N + 1), Y A j * Y A p * (2 ^ z) ^ j) + β * (A + ((A >>> (z * p) &&& mask rb : ℕ) : ℤ) * ((Ex.ones z N : ℕ) : ℤ)) := by
        have e1 : ∑ j ∈ range (N + 1), Y A j * Y A p * (2 ^ z) ^ j = Y A p * (A - β * ((Ex.ones z N : ℕ) : ℤ)) := by
          rw [hJ]
          rw [hA]
          rw [mul_sum, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun j _ => by simp only [Y]; ring
        rw [e1]
        have : ((A >>> (z * p) &&& mask rb : ℕ) : ℤ) = Y A p + β := by simp only [Y, slt]; ring
        rw [this]; ring
      simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, sum_add_distrib]
      push_cast at ih' e ⊢
      linarith
  have key : ∑ j ∈ range (N + 1), (g j + γ - (slt z z B j : ℤ)) * (2 ^ z) ^ j = 0 := by
    have h9 := hcols cols h4
    have h10 : ((rowS rb (z * p) cols : ℕ) : ℤ) + (cols.length * (β * β) + γ) * ((Ex.ones z N : ℕ) : ℤ) =
        B + β * ((colS cols : ℕ) + (digS rb (z * p) cols : ℕ) * ((Ex.ones z N : ℕ) : ℤ)) := by
      rw [← h4β, hβ, hγ]; exact_mod_cast hrow
    rw [rowS_eq, digS_eq, colS_eq] at h10
    have e : ∑ j ∈ range (N + 1), (g j + γ - (slt z z B j : ℤ)) * (2 ^ z) ^ j =
        ∑ j ∈ range (N + 1), g j * (2 ^ z) ^ j + γ * ((Ex.ones z N : ℕ) : ℤ) - B := by
      rw [hB, hJ, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    push_cast at h9 h10
    simp only [g]
    linarith
  have hz2 : (0 : ℤ) < 2 ^ z := by positivity
  have hd : ∀ j, |g j + γ - (slt z z B j : ℤ)| < 2 ^ z := by
    intro j
    have b1 := abs_le.mp ((hg j).trans hlen.le)
    have b1' := abs_lt.mp ((hg j).trans_lt hlen)
    have b2 : ((slt z z B j : ℕ) : ℤ) < 2 ^ z := by exact_mod_cast slt_lt z z B j
    have b3 : (0 : ℤ) ≤ (slt z z B j : ℕ) := Int.natCast_nonneg _
    rw [abs_lt]; constructor <;> linarith [b1'.1, b1'.2]
  have := kron1 hz2 (N + 1) _ hd (by rw [key]; exact dvd_zero _) i hi
  rw [← hBs i hi]
  simp only [g, Y] at this
  linarith

theorem psd_of {D : Dat} {rb : ℕ} {cols : ℕ → List ℕ}
    (h : ∀ k < 6, gramCheck D.wG rb (24 * (6 - k) - 1) (cols k) (D.G k) = true) : D.Psd := by
  intro k hk
  refine ⟨(cols k).length, fun c p => (((slt rb D.wG ((cols k).getD c 0) p : ℤ) - 2 ^ (rb - 1) : ℤ) : ℝ), ?_⟩
  intro a ha b hb p hp q hq
  have e6 : 24 * (6 - k) - 1 + 1 = 24 * (6 - k) := by omega
  have key : ∀ a p, a < 24 → p < 6 - k → a * (6 - k) + p < 24 * (6 - k) - 1 + 1 := by
    intro a p ha hp
    rw [e6]
    calc a * (6 - k) + p < a * (6 - k) + (6 - k) := by omega
      _ = (a + 1) * (6 - k) := by ring
      _ ≤ 24 * (6 - k) := Nat.mul_le_mul_right _ ha
  have := gramCheck_sound (h k hk) (key a p ha hp) (key b q hb hq)
  have e : D.g k a p b q = (((slt D.wG D.wG (D.G k) (a * (6 - k) + p + (24 * (6 - k) - 1 + 1) * (b * (6 - k) + q)) : ℤ) - 2 ^ (D.wG - 1) : ℤ) : ℝ) := by
    rw [e6]
    unfold Dat.g digR slt
    push_cast
    rfl
  rw [e]
  refine (congrArg (fun z : ℤ => (z : ℝ)) this).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun c => (((slt rb D.wG ((cols k).getD c 0) (a * (6 - k) + p) : ℤ) - 2 ^ (rb - 1) : ℤ) : ℝ) *
    (((slt rb D.wG ((cols k).getD c 0) (b * (6 - k) + q) : ℤ) - 2 ^ (rb - 1) : ℤ) : ℝ))]
  rw [← Fin.sum_univ_fun_getElem (cols k) (fun c => ((slt rb D.wG c (a * (6 - k) + p) : ℤ) - 2 ^ (rb - 1)) * ((slt rb D.wG c (b * (6 - k) + q) : ℤ) - 2 ^ (rb - 1)))]
  push_cast
  refine sum_congr rfl fun c _ => ?_
  rw [List.getD_eq_getElem _ _ c.isLt]

end P24.Term
