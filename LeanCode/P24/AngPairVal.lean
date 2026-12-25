import P24.AngPairRow

/-! # Pairs that are not edges, second part: the values of the rows as integers -/
namespace P24.Ang
open T24.Rows Finset P24.Curv
open T24.One (at' gam)

/-- the value of a row at the matrix entries `y` -/
def vrow (r : Row) (y : ℕ → ℕ) : ℕ := cA r + (y 0 * z (nth 0 r.q 0) + y 1 * z (nth 0 r.q 1) + y 2 * z (nth 0 r.q 2) + y 3 * z (nth 0 r.q 3) + y 4 * z (nth 0 r.q 4) + y 5 * z (nth 0 r.q 5))
/-- smallest admissible matrix entry -/
def lbd : ℕ → ℕ := fun l => 2^34 - (at' gam l).toNat * 2^28
/-- all numbers of the row are positive, no lane overflows, and the value is at least `2^66` -/
def rowOK (r : Row) : Bool := decide (r.q.length = 6) && decide (0 ≤ r.c * 4096 - 2^34 * s r.q + 2^66) && r.q.all (fun q => decide (-2^25 ≤ q)) &&
  Nat.ble (vrow r fun _ => 2^36) (2^68) && Nat.ble (2^66) (vrow r lbd)
theorem rows_ok : ((List.range 7).all fun k => (rows k pieces3).all rowOK) = true := by decide +kernel
/-- every piece has its seven rows, up to a smaller constant -/
def hasRows (p : Piece) : Bool := (fun L => (List.range 7).all fun h => L.any fun r => decide (r.c ≤ (p.c.getD h 0 : ℕ)) && r.q == [qr 1 h p.a p.b, qr 2 h p.a p.b, qr 3 h p.a p.b, qr 4 h p.a p.b, qr 5 h p.a p.b, qr 6 h p.a p.b]) (rows p.g pieces3)
theorem pieces_rows : pieces3.all hasRows = true := by decide +kernel

theorem vrow_mono (r : Row) {y y' : ℕ → ℕ} (h : ∀ l < 6, y l ≤ y' l) : vrow r y ≤ vrow r y' := by
  have k (l) (hl : l < 6) := Nat.mul_le_mul_right (z (nth 0 r.q l)) (h l hl)
  have := k 0 (by norm_num); have := k 1 (by norm_num); have := k 2 (by norm_num); have := k 3 (by norm_num); have := k 4 (by norm_num); have := k 5 (by norm_num)
  unfold vrow; omega

/-- the smallest row -/
def rmin (r0 : Row) (y : ℕ → ℕ) : List Row → ℕ
  | [] => vrow r0 y
  | r :: l => min (rmin r0 y l) (vrow r y)
def lmin (y : ℕ → ℕ) : List Row → ℕ
  | [] => 0
  | r :: l => rmin r y l
theorem rmin_le (r0 : Row) (y : ℕ → ℕ) : ∀ (l : List Row), ∀ r ∈ r0 :: l, rmin r0 y l ≤ vrow r y
  | [], r, h => by rw [List.mem_singleton.mp h]; exact le_rfl
  | a :: l, r, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (min_le_left _ _).trans (rmin_le _ y l _ List.mem_cons_self)
    · rcases List.mem_cons.mp h with rfl | h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (rmin_le _ y l _ (List.mem_cons_of_mem _ h))
theorem rmin_mem (r0 : Row) (y : ℕ → ℕ) : ∀ (l : List Row), ∃ r ∈ r0 :: l, rmin r0 y l = vrow r y
  | [] => ⟨r0, List.mem_cons_self, rfl⟩
  | a :: l => by
    obtain ⟨r, h, e⟩ := rmin_mem r0 y l
    rcases min_choice (rmin r0 y l) (vrow a y) with k | k
    · refine ⟨r, ?_, k.trans e⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact ⟨a, List.mem_cons_of_mem _ List.mem_cons_self, k⟩
/-- the minimum of a group -/
def gmin (k : ℕ) (y : ℕ → ℕ) : ℕ := lmin y (rows k pieces3)
theorem gmin_le (k : ℕ) (y : ℕ → ℕ) {r : Row} (h : r ∈ rows k pieces3) : gmin k y ≤ vrow r y := by
  unfold gmin
  cases e : rows k pieces3 with
  | nil => rw [e] at h; exact absurd h (by simp)
  | cons a l => rw [e] at h; exact rmin_le a y l r h

theorem row_ok {k : ℕ} (hk : k < 7) {r : Row} (h : r ∈ rows k pieces3) : rowOK r = true :=
  List.all_eq_true.mp (List.all_eq_true.mp rows_ok k (List.mem_range.mpr hk)) r h
theorem vrow_lt {k : ℕ} (hk : k < 7) {r : Row} (h : r ∈ rows k pieces3) {y : ℕ → ℕ} (hy : ∀ l < 6, y l ≤ 2^36) : vrow r y ≤ 2^68 := by
  have o := row_ok hk h
  simp only [rowOK, Bool.and_eq_true] at o
  exact (vrow_mono r hy).trans (Nat.le_of_ble_eq_true o.1.2)
theorem vrow_ge {k : ℕ} (hk : k < 7) {r : Row} (h : r ∈ rows k pieces3) {y : ℕ → ℕ} (hy : ∀ l < 6, lbd l ≤ y l) : 2^66 ≤ vrow r y := by
  have o := row_ok hk h
  simp only [rowOK, Bool.and_eq_true] at o
  exact (Nat.le_of_ble_eq_true o.2).trans (vrow_mono r hy)
theorem rows_len : ((List.range 7).all fun k => !(rows k pieces3).isEmpty) = true := by decide +kernel
theorem rows_ne (k : ℕ) (hk : k < 7) : rows k pieces3 ≠ [] := by
  intro e
  have := List.all_eq_true.mp rows_len k (List.mem_range.mpr hk)
  rw [e] at this; exact absurd this (by decide)
theorem gmin_mem {k : ℕ} (hk : k < 7) (y : ℕ → ℕ) : ∃ r ∈ rows k pieces3, gmin k y = vrow r y := by
  unfold gmin
  cases e : rows k pieces3 with
  | nil => exact absurd e (rows_ne k hk)
  | cons a l => exact rmin_mem a y l
end P24.Ang
