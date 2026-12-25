import P24.AngCell

/-! # The tables at the nodes: values and corrections -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv MM K4 f13)

def nva (n : ℕ) : Nv := nvL.getD n nv0
def corr (r p : ℕ) : ℕ := Nat.land (Nat.shiftRight r (p + 44)) M36
def lowOK (r : ℕ) : Bool := (List.range 468).all fun k => Nat.ble (corr r (80*k)) (val r (80*k))
theorem low_t : nvL.all (fun N => lowOK N.t) = true := by decide +kernel
theorem low_e : nvL.all (fun N => lowOK N.e) = true := by decide +kernel
theorem nva_mem : ∀ n < 26, nva n ∈ nvL ∧ (nva n).m = n := by
  have h : (List.range 26).all (fun n => decide ((nvL.getD n nv0).m = n)) = true := by decide +kernel
  intro n hn
  have := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  have this := of_decide_eq_true this
  refine ⟨?_, this⟩
  have l : n < nvL.length := by rw [show nvL.length = 26 from rfl]; exact hn
  unfold nva; rw [List.getD_eq_getElem _ _ l]; exact List.getElem_mem l
attribute [irreducible] nva

theorem pos_symm (q r : ℕ) : pos q r = pos r q := by
  have i (n a b : ℕ) : T24.Curv.ifz n a b = if n = 0 then a else b := by cases n <;> rfl
  have e (q r : ℕ) : pos q r = 80 * ((if q - r = 0 then 18*q + r else 18*r + q) - 8) := by unfold pos; rw [i]; rfl
  rw [e, e]; congr 2; split_ifs <;> omega
theorem pos_lane {q r : ℕ} (h : q ≤ 25) (h' : r ≤ 25) (g : 8 ≤ q ∨ 8 ≤ r) : ∃ k < 468, pos q r = 80 * k := by
  have i (n a b : ℕ) : T24.Curv.ifz n a b = if n = 0 then a else b := by cases n <;> rfl
  have e : pos q r = 80 * ((if q - r = 0 then 18*q + r else 18*r + q) - 8) := by unfold pos; rw [i]; rfl
  exact ⟨_, by split_ifs <;> omega, e⟩
theorem low_eq (r p : ℕ) : low r p = val r p - corr r p := by
  have a : Nat.land (Nat.land (Nat.shiftRight r p) M80) M44 = Nat.land (Nat.shiftRight r p) M44 := by
    show ((r >>> p) &&& M80) &&& M44 = (r >>> p) &&& M44
    rw [Nat.and_assoc]; congr 1
  have b : Nat.shiftRight (Nat.land (Nat.shiftRight r p) M80) 44 = corr r p := by
    show ((r >>> p) &&& M80) >>> 44 = (r >>> (p + 44)) &&& M36
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_add]; congr 1
  show Nat.land (Nat.land (Nat.shiftRight r p) M80) M44 - Nat.shiftRight (Nat.land (Nat.shiftRight r p) M80) 44 = _
  rw [a, b]; rfl

/-- values and corrections of the rows, as real numbers -/
noncomputable def tv (n q r : ℕ) : ℝ := (val (nva n).t (pos q r) : ℝ)
noncomputable def ev' (n q r : ℕ) : ℝ := (val (nva n).e (pos q r) : ℝ)
noncomputable def tl (n q r : ℕ) : ℝ := (low (nva n).t (pos q r) : ℝ)
noncomputable def el (n q r : ℕ) : ℝ := (low (nva n).e (pos q r) : ℝ)
theorem tl_symm (n q r : ℕ) : tl n q r = tl n r q := by unfold tl; rw [pos_symm]
theorem el_symm (n q r : ℕ) : el n q r = el n r q := by unfold el; rw [pos_symm]
theorem tv_symm (n q r : ℕ) : tv n q r = tv n r q := by unfold tv; rw [pos_symm]
theorem ev'_symm (n q r : ℕ) : ev' n q r = ev' n r q := by unfold ev'; rw [pos_symm]
theorem low_real {n q r : ℕ} (hn : n < 26) (h : q ≤ 25) (h' : r ≤ 25) (g : 8 ≤ q ∨ 8 ≤ r) :
    tl n q r = tv n q r - corr (nva n).t (pos q r) ∧ el n q r = ev' n q r - corr (nva n).e (pos q r) := by
  obtain ⟨k, hk, e⟩ := pos_lane h h' g
  have m := (nva_mem n hn).1
  have a := Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp low_t _ m) k (List.mem_range.mpr hk))
  have b := Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp low_e _ m) k (List.mem_range.mpr hk))
  unfold tl el tv ev'
  rw [low_eq, low_eq, e, Nat.cast_sub a, Nat.cast_sub b]
  exact ⟨rfl, rfl⟩

end P24.Ang
