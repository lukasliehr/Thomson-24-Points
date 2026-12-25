import P24.AngGramLane
import T24.Ind

/-! # Numbers in lanes, indexed by natural numbers -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ind
open Finset P24.Walk
open P24.Ang (fin_inj)

/-- `f 0, ..., f (n-1)` in lanes of `w` bits -/
def L (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ k ∈ range n, f k * 2^(w*k)
theorem L_pl (w n : ℕ) (f : ℕ → ℕ) : L w n f = pl w (Fin.val : Fin n → ℕ) (fun i => f i) := by
  unfold L pl; exact Finset.sum_range (fun k => f k * 2^(w*k))
theorem L_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, f k = g k) : L w n f = L w n g :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]
theorem L_add (w n : ℕ) (f g : ℕ → ℕ) : L w n f + L w n g = L w n fun k => f k + g k := by
  simp only [L, add_mul, sum_add_distrib]
theorem L_mul (w n : ℕ) (f : ℕ → ℕ) (c : ℕ) : L w n f * c = L w n fun k => f k * c := by
  simp only [L, sum_mul]; exact sum_congr rfl fun a _ => by ring
theorem L_shl (w n : ℕ) (f : ℕ → ℕ) (c : ℕ) : L w n f <<< c = L w n fun k => f k * 2^c := by
  rw [Nat.shiftLeft_eq, L_mul]
theorem L_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, g k ≤ f k) : L w n f - L w n g = L w n fun k => f k - g k := by
  have : (L w n fun k => f k - g k) + L w n g = L w n f := by
    rw [L_add]; exact L_congr fun k hk => Nat.sub_add_cancel (h k hk)
  omega
theorem L_and {w n : ℕ} {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2^w) (hg : ∀ k < n, g k < 2^w) : L w n f &&& L w n g = L w n fun k => f k &&& g k := by
  rw [L_pl, L_pl, L_pl]; exact pl_and (fin_inj n) (fun a => hf a a.2) (fun a => hg a a.2)
theorem L_shr_and {w n : ℕ} {f g : ℕ → ℕ} (c : ℕ) (hc : c ≤ w) (hf : ∀ k < n, f k < 2^w) (hg : ∀ k < n, g k < 2^(w-c)) :
    (L w n f >>> c) &&& L w n g = L w n fun k => (f k >>> c) &&& g k := by
  rw [L_pl, L_pl, L_pl]; exact pl_shr_and (fin_inj n) c hc (fun a => hf a a.2) (fun a => hg a a.2)
theorem L_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2^w) : L w n f < 2^(w*n) := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have := ih fun k hk => hf k (by omega)
    have h := hf n (by omega)
    unfold L at *; rw [sum_range_succ, mul_add, mul_one, pow_add]
    calc _ < 2^(w*n) + f n * 2^(w*n) := by omega
      _ = (f n + 1) * 2^(w*n) := by ring
      _ ≤ 2^w * 2^(w*n) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
theorem L_split (w a b : ℕ) (f : ℕ → ℕ) : L w (a+b) f = L w a f + 2^(w*a) * L w b fun k => f (a+k) := by
  unfold L; rw [sum_range_add, mul_sum]; congr 1; exact sum_congr rfl fun k _ => by rw [mul_add, pow_add]; ring
/-- moving down by whole lanes -/
theorem L_shr {w n : ℕ} {f : ℕ → ℕ} (c : ℕ) (hc : c ≤ n) (hf : ∀ k < n, f k < 2^w) : L w n f >>> (w*c) = L w (n-c) fun k => f (k+c) := by
  have e := L_split w c (n-c) f
  rw [show c + (n-c) = n by omega] at e
  have lt : L w c f < 2^(w*c) := L_lt fun k hk => hf k (by omega)
  rw [e, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lt, zero_add]
  exact L_congr fun k _ => by rw [add_comm]
/-- the content of a lane -/
theorem L_read {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2^w) {k : ℕ} (hk : k < n) : (L w n f >>> (w*k)) % 2^w = f k := by
  rw [L_shr k hk.le hf, show n - k = 1 + (n-k-1) by omega, L_split]
  have : L w 1 (fun j => f (j+k)) = f k := by simp [L]
  rw [this, mul_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf k hk)]
/-- masking a number by lanes -/
theorem and_L (x : ℕ) {w n : ℕ} {g : ℕ → ℕ} (hg : ∀ k < n, g k < 2^w) : x &&& L w n g = L w n fun k => (x >>> (w*k)) % 2^w &&& g k := by
  have a : L w n g = (L w n fun _ => 2^w - 1) &&& L w n g := by
    rw [L_and (fun _ _ => by have := Nat.two_pow_pos w; omega) hg]
    exact L_congr fun k hk => by rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hg k hk)]
  have b : x &&& (L w n fun _ => 2^w - 1) = L w n fun k => (x >>> (w*k)) % 2^w := by
    rw [L_pl, L_pl]; exact P24.Ang.and_lanes x (le_refl w) n
  conv_lhs => rw [a]
  rw [← Nat.and_assoc, b, L_and (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)) hg]
/-- lanes made of `a` smaller lanes -/
theorem L_reg (w a n : ℕ) (f : ℕ → ℕ) : L (w*a) n (fun g => L w a fun j => f (a*g+j)) = L w (a*n) f := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have e : L (w*a) (n+1) (fun g => L w a fun j => f (a*g+j)) = L (w*a) n (fun g => L w a fun j => f (a*g+j)) + (L w a fun j => f (a*n+j)) * 2^(w*a*n) := by
      unfold L; rw [sum_range_succ]
    rw [e, ih, mul_add, mul_one, L_split]; ring
theorem rep_L (w n : ℕ) (hw : 0 < w) : T24.Ind.rep w n = L w n fun _ => 1 := by
  rw [L_pl]; exact P24.Ang.rep_pl w n hw
theorem L_const (w n c : ℕ) : (L w n fun _ => c) = (L w n fun _ => 1) * c := by rw [L_mul]; exact L_congr fun _ _ => (one_mul c).symm
/-- every number of `w * n` bits is made of lanes -/
theorem lanes_of {x w n : ℕ} (h : x < 2^(w*n)) : x = L w n fun k => (x >>> (w*k)) % 2^w := by
  have h' := and_L x (w := w) (n := n) (g := fun _ => 2^w - 1) (fun _ _ => by have := Nat.two_pow_pos w; omega)
  have r : L w n (fun _ => 2^w - 1) = 2^(w*n) - 1 := by
    clear h h'
    induction n with
    | zero => simp [L]
    | succ n ih =>
      have e : L w (n+1) (fun _ => 2^w - 1) = L w n (fun _ => 2^w - 1) + (2^w - 1) * 2^(w*n) := by unfold L; rw [sum_range_succ]
      have p1 := Nat.two_pow_pos w; have p2 := Nat.two_pow_pos (w*n)
      rw [e, ih, mul_add, mul_one, pow_add, Nat.sub_mul, one_mul, mul_comm (2^w)]
      have : 2^(w*n) ≤ 2^(w*n) * 2^w := Nat.le_mul_of_pos_right _ p1
      omega
  rw [r, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h] at h'
  conv_lhs => rw [h']
  exact L_congr fun k _ => by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
theorem list_L (w : ℕ) (f : ℕ → ℕ) (l : List ℕ) : (List.rec (motive := fun _ => ℕ) 0 (fun D _ ih => Nat.add (f D) (Nat.shiftLeft ih w)) l : ℕ) =
    L w l.length fun g => f (l.getD g 0) := by
  induction l with
  | nil => simp [L]
  | cons D l ih =>
    show f D + (List.rec (motive := fun _ => ℕ) 0 (fun D _ ih => Nat.add (f D) (Nat.shiftLeft ih w)) l : ℕ) <<< w = _
    rw [ih, List.length_cons, add_comm l.length 1, L_split, Nat.shiftLeft_eq, mul_comm, mul_one]
    congr 1
    · simp [L]
    · congr 1; exact L_congr fun k _ => by rw [add_comm 1 k, List.getD_cons_succ]
/-- the lanes beyond the end are zero -/
theorem L_ext {w n m : ℕ} (h : n ≤ m) (f : ℕ → ℕ) : L w n f = L w m fun k => if k < n then f k else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [L_split, L_congr (n := d) (g := fun _ => 0) (fun k _ => if_neg (by omega))]
  have : L w d (fun _ => 0) = 0 := by simp [L]
  rw [this, mul_zero, add_zero]; exact L_congr fun k hk => (if_pos hk).symm
end P24.Ind
