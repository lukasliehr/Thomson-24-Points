import P24.IndWide

/-! # Adjacency and common neighbours in lanes -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset P24.Walk
open P24.Ang (ep transpose prod_lanes)
open T24.Ind (NG NS sel adj cnv common digs digr bitc M864 K863 L576 C18 JJ R1)

theorem M864_eq : M864 = 2^864 - 1 := rfl
theorem C18_eq : C18 = T24.Ang.rep 864 24 * (2^18 - 1) := rfl
theorem JJ_eq : JJ = T24.Ang.JJ := rfl
attribute [local irreducible] T24.Ind.rep T24.Ang.rep T24.Ind.M864 T24.Ind.K863 T24.Ind.L576 T24.Ind.C18 T24.Ind.JJ T24.Ind.R1 T24.Ind.NG

theorem run_L (F : ℕ → ℕ) (n w : ℕ) : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih w => Nat.add (F (Nat.land w M864)) (Nat.shiftLeft (ih (Nat.shiftRight w 864)) 20736)) n w : ℕ) =
    L 20736 n fun g => F ((w >>> (864*g)) % 2^864) := by
  induction n generalizing w with
  | zero => simp [L]
  | succ n ih =>
    show F (w &&& M864) + (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih w => Nat.add (F (Nat.land w M864)) (Nat.shiftLeft (ih (Nat.shiftRight w 864)) 20736)) n (w >>> 864) : ℕ) <<< 20736 = _
    rw [ih, add_comm n 1, L_split, Nat.shiftLeft_eq, mul_comm, mul_one]
    congr 1
    · have : M864 = 2^864 - 1 := M864_eq
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; simp [L]
    · congr 1; exact L_congr fun k _ => by rw [← Nat.shiftRight_add, show 864 + 864*k = 864*(1+k) by ring]
theorem run_L2 (F : ℕ → ℕ → ℕ) (n x y : ℕ) : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ ih x y => Nat.add (F (Nat.land x M864) (Nat.land y M864))
      (Nat.shiftLeft (ih (Nat.shiftRight x 864) (Nat.shiftRight y 864)) 20736)) n x y : ℕ) =
    L 20736 n fun g => F ((x >>> (864*g)) % 2^864) ((y >>> (864*g)) % 2^864) := by
  induction n generalizing x y with
  | zero => simp [L]
  | succ n ih =>
    show F (x &&& M864) (y &&& M864) + (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ ih x y => Nat.add (F (Nat.land x M864) (Nat.land y M864))
      (Nat.shiftLeft (ih (Nat.shiftRight x 864) (Nat.shiftRight y 864)) 20736)) n (x >>> 864) (y >>> 864) : ℕ) <<< 20736 = _
    rw [ih, add_comm n 1, L_split, Nat.shiftLeft_eq, mul_comm, mul_one]
    congr 1
    · have : M864 = 2^864 - 1 := M864_eq
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]; simp [L]
    · congr 1; exact L_congr fun k _ => by rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, show 864 + 864*k = 864*(1+k) by ring]

theorem adj_run (n w : ℕ) : adj n w = L 20736 n fun g => Nat.land (Nat.mul ((w >>> (864*g)) % 2^864) K863) L576 := by
  unfold adj; exact run_L (fun w => Nat.land (Nat.mul w K863) L576) n w
theorem cnv_run (n x y : ℕ) : cnv n x y = L 20736 n fun g => Nat.mul ((x >>> (864*g)) % 2^864) (Nat.land (Nat.mul ((y >>> (864*g)) % 2^864) JJ) C18) := by
  unfold cnv; exact run_L2 (fun x y => Nat.mul x (Nat.land (Nat.mul y JJ) C18)) n x y

/-- the 24 rows of one graph -/
theorem rows_of {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^36) {g : ℕ} (hg : g < 32) : (L 36 768 f >>> (864*g)) % 2^864 = L 36 24 fun i => f (24*g + i) := by
  have a : L 36 768 f = L 864 32 fun g => L 36 24 fun i => f (24*g + i) := by rw [show 768 = 24*32 from rfl, ← L_reg 36 24 32]
  rw [a]
  exact L_read (w := 864) (n := 32) (f := fun g => L 36 24 fun i => f (24*g + i)) (fun k hk => L_lt (w := 36) (n := 24) fun i hi => hf _ (by omega)) hg

/-- the bit `c` of row `r` -/
def bt (f : ℕ → ℕ) (r c : ℕ) : ℕ := (f r >>> c) &&& 1
theorem bt_le (f : ℕ → ℕ) (r c : ℕ) : bt f r c ≤ 1 := Nat.and_le_right
theorem bt_test (f : ℕ → ℕ) (r c : ℕ) : bt f r c = if (f r).testBit c = true then 1 else 0 := by
  unfold bt
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_lt (f r / 2^c) (show 0 < 2 by norm_num)
  by_cases h : f r / 2^c % 2 = 1
  · simp [h]
  · simp [h]; omega

theorem pw {a b c : ℕ} (h : a + b = c) : 2^a * 2^b = 2^c := by rw [← pow_add, h]
/-- a run of eight ones is too many -/
theorem no_run {x c : ℕ} (hc : c < 24) (h8 : 8 ≤ c) (hd : ∑ j ∈ range 24, bt (fun _ => x) 0 j ≤ 7) : (x % 2^c) / 2^(c-8) ≠ 255 := by
  intro h
  have b (j : ℕ) (hj : j ∈ Ico (c-8) c) : bt (fun _ => x) 0 j = 1 := by
    obtain ⟨h1, h2⟩ := mem_Ico.mp hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e : ((x % 2^c) / 2^(c-8)).testBit i = true := by
      rw [h, show 255 = 2^8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Bool.and_eq_true] at e
    rw [bt_test, if_pos e.2]
  have s : ∑ j ∈ Ico (c-8) c, bt (fun _ => x) 0 j ≤ ∑ j ∈ range 24, bt (fun _ => x) 0 j :=
    sum_le_sum_of_subset fun j hj => mem_range.mpr (by have := mem_Ico.mp hj; omega)
  rw [sum_congr rfl b, sum_const, Nat.card_Ico, smul_eq_mul] at s
  omega
/-- the part of a shifted row that falls into the lane below leaves room for the row of that lane -/
theorem low_room {x c : ℕ} (hc : c < 24) (hd : ∑ j ∈ range 24, bt (fun _ => x) 0 j ≤ 7) : (x % 2^c) * 2^(36-c) + 2^24 ≤ 2^36 := by
  have p : 2^c * 2^(36-c) = 2^36 := by rw [← pow_add]; congr 1; omega
  have lt : x % 2^c < 2^c := Nat.mod_lt _ (Nat.two_pow_pos c)
  rcases lt_or_ge c 8 with h | h
  · have q : 2^24 ≤ 2^(36-c) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc _ ≤ (x % 2^c) * 2^(36-c) + 2^(36-c) := by omega
      _ = (x % 2^c + 1) * 2^(36-c) := by ring
      _ ≤ 2^c * 2^(36-c) := Nat.mul_le_mul_right _ lt
      _ = _ := p
  · have n := no_run hc h hd
    have q : 2^c = 256 * 2^(c-8) := by rw [show (256:ℕ) = 2^8 by norm_num, ← pow_add]; congr 1; omega
    have q' : 2^(c-8) * 2^(36-c) = 2^28 := by rw [← pow_add]; congr 1; omega
    have l1 : (x % 2^c) / 2^(c-8) < 256 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have l2 : x % 2^c < 255 * 2^(c-8) := by
      have := Nat.lt_mul_of_div_lt (show (x % 2^c) / 2^(c-8) < 255 by omega) (Nat.two_pow_pos (c-8)); exact this
    have := Nat.mul_le_mul_right (2^(36-c)) l2.le
    rw [mul_assoc, q'] at this
    omega
/-- one graph: the rows, spread by 863, put the bit `c` of row `i` into the lane `24 c + i`; no carry enters a lane as every row has at most seven ones -/
theorem adj_one {r : ℕ → ℕ} (hr : ∀ i < 24, r i < 2^24) (hd : ∀ i < 24, ∑ j ∈ range 24, bt r i j ≤ 7) {k : ℕ} (hk : k < 576) :
    ((L 36 24 r * K863) >>> (36*k)) % 2^36 &&& 1 = bt r (k % 24) (k / 24) := by
  let hi : ℕ → ℕ := fun X => r (X % 24) / 2^(X/24)
  let lo : ℕ → ℕ := fun X => if X < 576 then (r (X % 24) % 2^(X/24)) * 2^(36 - X/24) else 0
  have hil (X) : hi X < 2^24 := (Nat.div_le_self _ _).trans_lt (hr _ (Nat.mod_lt _ (by norm_num)))
  have lol (X) : lo X + 2^24 ≤ 2^36 := by
    show (if _ then _ else _) + _ ≤ _
    split_ifs with h
    · exact low_room (by omega) (hd (X % 24) (Nat.mod_lt _ (by norm_num)))
    · norm_num
  have lo0 : lo 0 = 0 := by
    show (if _ then _ else _) = _
    rw [if_pos (by norm_num)]; simp [Nat.mod_one]
  have e2 : K863 = L 863 24 fun _ => 1 := by unfold K863; exact rep_L 863 24 (by decide)
  have prod : L 36 24 r * K863 = L 36 576 fun X => hi X + lo (X+1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 36)
    have a : L 36 24 r * K863 * 2^36 = ∑ X ∈ range 576, (hi X * 2^36 * 2^(36*X) + lo X * 2^(36*X)) := by
      have s := L_reg 36 24 24 (fun X => hi X * 2^36 + lo X)
      have t : ∑ X ∈ range 576, (hi X * 2^36 * 2^(36*X) + lo X * 2^(36*X)) = L 36 (24*24) (fun X => hi X * 2^36 + lo X) := sum_congr rfl fun X _ => by ring
      rw [t, ← s, e2]; unfold L
      rw [mul_comm (∑ k ∈ range 24, r k * 2^(36*k)), sum_mul, sum_mul]
      refine sum_congr rfl fun c hc => ?_
      have hc := mem_range.mp hc
      rw [mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun i hi' => ?_
      have hi' := mem_range.mp hi'
      have e1 : (24*c+i) % 24 = i := by omega
      have e3 : (24*c+i) / 24 = c := by omega
      have h1 : hi (24*c+i) = r i / 2^c := by show r _ / 2^_ = _; rw [e1, e3]
      have h2 : lo (24*c+i) = (r i % 2^c) * 2^(36-c) := by show (if _ then _ else _) = _; rw [if_pos (by omega), e1, e3]
      show 1 * 2^(863*c) * (r i * 2^(36*i)) * 2^36 = (hi (24*c+i) * 2^36 + lo (24*c+i)) * 2^(36*i) * 2^(36*24*c)
      rw [h1, h2]
      have p : 2^36 = 2^c * 2^(36-c) := (pw (by omega)).symm
      have d := Nat.div_add_mod (r i) (2^c)
      have w : 2^(863*c) * 2^36 = 2^(36-c) * 2^(36*24*c) := (pw rfl).trans (pw (by omega)).symm
      calc _ = r i * 2^(36*i) * (2^(863*c) * 2^36) := by ring
        _ = r i * 2^(36-c) * 2^(36*i) * 2^(36*24*c) := by rw [w]; ring
        _ = (2^c * (r i / 2^c) + r i % 2^c) * 2^(36-c) * 2^(36*i) * 2^(36*24*c) := by rw [d]
        _ = ((r i / 2^c) * (2^c * 2^(36-c)) + (r i % 2^c) * 2^(36-c)) * 2^(36*i) * 2^(36*24*c) := by ring
        _ = _ := by rw [← p]
    have b : ∑ X ∈ range 576, lo X * 2^(36*X) = ∑ X ∈ range 576, lo (X+1) * 2^(36*X) * 2^36 := by
      have z : lo 576 = 0 := if_neg (by norm_num)
      have s1 := sum_range_succ (fun X => lo X * 2^(36*X)) 576
      have s2 := sum_range_succ' (fun X => lo X * 2^(36*X)) 576
      rw [z, zero_mul, add_zero] at s1
      rw [lo0, zero_mul, add_zero] at s2
      rw [← s1, s2]; exact sum_congr rfl fun X _ => by ring
    rw [a, sum_add_distrib, b, ← sum_add_distrib]; unfold L; rw [sum_mul]
    exact sum_congr rfl fun X _ => by ring
  rw [prod, L_read (fun X _ => by have := hil X; have := lol (X+1); omega) hk]
  have ev : lo (k+1) % 2 = 0 := by
    show (if _ then _ else _) % 2 = 0
    split_ifs with h
    · obtain ⟨m, hm⟩ : ∃ m, 36 - (k+1)/24 = m + 1 := ⟨35 - (k+1)/24, by omega⟩
      rw [hm, pow_succ, ← mul_assoc, Nat.mul_mod_left]
    · rfl
  unfold bt
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.add_mod, ev]
  show (r (k%24) / 2^(k/24) % 2 + 0) % 2 = _
  omega

/-- the lanes of `adj` -/
def ae (f : ℕ → ℕ) (k : ℕ) : ℕ := (((L 36 24 fun i => f (24*(k/576) + i)) * K863) >>> (36*(k%576))) % 2^36 &&& 1
theorem ae_le (f : ℕ → ℕ) (k : ℕ) : ae f k ≤ 1 := Nat.and_le_right
theorem ae_eq {f : ℕ → ℕ} {g k : ℕ} (hk : k < 576) (hf : ∀ i < 24, f (24*g+i) < 2^24) (hd : ∀ i < 24, ∑ j ∈ range 24, bt f (24*g+i) j ≤ 7) :
    ae f (576*g+k) = bt f (24*g + k%24) (k/24) := by
  unfold ae
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk, show (576*g+k)/576 = g by omega]
  exact adj_one (r := fun i => f (24*g+i)) hf hd hk
theorem adj_eq {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) : adj 32 (L 36 768 f) = L 36 18432 (ae f) := by
  have a : adj 32 (L 36 768 f) = L 20736 32 fun g => Nat.land (Nat.mul ((L 36 768 f >>> (864*g)) % 2^864) K863) L576 := adj_run 32 _
  have e3 : L576 = L 36 576 fun _ => 1 := by unfold L576; exact rep_L 36 576 (by decide)
  rw [a, show 18432 = 576*32 from rfl, ← L_reg 36 576 32]
  refine L_congr fun g hg => ?_
  rw [on, om, rows_of (fun r hr => (hf r hr).trans (by norm_num)) hg, e3, and_L _ (fun _ _ => by norm_num)]
  refine L_congr fun j hj => ?_
  unfold ae
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, show (576*g+j)/576 = g by omega]

theorem bitc_eq {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) {c : ℕ} (hc : c < 32) : bitc (L 36 768 f) c = L 36 768 fun r => bt f r c := by
  have : R1 = L 36 768 fun _ => 1 := by unfold R1; exact rep_L 36 768 (by decide)
  show (L 36 768 f >>> c) &&& R1 = _
  rw [this]
  exact L_shr_and c (by omega) (fun r hr => (hf r hr).trans (by norm_num)) (fun _ _ => Nat.one_lt_two_pow (by omega))

/-- six columns as digits, in both orders -/
def ds (f : ℕ → ℕ) (c r : ℕ) : ℕ := bt f r c + bt f r (c+1) * 2^3 + bt f r (c+2) * 2^6 + bt f r (c+3) * 2^9 + bt f r (c+4) * 2^12 + bt f r (c+5) * 2^15
def dr (f : ℕ → ℕ) (c r : ℕ) : ℕ := bt f r (c+5) + bt f r (c+4) * 2^3 + bt f r (c+3) * 2^6 + bt f r (c+2) * 2^9 + bt f r (c+1) * 2^12 + bt f r c * 2^15
theorem ds_lt (f : ℕ → ℕ) (c r : ℕ) : ds f c r < 2^16 := by
  have h (j) := bt_le f r j
  have h0 := h c; have h1 := h (c+1); have h2 := h (c+2); have h3 := h (c+3); have h4 := h (c+4); have h5 := h (c+5)
  unfold ds; omega
theorem dr_lt (f : ℕ → ℕ) (c r : ℕ) : dr f c r < 2^16 := by
  have h (j) := bt_le f r j
  have h0 := h c; have h1 := h (c+1); have h2 := h (c+2); have h3 := h (c+3); have h4 := h (c+4); have h5 := h (c+5)
  unfold dr; omega
theorem digs_eq {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) {c : ℕ} (hc : c + 5 < 32) : digs (L 36 768 f) c = L 36 768 (ds f c) := by
  unfold digs; simp only [oa, ol]
  rw [bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega)]
  simp only [L_shl, L_add]; rfl
theorem digr_eq {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) {c : ℕ} (hc : c + 5 < 32) : digr (L 36 768 f) c = L 36 768 (dr f c) := by
  unfold digr; simp only [oa, ol]
  rw [bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega), bitc_eq hf (by omega)]
  simp only [L_shl, L_add]; rfl

/-- one graph: all products -/
theorem cnv_one {p q : ℕ → ℕ} (hq : ∀ i < 24, q i < 2^18) : L 36 24 p * ((L 36 24 q * JJ) &&& C18) = L 36 576 fun k => q (k/24) * p (k%24) := by
  have t := transpose (s := 18) (le_refl _) (f := fun i : Fin 24 => q i) (fun i => hq i i.2)
  have c : C18 = T24.Ang.rep 864 24 * (2^18 - 1) := C18_eq
  have j : JJ = T24.Ang.JJ := JJ_eq
  rw [L_pl, L_pl, c, j, t, prod_lanes, show 576 = 24*24 from rfl, ← L_reg]
  unfold pl ep L
  rw [← univ_product_univ, sum_product, Finset.sum_range (fun k => (∑ j ∈ range 24, q ((24*k+j)/24) * p ((24*k+j)%24) * 2^(36*j)) * 2^(36*24*k))]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range (fun j => q ((24*(a:ℕ)+j)/24) * p ((24*(a:ℕ)+j)%24) * 2^(36*j)), sum_mul]
  refine sum_congr rfl fun b _ => ?_
  show q a * p b * 2^(36 * (24 * (a:ℕ) + b)) = _
  rw [show (24*(a:ℕ)+b)/24 = a by omega, show (24*(a:ℕ)+b)%24 = b by omega, show 36 * (24 * (a:ℕ) + b) = 36*b + 36*24*a by ring, pow_add]; ring
theorem cnv_eq {f : ℕ → ℕ} (c : ℕ) : cnv 32 (L 36 768 (ds f c)) (L 36 768 (dr f c)) = L 36 18432 fun k => dr f c (24*(k/576) + k%576/24) * ds f c (24*(k/576) + k%576%24) := by
  have a (x y : ℕ) : cnv 32 x y = L 20736 32 fun g => Nat.mul ((x >>> (864*g)) % 2^864) (Nat.land (Nat.mul ((y >>> (864*g)) % 2^864) JJ) C18) := cnv_run 32 _ _
  rw [a, show 18432 = 576*32 from rfl, ← L_reg 36 576 32]
  refine L_congr fun g hg => ?_
  rw [om, on, om, rows_of (fun r _ => (ds_lt f c r).trans (by norm_num)) hg, rows_of (fun r _ => (dr_lt f c r).trans (by norm_num)) hg, cnv_one fun i _ => (dr_lt f c _).trans (by norm_num)]
  refine L_congr fun j hj => ?_
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, show (576*g+j)/576 = g by omega]

/-- the four products of the rows `r`, `r'` -/
def TT (f : ℕ → ℕ) (r r' : ℕ) : ℕ := dr f 0 r * ds f 0 r' + dr f 6 r * ds f 6 r' + dr f 12 r * ds f 12 r' + dr f 18 r * ds f 18 r'
theorem TT_lt (f : ℕ → ℕ) (r r' : ℕ) : TT f r r' < 2^36 := by
  have h (c) : dr f c r * ds f c r' ≤ 2^16 * 2^16 := Nat.mul_le_mul (dr_lt f c r).le (ds_lt f c r').le
  have h0 := h 0; have h1 := h 6; have h2 := h 12; have h3 := h 18
  unfold TT; omega
theorem common_eq {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) :
    common (L 36 768 f) = sel (L 36 18432 fun k => TT f (24*(k/576) + k%576/24) (24*(k/576) + k%576%24)) := by
  unfold common; simp only [oa]
  rw [digs_eq hf (by norm_num), digs_eq hf (by norm_num), digs_eq hf (by norm_num), digs_eq hf (by norm_num), digr_eq hf (by norm_num), digr_eq hf (by norm_num), digr_eq hf (by norm_num), digr_eq hf (by norm_num)]
  rw [cnv_eq, cnv_eq, cnv_eq, cnv_eq, L_add, L_add, L_add]; rfl

/-- the digit 5 of the product counts common ones; the digits below cannot carry into it if the second factor has few ones -/
theorem six (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 : ℕ) (h0 : u0 ≤ 1) (h1 : u1 ≤ 1) (h2 : u2 ≤ 1) (h3 : u3 ≤ 1) (h4 : u4 ≤ 1) (h5 : u5 ≤ 1) :
    ∃ lo hi, (u5 + u4*2^3 + u3*2^6 + u2*2^9 + u1*2^12 + u0*2^15) * (v0 + v1*2^3 + v2*2^6 + v3*2^9 + v4*2^12 + v5*2^15) =
      lo + 2^15 * ((u0*v0 + u1*v1 + u2*v2 + u3*v3 + u4*v4 + u5*v5) + 8*hi) ∧ lo ≤ 4681 * (v0 + v1 + v2 + v3 + v4 + v5) := by
  refine ⟨u5*v0 + 2^3*(u4*v0+u5*v1) + 2^6*(u3*v0+u4*v1+u5*v2) + 2^9*(u2*v0+u3*v1+u4*v2+u5*v3) + 2^12*(u1*v0+u2*v1+u3*v2+u4*v3+u5*v4),
    (u0*v1+u1*v2+u2*v3+u3*v4+u4*v5) + 2^3*(u0*v2+u1*v3+u2*v4+u3*v5) + 2^6*(u0*v3+u1*v4+u2*v5) + 2^9*(u0*v4+u1*v5) + 2^12*(u0*v5), by ring, ?_⟩
  have m {u : ℕ} (v : ℕ) (h : u ≤ 1) : u*v ≤ v := (Nat.mul_le_mul_right v h).trans_eq (one_mul v)
  have a1 := m v0 h5; have a2 := m v0 h4; have a3 := m v1 h5; have a4 := m v0 h3; have a5 := m v1 h4; have a6 := m v2 h5
  have a7 := m v0 h2; have a8 := m v1 h3; have a9 := m v2 h4; have b1 := m v3 h5
  have b2 := m v0 h1; have b3 := m v1 h2; have b4 := m v2 h3; have b5 := m v3 h4; have b6 := m v4 h5
  omega
/-- the last two binary digits of the number of common ones -/
theorem TT_digits {f : ℕ → ℕ} {r r' : ℕ} (hd : ∑ j ∈ range 24, bt f r' j ≤ 7) :
    (TT f r r' >>> 15) &&& 1 = (∑ j ∈ range 24, bt f r j * bt f r' j) % 2 ∧ (TT f r r' >>> 16) &&& 1 = (∑ j ∈ range 24, bt f r j * bt f r' j) / 2 % 2 := by
  have six' (c : ℕ) := six (bt f r c) (bt f r (c+1)) (bt f r (c+2)) (bt f r (c+3)) (bt f r (c+4)) (bt f r (c+5))
    (bt f r' c) (bt f r' (c+1)) (bt f r' (c+2)) (bt f r' (c+3)) (bt f r' (c+4)) (bt f r' (c+5)) (bt_le _ _ _) (bt_le _ _ _) (bt_le _ _ _) (bt_le _ _ _) (bt_le _ _ _) (bt_le _ _ _)
  obtain ⟨l0, m0, e0, i0⟩ := six' 0
  obtain ⟨l1, m1, e1, i1⟩ := six' 6
  obtain ⟨l2, m2, e2, i2⟩ := six' 12
  obtain ⟨l3, m3, e3, i3⟩ := six' 18
  have s (g : ℕ → ℕ) : ∑ j ∈ range 24, g j = (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) + (g 6 + g 7 + g 8 + g 9 + g 10 + g 11) + (g 12 + g 13 + g 14 + g 15 + g 16 + g 17) + (g 18 + g 19 + g 20 + g 21 + g 22 + g 23) := by
    simp only [sum_range_succ, sum_range_zero]; ring
  rw [s] at hd
  have t : TT f r r' = (l0 + l1 + l2 + l3) + 2^15 * ((∑ j ∈ range 24, bt f r j * bt f r' j) + 8 * (m0 + m1 + m2 + m3)) := by
    unfold TT dr ds; rw [e0, e1, e2, e3, s]; simp only [Nat.zero_add, Nat.reduceAdd]; ring
  have lo : l0 + l1 + l2 + l3 < 2^15 := by
    simp only [Nat.zero_add, Nat.reduceAdd] at i0 i1 i2 i3
    omega
  rw [t, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  generalize (∑ j ∈ range 24, bt f r j * bt f r' j) = N
  generalize l0 + l1 + l2 + l3 = l at *
  generalize m0 + m1 + m2 + m3 = m
  constructor <;> omega
end P24.Ind
