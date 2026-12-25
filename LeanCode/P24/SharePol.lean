import P24.SharePolA
import P24.ShareTab
import P24.PriceStmt
import P24.PriceCw
import P24.PriceCalcOne
import P24.PlanLeg
import Mathlib.Data.ZMod.Basic
/-!
# The meaning of the packed polynomials `polE`, `polN`

`polE_spec`, `polN_spec`: the 15 fields are the coefficients of `- 2^14 Σ_k Z_k P_k(t)`.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Price
open Finset T24.Price P24.PriceCalc
noncomputable section
/-! ### Residues -/
abbrev Rm := ZMod T24.Price.MM
theorem mo_c (a : ℕ) : ((Nat.mod a MM : ℕ) : Rm) = a := ZMod.natCast_mod a MM
theorem M1_c : ((M1 : ℕ) : Rm) = -1 := by
  have h : M1 + 1 = MM := by decide +kernel
  have := congrArg (Nat.cast : ℕ → Rm) h
  rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one] at this
  exact eq_neg_of_add_eq_zero_left this
theorem sb_c (a b : ℕ) : ((sb a b : ℕ) : Rm) = a - b := by
  unfold sb; rw [mo_c, r_add, r_mul, Nat.cast_add, Nat.cast_mul, M1_c]; ring
theorem sg_c (r i : ℕ) : ((sg r i : ℕ) : Rm) = ((ent r i : ℤ) : Rm) := by
  unfold sg ent
  have e : Nat.land (Nat.shiftRight r (Nat.shiftLeft i 5)) 4294967295 = (r >>> (32*i)) % 2^32 := by
    rw [r_shl, r_shr, r_and, show 4294967295 = 2^32-1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show i * 2^5 = 32 * i by ring]
  rw [e, r_add, r_sub, Nat.cast_add, Nat.cast_sub (by decide +kernel), ZMod.natCast_self]
  generalize (r >>> (32*i)) % 2^32 = d
  push_cast; ring
theorem rows_c (l : List ℕ) (f : ℕ → ℕ) (g : ℕ → ℤ) (h : ∀ r, ((f r : ℕ) : Rm) = ((g r : ℤ) : Rm)) :
    ((T24.Price.rows l f : ℕ) : Rm) = (((l.map g).sum : ℤ) : Rm) := by
  induction l with
  | nil => simp [T24.Price.rows]
  | cons a l ih =>
    rw [show T24.Price.rows (a :: l) f = Nat.mod (Nat.add (f a) (T24.Price.rows l f)) MM from rfl, mo_c, r_add, Nat.cast_add, h, ih, List.map_cons, List.sum_cons, Int.cast_add]
theorem dgc (T : Tb) (a : ℕ) : ((dg T a : ℕ) : Rm) = ((dg T a : ℤ) : Rm) := by push_cast; rfl
theorem zz_c (x : Fa) (a b : ℕ) : ((zz x a b : ℕ) : Rm) = (((x.z.map fun r => ent r a * ent r b).sum : ℤ) : Rm) :=
  rows_c _ _ _ fun r => by rw [r_mul, Nat.cast_mul, sg_c, sg_c, Int.cast_mul]
theorem qq_c (n : ℕ) (x : Fa) (a b : ℕ) : ((qq n x a b : ℕ) : Rm) = (((x.pq.map fun r => ent r (n + a) * ent r (n + b)).sum : ℤ) : Rm) :=
  rows_c _ _ _ fun r => by rw [r_mul, r_add, r_add, Nat.cast_mul, sg_c, sg_c, Int.cast_mul]
theorem ss_c (T : Tb) (x : Fa) (a b : ℕ) : ((ss T.n (dg T a) (dg T b) x a b : ℕ) : Rm) = (((x.pq.map fun r => rs T r a * rs T r b).sum : ℤ) : Rm) :=
  rows_c _ _ _ fun r => by
    rw [r_mul, Nat.cast_mul]; unfold T24.Price.mo rs; simp only [mo_c, r_mul, r_add, Nat.cast_add, Nat.cast_mul, sg_c]; push_cast; ring
theorem pq2_c (n : ℕ) (x : Fa) (a b : ℕ) : ((pq2 n x a b : ℕ) : Rm) = (((x.pq.map fun r => ent r a * ent r (n + b) + ent r (n + a) * ent r b).sum : ℤ) : Rm) :=
  rows_c _ _ _ fun r => by
    unfold T24.Price.mo; simp only [mo_c, r_mul, r_add, Nat.cast_add, Nat.cast_mul, sg_c]; push_cast; ring
theorem pp_c (T : Tb) (x : Fa) (a : ℕ) : ((pp T.n (dg T a) x a : ℕ) : Rm) = (((x.pq.map fun r => ent r a * ent r a + dg T a * (ent r (T.n + a) * ent r (T.n + a))).sum : ℤ) : Rm) :=
  rows_c _ _ _ fun r => by
    unfold T24.Price.mo; simp only [mo_c, r_mul, r_add, Nat.cast_add, Nat.cast_mul, sg_c]; push_cast; ring
theorem zn_c (T : Tb) (m a b : ℕ) (x : Fa) : ((zn T m a b x : ℕ) : Rm) = ((Zm T m a b x : ℤ) : Rm) := by
  unfold zn Zm; rw [sb_c, r_mul, r_add, r_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, zz_c, qq_c, ss_c]; push_cast; ring
theorem zd_c (T : Tb) (a : ℕ) (x : Fa) : ((zd T a x : ℕ) : Rm) = ((Zd T a x : ℤ) : Rm) := by
  unfold zd Zd; rw [sb_c, r_mul, r_add, Nat.cast_mul, Nat.cast_add, zz_c, pp_c, ss_c]; push_cast; ring
theorem ze_c (T : Tb) (a b : ℕ) (x : Fa) : ((ze T a b x : ℕ) : Rm) = ((Ze T a b x : ℤ) : Rm) := by
  unfold ze Ze
  have e : (x.pq.map fun r => ent r a * ent r (T.n + b) + ent r (T.n + a) * ent r b + 2 * (ent r (T.n + a) * ent r (T.n + b))).sum =
      (x.pq.map fun r => ent r a * ent r (T.n + b) + ent r (T.n + a) * ent r b).sum + 2 * (x.pq.map fun r => ent r (T.n + a) * ent r (T.n + b)).sum := by
    rw [List.sum_map_add, List.sum_map_mul_left]
  rw [e, sb_c, r_mul, r_add, r_add, r_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, zz_c, pq2_c, qq_c, ss_c]; push_cast; ring

/-! ### Lists of coefficients -/
def hv {R : Type*} [CommRing R] (l : List ℤ) (X : R) : R := l.foldr (fun (c : ℤ) (s : R) => (c : R) + X * s) 0
theorem hv_sum {R : Type*} [CommRing R] (X : R) (l : List ℤ) : ∀ n, l.length ≤ n → hv l X = ∑ m ∈ range n, (l.getD m 0 : R) * X^m := by
  induction l with
  | nil => intro n _; simp [hv]
  | cons a l ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [sum_range_succ', show hv (a :: l) X = (a : R) + X * hv l X from rfl, ih n (by simpa using hn), mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun m _ => by rw [pow_succ]; ring
theorem hv_ev (l : List ℤ) (t : ℝ) : P24.Plan.ev l t = hv l t := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [P24.Plan.ev_cons, ih]; rfl
theorem hv_hz (l : List ℤ) : hz l = hv l (2^104 : ℤ) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [show hz (a :: l) = a + 2^104 * hz l from rfl, ih]; rfl
/-- the coefficients of `- Σ_k Z_k l_k` -/
def co (Z : Fa → ℤ) : List Fa → List (List ℤ) → ℕ → ℤ
  | x :: fs, l :: ls, m => -(Z x * l.getD m 0) + co Z fs ls m
  | _, _, _ => 0
/-- the packed form of `- l` -/
def pk (l : List ℤ) : ℕ := ((-hz l) % (2^2048 : ℤ)).toNat
theorem MM_eq : MM = 2^2048 := by rw [MM, r_shl, one_mul]
set_option exponentiation.threshold 3000 in
theorem pk_c (l : List ℤ) (h : l.length ≤ 15) : ((pk l : ℕ) : Rm) = ((-∑ m ∈ range 15, l.getD m 0 * (2^104)^m : ℤ) : Rm) := by
  have e : ((pk l : ℕ) : ℤ) = (-hz l) % ((MM : ℕ) : ℤ) := by
    rw [pk, MM_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; push_cast; rfl
  rw [← Int.cast_natCast, e, ZMod.intCast_mod, hv_hz, hv_sum _ l 15 h]; simp only [Int.cast_id]
theorem fsum_c (f : Fa → ℕ) (Z : Fa → ℤ) (h : ∀ x, ((f x : ℕ) : Rm) = ((Z x : ℤ) : Rm)) (fs : List Fa) : ∀ ls : List (List ℤ), (∀ l ∈ ls, l.length ≤ 15) →
    ((fsum fs (ls.map pk) f : ℕ) : Rm) = ((∑ m ∈ range 15, co Z fs ls m * (2^104)^m : ℤ) : Rm) := by
  induction fs with
  | nil => intro ls _; simp [fsum, co]
  | cons x fs ih =>
    intro ls hl
    cases ls with
    | nil => simp [fsum, co]
    | cons l ls =>
      rw [List.map_cons, show fsum (x :: fs) (pk l :: ls.map pk) f = Nat.mod (Nat.add (Nat.mul (f x) (pk l)) (fsum fs (ls.map pk) f)) MM from rfl,
        mo_c, r_add, r_mul, Nat.cast_add, Nat.cast_mul, h, pk_c l (hl l List.mem_cons_self), ih ls fun l h => hl l (List.mem_cons_of_mem _ h), ← Int.cast_mul, ← Int.cast_add]
      congr 1
      simp only [co]
      rw [mul_neg, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
theorem co_le {Z : Fa → ℤ} {K L : ℤ} (hK : 0 ≤ K) (hL : 0 ≤ L) (fs : List Fa) : ∀ ls : List (List ℤ), (∀ x ∈ fs, |Z x| ≤ K) → (∀ l ∈ ls, ∀ c ∈ l, |c| ≤ L) → ∀ m, |co Z fs ls m| ≤ fs.length * (K * L) := by
  induction fs with
  | nil => intro ls _ _ m; simp [co]
  | cons x fs ih =>
    intro ls h k m
    cases ls with
    | nil => simp only [co, abs_zero]; positivity
    | cons l ls =>
      have a := ih ls (fun x h' => h x (List.mem_cons_of_mem _ h')) (fun l h' => k l (List.mem_cons_of_mem _ h')) m
      have b : |l.getD m 0| ≤ L := by
        rw [List.getD_eq_getElem?_getD]
        rcases lt_or_ge m l.length with g | g
        · rw [List.getElem?_eq_getElem g]; exact k l List.mem_cons_self _ (List.getElem_mem g)
        · rw [List.getElem?_eq_none g]; simpa using hL
      have c := mul_le_mul (h x List.mem_cons_self) b (abs_nonneg _) hK
      simp only [co]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, List.length_cons]; push_cast; linarith
theorem co_val (Z : Fa → ℤ) (t : ℝ) (d : Fa) (fs : List Fa) : ∀ (ls : List (List ℤ)) (p : ℕ → ℝ), (∀ l ∈ ls, l.length ≤ 15) → fs.length ≤ ls.length →
    (∀ i < ls.length, P24.Plan.ev (ls.getD i []) t = p i) → ∑ m ∈ range 15, (co Z fs ls m : ℝ) * t^m = -∑ i ∈ range fs.length, (Z (fs.getD i d) : ℝ) * p i := by
  induction fs with
  | nil => intro ls p _ _ _; simp [co]
  | cons x fs ih =>
    intro ls p hl hn hp
    cases ls with
    | nil => simp at hn
    | cons l ls =>
      have a := ih ls (fun i => p (i + 1)) (fun l h => hl l (List.mem_cons_of_mem _ h)) (by simpa using hn) fun i h => by simpa only [List.getD_cons_succ] using hp (i + 1) (by simpa using h)
      have b : hv l t = p 0 := by rw [← hv_ev]; exact hp 0 (by simp)
      rw [hv_sum t l 15 (hl l List.mem_cons_self)] at b
      rw [List.length_cons, sum_range_succ' _ fs.length]
      simp only [List.getD_cons_succ, List.getD_cons_zero, co]
      rw [← b, neg_add, ← a, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by push_cast; ring

/-! ### The Legendre polynomials -/
section
open Zonal P24.Plan
def legA : ℕ → List Poly → Bool
  | _, [] => true
  | n, q :: l => ((hom [1] [1] q).1.headD 0 == 16384) && (legSteps n n 0 q (der q) && legA (n + 1) l)
theorem legA_ok : legA 1 LG = true := by decide +kernel
theorem legA_sound (n : ℕ) (l : List Poly) (h : legA n l = true) (i : ℕ) (hi : i < l.length) (x : ℝ) : ev l[i] x = 16384 * P (n + i) x := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons q l ih =>
    simp only [legA, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      obtain ⟨c, hc⟩ := legSteps_sound n n 0 (by omega) q (by exact_mod_cast h.2.1)
      have one : ev q 1 = 16384 := by
        have e := hom_fst [1] [1] q 0 (y := 1) (by simp)
        have b : ev (hom [1] [1] q).1 0 = ((hom [1] [1] q).1.headD 0 : ℤ) := by
          cases (hom [1] [1] q).1 <;> simp
        rw [b, h.1] at e; simpa using e.symm
      have p := (hc 1).1
      rw [D_one (Nat.zero_le n), one] at p
      have t : top n 0 = 1 := by simp [top]
      have c1 : c = 1 / 16384 := by rw [t] at p; linarith
      have g := (hc x).1
      simp only [List.getElem_cons_zero, add_zero]
      rw [P, g, c1]; ring
    | succ i =>
      have g := ih (n + 1) h.2.2 i (by simpa using hi)
      simpa [add_assoc, add_comm 1 i] using g
end

/-! ### The fields -/
theorem LGl : ∀ l ∈ LG, l.length ≤ 15 ∧ ∀ c ∈ l, |c| ≤ 178474296 := by
  intro l hl
  have := List.all_eq_true.mp LG_ok l hl
  rw [Bool.and_eq_true, List.all_eq_true] at this
  refine ⟨Nat.le_of_ble_eq_true this.1, fun c hc => ?_⟩
  have := Nat.le_of_ble_eq_true (this.2 c hc)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this
set_option exponentiation.threshold 3000 in
theorem OFC_eq : OFC = ∑ m ∈ range 15, 2^95 * (2^104)^m := by decide +kernel
theorem dig_lt (B : ℤ) (hB : 0 < B) (d : ℕ → ℤ) (h : ∀ m, 0 ≤ d m ∧ d m < B) (n : ℕ) : 0 ≤ ∑ m ∈ range n, d m * B^m ∧ ∑ m ∈ range n, d m * B^m < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have p : 0 < B^n := by positivity
    have := h n
    refine ⟨add_nonneg ih.1 (mul_nonneg this.1 p.le), ?_⟩
    have : d n * B^n ≤ (B - 1) * B^n := mul_le_mul_of_nonneg_right (by omega) p.le
    rw [pow_succ]; linarith [ih.2]
set_option exponentiation.threshold 3000 in
theorem cw_mk {C : ℕ} {c : ℕ → ℤ} (h0 : C < MM) (hc : ∀ m, |c m| ≤ 2^95) (h : ((C : ℕ) : Rm) = ((∑ m ∈ range 15, (c m + 2^95) * (2^104)^m : ℤ) : Rm)) : Cw C c := by
  refine ⟨?_, hc⟩
  have b := dig_lt (2^104) (by norm_num) (fun m => c m + 2^95) (fun m => have q : (2:ℤ)^95 + 2^95 < 2^104 := by norm_num
    ⟨by linarith [(abs_le.mp (hc m)).1], by linarith [(abs_le.mp (hc m)).2]⟩) 15
  have m2 : ((2:ℤ)^104)^15 < (MM : ℕ) := by rw [MM_eq]; norm_num
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff, Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h0), Int.emod_eq_of_lt b.1 (b.2.trans m2)] at h
  rw [h]; exact sum_congr rfl fun m _ => by rw [← pow_mul]
theorem YD_eq : ((P24.PC.YD : ℕ) : ℝ) = 24 * 2^68 := by rw [P24.PC.YD, r_shl]; push_cast; ring
theorem facB_of {T : Tb} (hT : T ∈ tbs) : facB T = true := List.all_eq_true.mp facs_ok T hT
theorem fac_len {T : Tb} (hT : T ∈ tbs) : T.fac.length ≤ 14 := by
  have := facB_of hT; rw [facB, Bool.and_eq_true] at this; exact Nat.le_of_ble_eq_true this.1
/-- the general form: `f` computes residues of small numbers `Z` -/
theorem pol_spec {T : Tb} (hT : T ∈ tbs) {f : Fa → ℕ} {Z : Fa → ℤ} (h : ∀ x, ((f x : ℕ) : Rm) = ((Z x : ℤ) : Rm)) (b : ∀ x ∈ T.fac, |Z x| ≤ 1605 * 80000000^2) :
    ∃ c, Cw (Nat.mod (Nat.add OFC (fsum T.fac PBN f)) MM) c ∧ ∀ t, cpv c P24.PC.YD t = -leg T Z t := by
  have hl := fac_len hT
  have cb (m) : |co Z T.fac LG m| ≤ 2^95 := by
    refine (co_le (by norm_num) (by norm_num) T.fac LG b (fun l h => (LGl l h).2) m).trans ?_
    have : (T.fac.length : ℤ) ≤ 14 := by exact_mod_cast hl
    calc _ ≤ (14 : ℤ) * (1605 * 80000000^2 * 178474296) := mul_le_mul_of_nonneg_right this (by norm_num)
      _ ≤ _ := by norm_num
  refine ⟨co Z T.fac LG, cw_mk (Nat.mod_lt _ (by rw [MM_eq]; positivity)) cb ?_, fun t => ?_⟩
  · rw [mo_c, r_add, Nat.cast_add, show T24.Price.PBN = LG.map pk from PBN_eq, fsum_c f Z h T.fac LG fun l h => (LGl l h).1, OFC_eq]
    rw [← Int.cast_natCast (R := Rm) (∑ m ∈ range 15, 2^95 * (2^104)^m), ← Int.cast_add]
    congr 1
    rw [Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by push_cast; ring
  · have e := co_val Z t ⟨[], []⟩ T.fac LG (fun i => 16384 * Zonal.P (i + 1) t) (fun l h => (LGl l h).1) hl fun i h => by
      rw [List.getD_eq_getElem _ _ h, legA_sound 1 LG legA_ok i h t, add_comm]
    rw [cpv, e, leg, YD_eq, DEN, neg_div, neg_inj]
    have : ∑ i ∈ range T.fac.length, (Z (T.fac.getD i ⟨[], []⟩) : ℝ) * (16384 * Zonal.P (i + 1) t) = 16384 * ∑ i ∈ range T.fac.length, (Z (T.fac.getD i ⟨[], []⟩) : ℝ) * Zonal.P (i + 1) t := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]; ring
/-! ### Bounds of the numbers `Z` -/
section
variable {T : Tb} (hT : T ∈ tbs)
include hT
theorem dg_le {a : ℕ} (ha : a < T.n) : |(dg T a : ℤ)| ≤ 8 := by
  have := facB_of hT
  rw [facB, Bool.and_eq_true, Bool.and_eq_true] at this
  have := Nat.le_of_ble_eq_true (range_all this.2.1 ha)
  rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast this
omit hT in
theorem ent_le {r i : ℕ} (h : entB r i = true) : |ent r i| ≤ 80000000 := by
  unfold ent
  unfold entB at h
  generalize (r >>> (32 * i)) % 2^32 = d at h ⊢
  rw [Bool.and_eq_true] at h
  have a := Nat.le_of_ble_eq_true h.1
  have b := Nat.le_of_ble_eq_true h.2
  rw [abs_le]; constructor <;> omega
theorem fac_bd {x : Fa} (hx : x ∈ T.fac) : (x.z.length ≤ 5 ∧ x.pq.length ≤ 5) ∧ (∀ r ∈ x.z, ∀ i < T.n, |ent r i| ≤ 80000000) ∧ ∀ r ∈ x.pq, ∀ i < 2 * T.n, |ent r i| ≤ 80000000 := by
  have := facB_of hT
  rw [facB, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true (l := T.fac)] at this
  have := this.2.2 x hx
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true (l := x.z), List.all_eq_true (l := x.pq)] at this
  exact ⟨⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2.1⟩, fun r hr i hi => ent_le (range_all (this.2.2.1 r hr) hi), fun r hr i hi => ent_le (range_all (this.2.2.2 r hr) hi)⟩
omit hT in
theorem sum_bd (l : List ℕ) (g : ℕ → ℤ) {n : ℕ} {K : ℤ} (hK : 0 ≤ K) (hl : l.length ≤ n) (h : ∀ r ∈ l, |g r| ≤ K) : |(l.map g).sum| ≤ n * K := by
  have : |(l.map g).sum| ≤ l.length * K := by
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast
      have := (abs_add_le (g a) (l.map g).sum)
      have := h a List.mem_cons_self
      have := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
      linarith
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hK)
omit hT in
theorem mul_bd {a b K L : ℤ} (ha : |a| ≤ K) (hb : |b| ≤ L) : |a * b| ≤ K * L := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
theorem rs_bd {x : Fa} (hx : x ∈ T.fac) {r : ℕ} (hr : r ∈ x.pq) {a : ℕ} (ha : a < T.n) : |rs T r a| ≤ 9 * 80000000 := by
  have h := (fac_bd hT hx).2.2 r hr
  have := mul_bd (dg_le hT ha) (h (T.n + a) (by omega))
  exact (abs_add_le _ _).trans (by linarith [h a (by omega)])
theorem ss_bd {x : Fa} (hx : x ∈ T.fac) {a b : ℕ} (ha : a < T.n) (hb : b < T.n) : |(x.pq.map fun r => rs T r a * rs T r b).sum| ≤ (5 : ℕ) * (9 * 80000000 * (9 * 80000000)) :=
  sum_bd _ _ (by norm_num) (fac_bd hT hx).1.2 fun r hr => mul_bd (rs_bd hT hx hr ha) (rs_bd hT hx hr hb)
theorem zz_bd {x : Fa} (hx : x ∈ T.fac) {a b : ℕ} (ha : a < T.n) (hb : b < T.n) : |(x.z.map fun r => ent r a * ent r b).sum| ≤ (5 : ℕ) * (80000000 * 80000000) :=
  sum_bd _ _ (by norm_num) (fac_bd hT hx).1.1 fun r hr => mul_bd ((fac_bd hT hx).2.1 r hr a ha) ((fac_bd hT hx).2.1 r hr b hb)
theorem Zm_bd {m : ℕ} (hm : m ≤ 3) {a b : ℕ} (ha : a < T.n) (hb : b < T.n) : ∀ x ∈ T.fac, |Zm T m a b x| ≤ 1605 * 80000000^2 := by
  intro x hx
  have h1 := zz_bd hT hx ha hb
  have h3 := ss_bd hT hx ha hb
  have h2 : |(x.pq.map fun r => ent r (T.n + a) * ent r (T.n + b)).sum| ≤ (5 : ℕ) * (80000000 * 80000000) :=
    sum_bd _ _ (by norm_num) (fac_bd hT hx).1.2 fun r hr => mul_bd ((fac_bd hT hx).2.2 r hr _ (by omega)) ((fac_bd hT hx).2.2 r hr _ (by omega))
  have hm' : |(m : ℤ)| ≤ 3 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hm
  have h4 := mul_bd hm' h2
  unfold Zm
  rw [abs_le] at *
  push_cast at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]
theorem Ze_bd {a b : ℕ} (ha : a < T.n) (hb : b < T.n) : ∀ x ∈ T.fac, |Ze T a b x| ≤ 1605 * 80000000^2 := by
  intro x hx
  have h1 := zz_bd hT hx ha hb
  have h3 := ss_bd hT hx ha hb
  have h2 : |(x.pq.map fun r => ent r a * ent r (T.n + b) + ent r (T.n + a) * ent r b + 2 * (ent r (T.n + a) * ent r (T.n + b))).sum| ≤ (5 : ℕ) * (4 * (80000000 * 80000000)) :=
    sum_bd _ _ (by norm_num) (fac_bd hT hx).1.2 fun r hr => by
      have e := (fac_bd hT hx).2.2 r hr
      have a1 := mul_bd (e a (by omega)) (e (T.n + b) (by omega))
      have a2 := mul_bd (e (T.n + a) (by omega)) (e b (by omega))
      have a3 := mul_bd (e (T.n + a) (by omega)) (e (T.n + b) (by omega))
      rw [abs_le] at *
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  unfold Ze
  rw [abs_le] at *
  push_cast at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h2.1, h2.2]
theorem Zd_bd {a : ℕ} (ha : a < T.n) : ∀ x ∈ T.fac, |Zd T a x| ≤ 1605 * 80000000^2 := by
  intro x hx
  have h1 := zz_bd hT hx ha ha
  have h3 := ss_bd hT hx ha ha
  have h2 : |(x.pq.map fun r => ent r a * ent r a + dg T a * (ent r (T.n + a) * ent r (T.n + a))).sum| ≤ (5 : ℕ) * (9 * (80000000 * 80000000)) :=
    sum_bd _ _ (by norm_num) (fac_bd hT hx).1.2 fun r hr => by
      have e := (fac_bd hT hx).2.2 r hr
      have a1 := mul_bd (e a (by omega)) (e a (by omega))
      have a3 := mul_bd (dg_le hT ha) (mul_bd (e (T.n + a) (by omega)) (e (T.n + a) (by omega)))
      rw [abs_le] at *
      constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]
  unfold Zd
  rw [abs_le] at *
  push_cast at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h2.1, h2.2]

/-- the fields of `polN` -/
theorem polN_spec {m a b : ℕ} (hm : m ≤ 3) (ha : a < T.n) (hb : b < T.n) :
    ∃ c, Cw (T24.Price.polN T m a b) c ∧ ∀ t, cpv c P24.PC.YD t = -leg T (Zm T m a b) t :=
  pol_spec hT (zn_c T m a b) (Zm_bd hT hm ha hb)
/-- the fields of `polE` -/
theorem polE_spec {a b : ℕ} (ha : a < T.n) (hb : b < T.n) :
    ∃ c, Cw (T24.Price.polE T a b) c ∧ ∀ t, cpv c P24.PC.YD t = -leg T (Ze T a b) t :=
  pol_spec hT (ze_c T a b) (Ze_bd hT ha hb)
end
end
end P24.Price
