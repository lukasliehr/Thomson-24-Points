import P24.SepBern

/-!
# Reducing the bit width after exact conversion to Bernstein form

The monomial data require wider lanes than the subsequent subdivision.
The proposed lower enclosures use narrower lanes. Check them at full
precision once, then carry only the smaller packed numbers through the
tree. Neither conversion by Python nor coefficient rounding is trusted.
-/
namespace P24.Sep
open CAP CAP.Bernstein Finset

/-- Copy m lanes of width v to lanes of width w. Cut the number in half
at each level, so each level only moves a linear amount of data. -/
noncomputable def repack (v w : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ x => x)
    (fun k ih m x =>
      let b := min m (Nat.shiftLeft 1 k)
      let offset := Nat.mul v b
      Nat.add (ih b (Nat.land x (mask offset)))
        (Nat.shiftLeft (ih (Nat.sub m b) (Nat.shiftRight x offset)) (Nat.mul w b)))

theorem repack_spec (v w : ℕ) : ∀ k m (f : ℕ → ℕ), m ≤ 2^k →
    (∀ i < m, f i < 2^v) → repack v w k m (packSum v m f) = packSum w m f := by
  intro k
  induction k with
  | zero =>
    exact fun m f hm _ =>
      (show m = 0 ∨ m = 1 from by simp only [pow_zero] at hm; omega).elim
        (fun e => by simp [e, repack, packSum])
        (fun e => by simp [e, repack, packSum])
  | succ k ih =>
    exact fun m f hm hf =>
      let b := min m (1 <<< k)
      have hb : b ≤ m := min_le_left _ _
      have hl : b ≤ 2 ^ k := (min_le_right m (1 <<< k)).trans_eq (Nat.one_shiftLeft _)
      have hr : m - b ≤ 2 ^ k := by
        simp only [b, Nat.one_shiftLeft, pow_succ] at *
        omega
      have hlow : ∀ i < b, f i < 2 ^ v := fun i hi => hf _ (hi.trans_le hb)
      have hhigh : ∀ i < m-b, f (i+b) < 2 ^ v := fun i hi => hf _ (by omega)
      have hleft : repack v w k b ((packSum v m f) &&& mask (v*b)) = packSum w b f := by
        rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, packSum_mod _ _ _ _ hb hlow, ih _ _ hl hlow]
      have hright : repack v w k (m-b) (packSum v m f >>> (v*b)) =
          packSum w (m-b) (fun j => f (j+b)) := by
        rw [Nat.shiftRight_eq_div_pow, packSum_div _ _ _ _ hb hlow, ih _ _ hr hhigh]
      calc
        _ = repack v w k b ((packSum v m f) &&& mask (v*b)) +
              (repack v w k (m-b) (packSum v m f >>> (v*b)) <<< (w*b)) := rfl
        _ = _ := by rw [hleft, hright, Nat.shiftLeft_eq, Nat.mul_comm _ (2^_), ← packSum_split w b m f hb]

/-- Width, offset, denominator of the lane reduction, and log of the padded slot count. -/
structure Compression where
  width : ℕ
  bias : ℕ
  scale : ℕ
  levels : ℕ

def slim (P : Params) (r : Compression) : Params :=
  {P with V := r.width, aH := r.width-2, A := r.bias, th := 0}

/-- The comparisons with the original array are in P.V-bit lanes.
Each side is bounded by twice the sum of the biases times the binomial mask. -/
def budget (P : Params) (r : Compression) : Bool :=
  Nat.ble 2 r.width && Nat.ble P.n r.width && fits (slim P r) &&
  Nat.ble 1 r.scale && Nat.ble (cube P.n) (Nat.shiftLeft 1 r.levels) &&
  Nat.blt (Nat.shiftLeft (Nat.mul 2 (Nat.add P.A (Nat.mul r.scale r.bias))) (Nat.mul 3 P.n))
    (Nat.shiftLeft 1 (Nat.sub P.V 1))

structure Capacity (P : Params) (r : Compression) : Prop where
  enough : 2 ≤ r.width
  pre : Pre (slim P r)
  pos : 1 ≤ r.scale
  span : (P.n+1)*(P.n+1)*(P.n+1) ≤ 2^r.levels
  limit : 2*(P.A + r.scale*r.bias)*2^(3*P.n) < 2^(P.V-1)
theorem capacity {P : Params} {r : Compression} (h : budget P r = true) :
    Capacity P r :=
  have h' : (((((Nat.ble 2 r.width && Nat.ble P.n r.width) && fits (slim P r)) &&
    Nat.ble 1 r.scale) && Nat.ble ((P.n+1)*(P.n+1)*(P.n+1)) (1 <<< r.levels)) &&
    Nat.blt ((2*(P.A + r.scale*r.bias)) <<< (3*P.n)) (1 <<< (P.V-1))) = true := h
  by
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.shiftLeft_eq, one_mul] at h'
    exact ⟨h'.1.1.1.1.1, ⟨Nat.le_trans (by decide : 1 ≤ 2) h'.1.1.1.1.1, h'.1.1.1.1.2, h'.1.1.1.2⟩,
      h'.1.1.2, h'.1.2, h'.2⟩

end P24.Sep

namespace P24.Sep
open CAP CAP.Bernstein Finset

def smallOk (P : Params) (r : Compression) (x : ℕ) : Bool :=
  dataOk (slim P r) x &&
    UniPos.geTest r.width (cube P.n) (Nat.mul (Nat.mul 2 r.bias) (binomJ (slim P r))) x

noncomputable def dominates (P : Params) (r : Compression) (X x : ℕ) : Bool :=
  smallOk P r x &&
    UniPos.geTest P.V (cube P.n)
      (Nat.add X (Nat.mul (Nat.mul r.scale r.bias) (binomJ P)))
      (Nat.add (Nat.mul r.scale (repack r.width P.V r.levels (cube P.n) x))
        (Nat.mul P.A (binomJ P)))

theorem small_rep {P : Params} {r : Compression} (hr : Capacity P r)
    {x : ℕ} (hx : smallOk P r x = true) :
    x = packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x) ∧
    ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → slot r.width x e ≤ 2*r.bias*cJ P.n e :=
  let ⟨ho, hm⟩ := Bool.and_eq_true_iff.mp hx
  let ⟨he, hb⟩ := (data_rep (slim P r) x hr.pre.1 ho).1
  have left := entries_lt (slim P r) hr.pre
    (fun e => 2*r.bias*cJ P.n e) (fun _ _ => le_rfl)
  have right : ∀ i, i < (P.n+1)*(P.n+1)*(P.n+1) →
      slot r.width x i < 2^(r.width-1) :=
    fun i hi => lt_of_le_of_lt (hb i hi)
      (show 2^(r.width-2) < 2^(r.width-1) from
        Nat.pow_lt_pow_right (by norm_num) (by have := hr.enough; omega))
  have test :
      UniPos.geTest r.width ((P.n+1)*(P.n+1)*(P.n+1))
        (packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (fun e => 2*r.bias*cJ P.n e))
        (packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x)) = true :=
    have he' : packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x) = x := he.symm
    have hj : packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (cJ P.n) = binomJ (slim P r) :=
      (binomJ_eq (slim P r)).symm
    by rw [packSum_mul, he', hj]; exact hm
  ⟨he, UniPos.geTest_sound r.width _ _ _ hr.pre.1 left right test⟩

theorem capacity_compare {P : Params} {r : Compression} (hr : Capacity P r)
    {a b e : ℕ} (ha : a ≤ 2*P.A*cJ P.n e) (hb : b ≤ 2*r.bias*cJ P.n e) :
    a + r.scale*r.bias*cJ P.n e < 2^(P.V-1) ∧
    r.scale*b + P.A*cJ P.n e < 2^(P.V-1) :=
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left _ (cJ_le P.n e)) hr.limit
  have hl : a + r.scale*r.bias*cJ P.n e ≤ 2*(P.A+r.scale*r.bias)*cJ P.n e := by
    nlinarith only [ha, Nat.zero_le (r.scale*r.bias*cJ P.n e)]
  have hh : r.scale*b + P.A*cJ P.n e ≤ 2*(P.A+r.scale*r.bias)*cJ P.n e := by
    nlinarith only [Nat.mul_le_mul_left r.scale hb, Nat.zero_le (P.A*cJ P.n e)]
  ⟨hl.trans_lt h, hh.trans_lt h⟩

theorem coordinate_le {P : Params} {r : Compression} (hp : Pre P) (hr : Capacity P r)
    {X x : ℕ} (h : dominates P r X x = true) (f : ℕ → ℕ)
    (he : X = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) f)
    (hf : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → f e ≤ 2*P.A*cJ P.n e) :
    ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) →
      r.scale * slot r.width x e + P.A*cJ P.n e ≤ f e + r.scale*r.bias*cJ P.n e :=
  let ⟨hs, htest⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hx, hb⟩ := small_rep hr hs
  have eq : repack r.width P.V r.levels ((P.n+1)*(P.n+1)*(P.n+1)) x =
      packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x) :=
    (congrArg (repack r.width P.V r.levels _) hx).trans
      (repack_spec _ _ _ _ _ hr.span (fun i _ => slot_lt _ _ i))
  have hc := fun e he' => capacity_compare hr (hf e he') (hb e he')
  UniPos.geTest_sound P.V _ (fun e => f e + r.scale*r.bias*cJ P.n e)
    (fun e => r.scale * slot r.width x e + P.A*cJ P.n e) hp.1
    (fun e he' => (hc e he').1) (fun e he' => (hc e he').2)
    (by rw [packSum_add, packSum_add, packSum_mul, packSum_mul, packSum_mul,
            ← binomJ_eq, ← he, ← eq]
        exact htest)

end P24.Sep


namespace P24.Sep
open CAP CAP.Bernstein Finset

theorem bad_slim {P : Params} {r : Compression} (hp : Pre P) (hr : Capacity P r)
    {X x : ℕ} (hc : dominates P r X x = true)
    {u v : ℕ → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) {s : Bool}
    (h : Bad P X u v s) : Bad (slim P r) x u v s :=
  let ⟨f, he, hf, h₁, h₂⟩ := h
  let ⟨hx, hb⟩ := small_rep hr (Bool.and_eq_true_iff.mp hc).1
  have hcoords := coordinate_le hp hr hc f he hf
  have hphi := Phi_mono (P.n+1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv)
    (f := fun e => r.scale * slot r.width x e + P.A * cJ P.n e)
    (g := fun e => f e + r.scale*r.bias*cJ P.n e) hcoords
  have hp' : (0:ℝ) < r.scale := by exact_mod_cast hr.pos
  have hsize : (r.scale : ℝ) * Phi (P.n+1) (hwω P.n u v) (slot r.width x)
      + (P.A : ℝ)*Jv P.n u v ≤
      Phi (P.n+1) (hwω P.n u v) f + (r.scale : ℝ)*r.bias*Jv P.n u v := by
    simpa only [Phi_add, Phi_smul, Phi_cJ, Nat.cast_mul, Jv] using hphi
  have hw : Phi (P.n+1) (hwω P.n u v) (slot r.width x) ≤ (r.bias:ℝ) * Jv P.n u v :=
    le_of_mul_le_mul_left (by linarith only [hsize,h₁]) hp'
  have hs : s = true → Phi (P.n+1) (hwω P.n u v) (slot r.width x) < (r.bias:ℝ) * Jv P.n u v :=
    fun ht => lt_of_mul_lt_mul_left (by linarith only [hsize,h₂ ht]) hp'.le
  ⟨_, hx, hb, hw, hs⟩

theorem expand_safe {P : Params} {r : Compression} (hp : Pre P) (hr : Capacity P r)
    {X Y x y : ℕ} (hx : dominates P r X x = true) (hy : dominates P r Y y = true)
    (h : Safe (slim P r) x y) : Safe P X Y :=
  fun _ _ hu hv hX hY =>
    h _ _ hu hv (bad_slim hp hr hx hu hv hX) (bad_slim hp hr hy hu hv hY)

end P24.Sep


/-! Reuse one Bernstein comparison under permutations of coordinates.
A discarded cell must be disjoint from the closed ordered chamber. -/
namespace P24.Sep
open CAP CAP.Bernstein

structure Sides where
  a : ℕ
  b : ℕ
  d : ℕ

def Sides.up (s : Sides) : Sides := ⟨s.a+s.b, 2*s.b, 2*s.d⟩
def Sides.down (s : Sides) : Sides := ⟨s.a+s.b, 2*s.a, 2*s.d⟩

def Sides.contains (s : Sides) (x u v : ℝ) : Prop :=
  0 < s.d ∧ 0 < u+v ∧ (u+v)*s.d*x = u*s.a + v*s.b

theorem Sides.up_mem {s : Sides} {x u v : ℝ} (h : s.contains x u v) :
    s.up.contains x u ((v-u)/2) :=
  ⟨Nat.mul_pos (by decide) h.1, by linarith [h.2.1],
   by simp only [up,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h.2.2]⟩

theorem Sides.down_mem {s : Sides} {x u v : ℝ} (h : s.contains x u v) :
    s.down.contains x v ((u-v)/2) :=
  ⟨Nat.mul_pos (by decide) h.1, by linarith [h.2.1],
   by simp only [down,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h.2.2]⟩

theorem Sides.bounds {s : Sides} {x u v : ℝ} (h : s.contains x u v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (min s.a s.b : ℕ) ≤ (s.d:ℝ)*x ∧ (s.d:ℝ)*x ≤ (max s.a s.b : ℕ) :=
  have la : ((min s.a s.b : ℕ) : ℝ) ≤ s.a := Nat.cast_le.mpr (min_le_left _ _)
  have lb : ((min s.a s.b : ℕ) : ℝ) ≤ s.b := Nat.cast_le.mpr (min_le_right _ _)
  have ua : (s.a : ℝ) ≤ (max s.a s.b : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
  have ub : (s.b : ℝ) ≤ (max s.a s.b : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  ⟨le_of_mul_le_mul_left (by linarith only [h.2.2, mul_le_mul_of_nonneg_left la hu,
       mul_le_mul_of_nonneg_left lb hv]) h.2.1,
   le_of_mul_le_mul_left (by linarith only [h.2.2, mul_le_mul_of_nonneg_left ua hu,
       mul_le_mul_of_nonneg_left ub hv]) h.2.1⟩

abbrev Cell := ℕ → Sides
def whole : Cell := fun _ => ⟨0,1,1⟩
def next (f : Cell) (a side : ℕ) : Cell :=
  fun i => if i = min a 2 then if side = 0 then (f i).up else (f i).down else f i

def Inside (f : Cell) (x u v : ℕ → ℝ) := ∀ i, (f i).contains (x i) (u i) (v i)
theorem Inside.up {f : Cell} {x u v : ℕ → ℝ} (h : Inside f x u v) (a : ℕ) :
    Inside (next f a 0) x u (updR v (min a 2) ((v (min a 2)-u (min a 2))/2)) :=
  fun i => if e : i = min a 2 then
    by subst i; simp only [next,updR_self]; exact Sides.up_mem (h (min a 2))
    else by simp only [next,if_neg e,updR_ne _ _ _ _ e]; exact h _

theorem Inside.down {f : Cell} {x u v : ℕ → ℝ} (h : Inside f x u v) (a : ℕ) :
    Inside (next f a 1) x (updR u (min a 2) (v (min a 2)))
      (updR v (min a 2) ((u (min a 2)-v (min a 2))/2)) :=
  fun i => if e : i = min a 2 then
    by subst i; simp only [next,updR_self,if_neg one_ne_zero]; exact Sides.down_mem (h (min a 2))
    else by simp only [next,if_neg e,updR_ne _ _ _ _ e]; exact h _

def Separated (s t : Sides) : Prop := max t.a t.b * s.d < min s.a s.b * t.d

instance (s t : Sides) : Decidable (Separated s t) := by unfold Separated; infer_instance

theorem separated {f : Cell} {x u v : ℕ → ℝ} {i j : ℕ} (h : Inside f x u v)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (hsep : Separated (f i) (f j)) :
    x j < x i :=
  have hz : ((max (f j).a (f j).b : ℕ):ℝ) * (f i).d <
      ((min (f i).a (f i).b : ℕ):ℝ) * (f j).d := by exact_mod_cast hsep
  have hi : (0:ℝ) < (f i).d := Nat.cast_pos.mpr (h i).1
  have hj : (0:ℝ) < (f j).d := Nat.cast_pos.mpr (h j).1
  lt_of_mul_lt_mul_left
    (show (f i).d * ((f j).d:ℝ) * x j < (f i).d * ((f j).d:ℝ) * x i by
      linarith only [hz, mul_le_mul_of_nonneg_right (Sides.bounds (h j) (hu j) (hv j)).2 hi.le,
        mul_le_mul_of_nonneg_right (Sides.bounds (h i) (hu i) (hv i)).1 hj.le]) (mul_pos hi hj).le

def Sorted (s : Bool) (x : ℕ → ℝ) := x 0 ≤ x 1 ∧ (s = true → x 1 ≤ x 2)
def OrderedSafe (s : Bool) (f : Cell) (P : Params) (X Y : ℕ) : Prop :=
  ∀ x u v, Sorted s x → Inside f x u v → (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
    Bad P X u v true → Bad P Y u v false → False

theorem full {s f P X Y} (h : Safe P X Y) : OrderedSafe s f P X Y :=
  fun _ _ _ _ _ hu hv hX hY => h _ _ hu hv hX hY

theorem skip01 {s} {f : Cell} {P X Y} (h : Separated (f 0) (f 1)) : OrderedSafe s f P X Y :=
  fun _ _ _ ho hi hu hv _ _ => ho.1.not_gt (separated hi hu hv h)

theorem skip12 {f : Cell} {P X Y} (h : Separated (f 1) (f 2)) : OrderedSafe true f P X Y :=
  fun _ _ _ ho hi hu hv _ _ => (ho.2 rfl).not_gt (separated hi hu hv h)

theorem ordered_split (P : Params) (hp : Pre P) (a : ℕ) {s f X Y}
    (hl : OrderedSafe s (next f a 0) P (child P a 0 X) (child P a 0 Y))
    (hr : OrderedSafe s (next f a 1) P (child P a 1 X) (child P a 1 Y)) :
    OrderedSafe s f P X Y :=
  fun _ u v ho hi hu hv hx hy =>
    have hx' := descend P hp a _ hu hv hx
    have hy' := descend P hp a _ hu hv hy
    if he : u (min a 2) ≤ v (min a 2) then
      have l := (if_pos he).mp hx'
      hl _ _ _ ho (hi.up a) hu l.1 l.2 ((if_pos he).mp hy').2
    else
      have r := (if_neg he).mp hx'
      hr _ _ _ ho (hi.down a) r.1 r.2.1 r.2.2 ((if_neg he).mp hy').2.2

end P24.Sep
