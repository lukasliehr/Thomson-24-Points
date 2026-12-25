import P24.Lib
import T24.Sup

/-! # Polynomials as lists of coefficients: second derivatives and Bernstein bounds -/
namespace P24.Curv
open Set

def pe : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: l, t => c + t * pe l t
/-- entries times `k, k+1, …` -/
def wt : ℕ → List ℝ → List ℝ
  | _, [] => []
  | k, c :: l => (k * c) :: wt (k+1) l

theorem d_pow (l : List ℝ) (k : ℕ) (t : ℝ) : HasDerivAt (fun s => s^(k+1) * pe l s) (t^k * pe (wt (k+1) l) t) t := by
  induction l generalizing k with
  | nil => simpa [pe, wt] using hasDerivAt_const t (0:ℝ)
  | cons c l ih =>
    have h1 : HasDerivAt (fun s : ℝ => s^(k+1)) (((k+1 : ℕ) : ℝ) * t^k) t := by simpa using hasDerivAt_pow (k+1) t
    have h := (h1.mul_const c).add (ih (k+1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [pe, Pi.add_apply]; ring
    · simp only [pe, wt]; push_cast; ring
def d1 (l : List ℝ) : List ℝ := wt 1 (l.drop 1)
theorem d_pe (l : List ℝ) (t : ℝ) : HasDerivAt (pe l) (pe (d1 l) t) t := by
  cases l with
  | nil => simpa [d1, pe, wt] using hasDerivAt_const t (0:ℝ)
  | cons c l =>
    have := (d_pow l 0 t).const_add c
    simpa [d1, pe] using this
theorem wt_drop (k : ℕ) (l : List ℝ) : (wt k l).drop 1 = wt (k+1) (l.drop 1) := by cases l <;> simp [wt]
theorem d1_d1 (l : List ℝ) : d1 (d1 l) = wt 1 (wt 2 (l.drop 2)) := by
  unfold d1; rw [wt_drop, List.drop_drop]

/-- the list `d2` of the program is the second derivative -/
theorem zip_wt {α : Type} (mul : ℤ → α → α) (val : α → ℝ) (hv : ∀ k v, val (mul k v) = k * val v) (l : List α) (s m : ℕ) (h : l.length ≤ m) :
    (List.zipWith (fun (k : ℕ) v => mul (((k:ℤ)+2)*((k:ℤ)+1)) v) (List.range' s m) l).map val = wt (s+1) (wt (s+2) (l.map val)) := by
  induction l generalizing s m with
  | nil => simp [wt]
  | cons c l ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at h; omega⟩
    simp only [List.range'_succ, List.zipWith_cons_cons, List.map_cons, wt, hv]
    rw [ih (s+1) m (by simpa using h)]
    congr 1; push_cast; ring
theorem d2_wt {α : Type} (mul : ℤ → α → α) (val : α → ℝ) (hv : ∀ k v, val (mul k v) = k * val v) (l : List α) :
    (T24.Curv.Sup.d2 mul l).map val = d1 (d1 (l.map val)) := by
  rw [d1_d1, ← List.map_drop]
  unfold T24.Curv.Sup.d2
  rw [List.range_eq_range']
  exact zip_wt mul val hv _ 0 _ (by simp)

def e1 (v : List ℤ) (z : ℝ) : ℝ := pe (v.map (fun i : ℤ => (i:ℝ))) z
def e2 (r : List (List ℤ)) (y z : ℝ) : ℝ := pe (r.map (fun v => e1 v z)) y
def e3 (p : List (List (List ℤ))) (x y z : ℝ) : ℝ := pe (p.map (fun r => e2 r y z)) x

theorem pe_mul (k : ℝ) (l : List ℝ) (t : ℝ) : pe (l.map (k * ·)) t = k * pe l t := by
  induction l with
  | nil => simp [pe]
  | cons c l ih => simp only [List.map_cons, pe, ih]; ring
theorem e1_m1 (k : ℤ) (v : List ℤ) (z : ℝ) : e1 (T24.Curv.Sup.m1 k v) z = k * e1 v z := by
  unfold e1 T24.Curv.Sup.m1; rw [← pe_mul, List.map_map, List.map_map]; congr 1; apply List.map_congr_left; intro a _; simp
theorem e2_m2 (k : ℤ) (r : List (List ℤ)) (y z : ℝ) : e2 (T24.Curv.Sup.m2 k r) y z = k * e2 r y z := by
  unfold e2 T24.Curv.Sup.m2; rw [← pe_mul, List.map_map, List.map_map]; congr 1; apply List.map_congr_left; intro a _; simp [e1_m1]

/-- the three second derivatives of a polynomial -/
theorem e3_x (p : List (List (List ℤ))) (y z : ℝ) : ∃ F' : ℝ → ℝ, ∀ x, HasDerivAt (fun t => e3 p t y z) (F' x) x ∧ HasDerivAt F' (e3 (T24.Curv.Sup.dx p) x y z) x := by
  refine ⟨pe (d1 (p.map fun r => e2 r y z)), fun x => ⟨d_pe _ x, ?_⟩⟩
  have := d_pe (d1 (p.map fun r => e2 r y z)) x
  unfold e3 T24.Curv.Sup.dx
  rwa [d2_wt _ _ (fun k v => e2_m2 k v y z)]
theorem pe_sum (l : List (ℝ → ℝ)) (l' : List (ℝ → ℝ)) (x y : ℝ) (h : List.Forall₂ (fun f f' => HasDerivAt f (f' y) y) l l') :
    HasDerivAt (fun t => pe (l.map (· t)) x) (pe (l'.map (· y)) x) y := by
  induction h with
  | nil => simpa [pe] using hasDerivAt_const y (0:ℝ)
  | cons h1 _ ih => simpa only [List.map_cons, pe] using HasDerivAt.fun_add h1 (ih.const_mul x)
theorem e2_y (r : List (List ℤ)) (z : ℝ) (y : ℝ) : HasDerivAt (fun t => e2 r t z) (pe (d1 (r.map fun v => e1 v z)) y) y ∧
    HasDerivAt (fun t => pe (d1 (r.map fun v => e1 v z)) t) (e2 (T24.Curv.Sup.d2 T24.Curv.Sup.m1 r) y z) y := by
  refine ⟨d_pe _ y, ?_⟩
  have := d_pe (d1 (r.map fun v => e1 v z)) y
  unfold e2; rwa [d2_wt _ _ (fun k v => e1_m1 k v z)]
theorem e1_z (v : List ℤ) (z : ℝ) : HasDerivAt (e1 v) (pe (d1 (v.map fun i : ℤ => (i:ℝ))) z) z ∧
    HasDerivAt (fun t => pe (d1 (v.map fun i : ℤ => (i:ℝ))) t) (e1 (T24.Curv.Sup.d2 (· * ·) v) z) z := by
  refine ⟨d_pe _ z, ?_⟩
  have := d_pe (d1 (v.map fun i : ℤ => (i:ℝ))) z
  unfold e1; rwa [d2_wt _ _ (fun k v => by push_cast; rfl)]
theorem lift {α : Type} (l : List α) (f f' : α → ℝ → ℝ) (x y : ℝ) (h : ∀ a, HasDerivAt (f a) (f' a y) y) :
    HasDerivAt (fun t => pe (l.map (fun a => f a t)) x) (pe (l.map (fun a => f' a y)) x) y := by
  have := pe_sum (l.map f) (l.map f') x y (by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact List.forall₂_same.mpr fun a _ => h a)
  simpa [List.map_map, Function.comp_def] using this
theorem e3_y (p : List (List (List ℤ))) (x z : ℝ) : ∃ F' : ℝ → ℝ, ∀ y, HasDerivAt (fun t => e3 p x t z) (F' y) y ∧ HasDerivAt F' (e3 (T24.Curv.Sup.dy p) x y z) y := by
  refine ⟨fun y => pe (p.map fun r => pe (d1 (r.map fun v => e1 v z)) y) x, fun y => ⟨lift p (fun r t => e2 r t z) _ x y fun r => (e2_y r z y).1, ?_⟩⟩
  have := lift p (fun r t => pe (d1 (r.map fun v => e1 v z)) t) (fun r y => e2 (T24.Curv.Sup.d2 T24.Curv.Sup.m1 r) y z) x y fun r => (e2_y r z y).2
  unfold e3 T24.Curv.Sup.dy; simpa [List.map_map, Function.comp_def] using this
theorem e3_z (p : List (List (List ℤ))) (x y : ℝ) : ∃ F' : ℝ → ℝ, ∀ z, HasDerivAt (fun t => e3 p x y t) (F' z) z ∧ HasDerivAt F' (e3 (T24.Curv.Sup.dz p) x y z) z := by
  refine ⟨fun z => pe (p.map fun r : List (List ℤ) => pe (r.map fun v : List ℤ => pe (d1 (v.map fun i : ℤ => (i:ℝ))) z) y) x, fun z =>
    ⟨lift p (fun r t => e2 r y t) (fun r z => pe (r.map fun v : List ℤ => pe (d1 (v.map fun i : ℤ => (i:ℝ))) z) y) x z fun r => lift r (fun v t => e1 v t) (fun (v : List ℤ) z => pe (d1 (v.map fun i : ℤ => (i:ℝ))) z) y z fun v => (e1_z v z).1, ?_⟩⟩
  have := lift p (fun r t => pe (r.map fun v => pe (d1 (v.map fun i : ℤ => (i:ℝ))) t) y) (fun r z => e2 (r.map (T24.Curv.Sup.d2 (· * ·))) y z) x z fun r => by
    have := lift r (fun v t => pe (d1 (v.map fun i : ℤ => (i:ℝ))) t) (fun v z => e1 (T24.Curv.Sup.d2 (· * ·) v) z) y z fun v => (e1_z v z).2
    unfold e2; simpa [List.map_map, Function.comp_def] using this
  unfold e3 T24.Curv.Sup.dz; simpa [List.map_map, Function.comp_def] using this
end P24.Curv
