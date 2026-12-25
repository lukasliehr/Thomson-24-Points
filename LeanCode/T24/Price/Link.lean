import T24.Core
import T24.Data.Classes
import T24.Price.Tabs
set_option Elab.async false
/-!
# The integers of the traversal and of the class bounds follow from the price tables

Write `P_m(a,b)`, `W(a,b,c)`, `V_a` for the prices of a table (nonadjacent pairs with `m` common neighbours, faces, vertices), and
`F(a,b,c) = W(a,b,c) + V_a/d_a + V_b/d_b + V_c/d_c`.  `T24.Core` and `T24.Data.Classes` contain integers `p_m(a,b)`, `f(a,b,c)` and a threshold `th`.
For numbers `p0` and `f0`, stored as `p0 + 2^36` and `420 (f0 + 16 * 10^9)`, the function `lk` checks

* `p_m(a,b) ≤ 3 (P_m(a,b) - p0)` and `p_m(b,a) ≤ 3 (P_m(a,b) - p0)`,
* `f ≤ F(a,b,c) - f0` for all six orders of the labels `a, b, c`,
* `6 U < th + 1260 p0 + 264 f0`, where `U = 223347074052` is the upper bound of the energy in units of `10^-9`.

A triangulation with 24 vertices has 210 nonadjacent pairs and 44 faces, so a score of at least `th` gives an energy above `U`.
Faces with two labels of degree 4 are left out: two vertices of degree 4 are not adjacent in an admissible graph.
-/
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace T24.Price
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:68 " &' " => Nat.land
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
/-- `420 v_a / d_a` for the negated vertex price `v_a` -/
def vd (T : Tb) (a : Nat) : Nat := nth T.v a *' (Nat.div 420 (dg T a))
/-- 1 if label 0 is skipped and occurs -/
def skp (sk a b c : Nat) : Nat := ifz sk 0 (ifz a 1 (ifz b 1 (ifz c 1 0)))
def lkN (sk : Nat) (ln : Nat → Nat → Nat → Nat) (ps : List Nat) (p0 : Nat) (e : Ne) : Nat :=
  Ne.rec (motive := fun _ => Nat) (fun a b q0 q1 q2 q3 _ _ _ _ => ifz (skp sk a b 1)
   ((fun x y => (fun f => an (an (f 0 x y q0) (an (f 1 x y q1) (an (f 2 x y q2) (f 3 x y q3))))
      (an (f 0 y x q0) (an (f 1 y x q1) (an (f 2 y x q2) (f 3 y x q3)))))
     (fun m x y q => le (ln m x y +' (3 *' p0)) (3 *' (q +' 68719476736)))) (nth ps a) (nth ps b)) 1) e
def lkF (T : Tb) (sk : Nat) (ln : Nat → Nat → Nat → Nat) (ps : List Nat) (f0 : Nat) (e : Fc) : Nat :=
  Fc.rec (motive := fun _ => Nat) (fun a b c w _ _ _ _ => ifz (skp sk a b c)
   ((fun x y z s => (fun f => an (an (f x y z) (an (f x z y) (f y x z))) (an (f y z x) (an (f z x y) (f z y x))))
     (fun g x y => le ((420 *' ln (4 +' g) x y) +' s) (420 *' w))) (nth ps a) (nth ps b) (nth ps c) (f0 +' (vd T a +' (vd T b +' vd T c)))) 1) e
/-- The integers `ln` with threshold `th` follow from the prices of `T`.  `ln m x y` is `p_m(x,y)` for `m < 4` and `ln (4+g) x y` is `f(g,x,y)`; the label
`a` of `T` has the number `ps_a` there.  If `sk = 1`, the entries with label 0 of `T` are left out. -/
def lk (T : Tb) (sk : Nat) (ln : Nat → Nat → Nat → Nat) (ps : List Nat) (th p0 f0 : Nat) : Nat :=
  an (all T.non (lkN sk ln ps p0)) (an (all T.fcs (lkF T sk ln ps f0))
   (le (Nat.succ (((2520 *' 223347074052) +' (264 *' 6720000000000)) +' (529200 *' 68719476736))) ((420 *' th) +' ((529200 *' p0) +' (264 *' f0)))))
/-- entry of the packed tables of `T24.Core` with `n` labels -/
def lnG (tabs : List Nat) (n t l l2 : Nat) : Nat := (nth tabs l2 >>' (768 *' ((t *' n) +' l))) &' (Nat.sub (Nat.pow 2 768) 1)
/-- entry of a class certificate -/
def lnC (c : Cls) (t x y : Nat) : Nat := (nth c.B t >>' (40 *' ((x *' c.n) +' y))) &' 1099511627775
def mem (x : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => ifz (Nat.xor a x) 1 ih) l
def dgc (c : Cls) (x : Nat) : Nat := (c.dgs >>' (x <<' 2)) &' 15
/-- The labels of the class `c` are labels of `T` with the same degrees.  A label of degree 4 may be missing or left out if the class has no vertex of degree 4. -/
def lbOK (c : Cls) (T : Tb) (sk : Nat) (ps : List Nat) : Nat :=
  an (ifz sk 1 (an (eq c.n4 0) (eq (dg T 0) 4)))
   (an (eq (len ps) T.n) (an (alli ps (fun a x => eq (dgc c x) (dg T a)) 0)
     (Nat.rec (motive := fun _ => Nat) 1 (fun x ih => an ih (ifz (mem x ps) (an (eq c.n4 0) (eq (dgc c x) 4)) 1)) c.n)))

/-! ### The tables used for the classes -/
/-- the 33 price tables -/
def tbs : List Tb := [tb0, tb1, tb2, tb3, tb4, tb5, tb6, tb7, tb8, tb9, tb10, tb11, tb12, tb13, tb14, tb15, tb16, tb17, tb18, tb19, tb20, tb21, tb22, tb23, tb24, tb25, tb26, tb27, tb28, tb29, tb30, tb31, tb32]
def tbAt (i : Nat) : Tb :=
  List.rec (motive := fun _ => Nat → Tb) (fun _ => tb0) (fun a _ ih i => Nat.rec (motive := fun _ => Tb) a (fun j _ => ih j) i) tbs i
/-- number of the table, skip flag, numbers of the labels, shifts -/
structure Lk where
  i : Nat
  sk : Nat
  ps : List Nat
  p0 : Nat
  f0 : Nat
def lkC (c : Cls) (k : Lk) : Nat := an (lbOK c (tbAt k.i) k.sk k.ps) (lk (tbAt k.i) k.sk (lnC c) k.ps c.th k.p0 k.f0)
def lks (l : List Cls) (m : List Lk) : Nat :=
  List.rec (motive := fun _ => List Lk → Nat) (fun m => List.rec (motive := fun _ => Nat) 1 (fun _ _ _ => 0) m)
   (fun c _ ih m => List.rec (motive := fun _ => Nat) 0 (fun k m' _ => an (lkC c k) (ih m')) m) l m
/-- the price table of every class, in the order of `classes` -/
def links : List Lk := [⟨3, 0, [1, 2, 3, 4], 69571990816, 7030632405048⟩,
 ⟨4, 0, [1, 2, 3], 8719481767, 7021497312396⟩,
 ⟨5, 0, [1, 2, 3, 4, 5], 69584882352, 7036635799200⟩,
 ⟨6, 0, [1, 2, 3, 4], 69581341492, 7035886918704⟩,
 ⟨7, 0, [1, 2, 3], 69565873313, 7029987850872⟩,
 ⟨8, 0, [1, 2, 3], 8719486774, 7022116549308⟩,
 ⟨9, 0, [0, 1, 2, 3, 4], 69579301479, 5650558071795⟩,
 ⟨10, 0, [0, 1, 2, 3, 4], 69560723600, 5565410464320⟩,
 ⟨11, 0, [0, 1, 2, 3], 69582628057, 5713238162520⟩,
 ⟨12, 0, [0, 1, 2, 3, 4], 69577190188, 5672124379635⟩,
 ⟨13, 0, [0, 1, 2, 3], 69565746205, 5615184852375⟩,
 ⟨14, 0, [0, 1, 2, 3], 8719485686, 5607484893675⟩,
 ⟨15, 0, [0, 1, 2, 3, 4], 69582794500, 5641629827295⟩,
 ⟨16, 0, [0, 1, 2, 3], 8719509506, 5663229486810⟩,
 ⟨17, 0, [0, 1, 2, 3, 4], 69581802879, 5641887345360⟩,
 ⟨18, 0, [0, 1, 2, 3, 4], 69581964920, 5588924157495⟩,
 ⟨19, 0, [0, 1, 2, 3], 69564735725, 5418851090625⟩,
 ⟨20, 0, [0, 1, 2, 3], 8719508052, 5615038803675⟩,
 ⟨21, 0, [0, 1, 2, 3, 4], 69581201069, 5629349419680⟩,
 ⟨22, 0, [0, 1, 2, 3, 4], 69578067603, 5612555039805⟩,
 ⟨23, 0, [0, 1, 2, 3], 69582687548, 5681347460985⟩,
 ⟨24, 0, [0, 1, 2, 3, 4], 69581148824, 5537315676480⟩,
 ⟨25, 0, [0, 1, 2, 3], 69578728657, 5758319612430⟩,
 ⟨26, 0, [0, 1, 2, 3], 8719928325, 5577163183830⟩,
 ⟨27, 0, [0, 1, 2, 3, 4], 69580569782, 5658578189355⟩,
 ⟨28, 0, [0, 1, 2, 3, 4], 69575765545, 5632647089790⟩,
 ⟨30, 1, [0, 1, 2, 3], 69574783257, 7031478296892⟩,
 ⟨30, 1, [0, 1, 2, 3], 69574783257, 7031478296892⟩,
 ⟨30, 1, [0, 1, 2, 3], 69574783257, 7031478296892⟩,
 ⟨30, 0, [0, 1, 2, 3], 69521016287, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69520760451, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69433706530, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨31, 0, [0, 1, 2, 3], 69576860390, 6786182430825⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69343561888, 6782260318365⟩,
 ⟨32, 0, [0, 1, 2, 3], 69577550935, 6758666125890⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨31, 0, [0, 1, 2, 3], 69577667892, 6786182430825⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨32, 0, [0, 1, 2, 3], 69577550935, 6758666125890⟩,
 ⟨32, 0, [0, 1, 2, 3], 69577550935, 6758666125890⟩,
 ⟨32, 0, [0, 1, 2, 3], 69577550935, 6758666125890⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨31, 0, [0, 1, 2, 3], 69577850714, 6786182430825⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69338016569, 6782260318365⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨32, 0, [0, 1, 2, 3], 69577550935, 6758666125890⟩,
 ⟨32, 0, [0, 1, 2, 3], 69577550935, 6758666125890⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨31, 0, [0, 1, 2, 3], 69579098129, 6786182430825⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69515300935, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨31, 0, [0, 1, 2, 3], 69579098129, 6786182430825⟩,
 ⟨31, 0, [0, 1, 2, 3], 69397409518, 6786182430825⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69514866377, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨31, 0, [0, 1, 2, 3], 69579098129, 6786182430825⟩,
 ⟨31, 0, [0, 1, 2, 3], 69579098129, 6786182430825⟩,
 ⟨31, 0, [0, 1, 2, 3], 69579098129, 6786182430825⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578938853, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69508041126, 6775599624570⟩,
 ⟨29, 0, [0, 1, 2, 3], 69578683044, 6775599624570⟩,
 ⟨31, 0, [0, 1, 2, 3], 69579098129, 6786182430825⟩,
 ⟨31, 0, [0, 1, 2, 3], 69388589161, 6786182430825⟩,
 ⟨31, 0, [0, 1, 2, 3], 69578069805, 6786182430825⟩,
 ⟨31, 0, [0, 1, 2, 3], 69470500952, 6786182430825⟩,
 ⟨30, 0, [0, 1, 2, 3], 69547031778, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩,
 ⟨30, 0, [0, 1, 2, 3], 69574783257, 6782260318365⟩]

/-- table A of the traversal: `walk_5_4` -/
theorem linkA : lk tb0 0 (lnG [tabA0, tabA1, tabA2, tabA3] 4) [0, 1, 2, 3] thA 69571126465 6756038171925 = 1 := by decide +kernel
/-- table B of the traversal: `walk_4_4` -/
theorem linkB : lk tb1 0 (lnG [tabB0, tabB1, tabB2, tabB3] 4) [0, 1, 2, 3] thB 69579437835 6793990797720 = 1 := by decide +kernel
/-- table C of the traversal: `shared7` -/
theorem linkC : lk tb2 0 (lnG [tabC0, tabC1, tabC2, tabC3, tabC4, tabC5, tabC6] 7) [0, 1, 2, 3, 4, 5, 6] thC 69578186869 6789894837915 = 1 := by decide +kernel
theorem linkClasses : lks classes links = 1 := by decide +kernel
theorem links_lt : ∀ k ∈ links, k.i < 33 := by decide +kernel
theorem an_one {a b : Nat} (h : an a b = 1) : a ≠ 0 ∧ b = 1 := by
  cases a with
  | zero => exact absurd (show 0 = 1 from h) (by decide)
  | succ n => exact ⟨Nat.succ_ne_zero n, h⟩
theorem an_ne {a b : Nat} (h : an a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  cases a with
  | zero => exact absurd (show an 0 b = 0 from rfl) h
  | succ n => exact ⟨Nat.succ_ne_zero n, h⟩
theorem lks_spec : ∀ (l : List Cls) (m : List Lk), lks l m = 1 → ∀ c ∈ l, ∃ k, k ∈ m ∧ lkC c k ≠ 0
  | [], _, _, c, hc => absurd hc List.not_mem_nil
  | _ :: _, [], h, _, _ => absurd (show 0 = 1 from h) (by decide)
  | c :: l, k :: m, h, d, hd => by
    have h' := an_one (show an (lkC c k) (lks l m) = 1 from h)
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨k, List.mem_cons_self, h'.1⟩
    · obtain ⟨j, hj, e⟩ := lks_spec l m h'.2 d hd
      exact ⟨j, List.mem_cons_of_mem _ hj, e⟩
end
end T24.Price
