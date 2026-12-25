import T24.Cover
import T24.Data.Classes
set_option Elab.async false
set_option maxRecDepth 100000
/-!
The tables are complete and well formed.

The programs in `Core`, `Ind` and `Dual` work on packed numbers.  They mean what their descriptions say only if every number in the
tables of graphs is an adjacency matrix, and if the data of a class give every vertex a label and stay within their fields.
The hints need no such condition, because the programs mask every field that they read from a hint.
-/
namespace T24
noncomputable section

/-- 1 if `A` is the adjacency matrix of a simple graph on the vertices `0, …, 23`: bit `32 i + j` is zero for `j ≥ 24` and for `j = i`,
and it equals bit `32 j + i`.  (Both sides of the second equation have the bits of `A` in lanes, at `768 i + 32 j`, the right-hand one transposed.) -/
def isGraph (A : Nat) : Nat :=
  Nat.mul (eqn (Nat.land A (Nat.mul L32 16777215)) A) (eqn (edg A) (Nat.land (Nat.land (Nat.mul A K767) LL) LN))

/-- `l` has exactly `m` entries, and all of them are graphs with at least one edge -/
def tab1 (l : List Nat) (m : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun m => eqn m 0) (fun a _ ih m => ifz a 0 (ifz m 0 (ifz (isGraph a) 0 (ih (Nat.pred m))))) l m
/-- the same for lists of 32 entries, only the last one may be shorter; `Nat.sub m (Nat.sub m 32)` is the minimum of `m` and `32` -/
def tab2 (l : List (List Nat)) (m : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun m => eqn m 0) (fun a _ ih m => ifz (tab1 a (Nat.sub m (Nat.sub m 32))) 0 (ih (Nat.sub m 32))) l m
/-- entry `(i, j, k)` of the table is a graph, and it is 0 exactly from number `m` on -/
def Table (l : List (List (List Nat))) (m : Nat) : Prop :=
  ∀ i j k, j < 32 → k < 32 → (at3 l i j k = 0 ↔ m ≤ 1024 * i + 32 * j + k) ∧ isGraph (at3 l i j k) ≠ 0

theorem ifz_ne {x y : Nat} (h : ifz x 0 y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by
  cases x with
  | zero => exact absurd rfl h
  | succ k => exact ⟨Nat.succ_ne_zero k, h⟩
theorem isGraph_zero : isGraph 0 ≠ 0 := by decide +kernel

theorem tab1_spec {l : List Nat} {m : Nat} (h : tab1 l m ≠ 0) (k : Nat) : (at1 l k = 0 ↔ m ≤ k) ∧ isGraph (at1 l k) ≠ 0 := by
  induction l generalizing m k with
  | nil =>
    have h0 : m = 0 := eqn_spec h
    exact ⟨⟨fun _ => by omega, fun _ => rfl⟩, isGraph_zero⟩
  | cons a l ih =>
    have h1 := ifz_ne (show ifz a 0 (ifz m 0 (ifz (isGraph a) 0 (tab1 l (Nat.pred m)))) ≠ 0 from h)
    have h2 := ifz_ne h1.2
    have h3 := ifz_ne h2.2
    have hm := h2.1
    cases k with
    | zero => exact ⟨⟨fun e => absurd e h1.1, fun e => by omega⟩, h3.1⟩
    | succ k =>
      have h4 := ih h3.2 k
      have e : Nat.pred m = m - 1 := rfl
      rw [e] at h4
      exact ⟨⟨fun e => by have := h4.1.1 e; omega, fun e => h4.1.2 (by omega)⟩, h4.2⟩
theorem tab2_spec {l : List (List Nat)} {m : Nat} (h : tab2 l m ≠ 0) (j k : Nat) (hk : k < 32) :
    (at2 l j k = 0 ↔ m ≤ 32 * j + k) ∧ isGraph (at2 l j k) ≠ 0 := by
  induction l generalizing m j with
  | nil =>
    have h0 : m = 0 := eqn_spec h
    exact ⟨⟨fun _ => by omega, fun _ => rfl⟩, isGraph_zero⟩
  | cons a l ih =>
    have h1 := ifz_ne (show ifz (tab1 a (m - (m - 32))) 0 (tab2 l (m - 32)) ≠ 0 from h)
    cases j with
    | zero =>
      have h4 := tab1_spec h1.1 k
      exact ⟨⟨fun e => by have := h4.1.1 e; omega, fun e => h4.1.2 (by omega)⟩, h4.2⟩
    | succ j =>
      have h4 := ih h1.2 j
      exact ⟨⟨fun e => by have := h4.1.1 e; omega, fun e => h4.1.2 (by omega)⟩, h4.2⟩
theorem table_nil : Table [] 0 := fun _ _ _ _ _ => ⟨⟨fun _ => by omega, fun _ => rfl⟩, isGraph_zero⟩
theorem table_cons {a : List (List Nat)} {l : List (List (List Nat))} {n m : Nat} (h : tab2 a (n - (n - 1024)) = 1) (e : n - 1024 = m)
    (t : Table l m) : Table (a :: l) n := fun i j k hj hk => by
  cases i with
  | zero =>
    have h4 := tab2_spec (by rw [h]; exact Nat.one_ne_zero) j k hk
    exact ⟨⟨fun e => by have := h4.1.1 e; omega, fun e => h4.1.2 (by omega)⟩, h4.2⟩
  | succ i =>
    have h4 := t i j k hj hk
    exact ⟨⟨fun e => by have := h4.1.1 e; omega, fun e => h4.1.2 (by omega)⟩, h4.2⟩
theorem table_at {l : List (List (List Nat))} {m : Nat} (t : Table l m) (i : Nat) : (pickAt l i = 0 ↔ m ≤ i) ∧ isGraph (pickAt l i) ≠ 0 := by
  have h1 : Nat.shiftRight i 10 = i / 1024 := by
    show i >>> 10 = _
    rw [Nat.shiftRight_eq_div_pow]
  have h2 : Nat.land (Nat.shiftRight i 5) 31 = i / 32 % 32 := by
    show (i >>> 5) &&& (2 ^ 5 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have h3 : Nat.land i 31 = i % 32 := by
    show i &&& (2 ^ 5 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have h4 := t (i / 1024) (i / 32 % 32) (i % 32) (by omega) (by omega)
  show (at3 l (Nat.shiftRight i 10) (Nat.land (Nat.shiftRight i 5) 31) (Nat.land i 31) = 0 ↔ m ≤ i) ∧ isGraph (at3 l (Nat.shiftRight i 10) (Nat.land (Nat.shiftRight i 5) 31) (Nat.land i 31)) ≠ 0
  rw [h1, h2, h3]
  have e : 1024 * (i / 1024) + 32 * (i / 32 % 32) + i % 32 = i := by omega
  rw [e] at h4; exact h4

theorem rootT0_ok : tab2 rootT0 1024 = 1 := by decide +kernel
theorem rootT1_ok : tab2 rootT1 1024 = 1 := by decide +kernel
theorem rootT2_ok : tab2 rootT2 1024 = 1 := by decide +kernel
theorem rootT3_ok : tab2 rootT3 1024 = 1 := by decide +kernel
theorem rootT4_ok : tab2 rootT4 1024 = 1 := by decide +kernel
theorem rootT5_ok : tab2 rootT5 1024 = 1 := by decide +kernel
theorem rootT6_ok : tab2 rootT6 545 = 1 := by decide +kernel
theorem roots_full : Table roots 6689 := table_cons (n := 6689) rootT0_ok rfl
  (table_cons (n := 5665) rootT1_ok rfl
  (table_cons (n := 4641) rootT2_ok rfl
  (table_cons (n := 3617) rootT3_ok rfl
  (table_cons (n := 2593) rootT4_ok rfl
  (table_cons (n := 1569) rootT5_ok rfl
  (table_cons (n := 545) rootT6_ok rfl
  (table_nil)))))))
/-- **Registered graphs.**  The table `roots` holds exactly 6689 graphs; every other index gives 0. -/
theorem roots_table (i : Nat) : (rootAt i = 0 ↔ 6689 ≤ i) ∧ isGraph (rootAt i) ≠ 0 := table_at roots_full i
theorem keyT0_ok : tab2 keyT0 1024 = 1 := by decide +kernel
theorem keyT1_ok : tab2 keyT1 1024 = 1 := by decide +kernel
theorem keyT2_ok : tab2 keyT2 1024 = 1 := by decide +kernel
theorem keyT3_ok : tab2 keyT3 1024 = 1 := by decide +kernel
theorem keyT4_ok : tab2 keyT4 1024 = 1 := by decide +kernel
theorem keyT5_ok : tab2 keyT5 1024 = 1 := by decide +kernel
theorem keyT6_ok : tab2 keyT6 1024 = 1 := by decide +kernel
theorem keyT7_ok : tab2 keyT7 1024 = 1 := by decide +kernel
theorem keyT8_ok : tab2 keyT8 1024 = 1 := by decide +kernel
theorem keyT9_ok : tab2 keyT9 1024 = 1 := by decide +kernel
theorem keyT10_ok : tab2 keyT10 1024 = 1 := by decide +kernel
theorem keyT11_ok : tab2 keyT11 1024 = 1 := by decide +kernel
theorem keyT12_ok : tab2 keyT12 1024 = 1 := by decide +kernel
theorem keyT13_ok : tab2 keyT13 1024 = 1 := by decide +kernel
theorem keyT14_ok : tab2 keyT14 1024 = 1 := by decide +kernel
theorem keyT15_ok : tab2 keyT15 1024 = 1 := by decide +kernel
theorem keyT16_ok : tab2 keyT16 1024 = 1 := by decide +kernel
theorem keyT17_ok : tab2 keyT17 1024 = 1 := by decide +kernel
theorem keyT18_ok : tab2 keyT18 1024 = 1 := by decide +kernel
theorem keyT19_ok : tab2 keyT19 1024 = 1 := by decide +kernel
theorem keyT20_ok : tab2 keyT20 1024 = 1 := by decide +kernel
theorem keyT21_ok : tab2 keyT21 1024 = 1 := by decide +kernel
theorem keyT22_ok : tab2 keyT22 1024 = 1 := by decide +kernel
theorem keyT23_ok : tab2 keyT23 1024 = 1 := by decide +kernel
theorem keyT24_ok : tab2 keyT24 1024 = 1 := by decide +kernel
theorem keyT25_ok : tab2 keyT25 1024 = 1 := by decide +kernel
theorem keyT26_ok : tab2 keyT26 1024 = 1 := by decide +kernel
theorem keyT27_ok : tab2 keyT27 1024 = 1 := by decide +kernel
theorem keyT28_ok : tab2 keyT28 1024 = 1 := by decide +kernel
theorem keyT29_ok : tab2 keyT29 1024 = 1 := by decide +kernel
theorem keyT30_ok : tab2 keyT30 1024 = 1 := by decide +kernel
theorem keyT31_ok : tab2 keyT31 1024 = 1 := by decide +kernel
theorem keyT32_ok : tab2 keyT32 762 = 1 := by decide +kernel
theorem keys_full : Table keys 33530 := table_cons (n := 33530) keyT0_ok rfl
  (table_cons (n := 32506) keyT1_ok rfl
  (table_cons (n := 31482) keyT2_ok rfl
  (table_cons (n := 30458) keyT3_ok rfl
  (table_cons (n := 29434) keyT4_ok rfl
  (table_cons (n := 28410) keyT5_ok rfl
  (table_cons (n := 27386) keyT6_ok rfl
  (table_cons (n := 26362) keyT7_ok rfl
  (table_cons (n := 25338) keyT8_ok rfl
  (table_cons (n := 24314) keyT9_ok rfl
  (table_cons (n := 23290) keyT10_ok rfl
  (table_cons (n := 22266) keyT11_ok rfl
  (table_cons (n := 21242) keyT12_ok rfl
  (table_cons (n := 20218) keyT13_ok rfl
  (table_cons (n := 19194) keyT14_ok rfl
  (table_cons (n := 18170) keyT15_ok rfl
  (table_cons (n := 17146) keyT16_ok rfl
  (table_cons (n := 16122) keyT17_ok rfl
  (table_cons (n := 15098) keyT18_ok rfl
  (table_cons (n := 14074) keyT19_ok rfl
  (table_cons (n := 13050) keyT20_ok rfl
  (table_cons (n := 12026) keyT21_ok rfl
  (table_cons (n := 11002) keyT22_ok rfl
  (table_cons (n := 9978) keyT23_ok rfl
  (table_cons (n := 8954) keyT24_ok rfl
  (table_cons (n := 7930) keyT25_ok rfl
  (table_cons (n := 6906) keyT26_ok rfl
  (table_cons (n := 5882) keyT27_ok rfl
  (table_cons (n := 4858) keyT28_ok rfl
  (table_cons (n := 3834) keyT29_ok rfl
  (table_cons (n := 2810) keyT30_ok rfl
  (table_cons (n := 1786) keyT31_ok rfl
  (table_cons (n := 762) keyT32_ok rfl
  (table_nil)))))))))))))))))))))))))))))))))
/-- **Listed graphs.**  The list `keys` holds exactly 33530 graphs; every other index gives 0. -/
theorem keys_table (i : Nat) : (keyAt i = 0 ↔ 33530 ≤ i) ∧ isGraph (keyAt i) ≠ 0 := table_at keys_full i

/-! ### Pattern sets -/

/-- number of vertices of degree 7 among the two that lose a neighbour, for the pair number `l`: (5,5),(5,6),(5,7),(6,6),(6,7),(7,7) -/
def lost7 (l : Nat) : Nat := sw l 0 0 1 0 1 2 0 0
/-- what the traversal needs to know about a pattern `q` in the set of the class `(n4, n7, e)` -/
def rule (n7 e q : Nat) : Prop := (q < 42 ∧ n7 ≤ 1 + lost7 (q % 6) ∧ (n7 = 3 ∨ e ≠ 0 ∨ q ≠ 41)) ∨ (42 ≤ q ∧ q ≤ 44 ∧ (n7 = 3 ∨ e = 0))
instance (n7 e q : Nat) : Decidable (rule n7 e q) := by unfold rule; exact inferInstance
theorem patterns_dec : ∀ n4, n4 < 16 → ∀ n7, n7 < 4 → ∀ e, e < 4 → ∀ q, q < 48 → n7 < 2 ∨ has (cls n4 n7 e) q = 0 ∨ rule n7 e q := by decide +kernel
/-- **Pattern sets.**  A deletion or contraction whose pattern belongs to the set of its class leaves at most one vertex of degree 7, so that it
leads to a graph of the traversal, and for two nonadjacent vertices of degree 7 it is not a contraction that lowers both.  The flips of a 7-7 edge
(42, 43, 44) belong only to classes with three vertices of degree 7 and, without any effect, to classes that have no such edge (`e = 0`). -/
theorem patterns_table (n4 n7 e q : Nat) (h4 : n4 < 16) (h7 : 2 ≤ n7) (h7' : n7 < 4) (he : e < 4) (hq : q < 48) (h : has (cls n4 n7 e) q ≠ 0) :
    (q < 42 ∧ n7 ≤ 1 + lost7 (q % 6) ∧ (n7 = 3 ∨ e ≠ 0 ∨ q ≠ 41)) ∨ (42 ≤ q ∧ q ≤ 44 ∧ (n7 = 3 ∨ e = 0)) := by
  rcases patterns_dec n4 h4 n7 h7' e he q hq with h1 | h1 | h1
  · omega
  · exact absurd h1 h
  · exact h1

/-! ### Class data -/

/-- number of labels of degree `d` with flag `f` -/
def lab (c : Cls) (d f : Nat) : Nat := sumN c.n (fun i => Nat.mul (eqn (nib4 c.dgs i) d) (eqn (nib4 c.fls i) f))
/-- 1 if every vertex has exactly one label: each degree has a single label with flag 0, or (degrees 5 and 6 only) one label with flag 1
and one with flag 2, and there are no labels of other degrees.  Further the multiplier of the adjacent pairs of degree 7 is below `2^40`
and the label slopes are below `2^44`, so that no subtraction in `clsOK` is cut off at 0. -/
def fits (c : Cls) : Nat :=
  Nat.mul (allN 8 4 (fun d => Nat.add (Nat.mul (eqn (lab c d 0) 1) (eqn (Nat.add (lab c d 1) (lab c d 2)) 0))
      (Nat.mul (Nat.add (eqn d 5) (eqn d 6)) (Nat.mul (eqn (lab c d 0) 0) (Nat.mul (eqn (lab c d 1) 1) (eqn (lab c d 2) 1))))))
    (Nat.mul (eqn (sumN 4 (fun d => sumN 3 (fun f => lab c (Nat.add 4 d) f))) c.n)
      (Nat.mul (eqn (Nat.shiftRight (Nat.lor c.ep c.em) 40) 0) (allN c.n 0 (fun a => eqn (Nat.shiftRight (l48 c.sl a) 44) 0))))
/-- **Class data.**  In every class certificate the labels are a partition of the vertices and the numbers stay within their fields. -/
theorem classes_table : ∀ c, c ∈ classes → fits c ≠ 0 := by decide +kernel
end
end T24
