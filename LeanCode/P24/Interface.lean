import P24.Model
import P24.Minimizer
import P24.Stationary
import P24.Harmonic
import P24.HullEulerPhysical
import P24.HullPhysicalAngles
import P24.HullLowerDegree
import P24.GlobalContract
import T24.Walk
import T24.Dual
import T24.Data.Classes
import T24.Data.Lists
import T24.Price.Link

/-! # Statements that connect the parts of the proof

`Sxx` is the Lean form of lemma `Axx` of the blueprint. A part may take earlier `Sxx` as hypotheses and proves its own;
`P24/Main.lean` combines them. Certificate lemmas do not appear here.  `Low` is used for "stationary with `E < U`"; the
paper has `E ≤ U`, and a minimizer satisfies the strict inequality. -/

namespace P24
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace
noncomputable section

/-- The energy threshold `U`. -/
def U : ℝ := 223.347074052
def prod (Y : Config) (i j : Label) : ℝ := ⟪Y i, Y j⟫
def Low (Y : Config) : Prop := admissible Y ∧ stationary Y ∧ energy Y < U
/-- Every closed cap of height `h` contains a point. -/
def Cap (Y : Config) (h : ℝ) : Prop := ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫

/-! ## The hull triangulation as an adjacency table -/
/-- Adjacency table of a 32-bit row word; the same layout is used by `T24.Core` and by `Faceted.mask`. -/
def tabOf (m : ℕ) : AdjTable := fun i j => adjacent m i j
def _root_.P24.CaseGeometry.Faceted.tab {Y : Config} (A : Faceted Y) : AdjTable := tabOf A.mask
def deg (G : AdjTable) (i : Label) : ℕ := (hood G i).card
/-- the common neighbours -/
def com (G : AdjTable) (i j : Label) : Finset Label := hood G i ∩ hood G j
/-- number of vertices of degree `d` -/
def num (G : AdjTable) (d : ℕ) : ℕ := (univ.filter fun i => deg G i = d).card
/-- number of adjacent pairs of vertices of degree 7 -/
def e77 (G : AdjTable) : ℕ :=
  (univ.filter fun p : Label × Label => p.1 < p.2 ∧ G p.1 p.2 = true ∧ deg G p.1 = 7 ∧ deg G p.2 = 7).card

/-- D07: admissible triangulations. -/
structure Adm (G : AdjTable) : Prop where
  mesh : Mesh G
  linked : Linked G univ
  sep : Separates G
  low : ∀ i, 4 ≤ deg G i
  high : ∀ i, deg G i ≤ 7
  sum : ∑ i, deg G i = 132
  four : ∀ i j, G i j = true → deg G i = 4 → deg G j ≠ 4
  square : ∀ i p j q, i ≠ j → p ≠ q → G i p = true → G p j = true → G j q = true → G q i = true →
    G i j = false → G p q = false → ∃ v, hood G v = {i, p, j, q}

/-! ## Scores, D10 -/
/-- `ln m x y` is the price `p_m(x,y)` of a nonadjacent pair with `m ≤ 3` common neighbours, `ln (4+z) x y` is the face price `w(x,y,z)`. -/
structure Score where
  n : ℕ
  dg : ℕ → ℕ
  ln : ℕ → ℕ → ℕ → ℕ
  th : ℕ
/-- `a` is a labelling of `G`: the degrees agree. -/
def Score.Fits (S : Score) (G : AdjTable) (a : Label → ℕ) : Prop := ∀ i, a i < S.n ∧ S.dg (a i) = deg G i
def Score.val (S : Score) (G : AdjTable) (a : Label → ℕ) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else if G i j = true then ∑ k ∈ com G i j, S.ln (4 + a k) (a i) (a j)
    else S.ln (com G i j).card (a i) (a j)
open T24 in
def scoreA : Score := ⟨4, fun l => (0x7654 >>> (4 * l)) &&& 15, Price.lnG [tabA0, tabA1, tabA2, tabA3] 4, thA⟩
open T24 in
def scoreB : Score := ⟨4, fun l => (0x7654 >>> (4 * l)) &&& 15, Price.lnG [tabB0, tabB1, tabB2, tabB3] 4, thB⟩
open T24 in
def scoreC : Score :=
  ⟨7, fun l => (0x6557654 >>> (4 * l)) &&& 15, Price.lnG [tabC0, tabC1, tabC2, tabC3, tabC4, tabC5, tabC6] 7, thC⟩
def classScore (c : T24.Cls) : Score := ⟨c.n, T24.Price.dgc c, T24.Price.lnC c, c.th⟩
/-- All scores of `G` for the tables A, B, C are below the threshold. -/
def BelowABC (G : AdjTable) : Prop :=
  ∀ S : Score, S = scoreA ∨ S = scoreB ∨ S = scoreC → ∀ a, S.Fits G a → S.val G a < S.th
/-- The same for the tables of the class certificates. -/
def BelowCls (G : AdjTable) : Prop :=
  ∀ c ∈ T24.classes, num G 4 = c.n4 → ∀ a, (classScore c).Fits G a → (classScore c).val G a < c.th

/-! ## Listed reductions, D12 -/
/-- the pattern set `M(T)` -/
def pats (G : AdjTable) : ℕ := T24.isOpen (num G 4) (num G 7) * T24.cls (num G 4) (num G 7) (e77 G)
def Listed (G : AdjTable) : Prop :=
  (∃ y a b c d, hood G y = {a, b, c, d} ∧ deg G y = 4 ∧ a ≠ b ∧ c ≠ d ∧ G a b = false ∧ G c d = false ∧
    T24.has (pats G) (6 * T24.prd (deg G a) (deg G b) + T24.prd (deg G c) (deg G d)) ≠ 0) ∨
  (∃ y z a c, G y z = true ∧ deg G y = 5 ∧ deg G z = 5 ∧ a ≠ c ∧ com G y z = {a, c} ∧
    T24.has (pats G) (36 + T24.prd (deg G a) (deg G c)) ≠ 0) ∨
  (∃ y z p q, G y z = true ∧ deg G y = 7 ∧ deg G z = 7 ∧ p ≠ q ∧ com G y z = {p, q} ∧ deg G p ≤ 5 ∧ deg G q ≤ 5 ∧
    T24.has (pats G) (42 + ((if deg G p = 4 then 1 else 0) + (if deg G q = 4 then 1 else 0))) ≠ 0)

/-! ## Faces -/
/-- The Gram determinant of three products. -/
def gram3 (u v w : ℝ) : ℝ := 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2
/-- D04: `e_i = 1 + u_i - u_j - u_k` -/
def hinge (u v w : ℝ) : ℝ := (1 + u - v - w) / Real.sqrt (gram3 u v w)
/-- D04: a supported triple. -/
def Supported (u v w : ℝ) : Prop :=
  0 < gram3 u v w ∧ 2 * 0.84 ^ 2 * ((1 - u) * (1 - v) * (1 - w)) ≤ (1 - 0.84 ^ 2) * gram3 u v w
/-- D04: the face domain. -/
def FaceDom (u v w : ℝ) : Prop :=
  (0.4112 ≤ u ∧ u ≤ 0.811) ∧ (0.4112 ≤ v ∧ v ≤ 0.811) ∧ (0.4112 ≤ w ∧ w ≤ 0.811) ∧
    (0.54 ≤ u ∨ 0.54 ≤ v) ∧ (0.54 ≤ u ∨ 0.54 ≤ w) ∧ (0.54 ≤ v ∨ 0.54 ≤ w)
/-- Three different vertices of a face. -/
def Tri {Y : Config} (A : Faceted Y) (i j k : Label) : Prop := i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ({i, j, k} : Finset Label) ∈ A.tiles
/-- D08: Chebyshev sum of degree six in `(100 t - 61)/21`. -/
def cheb6 (c0 c1 c2 c3 c4 c5 c6 : ℝ) (t : ℝ) : ℝ :=
  let x := (100 * t - 61) / 21
  (c0 + c1 * x + c2 * (2 * x ^ 2 - 1) + c3 * (4 * x ^ 3 - 3 * x) + c4 * (8 * x ^ 4 - 8 * x ^ 2 + 1) +
    c5 * (16 * x ^ 5 - 20 * x ^ 3 + 5 * x) + c6 * (32 * x ^ 6 - 48 * x ^ 4 + 18 * x ^ 2 - 1)) / 10 ^ 12
def polyF : ℝ → ℝ :=
  cheb6 9308267828 (-58332168740) (-16986063879) (-11061102233) (-945982998) (-1163021843) (-1316325109)
def polyH : ℝ → ℝ :=
  cheb6 45270345115 (-76277727134) 44203803017 (-15260260865) 937392886 1671296300 (-654444262)

/-! ## The reference graph, D17 -/
/-- the 24 boundary sides -/
def sideB : List (Label × Label) :=
  [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (8, 16), (8, 17), (9, 16), (9, 17), (10, 18), (10, 19),
   (11, 18), (11, 19), (12, 20), (12, 21), (13, 20), (13, 21), (14, 22), (14, 23), (15, 22), (15, 23)]
/-- the 36 other sides -/
def sideO : List (Label × Label) :=
  [(0, 8), (0, 12), (0, 16), (1, 10), (1, 14), (1, 19), (2, 9), (2, 15), (2, 17), (3, 11), (3, 13), (3, 18), (4, 10), (4, 12),
   (4, 21), (5, 8), (5, 14), (5, 22), (6, 9), (6, 13), (6, 20), (7, 11), (7, 15), (7, 23), (8, 22), (9, 20), (10, 21),
   (11, 23), (12, 16), (13, 18), (14, 19), (15, 17), (16, 20), (17, 22), (18, 21), (19, 23)]
/-- the quadrilaterals `(i, p, k, q)` in cyclic order; the diagonals are `i k` and `p q` -/
def quads : List (Label × Label × Label × Label) :=
  [(0, 4, 1, 5), (2, 6, 3, 7), (8, 16, 9, 17), (10, 18, 11, 19), (12, 20, 13, 21), (14, 22, 15, 23)]
def Side (i j : Label) : Prop := (i, j) ∈ sideB ++ sideO ∨ (j, i) ∈ sideB ++ sideO
def Diag (i j : Label) : Prop := ∃ q ∈ quads, (i = q.1 ∧ j = q.2.2.1) ∨ (j = q.1 ∧ i = q.2.2.1) ∨
  (i = q.2.1 ∧ j = q.2.2.2) ∨ (j = q.2.1 ∧ i = q.2.2.2)
/-- An assignment: `G` consists of the sides and one diagonal of every quadrilateral. The label `i` is the vertex `σ i`. -/
def Assigned (G : AdjTable) (σ : Equiv.Perm Label) : Prop :=
  (∀ i j, Side i j → G (σ i) (σ j) = true) ∧ (∀ i j, G (σ i) (σ j) = true → Side i j ∨ Diag i j) ∧
  ∀ q ∈ quads, G (σ q.1) (σ q.2.2.1) = !G (σ q.2.1) (σ q.2.2.2)
/-- A39: the angles of the quadrilateral at the ends of its edge `i k` in the triangulation. -/
def Convex4 (Y : Config) (i p k q : Label) : Prop :=
  angle (prod Y p k) (prod Y i p) (prod Y i k) + angle (prod Y q k) (prod Y i q) (prod Y i k) < 2.68 ∧
  angle (prod Y p i) (prod Y k p) (prod Y k i) + angle (prod Y q i) (prod Y k q) (prod Y k i) < 2.68
/-- The labelling of A42 together with A39. -/
structure Labelled {Y : Config} (A : Faceted Y) (σ : Equiv.Perm Label) : Prop where
  assigned : Assigned A.tab σ
  boundary : ∀ p ∈ sideB, 0.60 ≤ prod Y (σ p.1) (σ p.2)
  others : ∀ p ∈ sideO, 0.57 ≤ prod Y (σ p.1) (σ p.2)
  convex : ∀ q ∈ quads, (A.tab (σ q.1) (σ q.2.2.1) = true → Convex4 Y (σ q.1) (σ q.2.1) (σ q.2.2.1) (σ q.2.2.2)) ∧
    (A.tab (σ q.2.1) (σ q.2.2.2) = true → Convex4 Y (σ q.2.1) (σ q.1) (σ q.2.2.2) (σ q.2.2.1))
/-- The square of the distance of two families of products. -/
def gram2 (s t : Label → Label → ℝ) : ℝ := ∑ i, ∑ j, if i < j then (s i j - t i j) ^ 2 else 0

/-! ## Statements -/
/-- A02, with the digits and with `E(X) < U`. -/
def S02 : Prop := ∃ b c : ℝ, Critical b c ∧ (∀ s t : ℝ, Critical s t → s = b ∧ t = c) ∧
  b0 < b ∧ b < b0 + 1 / 10^30 ∧ c0 < c ∧ c < c0 + 1 / 10^30 ∧ e0 < F b c ∧ F b c < e0 + 1 / 10^30 ∧ admissible (conf b c)
/-- A08. -/
def S08 : Prop := ∀ b c, Critical b c → ∀ Y, admissible Y → stationary Y → (∀ i j, i ≠ j → prod Y i j ≤ 0.811) →
  gram2 (prod Y) (prod (conf b c)) ≤ 1.04 ^ 2 → energy Y ≤ F b c → ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y i = R (conf b c i)
/-- A09. -/
def S09 : Prop := ∀ Y, Low Y → ∀ i j, i ≠ j → prod Y i j < 0.811
/-- A10. -/
def S10 : Prop := ∀ Y, Low Y → Cap Y 0.84
/-- A11: edges of a hull triangulation and least degree. -/
def S11 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, (∀ i j, A.tab i j = true → 0.4112 < prod Y i j) ∧ ∀ i, 4 ≤ deg A.tab i
/-- A12: faces are supported, the angles at a vertex have sum `2π`, the hinge inequality at an edge. -/
def S12 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y,
  (∀ i j k, Tri A i j k → Supported (prod Y j k) (prod Y i k) (prod Y i j)) ∧
  (∀ i, (∑ j, ∑ k, if j < k ∧ {i, j, k} ∈ A.tiles ∧ i ≠ j ∧ i ≠ k then angle (prod Y j k) (prod Y i j) (prod Y i k) else 0)
    = 2 * Real.pi) ∧
  (∀ i j k l, k ≠ l → Tri A i j k → Tri A i j l →
    0 ≤ hinge (prod Y i j) (prod Y i k) (prod Y j k) + hinge (prod Y i j) (prod Y i l) (prod Y j l))
/-- strong pairs, D06 -/
def strongPairs (Y : Config) : Finset (Label × Label) := univ.filter fun p => p.1 < p.2 ∧ 0.54 ≤ prod Y p.1 p.2
/-- The shorter arcs `i j` and `k l` cross at an interior point of both. -/
def Cross (Y : Config) (i j k l : Label) : Prop :=
  ∃ p q r s : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ p • Y i + q • Y j = r • Y k + s • Y l
/-- A14. -/
def S14 : Prop := ∀ Y, Low Y → ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → Cross Y i j k l →
  ¬(0.516 ≤ prod Y i j ∧ 0.516 ≤ prod Y k l ∧ 1.056 ≤ prod Y i j + prod Y k l) ∧
  ¬(0.521 ≤ prod Y i j ∧ 0.521 ≤ prod Y k l) ∧
  ¬(0.509 ≤ prod Y i j ∧ 0.509 ≤ prod Y k l ∧ 1.051 ≤ prod Y i j + prod Y k l)
/-- A15. -/
def S15 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, ∀ i j, i ≠ j → 0.54 ≤ prod Y i j → A.tab i j = true
/-- A16. -/
def S16 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, faces A.mask ⊆ A.tiles
/-- A17. -/
def S17 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, ∀ i j k, Tri A i j k → 0.54 ≤ prod Y i j ∨ 0.54 ≤ prod Y i k
/-- A20. -/
def S20 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, ∀ i, deg A.tab i ≤ 7
/-- A21. -/
def S21 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, ∀ i j, A.tab i j = true → deg A.tab i = 4 → deg A.tab j ≠ 4
/-- A22. -/
def S22 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, Adm A.tab
/-- A23. -/
def S23 : Prop := ∀ G : AdjTable, Adm G → ∀ i j, i ≠ j → G i j = false → (com G i j).card ≤ 3
/-- A24(b), (c); part (a) is S09, S11, S17. -/
def S24 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y,
  (∀ i j, i ≠ j → A.tab i j = false →
    ((com A.tab i j).card = 0 → prod Y i j ≤ 0.251) ∧
    ((com A.tab i j).card = 1 → -0.662 ≤ prod Y i j ∧ prod Y i j < 0.486) ∧
    ((com A.tab i j).card = 2 → -0.501 ≤ prod Y i j ∧ prod Y i j < 0.54) ∧
    ((com A.tab i j).card = 3 → -0.501 ≤ prod Y i j ∧ prod Y i j ≤ 0.4866)) ∧
  (∀ i j k l, k ≠ l → Tri A i j k → Tri A i j l → prod Y i j ≤ 0.54 → 0.54 ≤ prod Y i k → 0.54 ≤ prod Y j k →
    0.54 ≤ prod Y i l → 0.54 ≤ prod Y j l → -0.243 < prod Y k l)
/-- A25. -/
def S25 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, (∑ i, ∑ j, if i < j ∧ A.tab i j = true then polyF (prod Y i j) else 0) < 0
/-- A26 with C15. -/
def S26 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, BelowABC A.tab ∧ BelowCls A.tab
/-- A31 with C16, C17. -/
def S31 : Prop := ∀ G : AdjTable, Adm G → BelowABC G → num G 7 ≤ 1 ∨ Listed G →
  ∃ i < 33530, Same G (tabOf (T24.keyAt i))
/-- A34 with C18. -/
def S34 : Prop := ∀ G : AdjTable, Adm G → BelowCls G → 2 ≤ num G 7 → Listed G
/-- A35 with C19, C20. -/
def S35 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, ∀ i < 33530, i ∉ T24.angular → ¬Same A.tab (tabOf (T24.keyAt i))
/-- A36: the hull triangulation is one of the 156 remaining ones. -/
def Angular (G : AdjTable) : Prop := ∃ i ∈ T24.angular, Same G (tabOf (T24.keyAt i))
def S36 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, Angular A.tab
/-- A37 to A42 with C21 to C28. -/
def S42 : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, Angular A.tab → ∃ σ, Labelled A σ

end
end P24
