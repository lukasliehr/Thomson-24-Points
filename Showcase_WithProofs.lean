import Mathlib
import P24.Final
import P24.ShapePolyhedron
import P24.ShapeSymmetry

/-!
# The Thomson problem for 24 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 24`: the minimizer consists of the 24 images of one point
under the rotations of a cube, it is unique up to orthogonal transformations and relabelling of
the points, its symmetry group is the rotation group `O` of the cube, and its convex hull is a
polyhedron with 60 edges and 38 faces, 32 triangles and 6 squares, like the snub cube.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section

namespace Thomson24

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-four distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 24 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 276 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 24 → Point) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 24)` is the type of the permutations of the
labels `0, …, 23`. -/
def Congruent (Y Z : Fin 24 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 24)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 24 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## An orbit of the rotations of the cube -/

/-- `X(b, c)` consists of the 24 images of the point `(u, v, w) = (1, b, c) / √(1 + b² + c²)` of
the unit sphere under the rotations of the cube with the vertices `(±1, ±1, ±1)`. These images
arise from `(u, v, w)` by the permutations of the coordinates and by changes of their signs; the
number of minus signs is even for the cyclic permutations and odd for the other three.
Here `!₂[x, y, z]` is the Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₃]` is
the family with the entries `x₀, …, x₂₃`. -/
def X (b c : ℝ) : Fin 24 → Point :=
  let u : ℝ := 1 / √(1 + b ^ 2 + c ^ 2)
  let v : ℝ := b * u
  let w : ℝ := c * u
  ![!₂[ u,  v,  w], !₂[ u, -v, -w], !₂[-u,  v, -w], !₂[-u, -v,  w],
    !₂[ u, -w,  v], !₂[ u,  w, -v], !₂[-u,  w,  v], !₂[-u, -w, -v],
    !₂[ v,  u, -w], !₂[-v,  u,  w], !₂[ v, -u,  w], !₂[-v, -u, -w],
    !₂[ v,  w,  u], !₂[-v, -w,  u], !₂[ v, -w, -u], !₂[-v,  w, -u],
    !₂[ w,  u,  v], !₂[-w,  u, -v], !₂[-w, -u,  v], !₂[ w, -u, -v],
    !₂[-w,  v,  u], !₂[ w, -v,  u], !₂[ w,  v, -u], !₂[-w, -v, -u]]

/-- `(b, c)` is a critical point of the function `(b, c) ↦ E(X(b, c))` in the rectangle
`[0.512, 0.513] × [0.290, 0.291]`: both partial derivatives vanish at `(b, c)`. Here
`HasDerivAt f 0 b` says that the function `f` has the derivative `0` at `b`. -/
def IsCriticalPoint (b c : ℝ) : Prop :=
  (0.512 ≤ b ∧ b ≤ 0.513) ∧ (0.290 ≤ c ∧ c ≤ 0.291) ∧
    HasDerivAt (fun s => E (X s c)) 0 b ∧ HasDerivAt (fun t => E (X b t)) 0 c

/-! ## The symmetry group -/

/-- The 24 rotations of the cube with the vertices `(±1, ±1, ±1)`: the map `f` permutes the three
coordinates of a point by one of the six permutations `σ` and multiplies them by signs
`s 0`, `s 1`, `s 2` whose product is the sign of `σ`, so that its determinant is `1`. It maps
`(p₀, p₁, p₂)` to `(± p_{σ 0}, ± p_{σ 1}, ± p_{σ 2})`. Here `ℤˣ` is the set of the two numbers
`1` and `-1`. -/
def IsCubeRotation (f : Point → Point) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ), s 0 * s 1 * s 2 = Equiv.Perm.sign σ ∧
    ∀ p k, f p k = s k * p (σ k)

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 23}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 24 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the rotation group `O` of the cube: an orthogonal transformation
is a symmetry of `Z` exactly if it is one of the 24 rotations of the cube. In particular no
reflection is a symmetry of `Z`. -/
def HasSymmetryGroupO (Z : Fin 24 → Point) : Prop :=
  ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z ↔ IsCubeRotation U

/-! ## The polyhedron -/

/-- The 60 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 24 × Fin 24) :=
  [(0, 4), (0, 5), (0, 8), (0, 12), (0, 16), (1, 4), (1, 5), (1, 10), (1, 14), (1, 19), (2, 6),
   (2, 7), (2, 9), (2, 15), (2, 17), (3, 6), (3, 7), (3, 11), (3, 13), (3, 18), (4, 10), (4, 12),
   (4, 21), (5, 8), (5, 14), (5, 22), (6, 9), (6, 13), (6, 20), (7, 11), (7, 15), (7, 23),
   (8, 16), (8, 17), (8, 22), (9, 16), (9, 17), (9, 20), (10, 18), (10, 19), (10, 21), (11, 18),
   (11, 19), (11, 23), (12, 16), (12, 20), (12, 21), (13, 18), (13, 20), (13, 21), (14, 19),
   (14, 22), (14, 23), (15, 17), (15, 22), (15, 23), (16, 20), (17, 22), (18, 21), (19, 23)]

/-- The 32 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 24 × Fin 24 × Fin 24) :=
  [(0, 4, 12), (0, 5, 8), (0, 8, 16), (0, 12, 16), (1, 4, 10), (1, 5, 14), (1, 10, 19),
   (1, 14, 19), (2, 6, 9), (2, 7, 15), (2, 9, 17), (2, 15, 17), (3, 6, 13), (3, 7, 11),
   (3, 11, 18), (3, 13, 18), (4, 10, 21), (4, 12, 21), (5, 8, 22), (5, 14, 22), (6, 9, 20),
   (6, 13, 20), (7, 11, 23), (7, 15, 23), (8, 17, 22), (9, 16, 20), (10, 18, 21), (11, 19, 23),
   (12, 16, 20), (13, 18, 21), (14, 19, 23), (15, 17, 22)]

/-- The 6 square faces of the polyhedron: the labels of the four corners of a square in cyclic
order. -/
def squares : List (Fin 24 × Fin 24 × Fin 24 × Fin 24) :=
  [(0, 4, 1, 5), (2, 6, 3, 7), (8, 16, 9, 17), (10, 18, 11, 19), (12, 20, 13, 21),
   (14, 22, 15, 23)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = d` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ d`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 24 → Point) (S : Set (Fin 24)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (d : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ d ∧ (inner ℝ u (Z i) = d ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 24 vertices `Z 0, …, Z 23`, the 60 edges of the
list `edges` and 38 faces, the triangles of the list `triangles` and the quadrilaterals of the
list `squares`: the faces of `Z` in the sense of `IsFace` are its single points and the sets of
these three lists, and no other sets. -/
def IsPolyhedron (Z : Fin 24 → Point) : Prop :=
  ∀ S : Set (Fin 24), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k}) ∨
        (∃ i j k l, (i, j, k, l) ∈ squares ∧ S = {i, j, k, l})

/-! ## The main theorem -/

/-- A decimal number with 30 decimal places, which approximates `b` from below. -/
def b₀ : ℝ := 0.512488305191310234004645741210

/-- A decimal number with 30 decimal places, which approximates `c` from below. -/
def c₀ : ℝ := 0.290468124012041467714135265812

/-- A decimal number with 30 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ := 223.347074051805105217600082055860

/-! ## The proof

The library `P24` proves the theorem for the configuration `P24.conf b c` with the energy
`P24.energy`, and its modules `P24.ShapeSymmetry` and `P24.ShapePolyhedron` prove the statements
about the symmetry group and the polyhedron. The lemmas below translate the definitions of the
library into those of this file. -/

/-- The configuration `X b c` is the configuration `P24.conf b c` of the proof. -/
theorem X_eq : X = P24.conf := by
  funext b c
  simp only [X, P24.conf, one_div]

/-- The energy is the energy of the proof. -/
theorem E_eq : E = P24.energy := by
  funext Y
  simp only [E, P24.energy, Finset.sum_filter, one_div]

/-- The critical points are the critical points of the proof. -/
theorem isCriticalPoint_iff (b c : ℝ) : IsCriticalPoint b c ↔ P24.Critical b c := by
  have h₁ : (fun s => E (X s c)) = fun s => P24.F s c := by rw [X_eq, E_eq]; rfl
  have h₂ : (fun t => E (X b t)) = fun t => P24.F b t := by rw [X_eq, E_eq]; rfl
  unfold IsCriticalPoint P24.Critical
  rw [h₁, h₂, Set.mem_Icc, Set.mem_Icc]
  norm_num

/-- The relation `Congruent` is the congruence of the proof. -/
theorem congruent_iff (Y Z : Fin 24 → Point) : Congruent Y Z ↔ P24.Congruent Y Z :=
  Iff.rfl

/-- The symmetry group, from `P24.Shape.symmetryGroup`. The module `P24.ShapeDefs` contains the
definitions of this file word for word, so that the two statements are the same. -/
theorem hasSymmetryGroupO {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249)
    (hc : 0.29046 < c ∧ c < 0.29047) : HasSymmetryGroupO (X b c) :=
  P24.Shape.symmetryGroup hb hc

/-- The polyhedron, from `P24.Shape.polyhedron`. -/
theorem isPolyhedron {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249)
    (hc : 0.29046 < c ∧ c < 0.29047) : IsPolyhedron (X b c) :=
  P24.Shape.polyhedron hb hc

/-- **The Thomson problem for 24 points.** There are real numbers `b`, `c` with the following
properties.

* `b₀ < b < b₀ + 10⁻³⁰` and `c₀ < c < c₀ + 10⁻³⁰`.
* `(b, c)` is the only critical point of the energy of `X(s, t)` in the rectangle
  `[0.512, 0.513] × [0.290, 0.291]`. This determines `b` and `c`.
* `X(b, c)` is a configuration of 24 distinct points on the unit sphere, every such configuration
  `Y` satisfies `E(X(b, c)) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X(b, c)` by
  an orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(b, c)` is the rotation group `O` of the cube: the 24 rotations of the
  cube map the set of the points of `X(b, c)` onto itself, and they are the only orthogonal
  transformations with this property.
* The convex hull of `X(b, c)` is a polyhedron with 24 vertices, 60 edges and 38 faces: a plane
  that has all points of `X(b, c)` on one side and contains one of them contains exactly one of
  them, or the two points of one of the 60 edges, or the three points of one of the 32 triangles,
  or the four points of one of the 6 squares, and each of these sets occurs.
* The minimal energy `E(X(b, c))` lies strictly between `E₀` and `E₀ + 10⁻³⁰`, so that the digits
  of `E₀` are its first 30 decimal places.

Every minimizer arises from `X(b, c)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(b, c)` by the same
orthogonal transformation. -/
theorem thomson_24_points :
    ∃ b c : ℝ,
      b₀ < b ∧ b < b₀ + 1 / 10 ^ 30 ∧ c₀ < c ∧ c < c₀ + 1 / 10 ^ 30 ∧
      (∀ s t, IsCriticalPoint s t ↔ s = b ∧ t = c) ∧
      IsUniqueMinimizer (X b c) ∧
      HasSymmetryGroupO (X b c) ∧
      IsPolyhedron (X b c) ∧
      E₀ < E (X b c) ∧ E (X b c) < E₀ + 1 / 10 ^ 30 := by
  obtain ⟨b, c, hcrit, huniq, hb, hb', hc, hc', hE, hE', hX, hmin⟩ := P24.closing
  have eb : b₀ = P24.b0 := by norm_num [b₀, P24.b0]
  have ec : c₀ = P24.c0 := by norm_num [c₀, P24.c0]
  have eE : E₀ = P24.e0 := by norm_num [E₀, P24.e0]
  rw [← eb] at hb hb'
  rw [← ec] at hc hc'
  -- the first digits of `b` and `c`, which the symmetry group and the polyhedron need
  have rb : 0.51248 < b ∧ b < 0.51249 := by
    rw [b₀] at hb hb'
    constructor <;> linarith
  have rc : 0.29046 < c ∧ c < 0.29047 := by
    rw [c₀] at hc hc'
    constructor <;> linarith
  refine ⟨b, c, hb, hb', hc, hc', fun s t => ?_, ?_, hasSymmetryGroupO rb rc,
    isPolyhedron rb rc, ?_, ?_⟩
  · -- the critical point is unique
    rw [isCriticalPoint_iff]
    exact ⟨huniq s t, by rintro ⟨rfl, rfl⟩; exact hcrit⟩
  · -- the global minimum and its uniqueness
    rw [X_eq]
    refine ⟨⟨hX.2, hX.1⟩, fun Y hY => ?_⟩
    rw [E_eq, congruent_iff]
    exact hmin Y ⟨hY.2, hY.1⟩
  · -- the lower bound of the minimal energy
    rw [E_eq, X_eq, eE]
    exact hE
  · -- the upper bound of the minimal energy
    rw [E_eq, X_eq, eE]
    exact hE'

end Thomson24

/-- info: 'Thomson24.thomson_24_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson24.thomson_24_points
