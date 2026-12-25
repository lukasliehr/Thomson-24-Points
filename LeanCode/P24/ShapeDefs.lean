import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin

/-!
# The configuration, its symmetries and its polyhedron: definitions

The definitions of `Showcase.lean` that concern the symmetry group and the convex hull of the
configuration `X(b, c)`, word for word, but with fewer imports. `ShapeSymmetry.lean` determines the
symmetry group of `X(b, c)` and `ShapePolyhedron.lean` its convex hull.
-/

noncomputable section

namespace P24.Shape

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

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

end P24.Shape
