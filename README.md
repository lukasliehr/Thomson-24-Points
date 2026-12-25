# The Thomson problem for 24 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=24$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the 24 images of one point under the rotations of a cube, that its symmetry group
is the rotation group $O$ of the cube, that its convex hull is a polyhedron with 60 edges and 38
faces, 32 triangles and 6 squares, and where it lies: the minimizer is determined by two numbers,
which are given up to $10^{-30}$, and the minimal energy is given up to $10^{-30}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group $O$,
which consists of 24 rotations: the identity, the rotations by $\pi/2$, $\pi$ and $3\pi/2$ about
the three axes through the centres of opposite faces of the cube, the rotations by $2\pi/3$ and
$4\pi/3$ about the four axes through opposite vertices, and the rotations by $\pi$ about the six
axes through the midpoints of opposite edges. These 24 map the minimizer onto itself, and no other
orthogonal transformation does. In particular no reflection does: the mirror image of the minimizer
is a minimizer that does not arise from it by a rotation. The 24 points are a single orbit of the
group, and exactly one rotation of the cube maps a given point to another given one. The second
part is the polyhedron: the points are the vertices of a convex polyhedron with 60 edges and 38
faces, and the theorem lists the edges and the faces. Every point has five neighbours and lies on
one square and four triangles, as in the snub cube, one of the Archimedean solids. The minimizer
has the edges and faces of a snub cube, but it is not a snub cube, whose edges all have the same
length: the inner products of the end points are about $0.742$ for the 24 sides of the squares, and
about $0.707$ for 24 and $0.698$ for 12 of the other edges. These are angular distances of 42° to
46°, and any two points that are not joined by an edge are more than 60° apart.

![The minimizer for 24 points on the unit sphere, rotating about an axis through the centres of two opposite squares.](Visualization/thomson-24-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{23})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 23}\frac{1}{\lVert y_i-y_j\rVert}.
```

For real numbers $b,c$ let $(u,v,w)$ be the point of $S^2$ in the direction of $(1,b,c)$,

```math
u=\frac{1}{\sqrt{1+b^2+c^2}},\qquad v=b\,u,\qquad w=c\,u,
```

and let $X(b,c)=(x_0,\ldots,x_{23})$ be the following 24 points:

| Points | Position | | | |
| --- | --- | --- | --- | --- |
| $x_0,\ldots,x_3$ | $(u,v,w)$ | $(u,-v,-w)$ | $(-u,v,-w)$ | $(-u,-v,w)$ |
| $x_4,\ldots,x_7$ | $(u,-w,v)$ | $(u,w,-v)$ | $(-u,w,v)$ | $(-u,-w,-v)$ |
| $x_8,\ldots,x_{11}$ | $(v,u,-w)$ | $(-v,u,w)$ | $(v,-u,w)$ | $(-v,-u,-w)$ |
| $x_{12},\ldots,x_{15}$ | $(v,w,u)$ | $(-v,-w,u)$ | $(v,-w,-u)$ | $(-v,w,-u)$ |
| $x_{16},\ldots,x_{19}$ | $(w,u,v)$ | $(-w,u,-v)$ | $(-w,-u,v)$ | $(w,-u,-v)$ |
| $x_{20},\ldots,x_{23}$ | $(-w,v,u)$ | $(w,-v,u)$ | $(w,v,-u)$ | $(-w,-v,-u)$ |

These are the images of $(u,v,w)$ under the rotations of the cube with the vertices
$(\pm1,\pm1,\pm1)$. These rotations are the 24 maps

```math
R_{\sigma,s}(p_0,p_1,p_2)=(s_0\,p_{\sigma(0)},\ s_1\,p_{\sigma(1)},\ s_2\,p_{\sigma(2)}),\qquad
s_0s_1s_2=\operatorname{sign}\sigma,
```

where $\sigma$ is one of the six permutations of the three coordinates and $s_0,s_1,s_2$ are signs
$\pm1$ whose product is the sign of $\sigma$. Let

```math
\begin{aligned}
b_0&=0.512488305191310234004645741210,\\
c_0&=0.290468124012041467714135265812,\\
E_0&=223.347074051805105217600082055860.
\end{aligned}
```

## Formalized theorem

**Theorem.** There exist real numbers $b,c$ with $b_0\lt b\lt b_0+10^{-30}$ and
$c_0\lt c\lt c_0+10^{-30}$ such that the configuration $X=X(b,c)$ has the following properties:

1. The pair $(b,c)$ is the only critical point of the energy near these values: it is the only
   point $(s,t)$ of the rectangle $[0.512,0.513]\times[0.290,0.291]$ at which both partial
   derivatives of the function $(s,t)\mapsto E(X(s,t))$ vanish.
2. $X$ consists of 24 distinct points of $S^2$. Every configuration $Y$ of 24 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the rotation group $O$ of the cube: the 24 rotations
   $R_{\sigma,s}$ map the set $\lbrace x_0,\ldots,x_{23}\rbrace$ onto itself, and they are the only
   orthogonal transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 24 vertices, 60 edges and 38 faces. Its faces are
   the 32 triangles with the corners $x_i,x_j,x_k$ for the triples $(i,j,k)$ below and the 6
   squares with the corners $x_i,x_j,x_k,x_l$, in cyclic order, for the quadruples $(i,j,k,l)$
   below, and its edges are the 60 sides of these triangles and squares. Precisely: if a plane has
   all points of $X$ on one side and contains at least one of them, then the points of $X$ in the
   plane are a single point, or the two end points of an edge, or the corners of a face; and every
   point, every edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-30}$.

The 32 triples and the 6 quadruples of the faces are

```math
\begin{gathered}
(0,4,12),\ (0,5,8),\ (0,8,16),\ (0,12,16),\ (1,4,10),\ (1,5,14),\ (1,10,19),\ (1,14,19),\\
(2,6,9),\ (2,7,15),\ (2,9,17),\ (2,15,17),\ (3,6,13),\ (3,7,11),\ (3,11,18),\ (3,13,18),\\
(4,10,21),\ (4,12,21),\ (5,8,22),\ (5,14,22),\ (6,9,20),\ (6,13,20),\ (7,11,23),\ (7,15,23),\\
(8,17,22),\ (9,16,20),\ (10,18,21),\ (11,19,23),\ (12,16,20),\ (13,18,21),\ (14,19,23),\ (15,17,22);\\[4pt]
(0,4,1,5),\ (2,6,3,7),\ (8,16,9,17),\ (10,18,11,19),\ (12,20,13,21),\ (14,22,15,23).
\end{gathered}
```

The first property determines $b$ and $c$, and the digits of $b_0$ and $c_0$ are their first 30
decimal places. By the second property every minimizer arises from $X$ by an orthogonal
transformation $U$ and a relabelling. So its symmetry group consists of the 24 transformations
$USU^{-1}$, where $S$ runs through the symmetry group of $X$, and its convex hull is a polyhedron
with the same edges and faces after the relabelling. By the fifth property the digits of $E_0$ are
the first 30 decimal places of the minimal energy.

`thomson_24_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_24_points :
    ∃ b c : ℝ,
      b₀ < b ∧ b < b₀ + 1 / 10 ^ 30 ∧ c₀ < c ∧ c < c₀ + 1 / 10 ^ 30 ∧
      (∀ s t, IsCriticalPoint s t ↔ s = b ∧ t = c) ∧
      IsUniqueMinimizer (X b c) ∧
      HasSymmetryGroupO (X b c) ∧
      IsPolyhedron (X b c) ∧
      E₀ < E (X b c) ∧ E (X b c) < E₀ + 1 / 10 ^ 30
```

The configuration `X b c` is the table above, and `E` is the energy. The first two properties are
the following definitions of the same file. Here `HasDerivAt f 0 b` says that the function `f` has
the derivative $0$ at `b`, `IsConfiguration Z` says that the points of `Z` are distinct and lie on
the unit sphere, and `Congruent Y Z` says that `Y` arises from `Z` by an orthogonal transformation
and a relabelling of the points.

```lean
def IsCriticalPoint (b c : ℝ) : Prop :=
  (0.512 ≤ b ∧ b ≤ 0.513) ∧ (0.290 ≤ c ∧ c ≤ 0.291) ∧
    HasDerivAt (fun s => E (X s c)) 0 b ∧ HasDerivAt (fun t => E (X b t)) 0 c

def IsUniqueMinimizer (Z : Fin 24 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)
```

The third and the fourth property are the following definitions. In the first two `ℤˣ` is the set
of the two signs, `Point ≃ₗᵢ[ℝ] Point` is the type of the orthogonal transformations of
$\mathbb{R}^3$, and `IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto itself.
In the other two `edges`, `triangles` and `squares` are the lists of the 60 pairs, the 32 triples
and the 6 quadruples, and `inner ℝ u p` is the inner product. Lean numbers the points from 0 to 23,
as above, and the coordinates from 0 to 2.

```lean
def IsCubeRotation (f : Point → Point) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ), s 0 * s 1 * s 2 = Equiv.Perm.sign σ ∧
    ∀ p k, f p k = s k * p (σ k)

def HasSymmetryGroupO (Z : Fin 24 → Point) : Prop :=
  ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z ↔ IsCubeRotation U

def IsFace (Z : Fin 24 → Point) (S : Set (Fin 24)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (d : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ d ∧ (inner ℝ u (Z i) = d ↔ i ∈ S)

def IsPolyhedron (Z : Fin 24 → Point) : Prop :=
  ∀ S : Set (Fin 24), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k}) ∨
        (∃ i j k l, (i, j, k, l) ∈ squares ∧ S = {i, j, k, l})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_24_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `P24`.
- [LeanCode/P24/Final.lean](LeanCode/P24/Final.lean): the last step of the proof. `P24.closing`
  is the theorem without the symmetry group and the polyhedron; its proof puts all parts together.
- [LeanCode/P24/Interface.lean](LeanCode/P24/Interface.lean) and
  [LeanCode/P24/Main.lean](LeanCode/P24/Main.lean): the statements that connect the parts of the
  proof, named `P24.S02` to `P24.S42`, and the derivation of the theorem from them, `P24.main`.
- [LeanCode/P24/Minimizer.lean](LeanCode/P24/Minimizer.lean) and
  [LeanCode/P24/Stationary.lean](LeanCode/P24/Stationary.lean): existence of a minimizer
  (`P24.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`P24.stationary_of_minimizes`).
- [LeanCode/P24/RefMain.lean](LeanCode/P24/RefMain.lean): the configuration $X$. `P24.Ref.s02`
  gives the critical point with the decimal places of $b$, $c$ and the energy. `P24.Ref.s08` says
  that a configuration in equilibrium that lies near $X$, with inner products of at most $0.811$,
  has a larger energy or is congruent to $X$.
- [LeanCode/P24/SepNear.lean](LeanCode/P24/SepNear.lean),
  [LeanCode/P24/SepCap.lean](LeanCode/P24/SepCap.lean) and
  [LeanCode/P24/CountMain.lean](LeanCode/P24/CountMain.lean): the geometry of a minimizer. Two
  points have an inner product of less than $0.811$ (`P24.Sep.s09`), every cap of height $0.84$
  contains a point (`P24.Sep.s10`), and at least two sides of every triangle of the convex hull
  have an inner product of at least $0.54$ (`P24.Count.s17`).
- [LeanCode/P24/WalkMain.lean](LeanCode/P24/WalkMain.lean) and
  [LeanCode/P24/ClsMain.lean](LeanCode/P24/ClsMain.lean): the search through the triangulations of
  the sphere with 24 vertices. Every triangulation that is compatible with the bounds for the
  energy is one of 33,530 stored ones (`P24.Walk.s31`, `P24.Class.s34`).
- [LeanCode/P24/IndMain.lean](LeanCode/P24/IndMain.lean) and
  [LeanCode/P24/AngLabel.lean](LeanCode/P24/AngLabel.lean): the stored triangulations. Individual
  certificates exclude 33,374 of them (`P24.Ind.s35_of`), and in the other 156 the points carry the
  labels of the edges and squares of $X$ (`P24.Ang.s42`).
- [LeanCode/P24/TermEnd.lean](LeanCode/P24/TermEnd.lean): a minimizer with these labels lies near
  $X$ (`P24.Term.s50`).
- [LeanCode/P24/ShapeSymmetry.lean](LeanCode/P24/ShapeSymmetry.lean) and
  [LeanCode/P24/ShapePolyhedron.lean](LeanCode/P24/ShapePolyhedron.lean): the symmetry group
  (`P24.Shape.symmetryGroup`) and the polyhedron (`P24.Shape.polyhedron`), for all $b,c$ with
  $0.51248\lt b\lt0.51249$ and $0.29046\lt c\lt0.29047$. They use no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), the reader of hexadecimal numerals (`CAPNumeral`), the programs that check the certificates (`T24`), and the proof for 24 points (`P24`): 582 modules with definitions, programs, soundness theorems, analytic arguments and small certificates. |
| [Certificates](Certificates) | The data of the certificates: 336 further modules of the libraries `T24` and `P24`, stored compressed (42 MB), the list of the SHA-256 of all modules, and the program that unpacks them into `LeanCode`. |
| [Visualization](Visualization) | The animation above, an SVG file of 106 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile both showcase
files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=3 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` writes the
336 data modules into `LeanCode` and compares all 918 modules of the four libraries with
the SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs
Python 3 only. The unpacked modules need 116 MB of disk space and the `.lake` directory, without
Mathlib, 1.7 GB.

`lake build` compiles 918 modules of this repository and the two showcase files on top of
Mathlib, in about 2.5 hours of CPU time. `LEAN_NUM_THREADS` is the number of modules that are
compiled at a time. On eight machines with several modules at a time on each, the libraries were
compiled in about ten minutes. Most modules need less than 5 GB of memory, ten need more, and the
largest one, `P24.PlanRowAC4`, needs 12.2 GB; the last module, `Showcase_WithProofs`, needs 7.2 GB.
So one module at a time needs a machine with 16 GB of memory, and three at a time need 32 GB. A
process also keeps thousands of files of Mathlib open, so that the limit of the system for open
files can bound the number of modules that can be compiled at a time.

## The reference proof

An earlier computer-assisted proof of the theorem, with programs that verify its own certificates,
preceded the formalization. The Lean proof follows its geometric arguments and does not use any of
its programs or results; most of the certificates are different.
[AnalyticArguments](AnalyticArguments) describes the differences.
