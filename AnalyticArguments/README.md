# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two halves, which meet in a neighbourhood of the configuration $X(b,c)$ of the theorem.
A local comparison says that a configuration in equilibrium that lies in the neighbourhood has a
larger energy than $X(b,c)$ or is congruent to it. A global comparison says that every global
minimizer lies in the neighbourhood after a relabelling of its points. Both rest on certificates and
on analytic arguments. The intermediate statements have the numbers S02 to S50, in the text and in
[Interface.lean](../LeanCode/P24/Interface.lean) and [Main.lean](../LeanCode/P24/Main.lean).

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean).
  Section 2 describes the steps of the proof, lists the statements S02 to S50 and says which of them
  rest on certificates. [Final.lean](../LeanCode/P24/Final.lean) joins the proofs of the statements.
* Section 3 shows that a minimizer exists and is in equilibrium. The Lean files are
  [Minimizer.lean](../LeanCode/P24/Minimizer.lean) and
  [Stationary.lean](../LeanCode/P24/Stationary.lean).
* Sections 4 and 5 contain the local comparison and the configuration itself. The two configurations
  are aligned by an orthogonal map, and one positive definite matrix, which uses the symmetry of
  $X(b,c)$, shows that the difference of the energies is positive (S08). The energy as a function of
  $b$ and $c$ has one critical point, with the stated digits (S02). The theorems are in
  [RefMain.lean](../LeanCode/P24/RefMain.lean), and the other files have names that begin with `Ref`.
* Section 6 contains the lower bounds for the energy with Legendre polynomials and marked points. They
  show that the inner products of two points of a minimizer are less than $0.811$ (S09) and that for
  every unit vector $n$ some point $y$ of a minimizer satisfies $\langle n,y\rangle>0.84$ (S10). The convex hull is then a triangulation with
  24 vertices, 66 edges and 44 faces, and its edges, angles and cycles of three edges satisfy simple
  conditions (S11, S12, S16). The Lean files begin with `Zonal`, `Sep`, `Hull` and `Plan`, and the
  theorems are in [SepNear.lean](../LeanCode/P24/SepNear.lean),
  [SepCap.lean](../LeanCode/P24/SepCap.lean) and [PlanFaces.lean](../LeanCode/P24/PlanFaces.lean).
* Section 7 shows that short arcs do not cross (S14), that every pair with an inner product of at least
  $0.54$ is an edge (S15), and that every face has at least two such sides (S17):
  [CrossMain.lean](../LeanCode/P24/CrossMain.lean),
  [CrossEdge.lean](../LeanCode/P24/CrossEdge.lean) and
  [CountMain.lean](../LeanCode/P24/CountMain.lean).
* Section 8 limits the degrees of the vertices and the inner products of the pairs that are not edges
  (S20 to S24): [PlanDegMain.lean](../LeanCode/P24/PlanDegMain.lean),
  [PlanTwinMain.lean](../LeanCode/P24/PlanTwinMain.lean),
  [PlanAdm.lean](../LeanCode/P24/PlanAdm.lean), [ClassCom.lean](../LeanCode/P24/ClassCom.lean) and
  [PairMain.lean](../LeanCode/P24/PairMain.lean).
* Section 9 bounds the energy from below by a sum of prices of the faces, the vertices and the pairs
  that are not edges (S25, S26). The Lean files begin with `Price`, `Face` and `Share`; the theorems
  are in [PriceS25.lean](../LeanCode/P24/PriceS25.lean) and
  [ShareMain.lean](../LeanCode/P24/ShareMain.lean).
* Section 10 searches all triangulations whose prices respect the limit (S31, S34). It leaves 33,530
  triangulations. The program is [Core.lean](../LeanCode/T24/Core.lean) in the library
  [T24](../LeanCode/T24), and the theorems are in [WalkMain.lean](../LeanCode/P24/WalkMain.lean) and
  [ClsMain.lean](../LeanCode/P24/ClsMain.lean).
* Section 11 excludes all but 156 of them by one energy bound for each triangulation (S35):
  [Ind.lean](../LeanCode/T24/Ind.lean) and [IndMain.lean](../LeanCode/P24/IndMain.lean).
* Section 12 treats the 156 triangulations that remain, by dividing the ranges of their edges. After
  this the points of a minimizer can be labelled like those of $X(b,c)$ (S42):
  [Ang.lean](../LeanCode/T24/Ang.lean), [AngTree.lean](../LeanCode/P24/AngTree.lean) and
  [AngLabel.lean](../LeanCode/P24/AngLabel.lean).
* Section 13 proves with one more energy bound that a labelled minimizer lies in the neighbourhood of
  $X(b,c)$ (S50), and derives the theorem on the minimizer: [GoodFin.lean](../LeanCode/P24/GoodFin.lean),
  [TermEnd.lean](../LeanCode/P24/TermEnd.lean) and [Main.lean](../LeanCode/P24/Main.lean).
* Section 14 determines the symmetry group of $X(b,c)$, which consists of the 24 rotations of a cube,
  and Section 15 the faces of its convex hull, 32 triangles and 6 squares. Both use only rough bounds
  for $b$ and $c$ and no certificate: [ShapeSymmetry.lean](../LeanCode/P24/ShapeSymmetry.lean) and
  [ShapePolyhedron.lean](../LeanCode/P24/ShapePolyhedron.lean).
* Section 16 describes the Lean files, lists the statements and the certificates with their theorems
  (Tables 6 and 7), and compares the proof with an earlier one that does not use Lean.

The note states the finite parts of the proof as certificates: for each it says what is asserted and
how the Lean kernel checks it. The data are in [Certificates](../Certificates). To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
