# LeanCode

The Lean code of the verification: the programs that the Lean kernel evaluates, their soundness
theorems, and the analytic part of the proof. The folder is the source directory of four Lake
libraries; the module `P24.Final` is the file `P24/Final.lean`.

| Path | Contents |
| --- | --- |
| [P24](P24) | The proof of the theorem for 24 points: definitions, analytic arguments, the statements that connect the parts, the soundness theorems of the programs, and certificates with little data. The folder holds 513 modules with 63,516 lines. |
| [T24](T24) | The programs for the search, the prices and the energy bounds of single triangulations, and their results. This library does not use Mathlib. The folder holds 30 modules with 4,993 lines. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to twenty-four points, from the library Lean4CAP: packed arithmetic (`Core`), interval arithmetic (`Interval`), positive semidefinite matrices (`PSD`), signs of polynomials on boxes (`Subdivision`) and on intervals (`UniPos`), and three-point bounds (`Schema`, `Wsos`). 37 files with 9,208 lines. |
| [CAPNumeral](CAPNumeral), [CAPNumeral.lean](CAPNumeral.lean) | The notation `hex% "…"` for large natural numbers. It is an elaborator that only produces `Nat` literals, and the kernel checks every statement about them. |

The other 336 modules of `P24` and `T24` are the data modules of the certificates. They are stored in
[Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them
into this folder.

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the theorem
`Thomson24.thomson_24_points` from `P24.closing` of [P24/Final.lean](P24/Final.lean), the theorem on
the minimizer, and from the two theorems on its shape, `P24.Shape.symmetryGroup` and
`P24.Shape.polyhedron`.

A checker is a function with values in `Bool` or `Nat` that computes with natural numbers and
integers. A certificate is accepted by a theorem `check data = true := by decide +kernel`, which the
Lean kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. No file uses `native_decide`, `sorry` or an additional axiom.

## The parts of the proof

The file [P24/Interface.lean](P24/Interface.lean) states the propositions S02 to S42 that connect the
parts, [P24/Main.lean](P24/Main.lean) states S50 (`P24.S50r`) and derives the theorem from all of them
(`P24.main`), and [P24/Final.lean](P24/Final.lean) puts the proofs of the parts together. The
propositions have the same names in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). A
configuration is called low in the comments (`P24.Low`) if it is in equilibrium and its energy is less
than 223.347074052; every minimizer is low. The numbers in the second column count the modules that are
stored in this folder.

| Modules of P24 | Number | Topic | Main theorems |
| --- | ---: | --- | --- |
| `Model`, `Minimizer`, `Stationary` | 3 | Configurations, the energy and the family $X(b,c)$ (`P24.conf`); existence of a minimizer and the equations of equilibrium | `P24.exists_minimizer`, `P24.stationary_of_minimizes` |
| `Ref…` | 26 | The critical point with 30 decimal places (S02), and the comparison of the energies near the configuration of the theorem (S08) | `P24.Ref.s02`, `P24.Ref.s08` |
| `Harmonic`, `Zonal…` | 5 | Legendre polynomials, the addition theorem, and the inequalities for sums over all pairs of points that follow from it | `P24.Zonal.addition`, `P24.zonal_pairs` |
| `Hull…`, `Geometry…`, `Global…`, `Physical…`, `Mask` | 52 | The convex hull as a triangulation of the sphere: faces, the cyclic order of the neighbours, the angles at a point, Euler's formula | `P24.CaseGeometry.Faceted.angle_sum` |
| `Sep…` | 29 | Three-point bounds with marked points: the least distance (S09) and the caps without points (S10), with the checker for polynomials on the domain of a Gram determinant | `P24.Sep.s09`, `P24.Sep.s10`, `P24.Sep.typed` |
| `Cross…` | 17 | Short arcs between points do not cross (S14), and the end points of a short arc are joined by an edge of the hull (S15) | `P24.Cross.s14`, `P24.Cross.s15` |
| `Count…` | 12 | Every face has at least two sides with inner product at least 0.54 (S17), by one energy bound for the whole triangulation | `P24.Count.s17` |
| `Plan…` | 41 | Bounds for the edges and the least degree (S11), angles of the faces (S12), cycles of three edges (S16), the degrees (S20, S21), cycles of four edges and the list of properties of a triangulation (S22), pairs with one common neighbour, and the area of the smaller diagonal of a quadrilateral (`PlanRowA…`) | `P24.Plan.s11`, `P24.Plan.s12`, `P24.Plan.s16`, `P24.Plan.s20`, `P24.Plan.s21`, `P24.Plan.s22` |
| `Pair…` | 7 | Bounds for the inner products of pairs that are not edges, by the number of their common neighbours (S24) | `P24.Pair.s24` |
| `Price…`, `Face…`, `Share…` | 49 | The inequality for the sides of all faces (S25), and the prices of faces, pairs and vertices, whose sum is at most the energy (S26) | `P24.Price.s25`, `P24.Price.s26_of` |
| `Walk…` | 35 | Soundness of the search: every triangulation that can still occur is stored (S31) | `P24.Walk.s31` |
| `Class…`, `Cls…` | 10 | At most three common neighbours (S23), and the triangulations with two or more vertices of degree 7 (S34) | `P24.Class.s23`, `P24.Class.s34` |
| `Ind…` | 32 | Soundness of the energy bounds for single triangulations (S35) | `P24.Ind.s35_of` |
| `Ang…`, folder `AngFit`, `Curv…` | 152 | The 156 remaining triangulations (S42): soundness of the bounds with angles, second derivatives of the angles of a spherical triangle (`Curv…`), and further checks of the 503 cases (`AngFit`) | `P24.Ang.s42`, `P24.Ang.leaf_sound` |
| `Good…`, `Area…`, `Term…` | 36 | The last triangulation (S50): intervals for all inner products (`Good…`), the areas of the faces (`Area…`), and the energy bound with a penalty for the distance from $X(b,c)$ (`Term…`) | `P24.Good.good`, `P24.Term.s50` |
| `Shape…` | 3 | The symmetry group and the polyhedron of the minimizer | `P24.Shape.symmetryGroup`, `P24.Shape.polyhedron` |
| `Interface`, `Main`, `Final`, `Lib` | 4 | The statements that connect the parts, and the assembly of the proof. `Lib` lists the modules of Mathlib that the library imports | `P24.main`, `P24.closing` |

| Modules of T24 | Topic | Main theorems |
| --- | --- | --- |
| [Core](T24/Core.lean), [Walk](T24/Walk.lean) | The search: the moves that add a vertex to a triangulation, the test with the prices, and the program that visits the triangulations (`T24.rootOK`) | `T24.roots_traversed` |
| [Dual](T24/Dual.lean), [Classes](T24/Classes.lean) | The bounds for all triangulations with given numbers of vertices of degree 4 and 7 | `T24.classes_certified` |
| [Ind](T24/Ind.lean), [Rows](T24/Rows.lean) | The energy bounds for single triangulations, 32 at a time, and the table of piecewise polynomials that they use | `T24.keys_certified` |
| [Cover](T24/Cover.lean), [Tables](T24/Tables.lean), [All](T24/All.lean) | From the single checks to statements about every stored triangulation, and all results of the search, of the individual bounds and of the classes in one theorem | `T24.finite_checks` |
| [Ang](T24/Ang.lean), [AngAll](T24/AngAll.lean), [AngLink](T24/AngLink.lean) | The bounds with angles for the 156 remaining triangulations | `T24.angular_certified` |
| [Nodes](T24/Nodes.lean), [NodeOne](T24/NodeOne.lean), [Curv](T24/Curv.lean), [Sup](T24/Sup.lean) | The tables of these bounds: values at the nodes of a grid and bounds for second derivatives between them | `P24.Ang.slab_all` |
| [Price](T24/Price.lean), folder [Price](T24/Price) | The price tables, and the derivation of the integers in the search and in the classes from them ([Price/Link](T24/Price/Link.lean)) | `T24.Price.price_tables` |

## The labels of the points

The library uses the labels of [Showcase.lean](../Showcase.lean): the point `P24.conf b c i` is the
point `X b c i` of the statement for $i=0,\ldots,23$.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `S02` to `S50`, `A02` to `A52`, `B07` to `B10`, `C01` to `C29`, `D01` to `D18` | The numbers of the statements, the analytic lemmas, the certificates and the definitions in an earlier version of the text, called the paper, the plan or the blueprint in the comments. The proposition `P24.S31` is the Lean form of the lemma `A31`. |
| the reference configuration | The configuration $X(b,c)$ of the theorem at the critical point. |
| $U$ | The threshold 223.347074052 for the energy (`P24.U`), slightly larger than the minimum. |
| hull triangulation, graph, key | The convex hull of a configuration, whose faces with more than three corners are cut into triangles; it is stored as the adjacency matrix of its 24 vertices in one natural number, its key. |
| weak, strong | An edge is strong if the inner product of its end points is at least 0.54, and weak otherwise. |
| price, score | A price is a lower bound for the contribution of a face, of a pair of points or of a vertex to the energy, and the score of a triangulation is the sum of its prices. |
| angular case, root, leaf | One of the 503 cases of the 156 remaining triangulations, given by intervals for the inner products of the edges (its root); a tree of bisections divides it into leaves, and each leaf has an energy bound. |
| lane, field, slot | A block of binary digits in a large natural number that stores one entry of a vector or a matrix. |
| `work/…`, `certgen/…`, `PARTS.md` and other programs and files | The programs that computed the certificates and wrote the data modules, and notes for them. They are not part of this repository, and nothing in the verification depends on them. |
| the 20-point and the 27-point project, `N11`, `N14` | Verifications of the theorem for other numbers of points, from which some files were adapted. |
