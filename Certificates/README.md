# Certificates

The computational part of the proof consists of exact data on which the Lean kernel evaluates
checkers. The checkers and the theorems that derive a mathematical statement from an accepted check
are in [LeanCode](../LeanCode). This folder holds the data: 336 Lean modules, stored compressed.

The modules of this folder are modules of the Lake libraries `T24` and `P24`. A packed file has the
full name of its module: `Certificates/Search/T24.Walk.W000.lean.xz` is the module `T24.Walk.W000`,
and Lean needs it as `LeanCode/T24/Walk/W000.lean`. The program [unpack.py](unpack.py) writes these
files. The folders below only sort the packed files.

A name such as S31 is that of a proposition of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) and of its
Lean form in [LeanCode/P24/Interface.lean](../LeanCode/P24/Interface.lean).

| Folder | Statement and data | Modules | MB unpacked | MB stored | Main theorems |
| --- | --- | ---: | ---: | ---: | --- |
| [Search](Search) | S31. The search through the triangulations: it starts with the octahedron, adds one vertex after the other, and shows that every triangulation that can still occur is one of 33,530 stored triangulations. `T24.Data.Keys` is the list of these triangulations, `T24.Data.Roots` lists the 6,689 places at which the search is cut into pieces, and the 47 files `T24.Walk.W…` contain the searches below these places | 49 | 15.7 | 2.9 | `T24.roots_traversed`, `P24.Walk.s31` |
| [Classes](Classes) | S34. 88 energy bounds, each for all triangulations with given numbers of vertices of degree 4 and of degree 7, at least two of degree 7, and in some cases with a given number of edges between vertices of degree 7. They show that such a triangulation has a reduction that leads back into the search | 1 | 0.3 | 0.04 | `T24.classes_ok`, `P24.Class.s34` |
| [Individual](Individual) | S35. One energy bound for each of 33,374 of the 33,530 triangulations, which excludes it. The files `T24.Ind.A…` treat 32,352 triangulations in 1,048 blocks of up to 32, the files `T24.Ind.B…` treat 1,022 triangulations in 32 blocks with larger matrices and a finer table of polynomials, and `T24.Data.Lists` says which triangulation belongs to which block | 143 | 59.3 | 27.8 | `T24.keys_certified`, `P24.Ind.dataCert` |
| [Angles](Angles) | S42. The other 156 triangulations. The 76 files `T24.Ang.F…` contain 503 cases with trees of energy bounds that use the angles of the faces: one case for 149 of the triangulations and 354 cases for the other seven. `P24.AngData` shows that these cases are all that can occur for the seven, and `T24.NodeData` contains values of the angles at the nodes of a grid | 78 | 10.9 | 4.8 | `T24.angular_certified`, `P24.Ang.specials_closed` |
| [Prices](Prices) | S25 and S26. 33 tables of prices (`T24.Price.Tabs`), which are lower bounds for the contributions of the faces, of the pairs of points that are not joined by an edge, and of the vertices to the energy. The files `P24.PriceCell…`, `P24.PriceFace…` and `P24.PricePair…` prove the prices of 752 faces and the 1,584 prices of pairs, and `P24.PriceArea` proves the inequality between the angles of a face and its sides on which S25 rests. For the other tables of this folder see below | 37 | 16.6 | 3.1 | `P24.PriceCalc.faceP`, `P24.Price.pairP`, `P24.PriceCalc.area_ineq` |
| [Distances](Distances) | Energy bounds with marked points or marked pairs: no two points are too close to each other (S09, `P24.SepFarData`), every spherical cap of height 0.84 contains a point (S10, `P24.SepHoleA`, `P24.SepHoleB`), two short arcs between points do not cross (S14, `P24.CrossBData`, `P24.CrossCData`), and every face has at least two short sides (S17, `P24.CountData`). The checks of these data are in the modules `P24.SepFarCell…`, `P24.CrossBCell…`, `P24.CountCell…` and others of [LeanCode/P24](../LeanCode/P24) | 6 | 0.4 | 0.1 | `P24.Sep.s09`, `P24.Sep.s10`, `P24.Cross.s14`, `P24.Count.s17` |
| [Final](Final) | S50. The last triangulation: an energy bound with a penalty for the distance from the configuration of the theorem. It consists of inequalities for 92 kinds of triples (`P24.TermCell…`) and for 29 kinds of pairs (`P24.TermPairs…`), positive semidefinite matrices (`P24.TermPsd`) and approximations of the forces (`P24.TermEnvDat`, `P24.TermCondDat`); `P24.TermDat` contains the numbers that all of them share | 20 | 6.1 | 2.6 | `P24.Term.valid`, `P24.Term.s50` |
| [Local](Local) | S08. The comparison near the configuration of the theorem: a positive semidefinite matrix of order 288 (`P24.RefGramData`) and tables of the coefficients of the polynomial to which it belongs (`P24.RefTabData`) | 2 | 1.3 | 0.2 | `P24.Ref.gram_ok`, `P24.Ref.s08` |
| all | | 336 | 110.4 | 41.6 | |

A *triangulation* is here a triangulation of the sphere with 24 vertices, 66 edges and 44 faces. The
convex hull of a configuration of low energy in equilibrium gives one, if its faces with more than
three corners are cut into triangles.

The folder `Prices` also contains the tables `T24.Price.Grid`, `T24.Price.Cells` and
`T24.Price.Facts`. The programs of [LeanCode/T24/Price.lean](../LeanCode/T24/Price.lean) use them in
three checks of every price table, whose results are joined in
[LeanCode/T24/Price/All.lean](../LeanCode/T24/Price/All.lean). From these checks the proof takes the
inequalities for the prices of the vertices, which do not depend on the numbers in the three tables.
The prices of the faces and of the pairs come from the files `P24.Price…`. They use only one of these
tables, the Legendre polynomials `T24.Price.PBN`, and `P24.Price.PBN_eq` proves that it is right. The
proof needs no statement about the other numbers in the three tables.

An earlier computer-assisted proof of the theorem exists, with its own certificates. The Lean proof
does not use its programs or results: every statement that this repository derives from data is
checked by the Lean kernel on the data of this folder and of `LeanCode`.

## Data modules

A data module contains natural numbers, most of them in hexadecimal notation, definitions that
arrange them, and in most cases theorems that the Lean kernel proves by evaluating a checker on the
data, theorems of the form `check data = true := by decide +kernel`. Some modules contain only data,
and the theorems are in other modules of their family. These theorems bind the data to the proof: the
theorem on the 24 points follows from them, and it contains no assumption about the data. All data
modules were written by programs. The header of some modules names its program; the programs are not
part of this repository, and nothing in the verification depends on them: Lean checks the modules as
they are.

The certificates with little data are in the folders of [LeanCode](../LeanCode) as plain files. These are
in particular the critical point and its digits (S02, `P24.RefData`), the degrees of the vertices
(S20 and S21, `P24.PlanDegData`, `P24.PlanTwinData`), the squares and the pairs with one common
neighbour (S22 and S24, `P24.PlanQuadData`, `P24.PlanOneData`), and polynomials below the area of a
triangle (S17 and S50, `P24.CountAreaData`, `P24.TermAreaDat`, `P24.PlanRowADat`).

## Unpacking

Lean needs the data modules as `.lean` files. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes the 336 data modules into `LeanCode/T24` and `LeanCode/P24` and then compares all 918
modules of the four libraries with [MANIFEST.sha256](MANIFEST.sha256), which lists the SHA-256 of
every module, a data module in its unpacked form. The program needs Python 3 only.

```sh
python3 Certificates/unpack.py --check    # only compare the modules with the manifest
python3 Certificates/unpack.py --clean    # remove the unpacked modules again
```

On Linux the comparison can also be made from the root of the repository by
`sha256sum --quiet -c Certificates/MANIFEST.sha256`. The file
[LeanCode/.gitignore](../LeanCode/.gitignore) keeps the unpacked modules out of the repository. No
packed file is larger than 1 MB.
