# Guide to the finite checks

The [manuscript](../AnalyticArguments/PROOF.md) gives the analytic implications. This directory contains the checking code and the data for them. The [root launcher](../check.sh) copies just the files in [SHA256SUMS](SHA256SUMS) into a fresh directory, checks them there and calls [replay.sh](replay.sh). For setup and the two full routes, see [VERIFY.md](../VERIFY.md).

## Dependencies in proof order

| Sections | Conclusion | Main entry points |
|:---|:---|:---|
| 2–3 | Orbit enclosure, optimal alignment, stationary radius 1.04 | [local](local/check.py), [stationary](stationary/verify.py), [scalar remainder](stationary/scalar.py), [quartic positivity](stationary/symmetry.py) |
| 4–5 | Distinct products below .811, covering above .84, minimum degree four | [pair](pair/check.py), [occupancy](moments/check_occ.py) |
| 6–8 | Threshold count, crossing exclusions and exposure, matching property | [faces](bounds/faces.py), [three crossings](dimer/replay.sh), [exposure](dimer/proof/block.py), [stereographic bounds](geometry/check_nonedge.py) |
| 9–10 | Degrees at most seven, no separating triangle or adjacent degree-four vertices, sharper nonedge bounds | [degree](degree/check.py), [face geometry](maps/geometry.py), [adjacent vertices](maps/check_twin.py), [gaps](maps/gaps.py) |
| 11 | Exhaustive triangulation list | [generator](maps/census.cpp), [three digests](maps/streams.sha256) |
| 12 | Shared area polynomial, harmonic bounds, ordered graph elimination | [face](bulk/face.py), [shared sweep](bulk/replay.sh), [individual verifier](area/certify.py), [integer kernel](area/check_bound.cpp) |
| 13 | Explicit embeddings and failure orbits | [assignment search](candidateD/audit.py), [marks](candidateD/blocking.py), [label check](candidateD/bridge.py) |
| 14 | Exclusion of other hulls and coverage at .54 | [angular ledger](last/ledger.py), [assembly](last/check.py), [interval kernel](last/box.cpp) |
| 15 | Convex quadrilaterals, corner and solid angle bounds | [corner orbits](candidateD/flags.py), [corner exclusions](last/angles.py), [upper](labelled/solid.py), [lower](labelled/checksolid.py) |
| 16 | Boundary and common sides, six opposite-pair comparisons, assignment switches | [rim](last/rim.py), [opposites](last/opposites.py), [common](last/orbit.py), [switching](last/free57.py) |
| 17–20 | Labelled positive kernels, frame and quartic inequalities | [typed algebra](labelled/check16.py), [frame](labelled/check_channels.py), [quartic](labelled/check_quartic7.py) |
| 21–22 | Signed tangent-force inequalities and four-site comparisons | [radial checks](forcecuts/verify.py), [star matrices](labelled/starmodel.py), [corner transfers](labelled/cornercheck.py) |
| 23 | A single penalized bound using the full set of roles | [command](allroles.sh), [driver](labelled/check.py), [signed credits](labelled/jointcheck.py) |

Section 10's cone argument uses only separation, the hull edge interval and minimum degree. It can therefore be used in the matching proof of Section 8. The earlier order of some computations in the shell scripts is immaterial to this logical dependence.

## Data flow

The master [first-stage script](foundations.sh) generates the three ordered graph6 streams. It checks all three digests. The [shared sweep](bulk/replay.sh) tests every graph and preserves the order of the survivors. The first input for the five individual passes is its concatenated 63,399-key output. Each retained list must be an ordered subsequence. For every omitted record the corresponding matrix factors must give a strict lower bound. After pass 4 the verifier compares the survivors directly with [pass4.g6](area/pass4.g6).

The compact route constructs proposed factors in [targeted.py](area/targeted.py) and [oracle.cpp](area/oracle.cpp). The direct route reads the [recorded factors](../Witnesses/README.md). Both use the same integer acceptance kernel, which operates on the complete univariate tables. No score returned by the numerical optimizer occurs in the mathematical proof.

Graph rows in [cuts.json](candidateD/cuts.json) start at one. Vertex and edge indices start at zero. The edge order is lexicographic on increasing pairs. The file records actual permutations and diagonal sets. The programs regenerate the assignments, image orbits and marked cases. The [additional coverage check](../Verification/coverage.py) uses a separate enumeration of the adjacency-preserving permutations.

The eight trees or lists of angular witnesses in [last](last/) use the same C++ interval kernel. The input domains are reconstructed by the Python drivers. The same energy ceiling, 223.347074052, is used throughout. The three angular Python assemblies differ in the extra domain or linear terms they accept.

The last comparison uses [final24.xz](labelled/final24.xz) and [final24.split.json](labelled/final24.split.json). Its compressed blocks are expanded on all 276 pairs and 2,024 triples. The option `--all-roles` prevents any credit for an unproved count of large diagonals or small sides. The names of some inherited helpers, including `check16.py`, reflect their original format. The supported calculation uses the arguments in [allroles.sh](allroles.sh). The [sources](../SOURCES.md) detail the provenance.
