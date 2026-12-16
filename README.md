# The Thomson problem for 24 points

[Read the proof (PDF)](AnalyticArguments/Thomson24.pdf) · [Mathematical argument](AnalyticArguments/PROOF.md) · [Verification guide](VERIFY.md) · [Stored witnesses](Witnesses/README.md)

This repository contains a computer-assisted proof that the Coulomb energy of 24 distinct points on the unit sphere has **a unique global minimizer up to orthogonal transformations and relabelling**. Each unordered pair is counted once.

```math
 E(x_1,\ldots,x_{24})=\sum_{1\le i<j\le24}\frac{1}{\lVert x_i-x_j\rVert},\qquad x_i\in S^2.
```

## The minimizer

Apply all 24 signed coordinate permutations of determinant +1 to the unit vector

```math
 \frac{(1,b,c)}{\sqrt{1+b^2+c^2}} .
```

The orbit has proper octahedral symmetry. Its convex hull has the incidence structure of a snub cube, with three distinct edge lengths. The 60 edges fall into the three orbits shown below.

![Orthographic view of the minimizer with the square edges and the two other edge orbits distinguished by color](AnalyticArguments/configuration.svg)

| Quantity | Decimal prefix |
|:---|---:|
| $`b`$ | 0.512488305191310234004645741210 |
| $`c`$ | 0.290468124012041467714135265812 |
| Minimum energy | 223.347074051805105217600082055860 |

[Section 2](AnalyticArguments/PROOF.md#2-the-octahedral-orbit-and-optimal-alignment) defines the parameters as the unique critical point of the orbit energy on an explicit rectangle. The [local computation](Verification/local.log) gives strict enclosures of width $`10^{-100}`$ for both parameters and the energy.

## Verify the proof

After installing the [dependencies](VERIFY.md), run the compact replay from the repository root.

~~~bash
WORKERS=12 THREADS_PER_PART=4 bash check.sh
~~~

For the same proof with the individual graph factors supplied in advance, run

~~~bash
bash Witnesses/fetch.sh
WORKERS=12 THREADS_PER_PART=4 bash check.sh --direct
~~~

The [compact replay](Verification/compact.log) took **19 min 30 s** and the [direct replay](Verification/direct.log) took **18 min 14 s** on the tested system, including compilation. Both routes check the full graph catalogue, each exclusion and the final uniqueness estimate. The compact route regenerates the individual factors numerically and then verifies them in a separate process. The direct route skips this numerical reconstruction. The [verification records](Verification/README.md) include both runs and additional checks. To verify only the orbit and the local estimates, use `bash check.sh --local`.

## How the proof works

1. **Restrict the hull.** Separation, covering, crossing exclusions and a triangle count imply that every face of a triangulated hull contains at most one edge with inner product below 0.54. The global search permits arbitrary configurations, including flat facets.
2. **Enumerate and exclude.** Two inverse moves starting at the octahedron give a complete census. Geometric restrictions leave 24,796,229 graphs. The sphere area and positive harmonic kernels give energy inequalities that reduce these to 156.
3. **Choose a labelling.** Angular comparisons leave seven hulls. Each admits the 60 reference edges and six diagonals. Two hulls admit alternative assignments. A switching argument gives a labelling in which the 24 square sides have inner products above 0.60 and the remaining sides have inner products at least 0.57.
4. **Prove uniqueness.** One inequality on 276 pairs and 2,024 triples places the Gram matrix within 0.733001 of the reference in the norm over unordered pairs. The stationary uniqueness theorem holds throughout the larger ball of radius 1.04.

## Repository guide

| Location | Contents |
|:---|:---|
| [AnalyticArguments](AnalyticArguments/) | Manuscript, editable source, diagram and typesetting tools |
| [Certificates](Certificates/README.md) | Proof programs, compact certificates, graph records and checksums |
| [Verification](Verification/README.md) | Replay transcripts, case accounting and additional arithmetic checks |
| [Witnesses](Witnesses/README.md) | Installer and checksums for the optional recorded factors |
| [SOURCES.md](SOURCES.md) | Mathematical background and code provenance |

The proof is available for independent mathematical and implementation review. It has not been independently peer reviewed. No proof assistant is required.
