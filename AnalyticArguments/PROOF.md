# The Thomson problem for 24 points

[Typeset proof](Thomson24.pdf) · [Verification guide](../VERIFY.md) · [Sources](../SOURCES.md)

We prove that the orbit of a single point under the 24 proper rotations of a cube minimizes the Coulomb energy of 24 points on the unit sphere. The minimum is unique up to orthogonal transformations and relabelling. The proof uses a complete enumeration of possible triangulated hulls, inequalities in at most three scalar products at a time for the global comparison, and a quartic estimate at the stationary orbit.

The first section states the theorem and assembles the proof. The remaining sections establish its lemmas, including the arithmetic and coverage conditions for the finite computations. Equation numbers are local to each section.

### Contents

1. [Global argument](#1-global-argument)
2. [The octahedral orbit and optimal alignment](#2-the-octahedral-orbit-and-optimal-alignment)
3. [A uniqueness region from the stationary equations](#3-a-uniqueness-region-from-the-stationary-equations)
4. [Pair separation](#4-pair-separation)
5. [Covering and the hull edge interval](#5-covering-and-the-hull-edge-interval)
6. [Counting triangles in the threshold graph](#6-counting-triangles-in-the-threshold-graph)
7. [Crossings and exposed edges](#7-crossings-and-exposed-edges)
8. [Stereographic projection and weak edges](#8-stereographic-projection-and-weak-edges)
9. [The upper bound on vertex degrees](#9-the-upper-bound-on-vertex-degrees)
10. [Planar restrictions and nonedge intervals](#10-planar-restrictions-and-nonedge-intervals)
11. [Exhaustive generation of the triangulations](#11-exhaustive-generation-of-the-triangulations)
12. [Area correction and harmonic elimination](#12-area-correction-and-harmonic-elimination)
13. [The seven candidate triangulations](#13-the-seven-candidate-triangulations)
14. [Angular comparisons on a fixed triangulation](#14-angular-comparisons-on-a-fixed-triangulation)
15. [Convexity and area of the quadrilaterals](#15-convexity-and-area-of-the-quadrilaterals)
16. [The choice of a side labelling](#16-the-choice-of-a-side-labelling)
17. [Labelled energy inequalities](#17-labelled-energy-inequalities)
18. [Harmonic moment inequalities](#18-harmonic-moment-inequalities)
19. [Rational integration of harmonic products](#19-rational-integration-of-harmonic-products)
20. [A joint estimate for three moments](#20-a-joint-estimate-for-three-moments)
21. [Polynomial bounds from the tangent forces](#21-polynomial-bounds-from-the-tangent-forces)
22. [Four-site comparisons using corner triples](#22-four-site-comparisons-using-corner-triples)
23. [The final bound and equality](#23-the-final-bound-and-equality)

## 1. Global argument

### Theorem

Let $`O`$ be the group of the 24 proper signed coordinate permutations in three dimensions. Write

```math
x(b,c)=\frac{(1,b,c)}{\sqrt{1+b^2+c^2}},\qquad X(b,c)=(g x(b,c))_{g\in O}.
```

Choose $`(b,c)`$ as the unique critical point of the orbit energy on $`[.512,.513]\times[.290,.291]`$ and write $`X=X(b,c)`$. The [candidate calculation](#2-the-octahedral-orbit-and-optimal-alignment) proves existence and uniqueness on this rectangle. It gives

```math
\begin{aligned}
 b&=0.512488305191310234004645741210\ldots,\\
 c&=0.290468124012041467714135265812\ldots .
\end{aligned}
```

For every 24-tuple $`Y=(y_1,\ldots,y_{24})`$ of distinct unit vectors,

```math
E(Y)=\sum_{1\le i<j\le24}\frac1{\|y_i-y_j\|}\ \ge\ E(X).
```

Equality holds precisely up to permutation of the points and a common element of $`O(3)`$. In particular the statement includes the reflected configuration. The strict rational enclosure for the minimum is

```math
223.347074051805105217600082055860<E(X)<
 223.347074051805105217600082055861 .
```

This is a computer-assisted argument. Sections 2 to 23 supply the derivations. The [replay](../check.sh) checks the finite inequalities, the catalogue and its coverage. Paths to programs in the text are relative to the Certificates directory unless indicated otherwise. The mathematical argument uses only the data and programs in this repository. Every terminating decimal used as an endpoint denotes a rational number.

### Proof strategy

Let $`Y`$ be an arbitrary global minimizer. We will label its points so that its Gram matrix lies in a certified uniqueness region. No symmetry, combinatorial type, planarity of a distance graph or generic position of $`Y`$ is assumed.

Write $`t_{ij}=y_i\cdot y_j`$, $`G=YY^T`$, $`S=XX^T`$ using row vectors, and use the norm

```math
\|G-S\|_{\mathrm{pairs}}^2=\sum_{i<j}(t_{ij}-S_{ij})^2.
```

This is half the squared Frobenius norm. Set $`U=223.347074052`$. The [stationary lemma](#3-a-uniqueness-region-from-the-stationary-equations) states that for a stationary tuple with the products of distinct points at most $`.811`$,

```math
\|G-S\|_{\mathrm{pairs}}\le1.04
 \quad\Longrightarrow\quad
 E(Y)-E(X)\ge .00004\min_{Q\in O(3)}\sum_i\|Qy_i-x_i\|^2.          \tag{1}
```

This large radius matters. It allows a single final lower bound to leave some error in the energy. The proof of (1) uses a projected force identity, the polar alignment of the two tuples and an explicit positive quartic in the displacement variables. It uses no global uniqueness premise.

Let $`H`$ have the 60 edges with reference product $`S_{ij}>.60`$. A **side** means an edge of $`H`$ transported by a labelling. A **square** means one of the six quadrilateral faces of that graph. It denotes incidence only. A triangulation of the competing hull will first be shown to consist of the sides and one diagonal per square, and then the side products will be bounded.

The argument keeps all edges of a triangulated convex hull until only seven graphs remain. This allows edges with small products to remain unclassified during the enumeration. We take the threshold graph and the use of distance penalties from the [earlier computations](../SOURCES.md). The new area inequality allows a common correction in millions of graph comparisons.

The notation for each local calculation is introduced in its own section. In particular $`b,c`$ are orbit parameters in Sections 1 and 2. In the geometric estimates the same letters denote the separation and covering constants. The alignment error $`D`$ of Sections 2 and 3 is distinct from the triangulated hull $`D`$ used later. The order of dependence is as follows.

* Sections 2 and 3 use only the explicitly specified reference orbit and the hypotheses of the stationary theorem.
* Sections 4 to 7 use the trial ceiling and stationarity of an arbitrary minimizer. The no-separating-triangle lemma in Section 10 uses the bounds of Section 5 without the matching property.
* Section 8 combines this lemma with Sections 6 and 7. The remaining geometric deductions, enumeration and elimination follow in Sections 9 to 16.
* Sections 17 to 23 use the resulting labelling, and return to the stationary theorem of Section 3.

### Analytic premises

A minimizing sequence has a convergent subsequence on the compact product of spheres. The trial energy is finite and collisions have unbounded energy, so a minimizer exists, has energy at most $`U`$ and satisfies the tangent force equations. No symmetry of a minimizer is assumed.

* [Separation](#4-pair-separation) gives $`t_{ij}<.811`$ for distinct labels by a marked pair force identity and harmonic completion.
* [Covering](#5-covering-and-the-hull-edge-interval) gives $`\max_i p\cdot y_i>.84`$ for every unit $`p`$. The two occupancy witnesses suffice for this. They cover the alternatives of at most four or at least five sites above $`.71`$ in an allegedly empty $`.84`$ cap. Thus the origin is strictly interior. A supporting plane has height above $`.84`$. In a triangulation $`D`$ of the hull boundary every edge has product above $`2(.84)^2-1=.4112`$, including diagonals of flat facets. The stereographic link argument bounds consecutive angles by $`2\pi/3`$, hence degrees below four are impossible.
* [Crossing and exposure](#7-crossings-and-exposed-edges) imply that **every pair with product at least $`.54`$ is an exposed edge**, hence is present in any $`D`$. This is stronger than planarity of the threshold graph.
* Every triangle in $`D`$ is facial by [the cone argument](#10-planar-restrictions-and-nonedge-intervals). That proof uses only the edge interval, separation and the minimum degree. In particular it precedes any use of the weak-edge matching.
* [The three-point comparison](#6-counting-triangles-in-the-threshold-graph) proves $`T-2m+88\le0`$, where $`m,T`$ count edges and triangles on products at least $`.54`$. Here there is a direct interpretation. For a face $`F`$ of $`D`$ let $`w_F`$ count edges of product strictly below $`.54`$. Then

```math
T-2m+88=2(66-m)-(44-T)=\sum_F(w_F-1)_+ .
```

Indeed $`D`$ has 66 edges and 44 faces, and its all-retained faces are exactly the $`T`$ triangles. Thus **each face has at most one weak edge**. The dual matching follows without enumerating any deletion patterns.
* The [upper degree comparison](#9-the-upper-bound-on-vertex-degrees) uses three vertex classes and pays for the actual angular sectors at a marked pole. It excludes degrees eight or greater. The [four-class comparison](#10-planar-restrictions-and-nonedge-intervals) rules out adjacent degree-four vertices. A separate spherical area comparison then shows that the small side of every induced four-cycle is the star of one degree-four vertex.

### A complete list at low cost

[The inverse-move argument and census](#10-planar-restrictions-and-nonedge-intervals) start at the octahedron. They generate all simple sphere triangulations with every triangle facial and degrees 4 through 7 by inserting a degree-four vertex on an edge or splitting a degree-six vertex. The proof of the inverse moves uses the small order $`n\le24`$. There are 126,234,135 isomorphism classes before the final filters. The proof uses the [supplied generator](../Certificates/maps/census.cpp). The unfiltered count is a diagnostic only. After the adjacent-degree and induced-cycle restrictions it produces **24,796,229** graphs in three disjoint parts.

On a nonedge with $`m`$ common hull neighbors the same [geometry](#10-planar-restrictions-and-nonedge-intervals) gives the following closed intervals. The sharper first two upper bounds use the [two-support argument](#8-stereographic-projection-and-weak-edges) and the angular charges in the [gap proof](#10-planar-restrictions-and-nonedge-intervals).

| $`m`$ | Product interval |
|---:|:---|
| 0 | $`[-1,.251]`$ |
| 1 | $`[-.662,.486]`$ |
| 2 | $`[-.501,.54]`$ |
| 3 | $`[-.501,.4866]`$ |

No larger value of $`m`$ is possible. Each edge has two common neighbors. These intervals are attached to a graph without fitting any positions.

### Shared area and harmonic inequalities

For a spherical face write $`u,v,w`$ for the three products, $`D_f=1+2uvw-u^2-v^2-w^2`$ and $`J_u=(1+u-v-w)/\sqrt{D_f}`$. At a shared edge the two values of $`J_u`$ have nonnegative sum by the supporting-plane test. This remains true for a coplanar edge. With fixed degree-six polynomials $`F,H_0`$ the [face proof](#12-area-correction-and-harmonic-elimination) gives $`H_0>0`$ and

```math
\Omega_f-\pi/11>\sum_{\mathrm{cyc}}\big(F(u)+H_0(u)J_u\big).
```

Sum over the 44 faces to get $`\sum_{e\in D}F(t_e)<0`$. This converts the required sphere area into a correction that can be used in a one-variable inequality.

For each graph take six positive semidefinite matrices $`Z_l=B_l^TB_l`$ and $`\lambda\ge0`$. The Legendre addition formula gives the exclusion test

```math
-\sum_l\operatorname{tr}Z_l+
 \sum_{i<j}\min_{t\in I_{ij}}
 \left[(2-2t)^{-1/2}+\lambda\mathbf{1}_{ij\in D}F(t)-2\sum_l(Z_l)_{ij}P_l(t)\right]>U.
```

The [fixed-point proof](#12-area-correction-and-harmonic-elimination) uses rational Bernstein control points in the chord. Three short formulas take the degree and walk statistics of a graph to integer factors. Each exclusion verifies the bound for that individual graph. On the residual, graph-specific factors replace the formulas. The compact replay regenerates the proposed factors and passes the resulting binary records to a separate integer verifier. The solver's objective value is never used as evidence.

| Comparison just completed | Remaining graphs |
|---|---:|
| Geometric filtering | 24,796,229 |
| First formula | 793,100 |
| Second formula | 63,544 |
| Third formula | 63,399 |
| Five individual passes | 61,050 → 262 → 171 → 158 → 156 |
| Face and angle comparisons | 7 |

### How the seven graphs become one labelled problem

The [angular comparisons](#14-angular-comparisons-on-a-fixed-triangulation) add signed transfers that cancel across edges, subtract nonnegative multiples of the paired $`J`$ terms, and use the exact $`2\pi`$ angle sums at all vertices. They reduce each graph to 210 one-variable and 44 three-variable minima. Each three-variable comparison uses only boxes on one triangular face. The 149 passing records leave rows 14, 37, 67, 88, 106, 132, 148 of [the 156-key list](../Certificates/area/pass4.g6), numbering from one.

[The chart audit](#13-the-seven-candidate-triangulations) enumerates 64 choices of diagonals in the reference graph. There are eight orbits under the 24 proper rotations, and seven isomorphism classes. The audit reconstructs actual permutations from the reference graph and checks all edges. For five survivors the assignment of the six diagonal roles is unique. Rows 132 and 148 admit two different assignments each.

For one assignment a failure of the $`.54`$ side bound would mark one weak side. For two assignments with extra-edge sets $`S,T`$ put $`C=D\setminus(S\cup T)`$. Either a common side in $`C`$ is weak, or one edge in $`S\setminus T`$ and one in $`T\setminus S`$ are both weak. We first exclude all common-side failures. Then the two-edge tests may impose $`t_e\ge.54`$ on $`C`$. The automorphism orbits and the exact representatives are regenerated by [`blocking.py`](../Certificates/candidateD/blocking.py). No ordering assumptions about the marked edges are needed.

Weakness gives an upper bound $`.54`$ and four exterior lower bounds $`.54`$ by the matching property. Cauchy applied to the diagonal sums gives the opposite nonedge a lower bound $`4(.54)^2/1.54-1>-.243`$. The [unified checker](../Certificates/last/ledger.py) starts from these restrictions and verifies binary subdivisions at $`.60`$. Every internal node has both closed children. Each leaf proves a strict inequality over all remaining products.

| Type | Roots | Leaves | Smallest certified excess above $`U`$, rounded down |
|---|---:|---:|---:|
| Other triangulation | 149 | 149 | .000994665 |
| Single side | 143 | 203 | .000144171 |
| Two sides | 9 | 179 | .000018433 |
| Square corner | 32 | 32 | .002035868 |

This proves that at least one labelling has all 60 reference sides retained. Call any such assignment admissible. The final row is the [corner angle check](#15-convexity-and-area-of-the-quadrilaterals). It applies to every labelling with the side bounds just proved. It shows that the six quadrilaterals are strictly convex and that either choice of diagonal gives the same total spherical area.

### Strengthening the side estimates

The [side proof](#16-the-choice-of-a-side-labelling) first works on **every** admissible assignment. It uses the two triangles at each selected diagonal to identify the 24 sides that border quadrilaterals. All those products exceed $`.60`$. Only on the two ambiguous hulls do we also need the unchosen diagonal products to exceed $`.10`$. Each assertion uses the same angular inequalities, with one additional Cauchy term in the test on the unchosen pair.

We now need **one** admissible assignment in which all 60 side products reach $`.57`$. Each common side has this bound, by 96 additional marked cases after removing the boundary sides already handled. A failure on the remaining four orbits can occur only in rows 132 and 148. Suppose the current admissible assignment omits the diagonal set $`R`$ and the other assignment omits $`T`$. Then

```math
C=D\setminus(R\cup T),\qquad
 H_R=C\cup(T\setminus R),\qquad H_T=C\cup(R\setminus T).
```

If the current assignment fails, mark a product below $`.57`$ in $`T\setminus R`$. Either all of $`R\setminus T`$ is at least $`.57`$ and we switch to $`H_T`$, or some edge of $`R\setminus T`$ is also below $`.57`$. This disjunction is valid even when we initially know only that $`H_R`$ is admissible. A successful switch is automatically admissible at $`.54`$, so the boundary-side and corner theorems apply anew.

| Failure tested | Orbits | Angular comparisons | Minimum excess over $`U`$, rounded down |
|---|---:|---:|---:|
| Quadrilateral side at most $`.60`$ | 64 | 69 | .000184598 |
| Unchosen diagonal at most $`.10`$ on rows 132 and 148 | 6 | 6 | .000542173 |
| Other common side at most $`.57`$ | 96 | 145 | .000036437 |
| Both assignments fail at $`.57`$ after the preceding tests | 4 | 317 | .000026498 |

Each angular comparison certifies the entire corresponding box. The last row also has six leaves resolved by switching. The two tables in this section account for all 1,100 angular inequalities. Thus we obtain one labelling with the 24 boundary products above $`.60`$ and the other 36 products at least $`.57`$. The number of large diagonals is unrestricted.

### Localization and equality

Fix that labelling. The [labelled comparison](#23-the-final-bound-and-equality) has the following ingredients.

1. For the six quadrilaterals the crossing inequalities bound the smaller diagonal product, and the covering inequality gives a lower bound for the larger. Three intervals for the larger product and both assignments of the two roles cover each square independently. All 64 choices of the six triangulation diagonals are allowed. The [label check](../Certificates/candidateD/bridge.py) matches the two enumerations of $`O`$ by the signed permutation itself. Simultaneously permuting both matrices preserves the norm in (1).
2. The [three-point expansion](#17-labelled-energy-inequalities) combines the spherical harmonic addition formula with squared tangent-plane sums. The [corner construction](#22-four-site-comparisons-using-corner-triples) expresses four-site inequalities by entries supported on corner triples. This keeps all polynomial checks in at most three product variables. The [area inequalities](#15-convexity-and-area-of-the-quadrilaterals) allow both diagonal decompositions because convexity is already proved.
3. [Harmonic moment bounds](#18-harmonic-moment-inequalities), a [quartic identity](#20-a-joint-estimate-for-three-moments) and [signed stationarity conditions](#21-polynomial-bounds-from-the-tangent-forces) restrict the sum of residuals. Every sign and every allowance for the nonpolynomial radial terms is included in the inequalities. The exact verifier expands the compressed data for all 276 pairs and 2,024 triples. Its 88 extra inequalities use the geometry and force equations already proved for $`Y`$.
4. Take the smaller credit over the two subintervals of each side and the least of the six compatible sums for each square. For each of three other pair orbits with prescribed populations, sorting the credit differences gives a lower bound for all assignments with those populations. These minimizations give simultaneous lower bounds even when actual assignments on different orbits are correlated.

Writing $`\tau`$ for the center of the squared penalty, the [exact computation](../Verification/compact.log) gives

```math
\|\tau-S\|_{\mathrm{pairs}}<10^{-9},\qquad
 E(Y)-\frac{573}{477803}\|G-\tau\|_{\mathrm{pairs}}^2
 \ge B=223.346429715121538322.                              \tag{2}
```

It follows that

```math
\|G-S\|_{\mathrm{pairs}}
 <\sqrt{\frac{477803}{573}(U-B)}+10^{-9}
 <.733001<1.04 .
```

All hypotheses of (1) now hold for $`Y`$. By minimality $`E(Y)\le E(X)`$, so the nonnegative squared distance on the right of (1) vanishes. The minimizing orthogonal transformation is attained by compactness, giving congruence. Since a minimizer exists, $`X`$ itself minimizes, and every equality case is a minimizer. This proves the theorem.

### What must be checked

The proof requires the geometric and algebraic deductions here and in the following sections, plus the finite comparisons in [the replay](../check.sh). For the large catalogue each key must be excluded or handed to the next list in order. For the angular stages every required case must be covered, including all closed subdivision endpoints. For (2) the program takes the parameters in [`allroles.sh`](../Certificates/allroles.sh). The [reproduction guide](../VERIFY.md) gives the commands and measured times. Approximate optimizer values and the independent census cross-check are unnecessary for the inference.

## 2. The octahedral orbit and optimal alignment

Let $`O`$ be the 24 signed permutation matrices of determinant $`+1`$. Put

```math
x=(1,b,c)/\sqrt{1+b^2+c^2},\qquad X=(g x)_{g\in O},\qquad
 E(Y)=\sum_{i<j}|y_i-y_j|^{-1}.
```

Choose $`(b,c)`$ as the unique critical point of the orbit energy on
$`[0.512,0.513]\times[0.290,0.291]`$. Existence and uniqueness are proved below.
The differences from the following lower endpoints lie strictly between zero and one unit in the last displayed place.

```math
\begin{aligned}
 b&>0.512488305191310234004645741210,\\
 c&>0.290468124012041467714135265812,\\
 E(X)&>223.347074051805105217600082055860.
\end{aligned}
```

For any labelled unit tuple $`Y`$ define

```math
\delta^2=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2,\qquad
 D=\min_{Q\in O(3)}\sum_i |Q y_i-x_i|^2.
```

Only the stationary neighborhood in Section 3 is needed. The local program additionally checks a smaller displacement ball without stationarity of the competitor and a covering of the symmetric orbits. They are redundant for the global proof.

Run `python3 local/check.py` from the Certificates directory. Only the standard library is needed. The checker uses no external input. [The replay](../Verification/local.log) gives 100-place enclosures.

### Identifying the stationary orbit

For $`v=(1,b,c)^T`$, $`s_g=v^Tgv/(v^Tv)`$, the orbit energy divided by 12 is

```math
e(b,c)=\sum_{g\ne I}(2-2s_g)^{-1/2}.
```

Each term corresponds to an interaction seen from the base vertex. For coordinates $`p,q`$ varying in $`b,c`$,

```math
(s_g)_p=\frac{(gv+g^Tv)_p-2s_g v_p}{v^Tv},\qquad
 (s_g)_{pq}=\frac{g_{pq}+g_{qp}-2s_g\delta_{pq}
 -2v_p(s_g)_q-2v_q(s_g)_p}{v^Tv}.
```

For $`u=\sqrt{2-2s_g}`$ the first and second scalar derivatives of $`u^{-1}`$ in $`s_g`$ are $`u^{-3}`$ and $`3u^{-5}`$. The checker proves $`\nabla^2 e\succ I`$ throughout the rectangle. Each gradient component at the rational seed in `candidate()` has absolute value below $`10^{-108}`$. The ball of radius $`10^{-106}`$ about the seed lies inside the rectangle. On its boundary the outward radial derivative is positive by the Hessian bound. Minimizing on the closed ball gives an interior zero of the gradient. Strict convexity gives uniqueness on the rectangle. Direct interval evaluation on the enclosing coordinate box gives the printed floors.

The chart is regular, since its inverse takes the two ratios to the first coordinate. Its two derivatives span all tangent directions of $`x`$. Equivariance transports the spherical gradient at $`x`$ to every vertex. Differentiating the restricted energy in either parameter therefore sums 24 equal first variations. Their vanishing proves full stationarity without assuming any symmetry of a competitor.

The five largest distinct products seen from each vertex lie in the following open intervals of width $`10^{-5}`$.

| Lower endpoint | Multiplicity |
|---|---:|
| 0.74238 | 2 |
| 0.70661 | 2 |
| 0.69828 | 1 |
| 0.48476 | 1 |
| 0.23629 | 1 |

Each double level pairs a rotation with its inverse, so its two products are exactly equal. A symmetry fixing the first vertex fixes its unique partners at the third and fourth levels. The checker verifies that these three vectors are independent. Hence the full symmetry group is $`O`$. Its rotations imply $`X^TX=8I`$ for the matrix of unit rows, and its orbit has centroid zero.

The first three levels give 60 exposed edges. On the endpoints, the exposing vector $`x_i+x_j`$ takes a value above 1.698, while on every other vertex the value is below $`2(0.743)`$. The coordinate planes at the maximum and minimum of each of the three coordinates expose six squares by quarter-turn symmetry. For a planar polyhedral graph we have $`E_{\mathrm{edges}}=3V-6-\sum_f(|f|-3)`$. Six quadrilaterals give the upper bound $`3V-6-6=60`$, forcing equality. The other 32 faces are triangles.

### Alignment

Take the minimizing alignment in $`D`$ and use row matrices. The singular value decomposition permits $`S=X^TY`$ to be symmetric positive semidefinite. Write $`d_i=y_i-x_i`$, $`D_i=|d_i|^2`$, $`T=S-8I`$ and $`M_0=(Y-X)^T(Y-X)`$. Then $`\sum x_i\times d_i=0`$ and $`\operatorname{tr}M_0=D`$. Expanding the squared Frobenius norm of the Gram difference gives

```math
2\delta^2=16D+2\operatorname{tr}T^2+4\operatorname{tr}(M_0T)+\operatorname{tr}M_0^2.
```

The same expression equals
$`\|M_0+4T/3\|_F^2+2\|T\|_F^2/9+4\operatorname{tr}(M_0S)/3+16D/3`$.
Thus $`D\le3\delta^2/8`$. Completing a different square gives
$`2\delta^2=16D+2\|T+M_0\|_F^2-\|M_0\|_F^2\ge16D-D^2`$.
The use of these two estimates at radius $`1.04`$ is in Section 3.

### How to audit the finite checks

The proof adapts the alignment and cubic expansion in [the eighteen-point proof, sections 15 and 16](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md). Here the linear product variation is projected onto the tangent planes, the quartic is charged to a matrix in the quadratic metric, and the cubic slices are redistributed before taking the Frobenius norm.

* The scale of `Ball` is $`10^{135}`$. A midpoint $`m`$ and radius $`r`$ represent $`[m-r,m+r]`$ divided by this scale. Products charge the two first-order radius terms, their product, and two units for the floors of midpoint and radius. Matrix products use the maximum radius in each input row and column for the same estimate. Reciprocal and square root use outward bounds at both endpoints by integer division and integer square root.
* `positive` performs interval $`LDL^T`$ elimination. Every diagonal pivot must have positive lower endpoint. For an inverse it also inverts the unit lower triangular factor by forward substitution.
* At the first vertex the frame is $`(a,x\times a,x)`$ with $`a=(-b,1,0)/\sqrt{1+b^2}`$. The other frames are its proper signed permutations. The group acts on moving-frame components by permuting only the vertex labels. In particular the derivatives of the invariant orbit energy transform by simultaneous permutation of their vertex indices. Section 3 gives the tensor comparisons and the symmetry reduction for the stationary estimate.
* Throughout these calculations these reductions use symmetry only at the reference orbit. The competing 24 vectors are arbitrary.

## 3. A uniqueness region from the stationary equations

Let $`X`$ be the exact octahedral orbit in [the candidate proof](#2-the-octahedral-orbit-and-optimal-alignment). For a labelled unit tuple $`Y`$ write

```math
D=\min_{A\in O(3)}\sum_i|A y_i-x_i|^2,\qquad
 \delta^2=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2.
```

**Stationary theorem.** Suppose $`Y`$ is stationary for the Coulomb energy and $`y_i\cdot y_j\le0.811`$ for distinct labels. Either $`\sqrt D\le0.37`$ or $`\delta\le1.04`$ implies

```math
E(Y)-E(X)\ \ge\ 0.00004 D\ \ge\ 0.000002\delta^2.
```

### A projected force with a scalar remainder

Use an optimal orthogonal alignment and the notation of [the local comparison](#2-the-octahedral-orbit-and-optimal-alignment). Put $`d_i=y_i-x_i`$, $`D_i=|d_i|^2`$, $`D_\bullet=(D_i)_i`$. In the moving orthonormal frames at $`X`$, $`d`$ has 72 scalar coordinates. Let

```math
Ud=(x_i\cdot d_i)_i=-D_\bullet/2,\qquad
 J=I-U^TU,\qquad Wd=\sum_i x_i\times d_i=0.
```

Here $`W d=0`$ follows from the symmetry of $`X^TY`$ at the optimal alignment. For a pair use

```math
\begin{aligned}
 s&=x_i\cdot x_j,& u&=\sqrt{2-2s},& a&=(D_i+D_j)/2,\\
 l&=L^Td=x_i\cdot(Jd)_j+x_j\cdot(Jd)_i,& q&=d^T Qd=d_i\cdot d_j-sa,\\
 z&=l/u^2,& w&=q/u^2,& t&=z+w.
\end{aligned}
```

In this section $`Q`$ is the symmetric matrix of the displayed quadratic form for the individual pair. We have $`y_i\cdot y_j=s+l+q`$ and $`v=|y_i-y_j|/u=\sqrt{1-2t}`$.

Test the force at $`y_i`$ on $`p_i=d_i-D_i y_i/2`$. This vector is tangent at $`y_i`$. Since $`p_i\cdot y_j+y_i\cdot p_j=l+2q-a(l+q)`$, stationarity gives

```math
0=\sum_{i<j}\frac{z+2w-at}{u v^3}.
```

Multiply the energy by $`1+2\gamma`$ and subtract $`\gamma`$ times this equation with $`\gamma=0.214`$. The term involving $`a`$ contributes at least $`\gamma at/u`$ because $`t/v^3\ge t`$.

For $`\sqrt D\le0.37`$ every pair satisfies

```math
|z|\le0.69,\qquad -0.24\le w\le0.04,\qquad t\le0.34.
```

Indeed $`|l|\le \sqrt D\|L\|`$ and $`-(1+s)a\le q\le(1-s)a`$. For the last inequality use either $`t\le(0.811-s)/u^2`$ or $`uv\ge u-\sqrt{2D}`$. The checker verifies the needed inequalities for the 23 pairs from one vertex. All others are their translates and these bounds use only the total $`D`$ and the product ceiling.

On this region the following scalar inequality holds.

```math
\begin{aligned}
 \frac{1+2\gamma}{v}-\gamma\frac{z+2w}{v^3}
 &\ge 1+2\gamma+(1+\gamma)z+w+\tfrac32 z^2\\
 &\quad +(1-\gamma)(3zw+\tfrac52 z^3)
       +0.38w^2+3.35z^2w+1.15z^4 .
\end{aligned}
```

For verification call the right side $`P`$ and set $`N=(1+2\gamma)(1-2t)-\gamma(t+w)>0`$. The polynomial $`10^6(N^2-(1-2t)^3 P^2)`$ is nonnegative by 169 leaves of bivariate Bernstein subdivision. Nonnegative coefficients suffice by the convex hull property. A box strictly above $`t=0.34`$ need not be checked. On the central box $`|z|,|w|\le0.01`$ split the same polynomial as $`z^4 A+z^2wB+w^2 C`$ by assigning each monomial to the last applicable term, in order of increasing power of $`w`$. Constant terms minus absolute tails give $`A>0`$ and $`4AC>B^2`$. The computation in `scalar.py` uses integer coefficients after scaling each initial axis by $`n!100^n`$ at its degree $`n`$ and clearing the factors of two at each subdivision.

### A quartic lower bound on the displacement

Use the matrices

```math
H=\sum_{i<j}\left(u^{-3}Q+\tfrac32 u^{-5}LL^T\right),\quad
 B=JHJ+7U^TU+W^TW,\quad M=7I-UHU^T.
```

Define the symmetric cubic $`C`$ by

```math
C[d]=\sum_{i<j}\left(3u^{-5}lq+\tfrac52 u^{-7}l^3\right)-D_\bullet^T UHJd.
```

For each pair put $`Z=l^2/u^2`$. Define a quartic

```math
R[d]=\sum_{i<j}u^{-5}
 \big(0.38q^2+3.35Zq+1.15Z^2+\gamma u^2 a q\big)
 -\tfrac14 D_\bullet^T M D_\bullet .
```

Then the comparison is

```math
(1+2\gamma)(E(Y)-E(X))\ge d^TBd+(1-\gamma)C[d]+R[d].
```

To see the cancellation, stationarity at $`X`$ gives $`\sum u^{-3}l=0`$ and

```math
\sum u^{-3} a l = D_\bullet^T U H Jd .
```

For the latter identity the terms proportional to $`D_i x_j\cdot (Jd)_i`$ vanish after summing at $`i`$. The remaining cross terms are exactly the $`Q`$ contribution to the right side, and $`UL=0`$. Expanding $`d=Jd-U^TD_\bullet/2`$ gives

```math
d^THd=d^TBd-D_\bullet^TUHJd-\tfrac14D_\bullet^T M D_\bullet .
```

Consequently the $`\gamma a z/u`$ term from the force changes the coefficient of the entire cubic to $`1-\gamma`$.

The proof of positivity below uses $`r=0.37`$, $`\alpha=0.55`$ and the matrix in `gram.xz`. It gives a gain at least $`0.00004(1+2\gamma)D`$. For the Gram radius, the alignment inequalities in the local proof give $`D\le3\delta^2/8`$ and $`2\delta^2\ge16D-D^2`$. At $`\delta\le1.04`$ the first bound gives $`D<1`$ and the second gives $`D<0.37^2`$ since $`16D-D^2`$ is increasing on $`[0,1]`$ and $`16(.37)^2-(.37)^4>2(1.04)^2`$. Conversely $`\sqrt2\delta\le(2\sqrt8+0.37)\sqrt D`$ on this position ball, so $`\delta^2\le19D`$. This proves the claimed growth estimates.

### Checking the quartic witness

For the stationary comparison set $`C_0=(1-\gamma)C`$. For this application $`B\succ0`$ is checked directly. Introduce a scalar $`u_0`$ and the homogeneous quartic

```math
F(d,u_0)=(1-\alpha)u_0^2 d^TBd+
 r u_0 C_0[d]+\alpha D d^TBd+r^2 R[d].
```

At $`u_0=r`$, the difference between $`r^2(d^TBd+C_0[d]+R[d])`$ and $`F(d,r)`$ is $`\alpha(r^2-D)d^TBd\ge0`$. It suffices to prove a lower bound for $`F`$.

#### Coefficients and rounding

Let $`b`$ have the 72 entries $`u_0d_i`$, then the 2628 entries $`(2-\mathbf{1}_{i=j})d_i d_j`$ with $`i\le j`$. Indices now refer to scalar moving-frame coordinates. The file supplies an integer symmetric matrix $`Z_0`$ with scale $`L_0=2^{27}`$. The checker verifies

```math
Z_0\succ 16384I,
```

and bounds each fully symmetrized tensor coefficient of $`F-b^TZ_0b/L_0`$ in absolute value by $`2/L_0`$. To see the coefficient convention, in units of $`1/L_0`$ the three kinds of coefficients of the supplied matrix are

```math
\begin{aligned}
 & (Z_0)_{a,b},\\
 & \tfrac23\big((Z_0)_{a,bc}+(Z_0)_{b,ac}+(Z_0)_{c,ab}\big),\\
 & \tfrac13\big((Z_0)_{ab,cd}+(Z_0)_{ac,bd}+(Z_0)_{ad,bc}\big).
\end{aligned}
```

The indices of each tensor run over *ordered* scalar tuples in its polynomial expansion. Any pair indexing the matrix is sorted.

Since $`\|d\|_1\le\sqrt{72D}`$ and $`72^{3/2}<612`$, the absolute residual is bounded by

```math
\frac{2}{L_0}\big((72+306)u_0^2D+(72^2+306)D^2\big).
```

Here $`2|u_0|D^{3/2}\le u_0^2D+D^2`$. Also $`b^Tb\ge u_0^2D+D^2`$. Subtracting these losses gives

```math
F(d,u_0)\ge 0.00004(1+2\gamma)u_0^2D+0.00004D^2 .
```

To assemble the quartic for a pair let $`Q`$ denote its quadratic matrix, $`Z_*=LL^T/u^2`$, and $`I_{ij}`$ the coordinate projector onto the six scalar coordinates of the two vertices. Set $`A=.38Q+3.35Z_*+\tfrac12\gamma u^2 I_{ij}`$. The pair contribution before symmetrization is $`r^2u^{-5}(Q\otimes A+1.15Z_*\otimes Z_*)`$. Symmetrizing first exchanges the two factors, then averages over the three pairings. A coefficient supported at a single vertex includes all pairs incident to it. This accounts for the multiplicities used in the code.

The necessary coefficients are evaluated with the integer ball operations from the candidate proof. In particular `verify.py` reuses its $`H`$ and $`C`$ calculation and adjusts the two quadratic penalties. The quartic pair contributions are supported on just two vertices each.

#### Symmetry and positivity

The reference moving frames turn the left action of the 24 rotations on labels into pure permutations of the 72 coordinates, and hence permutations of $`b`$. The compressed file contains 126 row representatives, each of length 2700, in little-endian signed 32-bit integers. `symmetry.py` expands every image, checks agreement at repeated rows and checks symmetry. This proves invariance under the full action. For the tensor comparison it therefore suffices to put the first scalar coordinate at the first vertex and sort the remaining indices. No constraint is imposed on the symmetry of $`d`$.

For the positive matrix test first use the subgroup of diagonal sign changes of determinant one. These commuting orthogonal involutions split the space into four mutually orthogonal common eigenspaces. Their characters are the constant 1 and the three coordinate signs. The three nontrivial spaces are carried into each other by coordinate cycles, so testing the constant character and the third coordinate sign suffices. The rotation $`(x,y,z)\mapsto(y,x,-z)`$ preserves each of these two spaces and splits it further into its two eigenspaces.

Equivalently, take the eight rotations $`H`$ preserving the unoriented third axis. The four tests correspond to the four characters given by either the constant or the third-axis sign, multiplied by either the constant or the sign of the permutation of the first two axes. For each character $`\chi`$ form $`\sum_{g\in H}\chi(g)g e_i`$ for one representative per coordinate orbit of $`b`$. Nonzero vectors from distinct orbits have disjoint support and span that character space by projection. The resulting block dimensions are 360, 342, 324 and 342. The checker subtracts the claimed margin times the squared basis norms on their diagonals.

All remaining matrix tests use one of two elementary procedures. The small interval matrices use the elimination in `local/check.py`. For integer matrices process a positive pivot $`p`$ with column $`v`$ and remaining block $`A`$ of order $`k`$. Replace $`A`$ by

```math
A-\lfloor vv^T/p\rfloor-(k+1)I
```

with entrywise floors. The true Schur complement dominates this matrix because the symmetric matrix of fractional parts has norm at most $`k`$. Positive pivots to the end suffice by induction.

The numerical search only supplied the matrices. It started with a Gram representation of $`F`$ in an eigenbasis of $`B`$, then corrected negative eigenvalues using changes whose fully symmetrized cubic and quartic tensors vanish. The proof uses the enclosed coefficients and integer positivity tests alone.

## 4. Pair separation

For unordered Coulomb energy on the unit sphere let $`f(t)=(2-2t)^{-1/2}`$ and $`U=223.347074052`$. **Every stationary configuration with $`E\le U`$ has $`t_{ij}<.811`$ for distinct labels.** Run `python3 -B check.py 24` in this directory.

A minimizer exists by compactness, with infinite energy at collisions. Normalize each of the 24 integer triples in [`p24.json`](../Certificates/pair/p24.json). Rounding the square-root denominator of the product down for nonnegative dot products and up otherwise gives upper bounds on all 276 products. Integer square roots then give

```math
E_{\min}<223.3470740518051176<U.
```

Every minimum is therefore collision free. Its tangent forces vanish,

```math
G_i=\sum_{j\ne i} f'(t_{ij})(x_j-t_{ij}x_i)=0,\qquad f'=f^3.
```

The first polynomial $`h=\sum h_\ell P_\ell`$ in [`cert24.json`](../Certificates/pair/cert24.json) satisfies $`h\le f`$ on $`[-1,1)`$, $`h_\ell\ge0`$ for $`\ell>0`$, and $`h+g\le f`$ for $`t\ge.87`$. The Legendre addition formula implies
$`E\ge276h_0-12\sum_{\ell>0}h_\ell+g>U`$
if any such pair exists. The comparison is polynomial after multiplication by the chord. The gain-free polynomial will also be used for completion.

### Sharpening by the opening force

The following is the marked-pair method of the [16-point proof](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/stationary), with the interpolation used in [section 2 at 18 points](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md).

Mark $`X,Y`$ of product $`t`$. For each of the 22 others $`z`$ put $`u=X\cdot z`$, $`v=Y\cdot z`$. Projecting their two anchor force equations onto one another's directions gives

```math
(1+t)f(t)+\sum_z R_z=0,\quad R_z=(v-tu)f'(u)+(u-tv)f'(v).
```

Use axes along $`X+Y,X-Y`$ and their normal. Put $`p=(1+t)/2,q=(1-t)/2`$ so that the coordinates of $`z`$ are $`\alpha=(u+v)/(2\sqrt p),\beta=(u-v)/(2\sqrt q),\gamma`$.
In the real addition formula the cosine harmonics

```math
\psi_{\ell k}=P_\ell^{(k)}(\alpha)\operatorname{Re}(\beta+i\gamma)^k
```

have coefficients $`1/n_{\ell k}`$ where $`n_{\ell k}=(\ell+k)!/((1+\mathbf{1}_{k>0})(\ell-k)!)`$. The superscript means differentiation. Keep even $`k`$ with $`h_\ell>0`$. A new minorant $`h`$ applies to interactions of the other points. Completing the corresponding squares with the witness weights gives their energy at least

```math
231h_0-11\sum_{\ell>0}h_\ell+\sum_z L_z-C,\quad
 L_z=\sum w_{\ell k}p^{\ell/2}q^{k/2}\psi_{\ell k},\quad
 C=\sum\frac{n_{\ell k}w_{\ell k}^2 p^\ell q^k}{2h_\ell}.
```

Indeed $`h_\ell s^2/(2n)\ge ws-nw^2/(2h_\ell)`$ for a shifted coefficient $`w`$. Thus $`E-U`$ dominates the mean over the 22 choices of $`z`$ of

```math
(1+c(1+t)) f(t)+231h_0-11\sum_{\ell>0}h_\ell-C-U
 +22(f(u)+f(v)+L_z+cR_z).
```

Each band uses a convex combination of two whole inequalities, with weights proportional to the distances from the opposite endpoints. The multipliers $`c\ge-1/2`$ make the first factor nonnegative. Replace $`f(t)`$ by a cubic lower Taylor polynomial at the left endpoint and round its positive prefactor down. The even orders remove radicals from $`L_z`$. Multiply by the positive cubed chords of the other two products. Exact tensor Bernstein coefficients in the two chords and $`t`$ prove positivity. The checker may discard a box violating $`(u\pm v)^2\le 2\pm 2t`$ throughout. Each pass uses the preceding bound for all third points.

| Excluded products | Degree of the minorants | Rectangles |
|---|---:|---:|
| $`[.845,.87]`$ | 10 | 384 |
| $`[.82,.845]`$ | 11 | 340 |
| $`[.811,.82]`$ | 13 | 639 |

The total is 1,363. No geometric or combinatorial classification is needed here.

## 5. Covering and the hull edge interval

Write $`f(t)=(2-2t)^{-1/2}`$ and $`E=\sum_{i<j}f(x_i\cdot x_j)`$ for 24 unit vectors. Assume stationarity, $`E\le U=223.347074052`$, and the separation bound $`t_{ij}<b=.811`$ proved in the sibling pair directory.

**Result.** Every unit vector $`y`$ has at least one point with $`y\cdot x_i>c=.84`$. The convex hull contains the ball of radius $`c`$ in its interior. Its edges, including any diagonals added to triangulate its faces, have products strictly greater than $`2c^2-1=.4112`$. Every hull vertex has degree at least four.

The two input files are verified by [the occupancy program](../Certificates/moments/check_occ.py) with the common Bernstein checker.

### A pair inequality around an arbitrary center

Take $`n=24`$ ordinary points and a unit vector $`y`$. For an ordinary pair $`x,z`$ put $`u=y\cdot x`$, $`v=y\cdot z`$, $`t=x\cdot z`$. Write $`\eta(x)`$ for the complex coordinate of the projection of $`x`$ on $`y^\perp`$ in any orthonormal frame. Let $`p=1-u^2`$, $`q=1-v^2`$, $`s=t-uv`$ and

```math
Q_0=1,\quad Q_1=s,\quad Q_k=2sQ_{k-1}-pqQ_{k-2}.
```

These are the real parts of $`(\overline{\eta(x)}\eta(z))^k`$. The Gram determinant is $`D=pq-s^2\ge0`$.

For an upper endpoint $`d`$ define $`w(u)=(2u+1-d)/(1+d)`$, and let $`\phi_k(u)`$ be the column of Chebyshev polynomials starting at order zero evaluated at $`w(u)`$, with length given by the size of matrix $`G_k`$. Set $`K_k(u,v)=\phi_k(u)^TG_k\phi_k(v)`$. The JSON arrays G encode rational factors multiplied by den. The checker forms each matrix as the product of its factor with the transpose, divided by den squared. All other coefficient arrays are divided by den. For nonnegative $`z_\ell`$ let

```math
A_n(u,v,t)=\sum_k\left[2Q_k K_k(u,v)+\frac{p^k K_k(u,u)+q^k K_k(v,v)}{n-1}\right]
+\sum_{\ell\ge1} z_\ell\left(P_\ell(t)+\frac1{n-1}\right).
```

Here $`P_\ell`$ denotes the Legendre polynomial with $`P_\ell(1)=1`$. Summing the $`k`$ term over ordinary pairs gives the nonnegative quadratic form of $`G_k`$ on $`\sum_x\eta(x)^k\phi_k(y\cdot x)`$. The Legendre terms sum to half of the corresponding nonnegative ordered-pair sums, diagonals included.

Let $`F`$ be the polynomial with the file's F coefficients in the Chebyshev basis at $`w(u)`$. Define

```math
J_n(u,v,t)= f(t)+ f'(t)\big((v-tu)F(u)+(u-tv)F(v)\big)-A_n(u,v,t).
```

Stationarity gives $`\sum_{z\ne x}f'(x\cdot z)(z-(x\cdot z)x)=0`$. Taking the dot product with $`F(y\cdot x)y`$ and summing over ordinary points explains the force terms.

### Counting points in a cap

Fix a unit $`y`$ and write $`M_a`$ for the number of products $`u=y\cdot x`$ strictly greater than $`a`$. Assume every product is at most $`d`$. For a pair put $`i=\mathbf{1}_{u>a}`$, $`j=\mathbf{1}_{v>a}`$. With a nonnegative rational $`\lambda`$ encoded by charge divided by den, each file proves

```math
J_{24}(u,v,t)+\lambda\sigma\left(i+j-\frac{m}{12}\right)>\frac{U}{276}.
```

The added term sums to $`23\lambda\sigma(M_a-m)`$. The force terms sum to zero. Since $`A_{24}`$ has nonnegative sum, any case with $`\sigma(M_a-m)\le0`$ contradicts $`E\le U`$.

| File | $`a`$ | $`d`$ | $`m`$ | $`\sigma`$ | Excluded case |
|---|---:|---:|---:|---:|---|
| occupancy4.json | .71 | .84 | 4 | 1 | $`M_{.71}\le4`$ |
| occupancy5.json | .71 | .84 | 5 | $`-1`$ | $`M_{.71}\ge5`$ |

The first two cases exhaust the possibilities under an empty open cap at $`.84`$.

### Hull geometry

The support-function description of a convex body gives the asserted interior ball. A face normal has product above $`c`$ with every corner of the face. For any two of them the same normal has product above $`c`$ with their midpoint. Its squared norm is $`(1+t)/2`$, proving the edge bound.

Every point is a vertex by the strict convexity of the unit ball. Suppose a vertex $`P`$ has only three neighbors $`Y_i`$. Write $`u_i=P\cdot Y_i`$, $`R(u)=\sqrt{(1+u)/(1-u)}`$ and $`H=c/\sqrt{1-c^2}`$. The tangent plane at $`P`$ contains the projected directions of these three neighbors. They surround zero strictly since the cone at $`P`$ generated by the three edge vectors contains the direction $`-P`$ in its interior. Thus each successive angular gap is strictly less than $`\pi`$ and the three gaps add to $`2\pi`$.

For each adjacent pair let the common outward face normal be $`sP+\sqrt{1-s^2}\nu`$, where $`\nu`$ is a tangent unit vector and $`s>c`$. Equality of the supporting products at $`P`$ and $`Y_i`$ gives

```math
\nu\cdot\frac{Y_i-u_iP}{1-u_i}=\frac{s}{\sqrt{1-s^2}}>H.
```

Thus the gap is less than $`\delta(u_i)+\delta(u_j)`$ where $`\delta(u)=\arccos(H/R(u))`$. Summation shows $`\sum_i\delta(u_i)>\pi`$.

But $`c^2(5-3b)>1+b`$ by direct rational arithmetic. Equivalently $`H/R(b)>1/2`$, so each $`\delta(u_i)<\pi/3`$. This contradiction proves the minimum degree bound.

### Exact polynomial checks

For each of the two product intervals $`[-1,.35]`$ and $`[.35,.811]`$, the radial arrays provide polynomials $`h,g`$ in the Chebyshev basis of the rescaled interval. With $`\epsilon=10^{-7}`$, univariate rational Bernstein tests in the chord $`r=\sqrt{2-2t}`$ check

```math
1-r(h-\epsilon)\ge0,\quad 1-r^3(g-\epsilon)\ge0,\quad r^3(g+\epsilon)-1\ge0.
```

Using $`h-\epsilon`$ for $`f`$ and $`g`$ for $`f'`$ costs at most an additional $`2\epsilon\sum_i |F_i|`$ for the force terms because $`|v-tu|,|u-tv|\le1`$. The two type intervals $`[-1,a]`$ and $`[a,d]`$ are closed. The checker verifies both assignments at the interface, and swaps the two points by symmetry to leave three unordered cases.

The resulting polynomial subtracts $`U/276+10^{-7}`$. The shared verifier converts to rational Bernstein coefficients, rounds the polynomial down and $`D`$ up, and subdivides. On each accepted box a nonnegative rational multiple of the rounded determinant is a coefficientwise lower bound for the rounded polynomial, possibly after adding the reported loss. The checker requires this loss to be smaller than $`10^{-7}`$. Each variable has degree at most 24.

## 6. Counting triangles in the threshold graph

The common hypotheses are stationarity and $`t_{ij}\le .811`$ for all distinct labels. The energy ceiling $`U=223.347074052`$ is used for the consequences.

### Exact identity

Let $`N=24,M=N-2=22,C=\binom{24}3=2024`$. For a chosen threshold $`a`$ let $`m,T,W`$ count edges, graph triangles and unordered wedges, so $`W=\sum_i\binom{d_i}2`$. The edge convention here is $`t\ge a`$. Both interval tests include equality. At each root $`i`$, use an orthonormal tangent frame and let $`\zeta_i(j)`$ be the complex coordinate of the tangent projection of $`x_j`$. Its modulus squared is $`1-t_{ij}^2`$.

Let $`B_k(u)`$ denote the column of first-kind Chebyshev polynomials on the linearly rescaled product interval, in its corresponding block, zero in the other block. The numbers of coordinates are given by `noncontact` and the remaining number of rows of the corresponding `roots` matrix. Let $`G_k`$ be that matrix times its transpose after division of the factor by $`2^{\mathrm{scale}}`$. Set

```math
R_i=\sum_k\left\|\sum_{j\ne i}\zeta_i(j)^k B_k(t_{ij})\right\|_{G_k}^2,\qquad
 \|v\|_G^2=v^*Gv .
```

For two sides $`u,v`$ at a root and opposite product $`w`$, set $`Q_0=1`$, $`Q_1=w-uv`$ and

```math
Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1},\quad
 K(u,v,w)=\sum_k Q_k B_k(u)^TG_k B_k(v).
```

These are the real parts of powers of the complex products of projections. $`K(u,u,1)`$ gives a diagonal term.

The dyadic constants are $`c`$, the four coefficients $`(A,B,C_1,D)`$ of `linear`, the polynomial $`F`$ of `st` on each side and nonnegative $`z_\ell`$ obtained by squaring the rescaled `zonal` entries. For a triple with $`j`$ contact edges set

```math
\begin{aligned}
 L&=-c+Aj/M+B\mathbf{1}_{j=3}+C_1\binom j2+D/C\\
 &+\sum_{\mathrm{cyc}}\Bigg[
 \frac{(1+(1+u)F(u))f(u)-2K(u,u,1)-2\sum_{\ell\ge1}z_\ell P_\ell(u)}{M}\\
 &\qquad -2K(u,v,w)+(w-uv)(F(u)f'(v)+F(v)f'(u))\Bigg].
\end{aligned}
```

Each pair occurs in $`M`$ triples. Each wedge is counted once. The $`F`$ terms sum to zero by dotting the tangent force with $`\sum_{j\ne i}F(t_{ij})x_j`$ at each root. The diagonal uses $`(1-u^2)f'(u)=(1+u)f(u)/2`$. Hence, with $`S_\ell=\sum_{i,j}P_\ell(t_{ij})\ge0`$,

```math
E+Am+BT+C_1 W+D=Cc-24\sum z_\ell+
 \sum_{\triangle} L+\sum_i R_i+\sum_\ell z_\ell S_\ell. \tag{1}
```

This is the rooted positivity argument used in [the 18-point proof](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md), with new 24-point data. General background is in [Cohn and Woo](https://arxiv.org/abs/1103.0485).

### Threshold graph

[`h54.json`](../Certificates/bounds/h54.json) gives $`H=T-2m+88\le0`$ at $`.54`$. Here $`B<0`$. If $`H\ge1`$ then $`T\ge2m-87`$. We bound the rounding losses before concluding. At any vertex the pairs of its neighbors have azimuth cosine bounded above by

```math
\max_{u,v\in\{a,.811\}}\frac{.811-uv}{\sqrt{(1-u^2)(1-v^2)}}<161/200<\cos(\pi/5).
```

The maximum occurs at corners since the derivative in $`u`$ has the sign of $`.811u-v`$. Thus $`d_i\le9`$, $`m\le108`$, $`W\le864`$. At most $`W`$ triples have exactly two edges. Put $`e'=\max(e_0,e_1,e_3)`$. With
$`B'=2024c-24\sum z_\ell-D-2024e'-864(e_2-e')_+`$,
the hypothesis would force

```math
E\ge B'-108(A+2B)_++87B-864(C_1)_+> U+.0001405.
```

This proves the claim without any graph assumptions.

### Exact verification

On each of the product intervals, the checker verifies the lower approximation to $`(1+(1+u)F(u))f(u)`$ and the two-sided approximation to $`f'(u)`$ after multiplication by the chord or its cube. Errors are the dyadic `ep` and `er` fields. In a cross term the latter is multiplied by the sum of absolute Chebyshev coefficients since $`|w-uv|\le1`$. This gives a polynomial lower enclosure on the Gram domain. The test treats the four edge counts separately.

The Python code forms exact rational Bernstein tensors of degree at most 24 in each of the three scaled coordinates. [`bern.cpp`](../Certificates/bounds/ref/bern.cpp) receives the residual rounded down, and $`\Delta=1+2uvw-u^2-v^2-w^2`$ rounded up, each with a common positive scale. Certifying the first plus a recorded loss coefficientwise above a nonnegative multiple of the second proves the desired inequality on $`\Delta\ge0`$. The two scales need not agree. The multiplier can be different on each leaf. Midpoint averaging rounds the first tensor down and the second up. At depth 45 a further loss is charged if needed. The stored initial allowance is added back to each loss. No leaf is accepted by sampling.

Both inputs have magnitude at most $`2^{61}`$. Averaging preserves this bound. The running loss is at most $`2^{61}`$ since the negated minimum always suffices. Sums and differences fit signed 64-bit integers. Products in the comparisons are at most $`2^{123}`$, within the signed 128-bit range. C++20 defines right shifts of negative integers by flooring. All displayed decimals in replay output are informational. The decisions compare rationals.

## 7. Crossings and exposed edges

Let $`b=.811`$ and $`U=223.347074052`$. Work throughout with a stationary configuration of 24 distinct sites with energy at most $`U`$ and products below $`b`$. Every global minimizer has these properties by [the candidate](#2-the-octahedral-orbit-and-optimal-alignment) and [separation](#4-pair-separation).

The following are impossible for two interior-crossing minor arcs on four distinct sites, with products $`u,v`$.

* Both products at least $`.516`$ and $`u+v\ge1.056`$.
* Both products at least $`.521`$.
* Both products at least $`.509`$ and $`u+v\ge1.051`$.

The first assertion forces every pair with product at least $`.54`$ to be an exposed edge of the convex hull. The second can also be used to distinguish the diagonals inside a quadrilateral. The geometric reduction and the four-marked-point inequality are both given below.

### Crossing constraints

The table gives the constants in [the checker](../Certificates/dimer/proof/verify.py). The hypotheses in each row are $`u,v\ge a`$ and $`u+v\ge a+a_2`$. Put $`h=t_0^2`$ and $`p_i=(1+a_i)/2`$ for $`i=0,2`$, where $`a_0=a`$.

| $`a`$ | $`a_2`$ | $`p`$ | $`t_0`$ | $`c`$ | $`\lambda`$ | side floor $`S`$ | diagonal cap | verified energy exceeds |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| .516 | .54 | .7639 | .254 | .1106 | .874 | .571 | .736 | 223.38100256 |
| .521 | .521 | .7605 | .242 | .1163 | .882 | .552 | .730 | 223.34797196 |
| .509 | .542 | .7627 | .269 | .1094 | .863 | .563 | .744 | 223.35715897 |

At the crossing there are positively collinear convex combinations $`y,z`$ of the two pairs with weights $`(1\pm A)/2,(1\pm B)/2`$ respectively. Write $`X=A^2,Y=B^2,L=X+Y+XY`$, $`r=(1+u)/2,s=(1+v)/2`$. The four products $`s_i`$ between endpoints of different arcs give a weighted average

```math
F=y\cdot z=\sqrt{(r+(1-r)X)(s+(1-s)Y)}\le b.
```

Both norms are between $`\sqrt{p_0}`$ and $`b/\sqrt{p_0}`$. This gives the diagonal cap $`2b^2/p_0-1`$ rounded up. The more heavily weighted endpoint of the first arc has product with the crossing direction at most $`b/\sqrt{p_0}`$ by averaging against the second arc. Its square is

```math
\frac{(r+(1-r)|A|)^2}{r+(1-r)A^2}.
```

It is increasing in $`|A|`$ and $`r\ge 1/2`$ by differentiation. At $`p_0,t_0`$ this already exceeds $`b^2/p_0`$. Thus $`X,Y\le h`$.

Hold $`X,Y`$ fixed and decrease $`u,v`$ to the minimum sum keeping both at least $`a`$. The partial derivatives of $`4F`$ in $`u,v`$ are at least $`(1-h)p_0/b\ge\lambda`$, since the first is $`(1-X)\|z\|/\|y\|`$. On the resulting segment $`r+s=p_0+p_2`$, $`F^2`$ is a concave quadratic in $`r`$. Both endpoint values are at least

```math
p^2+p_0(1-p_2)(X+Y)+(1-p_0)(1-p_2)XY\ \ge\ (p+cL)^2.
```

Here $`p^2\le p_0p_2`$. The last step follows on expanding the square, using $`XY\le h(X+Y)/2`$ and $`L^2\le 2h(1+h/2)^2(X+Y)`$. Restoring the original products gives $`4F\ge 4p+4cL+\lambda(u+v-a-a_2)`$. In $`4F`$ the four weights differ from one by numbers summing to zero whose squared sum is $`4L`$. Apply Cauchy with $`Q=\sum_i(s_i-p)^2`$ and $`2\sqrt{LQ}\le4cL+Q/(4c)`$ to conclude

```math
G=\sum_i\left(s_i-p+\frac{(s_i-p)^2}{4c}\right)-\lambda(u+v-a-a_2)\ge0.
```

If a side were less than $`S`$, write $`d=(b-S)/4`$ and $`w=|A|+|B|`$. Then $`F<b-d(1-|A|)(1-|B|)`$. But $`0<d\le2c`$ gives

```math
d(1-|A|)(1-|B|)+c(X+Y)
 \ge d-dw+\frac{2c+d}{4}w^2\ge\frac{2cd}{2c+d}\ge b-p.
```

This contradicts $`F\ge p+cL`$.

### Energy check

Use two classes of sizes 4 and 20, marked and ordinary. The four sides S and two diagonals D use the table intervals. The 80 mixed pairs X and 190 ordinary pairs Y have products in $`[-1,b]`$. For triple types SSD, SXX, DXX, XXY, YYY the counts are $`4,80,40,760,1140`$. For each pair of type $`p`$ the number of incident triples of type $`T`$ equals $`m_{pT}=n_T\#_T(p)/n_p`$ by symmetry.

The [polynomial assembly](../Certificates/dimer/proof/general.py) subtracts $`\mu G+\sigma(u+v-a-a_2)`$ with nonnegative multipliers. It also subtracts nonnegative squares and adds zero force terms as follows.

* For Legendre degree $`\ell`$ subtract $`\sum_{i,j}(Z_\ell)_{c_i c_j}P_\ell(t_{ij})`$. These are nonnegative by the addition theorem and the Gram factors of the two-class matrices.
* At a root $`i`$, identify the tangent projection of $`x_j`$ with a complex number $`\zeta_j`$. For each order $`k`$, subtract the squared norm of the transformed sum of $`\zeta_j^k\phi_{ij}(t_{ij})`$ over $`j\ne i`$. The real radial vector uses Chebyshev degrees 0 through $`K_i-k`$. At orders through 5 append features on S,D at a marked root and X at an ordinary root. These use the scaled interval coordinate for $`k=0`$ and the indicator otherwise. The recorded matrices are Gram factors. For distinct neighbors with products $`t,s`$ to the root and $`w`$ to each other, the real part of $`(\bar\zeta_j\zeta_l)^k`$ obeys the recursion with first terms $`1,w-ts`$ and subsequent terms $`2(w-ts)R_{k-1}-(1-t^2)(1-s^2)R_{k-2}`$.
* Dot the vanishing tangent force at each root with $`\sum_{j\ne i}s_{ij}(t_{ij})\operatorname{proj}_{x_i^\perp}x_j`$. Its diagonal at that root adds $`s_{ij}(t)(1+t)f(t)/2`$ where $`f(t)=(2-2t)^{-1/2}`$. Its ordered mixed terms add $`s_{ij}(t)f'(s)(w-ts)`$. The stored lower polynomial for the adjusted radial cost, and two-sided polynomial for $`f'`$, are checked by multiplying by the chord and chord cubed respectively and applying rational Bernstein bounds. The force error allowance uses $`|w-ts|\le1`$ and the sum of absolute Chebyshev coefficients.

Distribute each remaining pair contribution among its triple types. One share is determined by subtracting all the others times their multiplicities and dividing by the remaining multiplicity. The overrides in [`verify.py`](../Certificates/dimer/proof/verify.py) replace the older crossing polynomial exactly in these shares. Each triple is bounded on its rectangular product domain subject to nonnegative Gram determinant. [The tensor code](../Certificates/dimer/proof/check.py) and [the Bernstein kernel](../Certificates/bounds/ref/bern.cpp) implement the same one-sided rounding and subdivision described in [the three-point proof](#6-counting-triangles-in-the-threshold-graph). The final lower bound is

```math
\sum_T n_T(C_T-\epsilon_T)-\sum_\ell(4(Z_\ell)_{11}+20(Z_\ell)_{22}).
```

All three bounds exceed $`U`$. Run [`replay.sh`](../Certificates/dimer/replay.sh) after building the common kernel.

### Every product at least .54 gives an exposed edge

For sites $`x,y`$ of product $`t\ge.54`$ write $`r=(1+t)/2\ge.77`$. Choose an orthonormal frame $`p,q,n`$ with $`x,y=\sqrt r\,p\pm\sqrt{1-r}\,q`$. Each other site has coordinates $`(u,v,w)`$ satisfying

```math
\sqrt r\,u+\sqrt{1-r}|v|<b.
```

If $`xy`$ is not exposed, no $`\lambda`$ satisfies $`u+\lambda w<\sqrt r`$ for all other sites. In particular some site has $`u\ge\sqrt r`$, so $`r<b`$. For such sites

```math
u^2+v^2\le u^2+\frac{(b-\sqrt r\,u)^2}{1-r}\le b^2/r<1 .
```

The middle expression increases on $`[\sqrt r,b/\sqrt r]`$. There is no blocker with $`w=0`$. The finite inconsistent system gives sites $`z,z'`$ on opposite sides, oriented with $`w_z>0`$, such that the largest values of $`(u-\sqrt r)/|w|`$ on those sides satisfy

```math
0\le h=\frac{u_z-\sqrt r}{|w_z|}\le\frac{b-r}{\sqrt{r-b^2}},
 \qquad \frac{u_{z'}-\sqrt r}{|w_{z'}|}\ge-h .
```

Both have scalar product at least $`\sqrt{r/(1+h^2)}`$ with the unit direction of $`p-hn`$. Consequently

```math
z\cdot z'\ge\frac{2r}{1+(b-r)^2/(r-b^2)}-1>.516 .
```

The right hand side is increasing on $`[.77,b]`$ and [`block.py`](../Certificates/dimer/proof/block.py) checks its left endpoint. The proper convex combination of $`z,z'`$ on $`w=0`$ has $`p`$ coordinate at least $`\sqrt r`$. Normalization strictly increases that coordinate and puts the intersection inside the short arc $`xy`$. This violates the mixed crossing bound, proving exposure even in the presence of flat facets.

## 8. Stereographic projection and weak edges

Write $`P Q`$ for the inner product of two unit vectors. Use
$`b=.811`$, $`c=.84`$, $`a=.54`$ and $`K_0=2b-1=.622`$.
The preceding sections give three facts for a global minimizer.

* Distinct products are strictly below $`b`$ by [the marked-pair check](../Certificates/pair/check.py).
* Every cap center has product above $`c`$ with some site by [the covering certificate](#5-covering-and-the-hull-edge-interval).
* On the graph of products at least $`a`$, with $`m`$ edges and $`T`$ triangles, $`H=T-2m+88\le0`$ by [the count test](../Verification/compact.log).

All terminating decimals in the arguments are exact.

### Stereographic coordinates

Covering puts the origin strictly inside the convex hull. Denote any triangulation of its polygonal faces by $`D`$. A face normal $`n`$ has common product above $`c`$ with its vertices. Two vertices on the face have product above $`2c^2-1=.4112`$, including every added diagonal.

At a pole $`P`$ project $`Y`$ to $`s_Y=(Y-uP)/(1-u)`$ in the tangent plane, where $`u=PY`$ and $`|s_Y|=R(u)=\sqrt{(1+u)/(1-u)}`$. Zero is interior to the projected convex hull. In fact there are strictly positive weights $`\lambda_Y`$ on all original sites with $`\sum \lambda_Y Y=0`$, since zero is interior to their full-dimensional convex hull. Project to $`P^\perp`$ to obtain $`\sum_{Y\ne P}\lambda_Y(1-PY)s_Y=0`$ with positive weights and spanning support. Thus a planar supporting line has positive offset. The extreme points of the projected planar convex hull are exactly the genuine hull neighbors of $`P`$. Indeed a supporting plane through $`P`$ with normal $`P+v`$, $`v\perp P`$, corresponds to the line $`v\cdot s=1`$. Every such support line is at distance greater than $`h=c/\sqrt{1-c^2}`$ from zero, by covering. The planar hull therefore contains the disk of radius $`h`$. Consecutive anchors have azimuth gap smaller than $`\pi`$. Added neighbors in a triangulated face can subdivide this gap. Since $`h>R(b)/2`$ by $`c^2>(1+b)/(5-3b)`$, each gap is below $`2\pi/3`$. Thus the hull has minimum degree four. The comparisons are checked by [`check_angles.py`](../Certificates/geometry/check_angles.py).

For a nonneighbor $`Q`$ with $`t=PQ\in(-1,1)`$, the ray through $`s_Q`$ meets a boundary segment joining two genuine neighbors at distance at least $`R(t)`$. For at least one endpoint $`Y`$,
$`s_Q\cdot s_Y\ge |s_Q|^2`$, equivalently $`u+d\ge1+t`$ with $`d=QY`$. In particular $`t<K_0`$. This applies also to omitted coplanar diagonals.

### The two opposite witnesses

Use the orthonormal frame along $`P+Q,P-Q,P\times Q`$. Write
$`p=(1+t)/2`$, $`q=1-p`$, and
```math
\alpha=(u+d)/(2\sqrt p),\qquad \beta=(u-d)/(2\sqrt q),\qquad
g=|\gamma|=\sqrt{1-\alpha^2-\beta^2}.
```
For a ray meeting the relative interior of the segment, the two endpoints lie on opposite sides in the third coordinate. Some positive convex combination of the original vectors has third coordinate zero and first coordinate at least $`\sqrt p`$. This follows by rescaling each planar segment weight by $`1/(1-u)`$ for its vertex and normalizing their sum. Indeed the condition $`s_Q\cdot s_Y\ge |s_Q|^2`$ is obtained by dividing $`u+d-1-t\ge0`$ by the positive number $`(1-u)(1-t)`$, so the rescaled weights give a nonnegative mean of $`u+d-1-t`$. Thus whenever a positive projection witness $`\alpha\ge\sqrt p`$ has $`g>0`$, both endpoints have $`g>0`$, and their slopes
$`L=(\alpha-\sqrt p)/g`$ sum to a nonnegative number. A ray hitting a single extreme point would give a positive projection witness with $`g=0`$.

### The matching property

The [crossing calculation](#7-crossings-and-exposed-edges) proves that each edge of the graph $`K`$ on products at least $`a`$ is an exposed edge of the hull and hence present in every triangulation $`D`$. By [the cone argument](#10-planar-restrictions-and-nonedge-intervals) every three-cycle in $`D`$ is facial. That argument uses the edge interval and minimum degree only. Let $`w_F`$ count the edges not in $`K`$ on a face $`F`$ of $`D`$. We have

```math
0\ge T-2m+88
 =2(66-m)-(44-T)
 =\sum_F(w_F-1)_+\ge0 .
```

Here $`m,T`$ are the numbers of edges and triangles of $`K`$. Thus each face has at most one edge with product below $`a`$. Equivalently such edges give a matching in the triangle dual. This reasoning includes any triangulation of a coplanar facet. For example, a polygonal facet with at least five vertices would admit a fan triangulation with two interior diagonals in the same triangle. Both diagonals are unexposed and thus have product below $`a`$, which is impossible.

### Degree and angle restrictions

At a vertex of $`D`$ project the consecutive neighbors stereographically from that vertex. Put a short spoke of product $`u<a`$ on the positive horizontal axis. Its two adjacent spokes have products at least $`a`$ by the matching property. If a neighboring spoke has product $`v`$ and azimuth gap $`\theta`$, its projected coordinates are $`(R(v)\cos\theta,\pm R(v)\sin\theta)`$. The segment between the two adjacent projected sites meets the positive or negative horizontal ray at an abscissa at most $`R(u)`$ by convexity. This includes the case that the short spoke subdivides a straight side. Hence the sum at the two sectors of this spoke of

```math
\frac{\cos\theta-R(u)/R(v)}{\sin\theta}
```

is nonpositive. This is the geometric input to the [three-class comparison](#9-the-upper-bound-on-vertex-degrees). It proves $`\deg_D\le7`$, hence also $`\deg_K\le7`$.

### Checking the nonedge estimate

Run `python3 geometry/check_nonedge.py`. Only its first test is required. Take a nonedge $`PQ`$ in $`D`$ with no common neighbors and suppose $`t\ge.31`$. For each genuine hull neighbor $`Y`$ of $`P`$, write $`u=PY,d=QY`$. Then $`(u,d)\le(b,K_0)`$ coordinatewise, since $`Y`$ cannot also be adjacent to $`Q`$. Reverse coordinates at the other end.

For each allowed rectangle, a positive projection witness has $`1+t\le u+d`$ and $`t\le u_{\max}+d_{\max}-1`$. The first corner test in `coverage` checks that every such witness has $`g>0`$. Use the two witnesses of $`P`$ and those of $`Q`$, always measuring the third coordinate in the same frame. The sum of the four slopes is nonnegative. One side therefore has a pair of witnesses with slope sum nonnegative. Swap $`P,Q`$ if necessary so the witness $`Y`$ at $`P`$ has nonnegative slope. Write $`e=PZ,f=QZ`$ for the other witness on that side. The two witnesses are distinct. A duplicate would be a common original neighbor.

For fixed $`t`$ let
```math
g_t(u,d)=\sqrt{1-(u+d)^2/(2+2t)-(u-d)^2/(2-2t)}.
```
It is concave on its disk in the projected coordinates. On a box $`T\le t\le H`$, $`U\le u+d\le V`$, $`F_0\le f\le G`$, the checker uses the corners of the polygon given by the two upper coordinate bounds and the sum interval. It verifies all corners are inside the disk and bounds $`g_t(u,d)`$ below by their least lower bound $`g_*`$. The slope sum gives
```math
e+f\ge 1+T-(V-1-T)\,g_t(e,f)/g_*.
```
Starting with $`g_t(e,f)\le1`$ gives $`e+f\ge L\ge0`$. This in turn gives
$`g_t(e,f)^2\le1-L^2/(2+2H)`$. When $`2F_0\ge L`$, the stronger upper estimate used is
```math
1-F_0^2-\frac{(L-(1+H)F_0)_+^2}{1-T^2}.
```
Indeed the excluded squared projection is $`f^2+(e-tf)^2/(1-t^2)`$, bounded below by $`f^2+(L-(1+t)f)_+^2/(1-t^2)`$. This latter function increases for $`f\ge L/2`$. Apply seven updates, retaining the best lower bound on $`e+f`$.

Finally relax the constraint $`f\ge F_0`$ and use the larger triangle cut out by $`e+f\ge L`$ and the two upper coordinate bounds. Since the witnesses are on the same side, their product equals
```math
\frac{(u+d)(e+f)}{2+2t}+\frac{(u-d)(e-f)}{2-2t}
 +g_t(u,d)g_t(e,f).
```
For fixed $`t`$ this is separately concave in the two projected points, so testing all pairs of corners suffices. The integer checker encloses all quantities outwards with scale $`10^7`$, including square roots. The products are above $`b`$ in every remaining box, a contradiction. It accepts 35 boxes for $`D`$. The [stronger comparison](#10-planar-restrictions-and-nonedge-intervals) then uses this preliminary bound to restrict both witness rectangles.

## 9. The upper bound on vertex degrees

This bound applies to **every** triangulation $`D`$ of the convex hull faces under the preceding separation, covering and matching results. It requires no graph catalogue. Its [witness](../Certificates/degree/degree.json) has 13 small matrices. Run `python -B degree/check.py` with python-flint. [Replay results](../Verification/compact.log) give the strict margin.

Fix a pole $`P`$ of degree $`d\ge8`$. Put $`r=23-d`$ and use three classes, the pole, its $`d`$ neighbors in cyclic order, and the $`r`$ other points, numbered 0, 1, 2. Call the $`d`$ consecutive pairs of neighbors rim pairs. For $`t=x_i\cdot x_j`$ define

```math
g_{ab}(t)=(2-2t)^{-1/2}-2\sum_{\ell=1}^{13}(Z_\ell)_{ab}P_\ell(t).
```

The matrices $`Z_\ell`$ are the stored factors times their transpose divided by the squared denominator. The addition formula, with the three class labels pulled back to all vertices, gives

```math
E\ge \sum_{i<j}g_{a_i a_j}(t_{ij})-
 \sum_\ell[(Z_\ell)_{00}+d(Z_\ell)_{11}+r(Z_\ell)_{22}].
```

The checker reads rational constants $`(B,A,F,M,C,D_0,E_0,V)`$ in that order. Univariate chord tests prove $`g_{02}\ge B`$ through $`.622`$ and $`g_{11}\ge C`$, $`g_{12}\ge D_0`$, $`g_{22}\ge E_0`$ through $`.811`$, all starting at $`-1`$. The pole nonedge bound uses the exposing vector $`P+x_j`$.

### Paying for the angles of the link

For consecutive neighbors $`Y,Z`$ set $`u=P\cdot Y`$, $`v=P\cdot Z`$, $`w=Y\cdot Z`$. All three products lie in $`[.4112,.811]`$ by covering and separation. By the matching theorem in [the geometry notes](#8-stereographic-projection-and-weak-edges), at most one is below $`.54`$. If either spoke is below $`.54`$, call it $`u`$. Put

```math
\Delta=(1-u^2)(1-v^2)-(w-uv)^2,\quad
 \theta=\arccos\frac{w-uv}{\sqrt{(1-u^2)(1-v^2)}}.
```

These are successive positive azimuth gaps below $`\pi`$. They sum to $`2\pi`$. With $`m=0`$ on a sector between retained spokes, and otherwise

```math
m=(M+V(u-.48))\frac{w-1-u+v}{\sqrt{\Delta}},
```

the two incident contributions at a short spoke sum to at most zero. To see this, project stereographically from $`P`$ as in the geometry notes. The point of radius $`R(u)`$ on its ray is on the boundary of the convex polygon, even if it is an added neighbor on a straight side. The segment between its predecessor and successor meets the horizontal line at abscissa at most $`R(u)`$. After division by the two positive heights this says that the sum of
$`(\cos\theta-R(u)/R(v))/\sin\theta`$ on the two sides is nonpositive. This is the displayed quotient before the common nonnegative multiplier. No short spoke is paired twice with the same sector.

The essential bound on each sector is

```math
\frac{g_{01}(u)+g_{01}(v)}2+g_{11}(w)+F\theta+m>A.
```

The test uses the two closed boxes
$`[.54,.811]^2\times[.4112,.811]`$ and $`[.4112,.54]\times[.54,.811]^2`$.
It sums over all cyclic sectors, so each spoke is charged once and the $`d`$ rim pairs are each charged once. It follows that

```math
E>dA-\frac{44}7 F+rB+\frac{d(d-3)}2C+drD_0+\binom r2 E_0-
 \sum_\ell[(Z_\ell)_{00}+d(Z_\ell)_{11}+r(Z_\ell)_{22}].
```

Here $`F\ge0`$ and $`2\pi<44/7`$. For every integer $`8\le d\le23`$ the right side exceeds $`223.347074052`$ by more than $`.001571`$.

### Arithmetic

The univariate proof uses exact rational Bernstein coefficients. For the two boxes, `axis` translates the Legendre polynomial at the midpoint and differentiates it there as a polynomial in the offset. The checker uses Arb balls with outward rounding and evaluates the function at the midpoint plus the sum of three first partial derivative enclosures multiplied by their interval offsets. This is the integrated gradient along the segment from the midpoint to each point of the box. A box can pass only if the Gram determinant and the resulting lower bound are strictly positive. Failure to resolve a box is an error. The two checks use 638 and 1,291 terminal boxes.

## 10. Planar restrictions and nonedge intervals

The exact checks and combinatorial generation here give a finite list of **24,796,229** graphs. Every triangulation of the hull of any global minimizer is isomorphic to one on the list. The argument does not assert that every graph on the list can occur. The 48-byte lines are standard graph6 including the terminating LF.

The input facts are [separation](#4-pair-separation), [covering](#5-covering-and-the-hull-edge-interval), [the threshold map and its matching property](#8-stereographic-projection-and-weak-edges), and [maximum degree seven](#9-the-upper-bound-on-vertex-degrees). Write $`D`$ for a triangulation of the convex hull faces, including any chosen diagonals. In cyclic order at every vertex, the neighboring points divide the tangent plane into sectors of total angle $`2\pi`$. For distinct products $`t`$ use
```math
 b=.811,\qquad c=.84,\qquad a=.54,\qquad l=2c^2-1=.4112.
```
All products are below $`b`$, and edges of $`D`$ have products above $`l`$. A face loses at most one edge on removing products below $`a`$. The starting degrees are 4 through 7. The [exposure proof](#7-crossings-and-exposed-edges) gives $`.54`$ as a strict upper bound on nonedges. The adjacent-degree-four test uses only $`.622`$. The next lemma requires just the edge interval, separation and minimum degree four. It may be applied before Section 8.

### No separating triangle

For a triangle of edges of $`D`$, the smaller spherical triangle is the set of normalized convex combinations of its vertices. If an additional site $`z`$ lies there, write $`z=w/\|w\|`$. If its product with one vertex were at most $`a`$, with corresponding convex weight $`x`$, then
```math
\|w\|^2\ge l+(1-l)\left(x^2+\frac{(1-x)^2}2\right)
> (ax+b(1-x))^2 \ge (z\cdot w)^2.
```
The middle difference is a positive quadratic with negative discriminant. Therefore $`z`$ has product above $`a`$ with all three corners. Each of the three subtriangles with apex $`z`$ is empty. Indeed the squared norm of any convex combination inside one of them is at least
```math
\min_{0\le x\le1}\left[x^2+2ax(1-x)+\frac{1+l}2(1-x)^2\right]
=\frac{(1+l)/2-a^2}{1+(1+l)/2-2a}>b^2.
```
A further site there would give a scalar product with that combination at most $`b`$ instead of its norm. Thus the bounded triangular disk contains exactly one interior vertex if nonempty. Every edge leaving that vertex must end at one of the three corners, forcing degree at most three. This contradicts the minimum degree. The inequalities are in [`geometry.py`](../Certificates/maps/geometry.py). In particular all triangles are facial, every edge has exactly two common neighbors, and all links are induced cycles. The drawing is simple and has more than four vertices, so there is no four-clique.

### No adjacent degree-four vertices

**Local combinatorics.** After applying the matching result of Section 8, suppose adjacent vertices $`P_1,P_2`$ both have degree four. Call the two common neighbors $`A_1,A_2`$ and let $`B_i`$ be the remaining neighbor of $`P_i`$. The cyclic link at $`P_i`$ is $`P_{3-i},A_1,B_i,A_2`$ up to direction. The six vertices are distinct, since a shared $`B`$ would be a third common neighbor. The $`A`$ pair is a nonedge by the link condition. The $`B`$ pair is also a nonedge. Otherwise the two triangles through that edge and $`A_1,A_2`$ would have to be facial and the resulting octahedron fills the sphere.

Use four classes $`P,A,B,O`$ of sizes $`2,2,2,18`$, where $`O`$ consists of all other vertices. Every marked nonedge below uses only the general $`.622`$ cap.

**Charged sectors.** The thirteen four-by-four matrices $`Z_\ell`$ are each the stored factor times its transpose divided by the squared denominator. Define
```math
g_{ij}(t)=(2-2t)^{-1/2}-2\sum_{\ell=1}^{13}(Z_\ell)_{ij}P_\ell(t).
```
The Legendre addition formula gives
```math
E\ge\sum_{x<y}g_{i(x)i(y)}(t_{xy})-
\sum_\ell [2(Z_\ell)_{PP}+2(Z_\ell)_{AA}+2(Z_\ell)_{BB}+18(Z_\ell)_{OO}].
```
Two faces of type 0 are $`P_1P_2A_j`$, with products $`(u,v,w)`$ of class types $`(PA,PA,PP)`$. Four faces of type 1 are $`P_iB_iA_j`$, with class types $`(PA,PB,AB)`$ in that order. Write $`\theta_u`$ for the spherical angle opposite $`u`$, and likewise for the other products. Write $`s(u)`$ for the sum of Chebyshev polynomials of indices 1 through 5 in $`(u-.6111)/.2`$ with the last five stored coefficients. At each face of type 0 bound the following expression below by the first coefficient $`C_0`$.
```math
\tfrac12(g_{PA}(u)+g_{PA}(v)+g_{PP}(w))
+s(u)+s(v)+F(\theta_u+\theta_v-\pi)
```
At each face of type 1 use the second coefficient $`C_1`$ to bound
```math
\tfrac12(g_{PA}(u)+g_{PB}(v))+g_{AB}(w)
-s(u)+F(\theta_w-\pi/2).
```
Every internal spoke receives total weight one, and so does every edge of the exterior quadrilateral. The four $`PA`$ transfers cancel one at a time. The angles sum to $`4\pi`$ since they are exactly the sectors at $`P_1`$ and $`P_2`$. Thus the terms involving the tenth coefficient $`F`$ cancel.

For the other pairs the next seven coefficients give scalar lower bounds, in this order.

| Class pair | $`PB`$ opposite | $`AA`$ | $`BB`$ | $`PO`$ | $`AO`$ | $`BO`$ | $`OO`$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Count | 2 | 1 | 1 | 36 | 36 | 36 | 153 |
| Product cap | .622 | .622 | .622 | .622 | .811 | .811 | .811 |

The resulting lower bound, including $`2C_0+4C_1`$ and deducting the diagonal trace, is strictly above $`223.347074052`$.

**Numerical verification.** [`check_twin.py`](../Certificates/maps/check_twin.py) reads [`twin.json`](../Certificates/maps/twin.json) and checks the scalar bounds by rational Bernstein coefficients after clearing a chord. For the sector comparisons it uses 106-bit Arb balls. The three closed products are in $`[l,b]`$, with at most one allowed below $`a`$. Type 0 has interchange symmetry of $`u,v`$. A necessary face condition is
```math
H=(1-c^2)\Delta-2c^2(1-u)(1-v)(1-w)\ge0,\quad
\Delta=1+2uvw-u^2-v^2-w^2.
```
The Gram matrix minus $`c^2\mathbf{1}\mathbf{1}^\top`$ is positive semidefinite by orthogonal projection away from the face normal. Its determinant is $`H`$.

Writing $`R`$ for the charged expression minus its bound, the checker proves $`R-\mu H>0`$ on a box, using either zero or a nonnegative midpoint multiplier $`\mu`$. It encloses the value at the center plus the sum of each partial derivative interval times its coordinate offset. The same test applied to $`H`$ can prove a box empty. For the angular derivatives with coefficients $`r_u,r_v,r_w`$ before multiplication by $`F`$, the formula used is
```math
\partial_u\sum r_i\theta_i=
\left[-r_u+\frac{r_v(w-uv)+r_w(v-uw)}{1-u^2}\right]/\sqrt{\Delta}.
```
The radial polynomials are translated to the center before interval evaluation. Every unresolved box is split at the midpoint. The cap excludes a box only on a strict negative upper bound. The [replay](../Verification/compact.log) uses 76 scalar pieces and 6,844 sector boxes. The energy margin exceeds $`.000749`$.

### Every induced four-cycle encloses a single vertex

All four vertices of such a cycle lie in an open hemisphere, because their sum has positive product with each. Central projection onto a plane in that hemisphere gives a simple polygon. Triangulate its bounded side by an interior diagonal. If the two adjacent side lengths of a spherical triangle are $`r,s<\pi/2`$, its area is at most
```math
2\arcsin(\tan(r/2)\tan(s/2))\le A(\cos r)+A(\cos s),\qquad
A(u)=\arcsin((1-u)/(1+u)).
```
Indeed for included angle $`\phi`$, half the area is the argument of $`1+\tan(r/2)\tan(s/2)e^{i\phi}`$ by the spherical excess formula. The maximum argument is the tangent angle of this circle as seen from zero. The second estimate follows termwise by the nonnegative Taylor coefficients of arcsine and the arithmetic-geometric mean inequality. The area of the bounded disk is therefore at most $`\sum A(t)`$ over the four boundary sides.

For every covered triangular face, [`geometry.py`](../Certificates/maps/geometry.py) proves the two strict lower bounds on its area
```math
 B=2\arctan\frac{\sqrt{\Delta}}{1+u+v+w}>.17,\qquad
 B>A(t)-.17
```
for each edge product $`t`$. It sorts the three products, uses the smallest in $`A`$, bounds $`\Delta`$ below by concavity in each argument and by $`H\ge0`$, and takes integer square roots rounded down. The elementary scalar inequalities are $`\arctan x\ge x-x^3/3`$ for $`0\le x\le1`$ and $`\arcsin r\le r+r^3/6+3r^5/(40(1-r^2))`$ for $`0\le r<1`$, since the remaining arcsine coefficients decrease. A triangle with $`H<0`$ throughout a box is irrelevant. The check terminates on 2,938 boxes.

A quadrilateral disk with $`i`$ interior vertices has $`2i+2`$ faces. Its four boundary faces are distinct because there is no chord. If $`i\ge3`$, those four faces alone have area greater than $`\sum A(t)-4(.17)`$ and the four or more remaining ones add more than $`4(.17)`$. This contradicts the area upper bound. If $`i=2`$, there are seven edges other than the boundary. The two interior vertices have total degree at least eight, forcing the edge between them and degree four at each. This contradicts the adjacent-degree-four comparison. There are no empty disks since the cycle is induced. Thus the bounded side is exactly the star of one degree-four vertex.

Conversely every degree-four link is such a cycle and the other side cannot also contain just one vertex at order 24. Hence the number of induced four-cycles equals $`n_4`$.

### Consequences for domains

For each pair let $`m`$ be its number of common $`D`$-neighbors. If a nonedge has two nonadjacent common neighbors, the induced four-cycle has a central degree-four vertex which is also a common neighbor. Those are all the common neighbors. A fourth would be nonadjacent to the center since its four neighbors are accounted for. The resulting new four-cycle would force a degree-four vertex adjacent to the center. This is impossible. Three pairwise adjacent common neighbors would form a four-clique with an endpoint. Consequently $`m\le3`$ on nonedges. For $`m=3`$ the two endpoints are opposite neighbors of a degree-four vertex. Its gaps are all below $`120`$ degrees by the covering argument, hence the smaller angle between the two spokes exceeds $`120`$ degrees. The product is below $`1.5b^2-.5=.4865815`$.

For $`m\ge2`$ an adjacent common pair $`X,Y`$ exists. Both $`P\cdot(X+Y)`$ and $`Q\cdot(X+Y)`$ exceed $`a+l`$ by the matching property on the two faces, giving $`t_{PQ}>(a+l)^2/(1+b)-1>-.501`$. For $`m=1`$ the lower bound is $`2l^2-1`$. The upper bounds $`t<.251`$ for $`m=0`$ and $`t<.486`$ for $`m=1`$ use the additional $`.54`$ crossing result as detailed below.

Exactly $`2n_4`$ nonedges have $`m=3`$. Counting adjacent common pairs across edges of $`D`$ gives $`N_2+2N_3=66`$. Counting all two-edge paths gives $`N_1+2N_2+3N_3+132=\sum_i\binom{d_i}2=300+n_4+n_7`$. The nonedge counts are
```math
 (N_0,N_1,N_2,N_3)=(108-n_4-n_7,\ 36+3n_4+n_7,\ 66-4n_4,\ 2n_4).
```

### The two tighter product bounds

Assume every product at least $`.54`$ is an edge of $`D`$. The proof uses [`span.py`](../Certificates/maps/span.py) and [`gaps.py`](../Certificates/maps/gaps.py). Gaps at a pole are below $`2\pi/3`$ by the stereographic support and covering argument. Call spokes of product at least $`a`$ retained and the rest short. Consecutive short spokes are impossible.

**A local angle charge.** At a short spoke of radial product $`x`$ consider the gap $`\theta`$ to a neighboring spoke with radial product $`y`$. Put $`R(x)=\sqrt{(1+x)/(1-x)}`$ and
```math
 m(\theta)=\frac{\cos\theta-R(x)/R(y)}{\sin\theta}.
```
The two $`m`$ values at the short spoke sum to at most zero. In stereographic coordinates take the short spoke along the positive horizontal ray. Its image lies on the boundary of the convex polygon. The segment between the preceding and following images intersects the horizontal axis no farther right than this image. Multiplication by the two positive unsigned heights gives the claim. It remains valid if a neighboring image is replaced by any image inside the polygon on the same side of the ray with angle below $`\pi`$.

For $`\lambda=.22`$ or $`.34`$, the quantity $`\theta+\lambda m(\theta)`$ is increasing from the separation limit $`\theta_0`$ up to $`2\pi/3`$. Indeed its derivative is $`1-\lambda(1-\rho\cos\theta)/\sin^2\theta`$, where $`\rho=R(x)/R(y)`$. The ranges below give $`1/2<\rho<2`$ and $`\cos\theta_0<.9`$. On $`[.5,.9]`$ the function $`(1-u^2)-.34(1-u/2)`$ is positive by concavity and its endpoint values. On $`[-.5,.5]`$ the bounds $`\sin^2\theta\ge.75`$ and $`1-\rho\cos\theta\le2`$ suffice. At the separation limit,
```math
 \cos\theta_0=\frac{b-xy}{\sqrt{(1-x^2)(1-y^2)}},
 \qquad
 m(\theta_0)=\frac{b-1-x+y}{\sqrt{1+2bxy-b^2-x^2-y^2}} .
```
The checker takes the largest cosine at a rectangle corner, since each partial derivative has sign $`bx-y`$ or $`by-x`$ and changes sign only from negative to positive in its own coordinate. It bounds $`\theta_0`$ below by $`r+r^3/24+3r^5/640`$ where $`r=\sqrt{2-2\cos\theta_0}`$, using the positive arcsine series. For the charge denominator it uses the minimum radicand at a corner if the numerator lower bound is negative and an interval upper bound otherwise. Every square root and division in `charge` is rounded outwards at scale $`10^8`$.

A retained-retained gap exceeds $`.711`$ by the cosine test. Any sector with a short spoke has gap above $`.45`$ since $`\cos\theta_0<.9<\cos(.45)`$. With two retained neighbors of a short spoke, the two sectors together exceed $`1.29`$ by the charge $`.22`$, since each charged term exceeds $`.645`$. If at least one of the retained neighbors has radial product at least $`.77`$, their sum exceeds $`1.387`$ by the charge $`.34`$. For this last bound `verify` uses the same $`x`$-interval for the two terms, minimizing independently over the remaining radii.

**Exactly one common neighbor.** Suppose $`PQ=t\ge.486`$ is a nonedge with unique common neighbor $`Y`$. By stereographic support at $`P`$ some neighbor of $`P`$ has the sum of its products with $`P,Q`$ at least $`1+t`$. Both exceed $`a`$ by separation. Thus this neighbor must be $`Y`$, and at $`Y`$ the two end spokes are retained. The two link paths between them each have at least three sectors. A path of length one gives the edge $`PQ`$ and length two another common neighbor.

Pair the two sectors bounding each internal short spoke. Each path then spans more than $`1.29+.711=2.001`$ radians. In fact both radial products must exceed $`.77`$. Otherwise the largest possible value of $`t`$ is at most $`.77b+\sqrt{(1-.77^2)(1-b^2)}\cos(2.001)<.486`$. With both end spokes above $`.77`$, any three-sector path has span above $`1.387+.711=2.098`$ by the stronger charge. Longer paths already exceed this. Therefore $`t\le b^2+(1-b^2)\cos(2.098)<.486`$, impossible. The checker uses the even Taylor upper bound of order twelve for these cosines.

**No common neighbor.** Suppose $`PQ=t\ge.251`$ is a nonedge with no common neighbors. We first prove that for *any* neighbor $`Y`$ of $`P`$, $`d=YQ<.487`$. Otherwise $`YQ`$ is a nonedge and has exactly two common neighbors $`X,Z`$. For zero common neighbors use the earlier $`.31`$ bound in [the geometry check](#8-stereographic-projection-and-weak-edges), for one use the preceding result, and for three use $`.4865815`$. The two common neighbors are adjacent, giving adjacent faces $`YXZ,QXZ`$.

The $`Q`$ ray at $`Y`$ lies strictly inside the sector from $`X`$ to $`Z`$. Indeed these four points lie in a common open hemisphere since all six products are positive. If the quadrilateral made by the two triangles were reflex or straight at $`X`$ or $`Z`$, then the two consecutive sectors there would sum to at least $`\pi`$ but less than $`4\pi/3`$. The smaller unsigned gap from $`Y`$ to $`Q`$ at that vertex would exceed $`2\pi/3`$, giving $`d<.4865815`$. At the other two vertices the sector is a single face angle. This proves strict convexity by central projection.

Follow the shorter path from the $`P`$ ray at $`Y`$ to the $`Q`$ ray, crossing one of the two bounding spokes, say $`X`$, immediately before $`Q`$. At least two full sectors precede $`X`$, because $`P`$ is neither equal nor adjacent to $`X`$ or $`Z`$. Denote the final partial angle by $`\theta`$. [`span.py`](../Certificates/maps/span.py) partitions $`d\in[.487,.54]`$. In each interval it computes the following lower bounds on the path length.

* If the $`X`$ spoke is retained it uses the separation bound on $`\theta`$ plus $`1.29`$ when the $`P`$ spoke is retained, or $`.45+.711`$ otherwise. To see the second sum, isolate the first sector at $`P`$, then pair sectors at every remaining short spoke.
* If the $`X`$ spoke is short, the preceding spoke is retained. The path up to that preceding spoke contributes at least $`.711`$ or $`.45`$ respectively. The next full sector and the final partial sector can be paired at $`X`$ by the segment argument above, using the actual $`Q`$ image. Their sum exceeds $`.645`$ plus the lower bound on $`\theta+.22m(\theta)`$ with the other argument in the current $`d`$ interval.

For a resulting common lower bound $`s`$, the product would be at most
$`Uh+\sqrt{(1-U^2)(1-h^2)}\cos s`$, where $`U`$ is $`b`$ or $`a`$ according to the $`P`$ spoke and $`h`$ is the upper endpoint of the $`d`$ interval. The cosine upper bound is negative and the displayed expression increases in the two radii. All 1,782 boxes give less than $`.251`$, impossible. This proves $`YQ<.487`$.

Finally use the two-witness cone calculation in [the earlier geometry check](#8-stereographic-projection-and-weak-edges). The projected witnesses now satisfy $`(PY,QY)\le(.811,.487)`$ at $`P`$ and the reversed bounds at $`Q`$. Since the witnesses cannot coincide, [`gaps.py`](../Certificates/maps/gaps.py) applies the identical same-side corner argument with this new rectangle and initial threshold $`.251`$. The 165 boxes exclude $`t\ge.251`$.

## 11. Exhaustive generation of the triangulations

At each order $`6\le n\le24`$ call a triangulation eligible if it is simple, every triangle is facial, and all degrees are 4 through 7. We use **only two inverse moves**. The first deletes a degree-four vertex and inserts a diagonal across the resulting square. The second contracts a suitable edge between two degree-five vertices. Both moves stay inside the degree bounds.

A triangulation in this class has induced cycles as links. In particular at order six it is the octahedron. If a degree-four vertex is present, let its link be $`a,b,c,d`$ in cyclic order. After deleting the vertex, either diagonal is admissible provided its endpoints have no common neighbor beyond the two other corners. Inserting that diagonal creates exactly its two incident triangles. The degree bound is preserved since each other corner was adjacent to all three of the deleted vertex and the two endpoints, and could have degree four only if it furnished an exterior common neighbor of the two endpoints. In detail, at a degree-four corner $`b`$ the fourth neighbor on its link would be adjacent to both $`a,c`$.

Both diagonals can fail only when two paths through extra common neighbors join alternating boundary vertices in the exterior disk. They must intersect, so their two internal vertices coincide. The four exterior triangles are then facial, and the graph is the octahedron. Hence at every larger order some such deletion is possible.

Suppose there is no degree-four vertex. Then there are at least 12 vertices of degree five by Euler. If no induced four-cycle exists, those vertices give at least 60 triangle incidences among at most 44 faces, so there is an edge with both endpoints of degree five. Otherwise choose a disk bounded by an induced four-cycle minimizing the number $`i`$ of interior vertices across all such disks on either side. Then $`1\le i\le10`$. Each boundary vertex has at least two interior neighbors. In fact if the only interior neighbor at $`b`$ were $`y`$, it would also be adjacent to both $`a,c`$ by the two boundary triangles. If $`yd`$ is absent, $`a,y,c,d`$ would be an induced four-cycle bounding a smaller disk. If present, the four triangles around $`y`$ fill the disk, giving degree four at $`y`$.

The disk triangulation satisfies
```math
\sum_{\mathrm{interior}}(6-d)+\sum_{\mathrm{boundary}}(4-d_{\mathrm{disk}})=6
```
by Euler, and the second sum is nonpositive. There are at least six degree-five interior vertices. They contribute at least 30 incidences among $`2i+2\le22`$ triangles, yielding an interior edge with both endpoints of degree five. Any induced four-cycle containing this edge must be inside the disk. To reach the exterior and return it would need at least two boundary vertices in addition to the two interior endpoints and an exterior vertex. An induced cycle entirely within the disk and using an interior vertex bounds a smaller disk, a contradiction.

Thus in either case there is a degree-five pair $`u,v`$ whose edge lies in no induced four-cycle. Contract it and merge each pair of edges to a common neighbor. The two common neighbors drop one degree each, hence stay at degree at least four. The new vertex has degree six. A new triangle unrelated to any old facial triangle would require an edge from an exclusive neighbor of $`u`$ to an exclusive neighbor of $`v`$, giving exactly a forbidden induced four-cycle. All triangles are therefore facial.

**Inverse generation.** The program starts at the octahedron. For each eligible parent it tries the following moves.

* Replace an edge by a degree-four vertex joined to both endpoints and their two common neighbors. Only the common neighbors gain degree. Neither can already have degree seven.
* Split a degree-six vertex along opposite link vertices. The two chosen vertices become common neighbors of a new edge. The two other link vertices on each arc go to their respective endpoint. This creates a pair of adjacent degree-five vertices. The chosen neighbors may not already have degree seven, and any degree-four vertices in the parent must be among these two. This last condition is valid because the second reduction is used only when there are no degree-four vertices in the child.

These are sphere triangulations with the required degrees. In the first move the only new triangles are those of the four sectors, since the two opposite vertices are nonadjacent by the absence of a four-clique. In the second the link is induced and the new triangles are exactly those in the split fan. This proves exhaustiveness without relying on an external planar generator.

### Exact labelling and pruning

[`census.cpp`](../Certificates/maps/census.cpp) uses one 32-bit adjacency mask per vertex. A rooted start is an ordered triangle. It determines a labelling by following each link in the direction fixed by two previously discovered consecutive neighbors. The three starting vertices have these ordered pairs fixed cyclically. A vertex newly reached in a link receives as its own pair the link center and the preceding neighbor. Every rooted word lists the degree of each vertex and the labels of its remaining neighbors in cyclic link order. The first two neighbors omitted at each vertex are reconstructed from the discovery rule. Thus words agree exactly when the position-by-position correspondence preserves adjacency and the ordered root.

When degree four is present, an admissible reduction is a pair consisting of the deleted vertex and the diagonal inserted. Its local score is the lexicographically ordered list of the two degrees losing one and then the two preserved degrees, each pair sorted in descending order. Only reductions maximizing this invariant are considered. For a tied reduction the ordered start is the deleted vertex, a higher-degree endpoint of its selected diagonal, and a higher-degree other corner. All ties are kept. When degree four is absent take all contractible degree-five pairs, both orders and each common neighbor. In either case use the lexicographically largest rooted word. Its initial triangle determines the reduction uniquely. Consequently the maximizing reductions form one orbit under automorphisms of the child.

A proposed child is visited only if its incoming reduction is in that maximizing orbit. Equally maximal words recover all nonidentity automorphisms by mapping like positions. The shortcut for a unique maximal degree-four reduction with asymmetric parent is safe since any automorphism fixes the deleted vertex and preserves the insertion edge on the parent. Conversely equally ranked roots giving the same word always supply actual automorphisms. At the octahedron the 47 nonidentity permutations preserving the three opposite pairs are listed directly.

At a parent each extension is tried only at the lexicographically least vertex data in its automorphism orbit. If two isomorphic children pass the reduction test, an isomorphism between them can be composed with an automorphism to preserve their incoming reductions. It descends to an isomorphism of their parents carrying the extension data, proving uniqueness by induction. For the split, the choice of which arc is assigned to the new label merely interchanges the endpoints.

The pruning uses only combinatorial comparisons. An [unfiltered count](../Verification/census.csv) gives 126,234,135 records at order 24. This diagnostic is independent of the argument for completeness.

### The final filters and output

For a degree-four insertion on the last step, both old endpoints retain their degrees. Neither may have degree four, and any adjacency among old degree-four vertices must be removed by raising one of the opposite corners. The early test in output mode is just this condition. The split creates a child with no degree-four vertices.

For the resulting graph the checker counts induced cycles by
```math
2I=\sum_{uv\text{ nonedge}}\binom{|N(u)\cap N(v)|}{2}-66 .
```
The subtracted adjacent common pairs occur exactly once for each edge across its two incident faces, since there is no four-clique. Each induced four-cycle contributes twice, once from each pair of opposite corners. The final output accepts exactly $`I=n_4`$ with no adjacent degree-four vertices.

The three parts select consecutive accepted nodes at order 19 modulo three, starting at index zero. Their descendants partition the canonical search. The graph6 encoder appends the adjacency bits of vertex $`i`$ to $`0,\ldots,i-1`$ in increasing $`i`$, packing six bits per character with offset 63. The digest file is [valid.log](../Certificates/maps/streams.sha256).

| Part | Graphs | Bytes |
|---|---:|---:|
| 0 | 7,126,779 | 342,085,392 |
| 1 | 10,257,469 | 492,358,512 |
| 2 | 7,411,981 | 355,775,088 |
| Total | 24,796,229 | 1,190,218,992 |

The octahedron is the only order-six parent. An ordered root gives a word of length $`\sum_v(d_v-1)=5n-12`$ bytes, below the allocated $`6\cdot24`$. There are at most $`8n`$ degree-four starts and at most $`4(3n-6)`$ starts for degree-five contractions. For $`n\le24`$ the implementation has room for all such starts and all ties. The traversed links are induced cycles, so an already followed edge has exactly one other incident triangle. Its third vertex is always defined.

The [driver](../Certificates/foundations.sh) generates the three lists, verifies their SHA-256 digests and submits each list in full to the next comparison. Hashes check reproducibility. The induction above gives coverage.

## 12. Area correction and harmonic elimination

**Result.** Starting with the 24,796,229 labelled representatives of the [triangulation census](#11-exhaustive-generation-of-the-triangulations), three shared formulas for positive semidefinite matrices leave 63,399 records. Five passes with individual matrices leave **156 records** in [the final graph6 file](../Certificates/area/pass4.g6). Every input graph omitted from that file has been excluded by a strict energy lower bound. Whether each remaining graph can be realized is a separate question.

### Premises and domains

For distinct unit vectors $`x_1,\ldots,x_{24}`$ put $`t_{ij}=x_i\cdot x_j`$, $`f(t)=(2-2t)^{-1/2}`$ and $`E=\sum_{i<j} f(t_{ij})`$. Test a putative global minimizer with

```math
E\le U=223.347074052.
```

Write $`D`$ for a triangulation of its convex hull faces, including any chosen diagonals of coplanar faces. Use the already established bounds

```math
b=.811,\qquad c=.84,\qquad l=2c^2-1=.4112,\qquad a=.54.
```

All products of distinct points are below $`b`$, every supporting face has height above $`c`$, all $`D`$-edges have products above $`l`$, and each of the 44 triangular faces has at most one edge with product below $`a`$. The origin lies strictly inside the hull. Radial projection gives a triangulation of the unit sphere with 66 edges. The premises are proved by the [separation](#4-pair-separation), [covering](#5-covering-and-the-hull-edge-interval) and [geometric reductions](#8-stereographic-projection-and-weak-edges).

We use the [pair bounds from the census](#10-planar-restrictions-and-nonedge-intervals), including the crossing input to the tighter bounds. In particular every product at least $`.54`$ is a $`D`$-edge. For a nonedge let $`m`$ count common $`D`$-neighbors. Then $`m\le3`$. The following intervals are closed supersets. The two upper bounds in the first two rows of the shared test are deliberately rounded out further.

| Pair | Shared interval | Individual interval |
|---|---|---|
| Nonedge, $`m=0`$ | $`[-1,.268]`$ | $`[-1,.251]`$ |
| Nonedge, $`m=1`$ | $`[L_1,.514]`$ | $`[-.662,.486]`$ |
| Nonedge, $`m=2`$ | $`[L_2,.54]`$ | $`[-.501,.54]`$ |
| Nonedge, $`m=3`$ | $`[L_3,.54]`$ | $`[-.501,.4866]`$ |
| Edge | $`[l,b]`$ | $`[l,b]`$ |

Here $`L_m=2ml^2/(1+(m-1)b)-1`$ for $`m\ge1`$. In fact if $`S`$ sums the $`m`$ common neighbors, $`(x_i+x_j)\cdot S>2ml`$ and $`\|S\|^2\le m(1+(m-1)b)`$. Apply Cauchy and $`\|x_i+x_j\|^2=2+2t_{ij}`$. The shared implementation allows unused tags $`m=4,\ldots,7`$ with interval $`[L_m,.54]`$. Tag 8 denotes an edge.

For the individual intervals $`L_1=-.66182912`$. When $`m\ge2`$ an adjacent common pair exists by the induced-four-cycle result. Applying Cauchy to its sum gives $`t_{ij}>(a+l)^2/(1+b)-1>-.501`$, since both incident triangles have at most one short edge. At $`m=3`$ the endpoints are opposite neighbors of a degree-four site. Their smaller azimuth gap exceeds $`120`$ degrees, whence $`t_{ij}<1.5b^2-.5=.4865815`$. The [two tighter upper bounds](#10-planar-restrictions-and-nonedge-intervals) supply the remaining nonedge caps. The individual checker uses tags $`0,1,2,3`$ and 4 for the edge.

### An area correction shared by all graphs

The integer arrays in [`val.1.json`](../Certificates/bulk/val.1.json), divided by $`10^{12}`$, define the two polynomials $`F,H`$ in the basis $`T_j((100t-61)/21)`$, $`0\le j\le6`$. For one triangular face let $`u,v,w`$ be its edge products, and write

```math
S=u+v+w,\qquad \Delta=1+2uvw-u^2-v^2-w^2,\qquad
 e_t=1+2t-S\quad(t=u,v,w).
```

Sums over these three variables count their positions with multiplicity. The area of its spherical projection is

```math
\Omega=2\arctan\frac{\sqrt\Delta}{1+S}.
```

For instance, the complex unit for the angle opposite $`u`$ is $`(u-vw+i\sqrt\Delta)/\sqrt{(1-v^2)(1-w^2)}`$. The negative product of the three units simplifies to $`(1+S+i\sqrt\Delta)/(1+S-i\sqrt\Delta)`$. Spherical excess and the fact that the triangle is contained in an open hemisphere give the stated branch.

The [face checker](../Certificates/bulk/face.py) proves $`H(t)>0`$ for $`l\le t\le b`$ and

```math
\Omega-\frac{\pi}{11}
  -\sum_t F(t)-\frac{\sum_t e_t H(t)}{\sqrt\Delta}>0.                 \tag{1}
```

To justify the sign after summation, put the endpoints of an edge of product $`u`$ at $`(A,\pm B,0)`$ where $`A^2=(1+u)/2`$, $`B^2=(1-u)/2`$ and $`A,B>0`$. Let the two opposite vertices be $`p,q`$ with $`p_3>0>q_3`$. They are on opposite sides of the plane through the origin and the edge, by the spherical triangulation. In the first face, $`e_u=2A(A-p_1)`$ and $`\sqrt\Delta=2ABp_3`$. The plane through the edge and $`p`$ has equation

```math
x_1+\frac{A-p_1}{p_3}x_3=A.
```

It supports the hull, with the origin on the inner side. Substitution of $`q`$ yields

```math
\frac{A-p_1}{p_3}+\frac{A-q_1}{|q_3|}\ge0 .
```

Thus the two coefficients $`e_u/\sqrt\Delta`$ sum to a nonnegative number, including the coplanar case. The $`44`$ areas sum to $`4\pi=44\pi/11`$. Each edge appears twice. Summing (1) now gives

```math
\sum_{ij\in D}F(t_{ij})<0.                                           \tag{2}
```

Any nonnegative weight $`\omega`$ can therefore be used in the corrected pair function $`f(t)+\omega\mathbf{1}_{ij\in D}F(t)`$. Its sum is at most $`E`$.

#### Directed verification of (1)

Order the three products $`u\le v\le w`$. The initial box is $`[l,b]\times[a,b]^2`$. Tightening lower endpoints from left to right and upper endpoints from right to left preserves every ordered triple. The squared height of the face plane is $`\Delta/(\Delta+2(1-u)(1-v)(1-w))`$, obtained from the scalar triple product and the squared cross product of the two edge vectors. Thus a necessary condition is

```math
184\Delta\ge882(1-u)(1-v)(1-w).
```

The checker discards a nonempty box by this test only when the strict reverse inequality holds throughout it.

Let $`V=\sum_t e_t H(t)`$ and $`z_u=vw-u`$. The derivative of the left side of (1) is

```math
-\frac{e_u}{(1+u)\sqrt\Delta}-F'(u)
 -\frac{2H(u)-\sum_t H(t)+e_u H'(u)}{\sqrt\Delta}
 +\frac{V z_u}{\Delta\sqrt\Delta},
```

and similarly in $`v,w`$. This follows from $`\partial_u\Delta=2z_u`$ and $`(1+S)^2+\Delta=2(1+u)(1+v)(1+w)`$. The program translates each polynomial to the interval midpoint before evaluating it and its derivative. All enclosures use Arb at 106-bit precision. On a box with strictly positive lower bound for $`\Delta`$, it compares the midpoint value with the sum of the three radii times the corresponding absolute derivative bounds. Integration along the segment from the midpoint proves positivity on the entire box if this comparison passes. Otherwise it bisects, also bisecting if $`\Delta`$ has not yet been proved positive. The depth guard is an error condition. The one-variable check for $`H`$ used 28 pieces and (1) used 18,964 leaves.

### A graph-dependent lower bound

For $`1\le k\le6`$ take arbitrary real positive semidefinite $`24`$-by-$`24`$ matrices $`Z_k`$. The Legendre addition formula gives

```math
\operatorname{tr}Z_k+2\sum_{i<j}(Z_k)_{ij}P_k(t_{ij})\ge0
```

for $`P_k(1)=1`$. Indeed the matrix of the $`P_k(t_{ij})`$ is itself positive semidefinite and the trace of the product is nonnegative. By (2), a sufficient exclusion is a strict lower bound above $`U`$ for

```math
-\sum_{k=1}^6\operatorname{tr}Z_k+
 \sum_{i<j}\min_{t\in I_{ij}}
 \left(f(t)+\omega\mathbf{1}_{ij\in D}F(t)
                  -2\sum_{k=1}^6(Z_k)_{ij}P_k(t)\right).            \tag{3}
```

Only the intervals and which pairs are edges remain from the geometry. The minimum over each closed interval can be replaced by any certified lower bound.

### Chord tables

Both comparisons use the [same rational routines](../Certificates/bulk/table.py). For $`I=[L,R]`$ put $`r=\sqrt{2-2t}`$. The endpoints in the code are

```math
r_0=\frac{\lfloor 10^9\sqrt{2-2R}\rfloor}{10^9},\qquad
 r_1=\frac{\lfloor 10^9\sqrt{2-2L}\rfloor+1}{10^9}.
```

Integer square roots and explicit squared inequalities check outward coverage and $`r_0>0`$. The one-unit padding at the right endpoint is allowed even if the exact chord is 2. Multiply the expression in parentheses in (3) by $`r`$. Its seven coefficient polynomials are

```math
p_0(r)=1+\omega\mathbf{1}_{ij\in D}\,rF(1-r^2/2),\qquad
 p_k(r)=-2rP_k(1-r^2/2)\quad(1\le k\le6).
```

Each has degree at most 13. The Legendre recurrence starts with $`1,1-r^2/2`$, and the Chebyshev recurrence uses $`(39-50r^2)/21`$. The shared pass uses [`tables.py`](../Certificates/bulk/tables.py). For the individual passes [`certify.py`](../Certificates/area/certify.py) uses the same polynomial routine with the individual weights.

Represent these polynomials and $`r`$ itself in the degree-13 Bernstein basis on $`[r_0,r_1]`$. If $`p(r_0+(r_1-r_0)s)=\sum a_m s^m`$, its coefficient at index $`h`$ is

```math
\sum_{m\le h}a_m\frac{\binom hm}{\binom{13}m}.
```

Midpoint de Casteljau subdivision to depth $`d`$ gives $`14\cdot2^d`$ rows per interval. In one subinterval write $`p_{kh}`$ for the numerator coefficients and $`r_h`$ for those of the chord. Every $`r_h>0`$. For each chord in that subinterval, the actual quotient is a convex combination of

```math
\frac{p_{0h}}{r_h}+\sum_{k=1}^6 (Z_k)_{ij}\frac{p_{kh}}{r_h},
```

since the weights are the nonnegative Bernstein basis functions times $`r_h`$, normalized by their sum.

At table scale $`T`$ store $`A_{kh}=\lfloor T p_{kh}/r_h\rfloor`$. For entries represented by signed integers $`z_k`$ at matrix scale $`S_0`$, multiply the following lower bound by $`1/(S_0T)`$ to return to energy units.

```math
\min_h\left(S_0A_{0h}+\sum_k z_k A_{kh}\right)
                 +\sum_k\min(0,z_k).                                \tag{4}
```

The minimum covers all subdivisions. For $`z_k<0`$ the inequality $`T p_{kh}/r_h<A_{kh}+1`$ gives $`z_k T p_{kh}/r_h>z_k A_{kh}+z_k`$. This explains the correction in (4). The positive denominator column has already been divided out.

### Shared factors

[`fast.cpp`](../Certificates/bulk/fast.cpp) and [`extra.cpp`](../Certificates/bulk/extra.cpp) differ only in the proposal formula and its clipping limits. A graph6 row has 48 bytes including the LF. Its first byte is W for 24 vertices. The next 46 bytes encode 276 bits, most significant first after subtracting 63, in increasing order of the larger endpoint and then the smaller. The programs form 24-bit adjacency masks and their intersection counts. They check degrees 4 through 7, total degree 132 and exactly two common neighbors on every edge.

For each graph, each order $`k`$ gives integer rows $`v_{ki}`$ of length 24 and one fixed integer $`h_k`$ repeated on every row. Use

```math
R_{kij}=v_{ki}\cdot v_{kj}+h_k^2,\qquad (Z_k)_{ij}=R_{kij}/2^{30}.
```

These are Gram matrices. The real-valued formulas serve only to propose the clipped integers. The matrices may be different on every graph. No optimality or rounding direction is needed for the proposals.

#### Quantization and exact comparisons

The shared pass uses $`S_0=T=2^{23}`$. For an off-diagonal entry put $`z_k=\lfloor R_{kij}/2^7\rfloor`$ using the C++20 signed right shift. Thus $`0\le(Z_k)_{ij}-z_k/S_0<1/S_0`$. On an actual product, $`|P_k(t)|\le1`$ by the addition formula. Replacing all six matrix entries in the pair by their rounded values costs at most $`12/S_0`$. The code accordingly subtracts a further $`12T`$ from (4). This estimate uses the actual product, so the slight padding of the chord interval causes no difficulty. The unrounded diagonal trace is deducted as $`2^{16}\sum R_{kii}`$ from the integer total at scale $`2^{46}`$. The final test is the strict integer comparison

```math
10^9\,\mathrm{total}>223347074052\cdot2^{46}.
```

#### Arithmetic bounds

The builds use 32-bit `int`, 64-bit `int64_t`, signed `__int128` and binary64 with 53 significant bits.

* The first formula clips every coordinate to $`[-9000,9000]`$. Any partial sum in a dot product has magnitude at most $`24\cdot9000^2=1,944,000,000<2^{31}`$. The second formula allows magnitude 20,000 at the diagonal position and 8,000 elsewhere. The diagonal dot products are bounded by $`20000^2+23\cdot8000^2=1,872,000,000`$. For distinct rows use $`2\cdot20000\cdot8000+22\cdot8000^2=1,728,000,000`$. The same bounds hold for arbitrary reduction order by summing absolute values. All coordinates fit signed 16 bits.
* The uniform coordinate is checked in $`[-32768,32767]`$. It is squared and added in signed 64 bits, with $`|R|<2^{32}`$. Thus $`|z_k|<2^{25}`$, and the sum of the 144 diagonal entries before scaling is below $`2^{40}`$. Its shift by 16 is safe.
* For every pair the program requires $`S_0+\sum_k|z_k|<2^{27}`$. Failure sends the graph to the next pass. Table entries have magnitude below $`2^{26}`$ by both construction and reading. Every product and every partial sum of the linear forms in (4) consequently has magnitude below $`2^{53}`$. They are integers represented exactly in binary64, even with a fused multiply-add or a different summation order. The minimum reduction begins at $`2^{53}`$ and conversion back to a signed integer is exact.
* The two downward corrections together have magnitude below $`2^{28}`$ per pair. Even summing absolute values, the bound $`276(2^{53}+2^{28})+2^{56}<2^{62}`$ leaves room in signed 64 bits. The final cross products fit signed 128 bits. The decimal minimum shown in progress messages is only a display.

#### Disposition

[`tables.py`](../Certificates/bulk/tables.py) generates each complete data file from the JSON formula and the verified face polynomial before the sweep. The recorded integer weight is divided by $`10^6`$ to give $`\omega`$, which takes the values $`1.165068,1.067742,.991921`$. Regeneration is part of the proof because the C++ reader checks the range of each table entry and relies on the generator for the coefficient inequalities. Each pass first uses depth 3 with 112 rows per tag, then depth 5 with 448 rows for graphs still unresolved. The following counts are from the three streams combined.

| Formula | Input | Closed at depth 3 | Further closed at depth 5 | Remaining |
|---|---:|---:|---:|---:|
| main | 24,796,229 | 23,855,640 | 147,489 | 793,100 |
| harder | 793,100 | 710,529 | 19,027 | 63,544 |
| long2 | 63,544 | 0 | 145 | 63,399 |

The replay reads every stream through its end, without a record limit. Threads evaluate distinct array slots, and unresolved rows are written serially in original order. [`replay.sh`](../Certificates/bulk/replay.sh) waits for all three jobs and concatenates their final survivors in part order. Counts alone would not ensure the required handoff.

### Individual factors

For each pass, the retained file is an ordered subsequence. If the current key equals the next retained key it is carried forward. Otherwise the checker requires a binary record with the identical 47-byte graph6 key, then reads 1,872 bytes of signed little-endian 16-bit factors. Any short record, unmatched retained key or trailing binary data fails verification. This checks every input position, including repeated keys if any.

Each order has a rectangular factor with 24 columns and respectively $`13,7,6,5,4,4`$ rows. The total is 39 rows, stored row by row. Let $`R_{kij}`$ be the integer dot product of columns $`i,j`$ of factor $`k`$ and take $`Z_k=R_k/2^{30}`$. The exact acceptance function is `check_bound`. It uses (4) with $`z_k=R_{kij}`$, $`S_0=2^{30}`$ and $`T=2^{26}`$. Thus no matrix-entry rounding correction is needed. It subtracts the diagonal contribution $`T\sum R_{kii}`$ at total scale $`2^{56}`$. The optional cuts pointer is null and all table rows are tested.

* Each signed 16-bit factor product has magnitude at most $`2^{30}`$. Even the allowed maximum rank 24 gives $`|R|<2^{35}`$ in signed 64 bits. The actual diagonal sum is at most $`39\cdot24\cdot2^{30}<2^{40}`$.
* Table entries have magnitude at most $`2^{28}`$. The C++ checker requires $`S_0+\sum_k|R_{kij}|<2^{34}`$ before taking the minimum. Thus each product and every partial sum in the row loop has magnitude below $`2^{62}`$. The negative-column correction has magnitude below $`2^{34}`$.
* The outer sum is in signed 128 bits and bounded in magnitude by $`276(2^{62}+2^{34})+2^{66}<2^{72}`$. The checker accepts only positive totals below $`2^{76}`$ for conversion. Division by $`2^{14}`$ rounds down to a signed 64-bit integer at scale $`2^{42}`$. Any failed range check returns a negative sentinel. The Python wrapper compares the resulting rational with $`U`$ strictly.

The separate optimizer in [`oracle.cpp`](../Certificates/area/oracle.cpp) searches over real rectangular factors. It samples the pair intervals, takes a smoothed maximum of the negative corrected pair terms, and applies limited-memory BFGS with decreasing smoothing parameters. [`targeted.py`](../Certificates/area/targeted.py) rounds factor entries after multiplication by 32,768 and records successful witnesses. Neither the sampled maximum nor the numerical solver is used for acceptance during replay.

| Pass | Weight $`\omega`$ | Depth | Closed | Remaining | Minimum margin in billionths, floored |
|---|---:|---:|---:|---:|---:|
| 0 | 1.04 | 5 | 2,349 | 61,050 | 815 |
| 1 | 1.10 | 5 | 60,788 | 262 | 29,691 |
| 2 | 1.12 | 6 | 91 | 171 | 40,090 |
| 3 | .96 | 6 | 13 | 158 | 172,438 |
| 4 | 1.26 | 6 | 2 | 156 | 79,973 |

In `certify.py` the edge weight is `weight/100`. The numerical routine in `targeted.py` uses `2*wt/100` with half those integers. Depth 6 uses 896 rows per interval. The 156 surviving keys, in order, are the input to the [angular checks](../Certificates/last/ledger.py).

### Compact replay

The [entry point](../Certificates/foundations.sh) feeds the concatenated stream directly into [`certify.py`](../Certificates/area/certify.py). It obtains the same 156 ordered survivors. It reconstructs the five batches in a separate process with the untrusted generator when the binary witnesses are absent. A fresh process then constructs the tags from the raw bits using Python sets and the exact tables with [`tables.py`](../Certificates/bulk/tables.py). The verifier invokes [`check_bound.cpp`](../Certificates/area/check_bound.cpp), the isolated integer part of the individual check. The five lists and witness files are treated as untrusted. Each input record is carried over in order or strictly excluded. The 156 final keys must equal the supplied file byte for byte. The verification process imports neither NumPy nor SciPy. Data reconstruction takes longer and can vary with the build environment. The full data variant skips this reconstruction.

## 13. The seven candidate triangulations

Write $`D`$ for a triangulation of the convex hull, including any chosen diagonals of coplanar faces. Let $`K_*`$ be the 60-edge graph of the [reference orbit](#2-the-octahedral-orbit-and-optimal-alignment) obtained at product threshold $`0.60`$. A candidate chart specifies a bijection of the reference labels to the hull labels such that $`D`$ consists of $`K_*`$ and one diagonal of each reference square. This definition concerns the abstract graph. It puts no threshold on any product of the competing tuple.

There are two verified conclusions.

1. The file [`pass4.g6`](../Certificates/area/pass4.g6) contains seven triangulations of this type. Five of them admit exactly one assignment of the six diagonal roles. Two admit two assignments each.
2. For any proposed lower bound $`h`$ on the 60 side roles, failure of every assignment reduces to 143 single-edge cases and nine two-edge cases. This is a covering of the failure set. The additional comparisons are supplied by [the unified ledger](../Certificates/last/ledger.py).

### Assignments

The 24 proper signed permutations act on the 64 choices of the diagonals by their left action on the vertex labels. The orbits have sizes $`6,6,12,24,6,2,4,4`$. For each representative and each target graph, choose one ordered triangle in the representative and try every ordered image triangle preserving the vertex colors. The color is the sorted list of the degrees of the neighbors. Across each edge the other common neighbor is unique. This propagates the map across the triangle dual. For each completed map the checker checks all vertices and edges. Inconsistent partial maps have no extension. The candidate charts have 44 triangles, one connected triangle dual and two common neighbors of each adjacent pair.

The [assignment list](../Certificates/candidateD/cuts.json) gives the maps from reference to graph labels. Maps giving the same six diagonal roles are checked to differ by a proper octahedral rotation. Row numbers start at one, vertex labels at zero.

| Row | Number of assignments | Single-edge orbits | Two-edge orbits |
|---:|---:|---:|---:|
| 14 | 1 | 5 | 0 |
| 37 | 1 | 60 | 0 |
| 67 | 1 | 30 | 0 |
| 88 | 1 | 11 | 0 |
| 106 | 1 | 16 | 0 |
| 132 | 2 | 14 | 4 |
| 148 | 2 | 7 | 5 |

### Assignment failures

For a single assignment with six extra edges $`S`$, the set of side edges is $`C=D\setminus S`$. Mark any edge below the threshold $`h`$ in $`C`$. For two assignments with extra edges $`S,T`$ put $`C=D\setminus(S\cup T)`$, $`U=S\setminus T`$ and $`V=T\setminus S`$. The side sets are $`C\cup V`$ and $`C\cup U`$. If neither works at $`h`$, either one edge in $`C`$ fails, or an edge in each of $`U,V`$ fails. Once all failures on $`C`$ have been excluded, the two-edge comparisons can use $`t_e\ge h`$ throughout $`C`$. No order statistics are needed.

The complete automorphism group of each hull graph preserves the family of assignments, possibly interchanging $`U,V`$. Taking orbits of the marked edge sets is therefore valid. The 143 singles have endpoint degree sums $`10,11,12`$ in counts $`24,98,21`$. All nine double cases have four degree-six endpoint incidences, allowing a vertex to be shared.

The checker reconstructs [`cuts.json`](../Certificates/candidateD/cuts.json) and compares it exactly. Edge indices in that file are zero-based in lexicographic order, given explicitly in `order`. The rows of `singles` contain the index and orbit size. The rows of `pairs` contain the two indices in $`U,V`$ order, then the orbit size.

### Comparing conventions

[`blocking.py`](../Certificates/candidateD/blocking.py) supplies explicit embeddings. The argument only needs that each used embedding is correct and the failure cases cover the stored assignments. Even a subset of all possible embeddings would suffice under these conditions. Every orbit identification used to skip cases is by an explicit permutation preserving the full input graph.

The [cross-check](../Certificates/candidateD/bridge.py) matches the local and labelled orderings by the signed coordinate permutation itself. It checks all 64 choices, the 32 common triangular faces, the 12 faces added by the six diagonals, all stored permutations and the side orbits. The integrated [transcript](../Verification/compact.log) records this check.

## 14. Angular comparisons on a fixed triangulation

This section gives the common proof for the exact angular comparisons in `last`. Each certificate is a **conditional energy exclusion** for a labelled triangulation and specified product intervals. Checking that a collection of certificates covers a search region is a separate step.

For 24 unit vectors $`x_i`$ set $`t_{ij}=x_i\cdot x_j`$, $`f(t)=(2-2t)^{-1/2}`$ and

```math
E=\sum_{i<j} f(t_{ij}),\qquad U_*=223.347074052.
```

All finite decimal bounds in this section denote rationals. A positive returned excess proves $`E>U_*`$ on the stated domain.

### Geometric inputs and domains

The origin is strictly interior to the convex hull. Let $`D`$ be a triangulation of its boundary, allowing either diagonal of a coplanar quadrilateral. Radial projection gives a spherical triangulation with 66 edges and 44 faces. The [map argument](#10-planar-restrictions-and-nonedge-intervals) rules out separating triangles and gives the common-neighbor bounds used here. The checkers take the following facts as input.

* On an edge of $`D`$ the product lies in $`[a,b]=[0.4112,0.811]`$. In each face at most one edge has product below $`c=0.54`$. This is the [matching property](#8-stereographic-projection-and-weak-edges).
* All products at least $`c`$ occur on edges of $`D`$. This additional condition is needed for the nonedge bounds. No threshold claim about the other edges of $`D`$ is required.
* For a nonedge let $`k`$ count its common neighbors in $`D`$. The allowed intervals are

| $`k`$ | Product interval |
|---:|:---|
| 0 | $`[-1,0.251]`$ |
| 1 | $`[-0.662,0.486]`$ |
| 2 | $`[-0.501,0.54]`$ |
| 3 | $`[-0.501,0.4866]`$ |

The endpoint estimates for zero and one common neighbor are in the section on the two tighter product bounds in the map argument. One common neighbor gives the lower bound $`2a^2-1`$. For $`k\ge2`$ an adjacent common pair exists, giving the lower bound $`(a+c)^2/(1+b)-1`$. For three common neighbors the upper bound is $`1.5b^2-0.5`$. The table rounds outwards.

There is one useful improvement. Suppose the faces at edge $`AB`$ have opposite vertices $`C,D`$, the product $`AB`$ is at most $`c`$ and all four exterior products are at least $`c`$. Here and below a pair of vertex letters in a scalar expression means its product. Then

```math
4c\le (x_A+x_B)\cdot(x_C+x_D)
 \le 2\sqrt{(1+AB)(1+CD)},\qquad
 CD\ge\frac{4c^2}{1+c}-1>-0.243 .
```

#### Input conventions

The graph6 key is decoded independently from the 46 six-bit entries after the 24-vertex header. For $`0\le i<j<24`$ the bit offset is $`j(j-1)/2+i`$, most significant bit first. The Python checkers reconstruct the edges and all three-cliques, check the counts 66 and 44, and require exactly two common neighbors of every edge. Every face is a three-clique. The counts therefore identify the face set for an actual triangulated hull. Edges, nonedges and triangles use lexicographic order on increasing tuples of labels.

[The unified verifier](../Certificates/last/check.py) reads the domains derived by [the ledger](../Certificates/last/ledger.py) and applies the improved lower bound to each opposite pair when the four exterior products are at least $`c`$ and the central product is at most $`c`$. It verifies that the final edge intervals lie inside $`[a,b]`$. In all three versions each face is checked on the union of three boxes. For box $`i`$ let edge $`i`$ range over $`[a,b]`$ and the other two over $`[c,b]`$, intersecting with any edge restrictions. Empty intersections contribute no cases. This union includes ties and the possibility that all three products are at least $`c`$.

### Two identities for each face

For a face with corners $`1,2,3`$ use $`u_i`$ for the product on the edge opposite corner $`i`$. Use cyclic indices $`i,j,k`$ and put

```math
\Delta=1+2u_1u_2u_3-u_1^2-u_2^2-u_3^2,\qquad
 e_i=1+u_i-u_j-u_k.
```

The determinant $`\Delta`$ is the squared scalar triple product. Projecting the two other unit vectors to the tangent plane at $`i`$ gives the face angle

```math
\theta_i=\arccos\frac{u_i-u_ju_k}{\sqrt{(1-u_j^2)(1-u_k^2)}}.
```

The incident angles at each vertex sum to $`2\pi`$.

Define the hinge contribution at the opposite edge by $`J_i=e_i/\sqrt\Delta`$. **The two contributions at a common edge have nonnegative sum.** To see this, fix edge $`AB`$ of product $`t`$. Use orthonormal directions along $`x_A+x_B`$, $`x_A-x_B`$ and their normal. Put $`p=\sqrt{(1+t)/2}`$. The incident faces have opposite vertices $`C,D`$ on opposite sides of the plane through the origin and $`A,B`$. Write their first coordinates as $`s_C,s_D`$ and their last coordinates as $`v_C,-v_D`$ with $`v_C,v_D>0`$.

The supporting plane of $`ABC`$ has equation $`s+(p-s_C)v/v_C=p`$. The origin and $`D`$ are on its lower side, allowing equality at $`D`$. Hence

```math
\frac{p-s_C}{v_C}+\frac{p-s_D}{v_D}\ge0.
```

For the first face $`1+t-AC-BC=2p(p-s_C)`$ and $`\sqrt\Delta=\sqrt{1-t^2}\,v_C`$. The second face has the same positive scale. This proves the claimed sign, including equality for a coplanar diagonal.

### Rational assembly of one certificate

Let $`S=2^{40}`$. The integer array `B` has 39 rows and 24 columns. Split the rows into groups of sizes $`13,7,6,5,4,4`$, divide by $`S`$, and call the resulting matrices $`B_1,\ldots,B_6`$. Put $`Z_l=B_l^T B_l`$ and

```math
q_{ij}(t)=-2\sum_{l=1}^6 (Z_l)_{ij} P_l(t),\qquad
 T=\sum_{l=1}^6\operatorname{tr}Z_l.
```

Here $`P_l`$ is the Legendre polynomial with $`P_l(1)=1`$. By the spherical harmonic addition formula the matrix with entries $`P_l(t_{ij})`$ is positive semidefinite. Taking its trace product with $`Z_l`$ and summing yields $`\sum_{i<j} q_{ij}(t_{ij})\le T`$. The trace is computed exactly as the sum of squares of all integer entries divided by $`S^2`$.

Write $`X(t)=(100t-61)/21`$ and $`T_j`$ for the Chebyshev polynomials of the first kind. For each edge $`e`$ define the transfer

```math
R_e(t)=\sum_{j=1}^{d_e} \frac{\mathrm{share}_{e,j}}S\, T_j(X(t)),\qquad d_e\le6.
```

It enters the first face of $`e`$ with sign $`+1`$ and the second with sign $`-1`$. The signs cancel in the sum. The scripts check that every sign returns to its initial value.

Let $`H(t)=10^{-12}\sum_{j=0}^6 H_j T_j(X(t))`$ from [the common polynomial](../Certificates/bulk/val.1.json). Each Python checker verifies strict positivity of $`H`$ on $`[a,b]`$ by [rational Bernstein subdivision](../Certificates/pair/univariate.py). This uses ten accepted intervals with the supplied polynomial. The common-edge multiplier $`g_e(t)`$ is

$`H(t)\,[M_{e,0}(1-y)^2+2M_{e,1}y(1-y)+M_{e,2}y^2]/S`$ for the general comparison, with $`y=(t-a)/(b-a)`$ and all $`M_{e,j}\ge0`$.

This polynomial is nonnegative on the actual edge interval and is the same on both sides of each edge.

The angle multipliers are $`\lambda_i=\mathrm{lam}_i/S\ge0`$ indexed by the **vertex**. For a face $`F`$ let $`e(i)`$ be the opposite edge and $`\sigma_{F,i}`$ its transfer sign. The quantities bounded below are

```math
\begin{aligned}
 L_{ij}(t)&=f(t)+q_{ij}(t) &&\text{on a nonedge},\\
 p_i(t)&=\tfrac12(f(t)+q_{e(i)}(t))+\sigma_{F,i} R_{e(i)}(t),\\
 L_F(u)&=\sum_{i\in F}\big(p_i(u_i)+\lambda_i\theta_i\big)
           -\frac{\sum_{i\in F}g_{e(i)}(u_i)e_i}{\sqrt\Delta}.
\end{aligned}
```

Every edge occurs in two faces. By cancellation, the angle sums, the hinge sign and the Legendre inequality,

```math
\sum_{ij\ \mathrm{nonedge}} L_{ij}+\sum_F L_F
 \le E+T+2\pi\sum_i\lambda_i .
```

Thus the 210 nonedge floors and 44 face floors $`b_j`$ returned by the C++ program give

```math
E-U_*\ge \frac{\sum_j b_j}{S}-T-
 2(3.141592653589794)\sum_i\lambda_i-U_* .
```

The replacement for $`\pi`$ is an upper bound. The scripts use Machin's identity $`\pi=16\arctan(1/5)-4\arctan(1/239)`$, bounding the first arctangent above by 15 terms of its alternating series and the second below by four. All operations in this final test use rational arithmetic. A decimal rendering of a margin is informational.

### Outward bounds in the C++ kernels

The source requires C++20 signed right shifts and a compiler with the signed `__int128` type.

#### Interval primitives

An interval stores integers $`l,h`$ for $`[l/S,h/S]`$. The Python side converts every polynomial to ordinary ascending powers over the rationals. A coefficient $`q`$ is sent as $`z=\lfloor Sq\rfloor`$ and read as $`[z,z+1]/S`$. Product interval endpoints round down on the left and up on the right. Every emitted token is an integer in the signed 64-bit range. The kernel checks the input counts, polynomial lengths, coefficient ranges and absence of trailing data. Python requires a successful exit and exactly 254 output integers.

Addition and subtraction use the appropriate endpoints. Multiplication forms all four integer products in signed 128-bit arithmetic. The lower endpoint is the minimum shifted right by 40. The upper endpoint is the maximum plus $`S-1`$, shifted right by 40. These are floor and ceiling division by $`S`$, also for negative values. Halving uses the same rule with divisor two. For a positive interval, reciprocal endpoints use floor division of $`S^2`$ by $`h`$ and ceiling division by $`l`$.

At integer endpoint $`v\ge0`$, `isqrt` returns the exact integer $`t`$ satisfying $`t^2\le vS<(t+1)^2`$. The floating square root initializes $`t`$. Integer comparisons and unit corrections enforce both inequalities. The resulting square-root interval uses the lower integer root and the upper integer root plus one.

The midpoint angle estimate needs only a **lower** bound because every $`\lambda_i`$ is nonnegative. Let $`[l,h]/S`$ enclose the cosine. For $`0<z<3`$, the degree-22 Taylor sum

```math
C_{22}(z)=\sum_{j=0}^{11}(-1)^j z^{2j}/(2j)!
```

is at most $`\cos z`$ by the alternating tail. The kernel proposes a dyadic $`z`$ below a floating estimate, then checks the lower interval endpoint of $`C_{22}(z)`$ against $`h/S`$. If that endpoint is at least $`h/S`$, monotonicity on $`[0,\pi]`$ proves $`z\le\theta_i`$. A proposal at or below zero gives the trivial lower bound zero. An unverified positive proposal is never accepted. This angle bound is used only at the midpoint. Box derivatives use the analytic formulas below.

#### Overflow and failure behavior

All stored interval endpoints have absolute value at most $`K=2^{60}`$. In particular the input coefficient is checked against $`[-K,K-1]`$ **before** forming $`z+1`$. The following bounds account for intermediate operations.

* Endpoint sums and differences are bounded by $`2K`$. Negation and absolute value are safe. The three nonnegative derivative costs in a face sum to at most $`3K`$, so subtraction from a midpoint bound uses at most $`4K=2^{62}`$ in magnitude. The lowering amounts are 250 units or an input tolerance strictly between zero and $`S/100`$.
* Wide endpoint products are at most $`K^2=2^{120}`$ before the rounding bias. Reciprocal numerators are at most $`S^2+K`$. The square-root radicand is at most $`KS=2^{100}`$. All wide results returning to intervals undergo a cap test. Differentiating a polynomial multiplies a shifted coefficient by at most 15 in the wide type.
* Floating proposals must be finite and in range before conversion to an integer. The integer root candidate starts below $`K`$, and the target root is at most $`2^{50}`$. Thus the correction squares are bounded by $`K^2`$. The angle candidate starts between zero and $`4S`$ and its integer offsets are below $`2^{27}`$.
* Midpoints are computed by shifting the sum of two domain endpoints. All domain endpoints have magnitude at most $`S`$. The two node counters are counted separately, with a checked limit of $`2^{62}`$ visits per phase. Depth limits and the requirement of a strict interior split abort on failure. The checks use explicit aborts and remain active in optimized C++ builds. The Python programs reject disabled assertions.

#### Polynomials, gradients and subdivisions

On an axis the integer midpoint is rounded down. The distance from it to the upper endpoint is a radius covering both halves. To enclose a polynomial derivative, `Poly::der` shifts the polynomial to the midpoint by Horner multiplication by $`t_0+d`$, then evaluates the differentiated coefficients on the symmetric displacement interval. The Coulomb derivative is $`f(t)^3`$. Hinge polynomials on the box use their midpoint values plus derivative intervals times the displacement.

For a face let $`g_i=g_{e(i)}(u_i)`$ and $`G=\sum_i e_i g_i`$. The determinant enclosure uses its midpoint value plus the sum of the three products of the intervals for $`2(u_j u_k-u_i)`$ and the coordinate displacements. The multivariate mean value bound justifies this step. If its lower endpoint is at most $`1/1024`$, the kernel subdivides before any division or angle evaluation. Otherwise the entire box has positive determinant. With cyclic $`i,j,k`$ the derivative used in the checker is

```math
\begin{aligned}
 \partial_i L_F=p_i'(u_i)+\frac1{\sqrt\Delta}\bigg[
 &-\lambda_i+
 \frac{(\lambda_j+\lambda_k)(u_j+u_k)}{2(1+u_i)}
 +\frac{(\lambda_j-\lambda_k)(u_k-u_j)}{2(1-u_i)}\\
 &-g_i'e_i-g_i+g_j+g_k+
     \frac{G}{\Delta}(u_j u_k-u_i)\bigg].
\end{aligned}
```

Indeed $`\partial_i\theta_i=-1/\sqrt\Delta`$ and $`\partial_i\theta_j=(u_k-u_i u_j)/((1-u_i^2)\sqrt\Delta)`$. Combining the two other angles gives the displayed pair of fractions. The remaining terms differentiate $`-G/\sqrt\Delta`$.

The values `co` and `cf` in a witness merely initialize running lower-bound proposals. The following invariant explains why no accuracy is required of them. A completed call returns a number no larger than the incoming proposal and no larger than the true minimum on its box.

* Let $`p`$ be a lower bound at the midpoint and $`R`$ an upper bound on the sum of axis radii times the corresponding absolute derivative bounds. Then $`p-R`$ is a lower bound on the entire box. If needed, lower the running proposal at the midpoint. The call may stop whenever $`p-R`$ is at least the current proposal.
* A sign-definite partial derivative reduces a minimization to the appropriate endpoint. The lower-dimensional face is visited recursively, or the endpoint is evaluated directly in one dimension. The variable is fixed only if it has positive width.
* On a sufficiently short interval the proposal can be reduced directly to the minimum of itself and $`p-R`$. The face kernel can also do this when just the selected split axis has tiny radius, since $`R`$ already includes all three axes.
* Otherwise divide a coordinate into two closed intervals sharing the midpoint. The second call receives the first call's returned proposal. The invariant follows by induction, including successive calls for the three possible weak-edge positions.

A face with all three initial boxes empty has no admissible realization in that subdomain. Its floor cannot certify any additional nonempty case. Selection of the splitting axis and the initial proposals affect running time only.

### Replay and scope

#### Unified ledger

[`last/ledger.py`](../Certificates/last/ledger.py) can use the restricted kernel for all three classes of record. A scalar hinge multiplier $`m`$ is represented by setting every row of `M` to $`(m,m,m)`$, since the quadratic Bernstein basis sums to one.  The loader reconstructs the intervals itself from graph keys, edge indices and split directions.

The [assignment argument](#13-the-seven-candidate-triangulations) is a prerequisite. At $`c=0.54`$ the ledger uses three sets of roots.

* The 149 other hulls start with all 66 products in $`[a,b]`$.
* Each of the 143 single-edge cases puts an upper bound $`c`$ on the marked product. The four exterior lower bounds are valid because the defect being excluded is strictly below $`c`$.
* Each of the nine two-edge cases puts an upper bound $`c`$ on both marked products and uses both sets of exterior lower bounds. The products on the common side set $`C`$ may be taken at least $`c`$ here. A violation on $`C`$ is already a single-edge case. If the single-edge exclusions have yet to be verified, the two-edge comparisons only cover this restricted part of the domain.

At each internal node the next split index must be the same in all descendant paths. The current product interval must contain $`0.60`$ strictly inside. Both closed children are required recursively. A terminal path is accepted only as the sole leaf of its subtree with the correct graph key. The block counts and the check that all submitted records are consumed guard the correspondence between roots and leaves.

The complete replay requires a positive worker count. The [side tests](#16-the-choice-of-a-side-labelling) continue from the resulting assignments.

These procedures verify supplied witnesses. The numerical fitting programs, approximate scores and the chosen order of searches do not justify skipping any subdomain.

## 15. Convexity and area of the quadrilaterals

Fix any one of the assignments in [the chart argument](#13-the-seven-candidate-triangulations) whose 60 side products have been proved at least $`.54`$. Call the spanning graph made of these sides $`H`$. It has 32 triangles. Each of the six remaining faces consists of two incident $`D`$-triangles with the prescribed extra edge between them. The 12 possible diagonals cover each vertex once. These statements can be checked in the exact reference graph, or by the matching list in [`audit.py`](../Certificates/candidateD/audit.py). Throughout the proof a reference square means this incidence pattern. No lengths, angles or symmetry of the square are imposed on the competitor.

### A uniform bound on the six sets of four corners

At an endpoint $`P`$ of a chosen diagonal $`e`$ there are six triangular sectors in $`D`$. Two form the quadrilateral angle $`\phi`$, and the other four have total angle $`2\pi-\phi`$. On $`\phi\ge2.68`$ the angular comparison may add

```math
\mu\left(\sum_{T\ni P,\ e\not\subset T}\theta_{P,T}-(2\pi-2.68)\right)\le0,
 \qquad \mu=2^{-40}\operatorname{round}(.12\cdot2^{40}).
```

This only increases four angular coefficients in [the existing comparison](#14-angular-comparisons-on-a-fixed-triangulation). The constant contribution uses the same upper bound on $`\pi`$. In [the checker](../Certificates/last/angles.py) the 60 side labels have lower bound $`.54`$. Each chosen diagonal has its original domain $`[.4112,.811]`$. There is no condition on how many diagonals exceed $`.54`$. The checker reconstructs the extra four sectors in the optional sector branch of [`check.py`](../Certificates/last/check.py).

[`flags.py`](../Certificates/candidateD/flags.py) lists assignments modulo the automorphisms of each triangulation. For each representative it takes one vertex from each orbit under the stabilizer of the chosen set of diagonals. The vertex determines the incident diagonal. This leaves 32 tests on eight assignments. All 32 pass with margins above $`.0020358`$. At either remaining corner the angle is a single $`D`$-face angle. Its cosine is at least $`(.4112-.811^2)/(1-.811^2)>-.8>\cos(2.68)`$. Thus **every corner is smaller than 2.68 radians**. Polynomial Taylor bounds of orders 18 and 20 also give $`\cos(2.68)>-.897`$.

All four sites are in a common open hemisphere. Indeed their sum has positive scalar product with each, since adjacent products are at least $`.54`$. Central projection onto a plane in this hemisphere gives a simple polygon. The arcs become segments. The polygon bounds the small side formed by the two original triangles, and the corner bound shows it is strictly convex. Either diagonal therefore gives a partition of the same spherical face into two positively oriented triangles. Neither of the new triangles needs to satisfy the supporting-plane height bound.

### Two degree-bounded inequalities

For products $`u,v,w`$ write

```math
q=1+u+v+w,\quad D=1+2uvw-u^2-v^2-w^2,\quad
 R=(1+u)(1+v)(1+w),\quad
 \Omega=2\arctan(\sqrt D/q).
```

The three sides of a triangular face lie in $`[.54,.811]`$. In a square corner triangle two sides $`u,v`$ lie in this interval and the third, $`w`$, is a diagonal product. Dotting the two diagonal sums gives $`w\ge4(.54)^2/1.811-1>-.356`$. In particular $`q>0`$ and $`0\le\Omega<\pi`$ in both situations. The upper bound on the cosine at the corner is $`.758`$ by the separation test at the four radial endpoints. Consequently

```math
.897^2(1-u^2)(1-v^2)-(w-uv)^2\ge0
```

for every square corner. The two angular bounds are independent of any energy model using the polynomials below.

Sum a triangle area approximant with weight one on the 32 triangular faces and weight one half on each of the 24 square corners. For true areas this equals $`4\pi`$, by averaging the two diagonal choices in each square. A polynomial upper bound thus gives a sum at least $`4\pi`$. A polynomial lower bound gives a sum at most $`4\pi`$. In each module the returned polynomials and the constant are signed so their total is **nonnegative**. The dual verifier may subtract a nonnegative multiple of that total. The constants for $`4\pi`$ are enclosed with Machin's identity as in the angular checker.

#### Upper polynomials

[`solid.py`](../Certificates/labelled/solid.py) chooses positive rational parameters $`d,q_0,a`$ from the reference triple. Their accuracy affects only sharpness. Write $`q_{\min}=2.62`$ for a triangular face or $`1.724`$ for a square corner, $`q_{\max}=3.433`$ and $`h=.7084`$. The inequality $`\sqrt D\le h`$ follows by projecting onto the tangent plane at the common endpoint of two sides of product at least $`.54`$.

Set $`r=1-q/q_0`$. An upper bound on $`1/q`$ is

```math
B=\frac{1+r+\cdots+r^5}{q_0}+\frac{r^6}{q_{\min}}.
```

The remainder before replacing its denominator is $`r^6/q`$. The exact identity for the tangent loss of the square root gives

```math
\frac{\sqrt D}{q}
 \le \frac{D+d^2}{2d}B-
       \frac{(D-d^2)^2}{2d(h+d)^2q_{\max}}.
```

Insert this into the tangent upper bound for $`2\arctan(x)`$ at $`a>0`$. The constant $`\arctan(a)`$ is bounded above by 13 terms of its alternating series. Rounding coefficients to multiples of $`10^{-16}`$ is compensated by adding the number of coefficients times $`10^{-16}`$, since each monomial has modulus at most one. The resulting polynomials have total degree at most nine.

#### Lower polynomials

[`solid2.py`](../Certificates/labelled/solid2.py) uses the integer coefficients from [`lower1.json`](../Certificates/labelled/lower1.json) for triangular faces and [`lower0.json`](../Certificates/labelled/lower0.json) for square corners, each divided by $`10^{13}`$. The monomials have the form

```math
\left(\frac{u+v-1.351}{.271}\right)^i
 \left(\frac{u-v}{.271}\right)^{2j}
 \left(\frac{2w-l-.811}{.811-l}\right)^k
```

with $`l=.54`$ or $`-.356`$. Subtract the rational allowance $`.000001`$ or $`.000012+.0018(u+v-1.48476)^4`$ respectively. Let $`P`$ denote the resulting lower candidate. On triangular faces the three cyclic placements are averaged. For a square $`w`$ is always the opposite diagonal.

[`checksolid.py`](../Certificates/labelled/checksolid.py) uses the same [degree-24 Bernstein kernel](../Certificates/bounds/ref/bern.cpp) and rational tensor assembly as the crossing check. The following device keeps the degrees within that kernel. Set $`s=P^2`$. The checker verifies $`s\le4`$ and

```math
D\left(1+\frac{s}{12}+\frac{2Vs-V^2}{240}\right) - \frac{R s}{2}\ge0.               \tag{1}
```

Here $`V`$ is any polynomial. The checker uses $`4D\sum_{i=0}^m z^i/b`$ with $`z=1-(q^2+2D/3)/b`$, taking $`(m,b)=(3,10)`$ or $`(4,9)`$. No approximation premise is needed because $`2Vs-V^2\le s^2`$.

Since $`0\le s\le4`$, the lower Taylor sum through degree six for cosine implies

```math
1-\cos P\le s(1/2-s/24+s^2/720)
 \le \frac{s}{2(1+s/12+s^2/240)}\le\frac D R.
```

For the middle inequality the product of the two parenthetical polynomials is $`1/2+s^3(s-10)/172800`$. The final step is (1). From $`q^2+D=2R`$ we have $`1-\cos\Omega=D/R`$. Monotonicity of cosine on $`[0,\pi]`$ gives $`|P|\le\Omega`$. The two tests used 1 and 27 Bernstein nodes on ordinary triangles, 39 and 34,049 on square corners, all with zero loss.

The upper comparison is algebraic. The reference-value diagnostic at the end of the upper script measures sharpness. Only the exact lower verifier uses cubical subdivision for the area polynomials.

## 16. The choice of a side labelling

The input is a global minimizer and one of the seven triangulations in [the assignment proof](#13-the-seven-candidate-triangulations). Call an assignment $`R`$ **admissible** when all 60 edges of $`D\setminus R`$ have products at least $`.54`$. Here $`R`$ is the set of six edges added to the reference graph. At least one admissible assignment exists by the first three groups of [angular tests](#14-angular-comparisons-on-a-fixed-triangulation). The [corner theorem](#15-convexity-and-area-of-the-quadrilaterals) holds for each admissible assignment.

Throughout these comparisons the 24 edges bordering quadrilaterals will be called boundary sides. The other 36 sides separate triangular faces from one another. The distinction follows from the reference graph. Each of its 32 triangles is facial in $`D`$, and every other face is one of the two triangles incident to an added edge. This follows by the face count or by [explicit enumeration](../Certificates/candidateD/bridge.py).

### Sides of quadrilaterals

For each assignment the two triangles at an added diagonal have four exterior edges in $`H`$. These give the 24 sides that border the six quadrilaterals. [`edges.py`](../Certificates/candidateD/edges.py) regenerates the orbits of a side and an assignment together under the automorphisms of each triangulation. An image of an assignment is computed by mapping its six diagonal edges. The automorphisms taking one assignment to another take square boundaries to square boundaries. Orbit representatives use the least assignment index followed by the least edge index within the stabilizer. This gives 64 cases for boundary sides and 100 for all other sides.

Suppose a boundary side has product at most $`.60`$. The [checker](../Certificates/last/rim.py) starts with products in $`[.4112,.811]`$ on the six diagonals, $`[.54,.60]`$ on this side and $`[.54,.811]`$ on the other 59 sides. The 64 binary covers at $`.60`$ are verified against these domains. The [angular comparison](#14-angular-comparisons-on-a-fixed-triangulation) is unchanged. There are 69 strict exclusions, the least energy excess over $`U`$ greater than $`.00018459`$. Hence **each of the 24 products is above $`.60`$**.

Run `bash rim.sh` after the previous graph checks and compilation of the angular kernel. The [Worldstream transcript](../Verification/compact.log) gives the individual bounds.

### Six opposite-diagonal checks on the two ambiguous triangulations

Let $`t`$ be the product at a selected square diagonal of the triangulation and $`s`$ that at the unchosen pair. There are 20 orbits of a chosen diagonal and an assignment, computed by [`diagonals.py`](../Certificates/candidateD/diagonals.py). The starting domain uses $`[.60,.811]`$ on the quadrilateral sides, $`[.54,.811]`$ on the other 36 reference sides and $`[.4112,.811]`$ on the six added diagonals.

[The lower check](../Certificates/last/opposites.py) excludes $`s\le.10`$ on the six orbits in rows 132 and 148. Only these two rows have alternative assignments. The other fourteen orbits need no comparison. It uses [`linear.py`](../Certificates/last/linear.py), which adds the following term to the energy. Here $`u_1,\ldots,u_4`$ are the four side products of the marked square.

```math
.12\Big(\sum_{a=1}^4 u_a-.84(1+t)-(1+s)/.84\Big).
```

The sum of side products is the scalar product of the two diagonal sums. The bracket is minus half the squared difference of those sums after multiplying them by $`\sqrt{.84}`$ and $`1/\sqrt{.84}`$ respectively. Thus the modified sum is a lower bound. The four sides and the selected diagonal receive their linear terms before splitting costs over faces. The unchosen pair receives its linear term in its one-variable comparison, and the negative constant is deducted once. The least excess is above $`.00054217`$.

Run `bash opp.sh` after the boundary-side check. The [transcript](../Verification/compact.log) lists all six exclusions. No improved upper bound on the chosen diagonal is used.

### Common sides

The remaining target is existential. We need some labelling in which every side product is at least $`.57`$. Any such labelling is admissible, so all universal statements above will hold in it.

For a triangulation with a single assignment put $`C=D\setminus R`$. For one with assignments $`R,S`$ put $`C=D\setminus(R\cup S)`$. Every edge in $`C`$ is a side in each assignment. Fix any admissible assignment $`R`$. Of the 100 nonboundary assignment and side orbits, 96 are in $`C`$. The [orbit computation](../Certificates/candidateD/classes.py) takes the joint action on the assignment and marked edge, identifies boundary sides by incidence and checks the actual three side classes of the reference. The classes with representatives $`(0,4),(0,8),(0,12)`$ in [the final labelling](../Certificates/labelled/config.py) have 24, 12, 24 members. The first is precisely the set of boundary sides.

In [the comparison](../Certificates/last/orbit.py) with argument 3, assume that the marked common side has product at most $`.57`$. The initial lower bounds are $`.4112`$ on the six added diagonals, $`.60`$ on the 24 boundary sides and $`.54`$ on the remaining sides. Initially the upper bounds are $`.811`$, apart from the marked edge. The 96 trees use closed subdivisions at $`.60`$. The [145 angular exclusions](../Verification/compact.log) give minimum excess above $`U`$ greater than $`.00003643`$. Together with the boundary sides, this proves $`t_e>.57`$ throughout $`C`$.

### The two ambiguous triangulations

Suppose no assignment achieves the target. An admissible $`R`$ must then come from a triangulation with two assignments. We can mark a side $`e`$ of $`R`$ with $`t_e<.57`$. By the preceding result this side lies in $`S\setminus R`$ and cannot be a boundary side. There are just four joint orbits. The identifiers in [the verifier](../Certificates/last/free57.py) refer to the one-based row of [the hull list](../Certificates/area/pass4.g6), the zero-based assignment number in [`cuts.json`](../Certificates/candidateD/cuts.json) and the zero-based edge in lexicographic order.

| Row | Assignment | Marked edge |
|---:|---:|---:|
| 132 | 0 | 19 |
| 132 | 1 | 17 |
| 132 | 1 | 26 |
| 148 | 0 | 12 |

The starting boxes use $`[.4112,.811]`$ on $`R`$, $`[.60,.811]`$ on the boundary sides, $`[.57,.811]`$ on the other sides in $`C`$, and $`[.54,.811]`$ on the remaining sides. The upper endpoint for $`e`$ is $`.57`$. The six opposite pairs to $`R`$ have lower endpoint $`.10`$. Each is a nonedge, determined by the two common neighbors of the chosen edge. The augmented [angular check](../Certificates/last/advanced.py) uses these endpoints in the 210 nonedge intervals.

**Switching assignments.** The sides of $`S`$ are exactly $`C\cup(R\setminus S)`$. Hence the hypothesis of failure implies

```math
\text{there exists }f\in R\setminus S\text{ with }t_f<.57.
```

This implication needs no hypothesis that $`S`$ was admissible at the beginning. On any current box let $`J`$ be the set of possible $`f`$, using just the current lower endpoints.

* If $`J`$ is empty, the choice $`S`$ works. No inequality specific to $`R`$ needs to be transferred to $`S`$.
* If $`J`$ consists of just one edge, a terminal comparison can reduce its upper endpoint to $`.57`$.
* For larger $`J`$ the angular comparison may ignore this extra condition.

Every split in [the forest](../Certificates/last/free57.xz) fixes an index and an interior rational cut, $`.60`$ or $`.535`$. Both closed halves must pass. The verifier regenerates the intervals from the Certificates directory, checks that a switch has empty $`J`$, and requires a strict energy exclusion at each other leaf. No bound on a sum of diagonal products is used. There are 317 comparisons and six switches. The least excess above $`U`$ exceeds $`.00002649`$ in [the Worldstream replay](../Verification/compact.log). Every failure of the existential target has thus been excluded.

The resulting assignment has 24 boundary products above $`.60`$ and 36 further side products at least $`.57`$. It satisfies all premises for [the final inequality](#23-the-final-bound-and-equality).

## 17. Labelled energy inequalities

See [the exact final comparison](#23-the-final-bound-and-equality) for all numerical bounds and geometric prerequisites.

### Reference coordinates

Let $`X`$ be the exact stationary configuration in [the local theorem](#2-the-octahedral-orbit-and-optimal-alignment), with Gram matrix $`S`$. Write $`G`$ for a competing labelled Gram matrix and $`E`$ for Coulomb energy, counting unordered pairs once. In `config.py` take the 24 proper signed permutations of

```math
(10^{30},512488305191310234004645741210,290468124012041467714135265812)
```

and round the products after normalization to the nearest $`10^{-12}`$, obtaining $`a_{ij}`$. By the local parameter enclosures the two nonleading input ratios are each within $`10^{-30}`$ of the exact ratios. Normalization changes a vector by at most twice the input error relative to a unit or longer reference. Thus every normalized product before rounding is within $`6\cdot10^{-30}`$ of $`S_{ij}`$. The checker uses $`|a_{ij}-S_{ij}|<10^{-12}`$.

### Algebra and provenance of the labelled test

The algebra develops the method of [Section 14 of the 18-point proof](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md). The rational verifier expands the integer factors without using the numerical optimizer.

At root $`i`$ write $`z_{ij}`$ for the two real components of the tangent projection of point $`j`$ as a complex number in any orthonormal frame. Use endpoint-dependent polynomial vectors $`\phi_{ik}(j,t_{ij})`$ of the affinely normalized products. Real Gram matrices $`F_{ik}`$ give nonnegative quadratic forms on

```math
\rho_{ik}+\sum_{j\ne i}\phi_{ik}(j,t_{ij})z_{ij}^k
```

Here $`\rho_{ik}=0`$ except for the constant slot at $`k=0`$. In that slot, labelled `g`, both $`\rho`$ and each summand's feature are one, making the total 24. A slot $`(j,m)`$ is zero for every other endpoint and is $`T_m(\widehat t_{ij})`$ at endpoint $`j`$, using the affine coordinate on the pair interval. The matrix $`F_{ik}`$ is the product of the recorded integer factor and its transpose divided by $`4^e`$, with the exponent $`e`$ stored for that block. The scalar tested is the Hermitian quadratic form on this complex vector. Each cross term is twice the corresponding bilinear form times $`Q_k`$. For products $`u,v`$ incident at the root and $`w`$ opposite it,

```math
Q_0=1,\quad Q_1=w-uv,\quad Q_{k+2}=2(w-uv)Q_{k+1}-(1-u^2)(1-v^2)Q_k .
```

For every triple the checker subtracts the cross terms at all three roots from the sum of three univariate shares, one for each pair in that triple. It subtracts further squares weighted by 1, interval factors $`1\pm x`$ and the Gram determinant. The constant Chebyshev coefficient minus the absolute sum of the others bounds the remainder from below. Denote the resulting lower bound by $`c_T`$.

Collect for each pair the 22 shares, both rooted diagonal and linear terms, all labelled Legendre terms $`2(Z_l)_{ij}P_l(t)`$ and the positive squared penalty into $`K_{ij}(t)`$. The labelled matrices $`Z_l`$ are also certified by rational factors. Substituting $`t=1-s^2/2`$, the checker subtracts squares with normalized chord weights $`1\pm\xi`$ from $`1-s K_{ij}`$. The same coefficient test and division by a positive lower bound on $`s`$ give a nonnegative loss $`\epsilon_{ij}`$ in $`1/s\ge K_{ij}-\epsilon_{ij}`$. Summing and applying the addition formula gives

```math
B=\sum_T c_T-\sum_i\rho_{i0}^T F_{i0}\rho_{i0}
 -\sum_l\operatorname{tr}Z_l-\sum_{i<j}\epsilon_{ij}.
```

To justify the sum, let $`P`$ be the total squared penalty, $`R`$ the sum of the rooted forms, and $`Z`$ the sum of the full Legendre trace products. Write $`R_0=\sum_i\rho_{i0}^T F_{i0}\rho_{i0}`$ and $`Z_0=\sum_l\operatorname{tr}Z_l`$. Let $`A_T`$ denote the three shares at $`T`$ less its rooted cross terms, before removing any weighted squares. Then

```math
\sum_e K_e-P=R-R_0+Z-Z_0+\sum_T A_T.
```

Indeed each share occurs exactly once on each side. The cross terms in $`R`$ cancel those in $`A_T`$, leaving exactly the diagonal and linear parts in the pair polynomials. Since $`R,Z\ge0`$ and $`A_T\ge c_T`$ in the basic comparison, the stated lower bound follows. Section 23 describes how the supplementary terms and signed credits modify this identity.

The 24 permutations compress storage. [`compact.py`](../Certificates/labelled/compact.py) expands the proposed factors and the verifier checks all 276 pairs and all 2,024 triples. Coverage never depends on any symmetry of the competing configuration.

### Sorting square diagonals

Let $`x\le y`$ be the two diagonal products in a square. The three crossing exclusions, convexity and the presence of a chosen diagonal in $`D`$ imply the six supports in [the final comparison](#23-the-final-bound-and-equality). Each support has a positive chord lower bound. On a given pair the physical-to-normalized product transformation stays fixed, while the chord interval for checking the minorant can change with the role.

There are separate chord minorants on each of the role intervals. For each of the twelve labelled pairs the verifier recomputes the signed lower bounds using its own polynomial shares. It extracts a constant $`c`$ by evaluating the chord residual divided by the chord at the midpoint, adds $`c`$ to the tested pair polynomial and applies the ordinary residual calculation. This proves a credit $`c-\epsilon`$ of either sign. For each square it charges the minimum of the six sums assigning compatible roles to the diagonals. In particular no assignment, distribution or equality of actual diagonals is assumed.

For the resulting lower bound add the sum of the signed role credits to $`B`$ above, and deduct the weighted constants for the additional inequalities. In the expression for $`B`$, the ordinary $`\epsilon_{ij}`$ is set to zero on every pair using credits. See [the complete sign accounting](#23-the-final-bound-and-equality).

The angle estimates use the four-corner comparison and the uniform product cap. The maximum possible azimuth cosine for products $`u,v`$ on the two spokes is

```math
\frac{.811-uv}{\sqrt{(1-u^2)(1-v^2)}}.
```

For fixed $`v`$ the derivative with respect to $`u`$ has the sign of $`.811u-v`$. Its maximum over an interval is at an endpoint, and likewise in $`v`$. [`angles.py`](../Certificates/labelled/angles.py) checks the endpoints on $`[.54,.811]^2`$ and the induced path of length four at each vertex. The path accounts for the four triangles, since they are all facial, and the two ends correspond to the one square sector. The proof of the additional weights now follows from the sector estimates in [the geometry of the final comparison](#23-the-final-bound-and-equality).

## 18. Harmonic moment inequalities

These inequalities are valid for any configuration of 24 unit vectors $`x_i`$ with Coulomb energy $`E\le U=223.347074052`$. The underlying bounds use no labelling, symmetry, hull or stationarity assumptions. A numerical moment profile can suggest which inequalities will help a particular comparison. Only the exact inequalities and the eventual dual verification enter a proof.

The [replay](../Verification/compact.log) checks the global minorant, the three operator norm bounds, the mixed traces, the degree-seven projection and all 13 trilinear comparisons. The polynomial checks are rational. Each supplied inequality has the form

```math
C+\sum_{i<j<k}p(t_{ij},t_{ik},t_{jk})\ \ge\ 0,
 \qquad t_{ij}=x_i\cdot x_j .
```

Here $`C`$ is the field CONSTANT, and rows returns $`p`$ in unnormalized product coordinates. A nonnegative multiple of the sum may be subtracted from the energy before bounding it below. The labelled verifier must still check its own interval inequalities, including these extra polynomials.

### The energy budget and the frame operators

Write $`P_r`$ for the Legendre polynomial with $`P_r(1)=1`$. By the spherical harmonic addition formula one may take a column $`Y_r(x)`$ of $`2r+1`$ real spherical harmonics of degree $`r`$ with

```math
Y_r(x)^T Y_r(y)=P_r(x\cdot y),\qquad \|Y_r(x)\|=1.
```

Write $`G_r=[P_r(t_{ij})]`$, $`S_r=\sum_i Y_r(x_i)`$ and $`D_r=\|S_r\|^2=\sum_{i,j}P_r(t_{ij})`$. Thus $`0\le D_r\le576`$.

[`check_moment.py`](../Certificates/labelled/check_moment.py) uses the coefficients $`h_r`$ of a degree-thirteen minorant specified in the same file. With $`h(t)=\sum_{r=0}^{13} h_rP_r(t)`$ it proves $`1-s h(1-s^2/2)>0`$ for $`0\le s\le 2`$ by rational Bernstein subdivision. The $`h_r`$ for $`r>0`$ are nonnegative. Subtracting the 24 diagonal terms from the ordered sums gives

```math
\sum_{r=1}^{13} h_r D_r
 \le 2U-552 h_0+24\sum_{r=1}^{13} h_r
 = B=\frac{340803171}{1562500000}.
```

For $`1\le r\le7`$, use $`B_r=B/h_r`$ to bound $`D_r`$. For higher orders use $`B_r=576`$.

Set $`d=2k+1`$, $`m_k=24/d`$ and

```math
A_k=\sum_iY_k(x_i)Y_k(x_i)^T-m_k I_d.
```

This matrix is traceless. Expanding $`P_k^2=1/d+\sum_{r>0}v_rP_r`$ gives

```math
\operatorname{tr} A_k^2
  =\operatorname{tr}G_k^2-24m_k=\sum_{r>0}v_rD_r
  \le B\max_{v_r>0}\frac{v_r}{h_r},\qquad k=1,2,3.
```

The checker verifies the expansion, $`v_r\ge0`$, and positivity of the needed $`h_r`$. For any eigenvalue $`u`$ of $`A_k`$, the remaining eigenvalues sum to $`-u`$. Cauchy therefore gives $`u^2\le(d-1)\operatorname{tr}A_k^2/d`$. We obtain the following strict bounds.

| $`k`$ | Upper bound on $`\operatorname{tr}A_k^2`$ | $`C_k`$ with $`\lVert A_k\rVert_{\mathrm{op}}<C_k`$ |
|---:|---:|---:|
| 1 | .305382 | .452 |
| 2 | .597799 | .692 |
| 3 | 2.250623 | 1.389 |

### Centered and mixed cubic traces

For $`\sigma=\pm1`$ the eigenvalue bound gives

```math
C_k\operatorname{tr} A_k^2-\sigma\operatorname{tr} A_k^3\ge0,\qquad
 \operatorname{tr} A_k^3=\operatorname{tr}G_k^3-3m_k\operatorname{tr}G_k^2+48m_k^2.
```

The trace relation follows by multiplying out the shift, since the unshifted frame operator has the same nonzero eigenvalues as $`G_k`$. [`moment3.py`](../Certificates/labelled/moment3.py) provides both signs and all three indices, with the positive sign used by default. In the cube of $`G_k`$, three distinct indices give six copies per triangle of the product of its three $`P_k`$ values. Exactly two distinct indices give six copies per unordered pair of $`P_k(t)^2`$.

Let $`\beta=\sigma m_k+C_k`$ for $`k\le3`$. Then

```math
\beta G_k-\sigma G_k^2\succeq0.
```

Indeed, test $`\beta I-\sigma\sum_iY_k(x_i)Y_k(x_i)^T`$ on arbitrary linear combinations of the $`Y_k(x_i)`$. Taking the trace against $`G_r\succeq0`$ gives the [mixed inequalities](../Certificates/labelled/mixed.py)

```math
\beta\operatorname{tr}(G_kG_r)-\sigma\operatorname{tr}(G_k^2 G_r)\ge0.
```

For $`k=4`$ and $`\sigma=1`$ the same conclusion holds with $`\beta=\frac74(m_3+C_3)`$. The Legendre recurrence gives $`G_1\circ G_3=(4G_4+3G_2)/7`$ with entrywise product $`\circ`$. The Schur product theorem applied to $`G_1`$ and $`(m_3+C_3)I-G_3`$ bounds $`G_1\circ G_3`$ above by $`(m_3+C_3)I`$.

### Projecting tensor products

Consider the matrix-valued polynomial

```math
V(x)=Y_a(x)Y_b(x)^T.
```

Let $`\Pi_d`$ denote orthogonal projection in the variable $`x`$ onto the spherical harmonic subspace of degree $`d`$, applied entrywise. Put $`V_d=\Pi_d V`$. The potential degrees are $`|a-b|, |a-b|+2,\ldots,a+b`$. To see this, restriction of a homogeneous polynomial of degree $`a+b`$ to the sphere gives degrees at most $`a+b`$ of that parity. For $`a\ge b`$ and $`d<a-b`$, the inner product of a degree-$`a`$ harmonic with the product of degrees $`d,b`$ vanishes by orthogonality. Exchanging $`a,b`$ proves the other case.

Let

```math
P_a(t)P_b(t)=\sum_d w_dP_d(t).
```

The matrix Frobenius inner product is $`\langle V(x),V(y)\rangle=P_a(x\cdot y)P_b(x\cdot y)`$. Project this identity in $`x`$ and $`y`$ separately. Each zonal kernel $`P_d(x\cdot y)`$ has degree $`d`$ in each variable in the harmonic sense. Thus

```math
\langle V_d(x), V_e(y)\rangle=\mathbf{1}_{d=e}\,w_dP_d(x\cdot y),
 \qquad
 \left\|\sum_i V_d(x_i)\right\|_F^2=w_d D_d.                         \tag{1}
```

This identity also proves nonnegativity of the weights. Only strictly positive weights are used as divisors.

#### Exact projection in three scalar variables

The projection machinery in [`framechannel.py`](../Certificates/labelled/framechannel.py) uses the spherical Laplacian. For $`u=x\cdot h`$, $`v=y\cdot h`$, $`w=x\cdot y`$, on unit inputs,

```math
\Delta_x f=(1-u^2)f_{uu}+(1-w^2)f_{ww}
       +2(v-uw)f_{uw}-2u f_u-2w f_w .
```

This follows by projecting the gradients of $`u,w`$ onto the tangent plane and using $`\Delta_x u=-2u`$, $`\Delta_x w=-2w`$. On the monomial $`u^i v^j w^k`$ the diagonal coefficient is $`-(i+k)(i+k+1)`$ and the other terms are

```math
i(i-1)u^{i-2}v^jw^k+
 k(k-1)u^iv^jw^{k-2}+
 2ik u^{i-1}v^{j+1}w^{k-1}.
```

Terms with zero coefficient are omitted. For the finite set of possible degrees $`\mathcal D`$, the polynomial operator

```math
\prod_{e\in\mathcal D\setminus\{d\}}
 \frac{\Delta_x+e(e+1)}{e(e+1)-d(d+1)}
```

acts as $`\Pi_d`$, by the eigenvalues $`-e(e+1)`$. Swapping variables gives the projection in $`y`$. The checker additionally reconstructs the original product by summing its projected polynomials and checks their Laplace eigenvalue equations.

#### The angular frame inequality

Take $`a=k`$, $`b=r`$ and $`M_d=\sum_i V_d(x_i)`$. Testing the frame bound on the columns of $`M_d`$ gives

```math
\beta w_d D_d-\sigma\sum_h\|M_d^TY_k(x_h)\|^2\ge0.               \tag{2}
```

Here $`h`$ denotes a site index. The kernel for the sum over three ordered indices $`i,j,h`$ is obtained by projecting

```math
P_k(x_i\cdot x_h)P_k(x_j\cdot x_h)P_r(x_i\cdot x_j)
```

to degree $`d`$ in $`x_i`$ and independently degree $`d`$ in $`x_j`$ before evaluating at the sites. This is precisely the expansion of the second term. The projections never increase total degree. [`channel7.py`](../Certificates/labelled/channel7.py) takes $`k=1,r=6,d=7,\sigma=1`$ and $`\beta=8.452`$, giving a degree-eight inequality. In this case $`w_7=7/13`$.

### Trilinear inequalities

In (1) take $`a,b`$ as before and project in degree $`c`$ with weight $`w=w_c>0`$. Define

```math
T_{abc}=\frac1w\sum_{h,i,j}Y_a(x_i)^T V_c(x_h)Y_b(x_j)
       =\frac1w S_a^T\left(\sum_h V_c(x_h)\right)S_b .
```

Its kernel in $`x_h,x_i,x_j`$ is the projection of $`P_a(x_h\cdot x_i)P_b(x_h\cdot x_j)`$ to degree $`c`$ in $`x_h`$, divided by $`w`$. Cauchy and (1) give

```math
|T_{abc}|\le\sqrt{D_aD_bD_c/w}.                                 \tag{3}
```

For each tag in [`triform.py`](../Certificates/labelled/triform.py) choose one degree $`f`$ in the list $`(a,b,c)`$, leaving two degrees $`i,j`$. The file fixes a positive rational $`p`$ and a sign $`\sigma`$. Its integer square root gives a rational $`K`$ with $`K^2w\ge B_f`$. Applying the weighted arithmetic-geometric mean inequality to the remaining factors of (3) gives

```math
\frac K2(p D_i + D_j/p)-\sigma T_{abc}\ge0.                     \tag{4}
```

When degrees repeat, remove only one occurrence. The checker verifies the normalization, the simultaneous harmonic degrees $`a,b,c`$ and the coefficient bound. In particular the total product degree of the projected polynomial is at most $`(a+b+c)/2`$, also checked directly. Every supplied polynomial has total degree at most ten.

Several bounds have zero slack at the reference orbit. For example $`D_2=D_7=0`$ there. For degree two the invariant quadratic is proportional to the squared radius and has no harmonic part. For degree seven, invariance under the three half turns forces all powers of the three coordinates to be odd. Factoring out $`xyz`$ leaves a polynomial in $`x^2,y^2,z^2`$ of degree two which changes sign under odd permutations. Such an alternating polynomial must contain the three pairwise differences as factors and hence vanishes. Averaging the harmonics over the orbit proves both cancellations. Thus (2) for channel7 and (4) for tri277 and tri677 are equalities at the reference. No symmetry of the competing tuple is required.

### Converting the sums for the labelled verifier

Each expression is the sum of an ordered pair term $`B(t)`$ over $`24^2`$ pairs and an ordered triple term $`Q(u,v,w)`$ over $`24^3`$ triples. The conversion used throughout is as follows.

* All equal indices give the constant $`24(B(1)+Q(1,1,1))`$.
* For exactly two distinct labels, each unordered pair contributes $`2(B(t)+Q(1,t,t)+Q(t,1,t)+Q(t,t,1))`$. Divide this polynomial by 22 and attach it to every triangle containing the pair.
* For three distinct labels add the sum of the six argument permutations of $`Q`$ to the triangle. Equal exponents still have their full multiplicities.

The [independent expansion check](../Certificates/labelled/check_channels.py) enumerates the assignments of two labels and compares every coefficient of these converted sums with the modules supplied to the labelled test. For (2) the triple polynomial at $`(1,1,1)`$ has magnitude $`w_d^2`$. Indeed its value before the sign is $`\|V_d(x)^TY_k(x)\|^2`$ and the projected vector is a scalar multiple of $`Y_r(x)`$ by invariance under all rotations fixing $`x`$. Its scalar product with $`Y_r(x)`$ is $`w_d`$ by (1). The checker also tests this identity directly. For (4), evaluating the projected kernel on three identical sites gives $`w/w=1`$.

## 19. Rational integration of harmonic products

Take $`a=b=7`$ in equation (1) of [the frame proof](#18-harmonic-moment-inequalities). For each even $`\ell\le14`$ let $`w_\ell=[P_\ell]P_7^2`$. There are isometric embeddings $`J_\ell`$ of degree-$`\ell`$ harmonic coordinates into the real $`15`$-by-$`15`$ matrices such that

```math
V_\ell(x)=\sqrt{w_\ell}\,J_\ell Y_\ell(x).
```

Indeed, the two families $`V_\ell(x)/\sqrt{w_\ell}`$ and $`Y_\ell(x)`$ have identical pairwise inner products, so the linear map sending the second family to the first is well-defined and isometric. The coordinates $`Y_\ell(x)`$ span the whole space by independence of the harmonics. The images of different $`J_\ell`$ are orthogonal.

For $`v\in\mathbb R^{15}`$ set $`f(x)=v^TY_7(x)`$ and $`s_\ell(v)=\|J_\ell^T(vv^T)\|^2`$. With normalized surface measure $`\sigma`$, orthogonality gives

```math
\|v\|^2=15\int f^2\,d\sigma,\qquad
 s_\ell(v)=\frac{2\ell+1}{w_\ell}\int |\Pi_\ell(f^2)|^2\,d\sigma.
```

The second formula follows by expanding $`f^2=\langle vv^T,\sum_\ell V_\ell(x)\rangle`$.

In Cartesian coordinates $`x,y,z`$ the integration basis at degree $`k`$ consists of $`P_k(z)`$ and the real and imaginary parts of $`(x+iy)^m P_k^{(m)}(z)`$ for $`1\le m\le k`$. These are the usual associated Legendre harmonics in real form. The checker verifies their nonzero norms and pairwise orthogonality at the required degrees. All integrations use zero for an odd exponent and otherwise the normalized sphere moment

```math
\int x^{2a}y^{2b}z^{2c}\,d\sigma=
 \frac{(2a-1)!!(2b-1)!!(2c-1)!!}{(2a+2b+2c+1)!!},
```

where $`(-1)!!=1`$. This follows by writing a standard Gaussian vector as its independent length and unit direction. Write $`f`$ as an arbitrary linear combination of the fifteen degree-seven basis functions. For every basis function $`g`$ of degree $`\ell`$, $`\int f^2 g\,d\sigma`$ is a quadratic form in these fifteen coefficients. Sum its square divided by $`\int g^2\,d\sigma`$ to get the integral in the formula for $`s_\ell`$. The [quartic checker](../Certificates/labelled/check_quartic7.py) imports the integration formulas from [`check_octet5.py`](../Certificates/labelled/check_octet5.py) and compares all degree-four coefficients in [the degree-seven identities](#20-a-joint-estimate-for-three-moments).

## 20. A joint estimate for three moments

The [quartic7 module](../Certificates/labelled/quartic7.py) supplies one degree-ten comparison, sharp at the octahedral trial. Use the notation of [the harmonic frame proof](#18-harmonic-moment-inequalities). In particular $`B`$ denotes the global ordered energy allowance there and $`\sum_{\ell=1}^{13} h_\ell D_\ell\le B`$.

For $`V(x)=Y_7(x)Y_7(x)^T`$ use the same isometries as in [the projection formulas](#19-rational-integration-of-harmonic-products), with weights $`w_k=[P_k]P_7^2`$. Thus the degree-$`k`$ component is $`\sqrt{w_k}J_kY_k(x)`$. Put $`v=S_7`$ and

```math
s_k=\|J_k^T(vv^T)\|^2,\qquad \|v\|^4=D_7^2.
```

Two identities control the needed components simultaneously,

```math
\begin{aligned}
 s_4-\frac{11}{38}s_2+\frac{15}{26}s_6&=\frac{572}{4845}D_7^2,\\
 s_6+\frac{349622}{296085}s_4+\frac{16445}{59217}s_{10}
 &=\frac{342056}{1480425}D_7^2.
\end{aligned}
```

In fact these hold for any real $`v`$ with $`D_7=\|v\|^2`$. The [checker](../Certificates/labelled/check_quartic7.py) proves them as polynomial identities in the 15 coefficients of $`v^TY_7`$. It uses the spherical integration and orthogonal projection formulas in the projection formulas and compares the complete quartic coefficient arrays.

For $`k=2,4,6`$ define

```math
T_k=\frac{\langle J_k^T(vv^T),S_k\rangle}{\sqrt{w_k}} .
```

Its polynomial is obtained by projecting $`P_7(x\cdot y)P_7(x\cdot z)`$ in $`x`$ onto degree $`k`$, dividing by $`w_k`$ and summing over all ordered triples. The total degree of the product variables after projection is at most $`(14+k)/2\le10`$. The checker also compares the final coefficients with those obtained by projecting the product of orders $`k,7`$ onto degree 7 as in the trilinear proof.

Choose $`(a_2,a_4,a_6)=(23/10,-16/10,1)`$. Cauchy applied to the three weighted inner products gives

```math
\left|\sum_k a_kT_k\right|^2
 \le \left(\sum_k h_kD_k\right)\left(\sum_k\frac{a_k^2s_k}{w_kh_k}\right)
 \le \frac{B}{w_6h_6}(s_6+t s_2+u s_4),
```

where $`t=a_2^2w_6h_6/(w_2h_2)`$ and $`u=a_4^2w_6h_6/(w_4h_4)`$. Solving the first identity for $`s_2`$ gives

```math
s_6+t s_2+u s_4=b s_6+(u+38t/11)s_4-\frac{38t}{11}\frac{572}{4845}D_7^2,\quad
 b=1+\frac{38t}{11}\frac{15}{26}.
```

The checker verifies $`u+38t/11\le b\cdot349622/296085`$. By the second identity and $`s_{10}\ge0`$, the final right side is at most

```math
\left(b\frac{342056}{1480425}-\frac{38t}{11}\frac{572}{4845}\right)D_7^2.
```

The parenthetical factor times $`B/(w_6h_6)`$ is below $`3.784^2`$, checked rationally. The resulting signed inequality is

```math
3.784 D_7-2.3T_2+1.6T_4-T_6\ge0 .
```

At the trial $`S_7=0`$. In fact, a degree-seven harmonic invariant under proper signed permutations would have to be odd in each coordinate by the diagonal sign changes. After division by $`xyz`$ it would be alternating of degree two in $`x^2,y^2,z^2`$, which is impossible since the Vandermonde has degree three. The identity at the trial is not used as a hypothesis. The conversion to an ordered constant and unordered triangle terms uses the same index accounting as in the frame comparison. The [replay](../Verification/compact.log) checks the expansion.

## 21. Polynomial bounds from the tangent forces

These cuts use stationarity of the actual competing configuration. Their radial polynomial comparisons and the resulting inequalities are exact. A numerical violation by a proposed moment vector is a diagnostic. Proving exclusion of an entire domain also requires a verified energy comparison incorporating the cuts.

Let $`x_i`$ be distinct unit vectors and $`t_{ij}=x_i\cdot x_j`$. The Coulomb energy counts every unordered pair once. Write $`h(t)=(2-2t)^{-3/2}`$. The spherical force at vertex $`i`$ is

```math
F_i=\sum_{j\ne i}h(t_{ij})(x_j-t_{ij}x_i).
```

A global minimizer has $`F_i=0`$. In particular, testing against any $`x_k`$ with $`k\ne i`$ yields

```math
(1-v^2)h(v)+\sum_{j\ne i,k} h(u)(w-uv)=0,\qquad
 u=t_{ij},\quad v=t_{ik},\quad w=t_{jk}.
 \tag{1}
```

The Cauchy inequality on the tangent plane gives $`|w-uv|\le\sqrt{(1-u^2)(1-v^2)}\le1`$.

### Domains and labels

Use the labelling of [`config.py`](../Certificates/labelled/config.py). A label represents a proper signed permutation of three coordinates. Left multiplication permutes the 24 labels regularly. Given $`i`$ there is exactly one such permutation of the labels taking $`0`$ to $`i`$. For a fixed $`k_0\in\{1,\ldots,23\}`$ denote the image of $`k_0`$ under it by $`k(i)`$. Choosing the test vectors this way is valid for any configuration. The regular action only specifies coefficients.

All radial enclosures are on the intervals returned by `boxes(2000,mode="d54")`, one for each pair, in the configuration file. Call these $`I_{ij}`$. The finite proof only uses the enclosures when the actual domain lies in those intervals. The function `forcepoly.domain` checks the inclusion with rational endpoints. In particular the `d57`, `d60` and `hull` boxes are subsets. The 16 distinct rounded reference products select groups of coefficients. They do not replace any variable inner product in (1).

### Constant test directions

[`forcepoly.py`](../Certificates/labelled/forcepoly.py) reads integers from [`forcepoly.json`](../Certificates/labelled/forcepoly.json) and divides by $`10^{18}`$, with coefficients in ascending powers of the physical product. It checks polynomials $`p_{ij}`$ of degree at most eight and $`q_{ij}`$ of degree at most ten satisfying

```math
q_{ij}(t)\ge |p_{ij}(t)-h(t)|\quad(t\in I_{ij}).
 \tag{2}
```

For a fixed $`k_0`$ and $`\sigma\in\{-1,1\}`$, let $`k=k(i)`$ and use one summand for every $`j\ne i,k`$,

```math
q_{ij}(u)+\frac{q_{ik}(v)+\sigma(1-v^2)p_{ik}(v)}{22}
 +\sigma p_{ij}(u)(w-uv).
 \tag{3}
```

Sum first over $`j`$, then over $`i`$. This sum is **nonnegative**. Indeed (1) cancels the exact force part, and (2) bounds the remaining signed error since $`1-v^2`$ and $`|w-uv|`$ are at most one. Dividing by 22 counts the self term exactly once. Every monomial has total degree at most ten.

The function `source(index)` returns a zero external constant and a polynomial `rows(t)` for each sorted triple of vertices. The three axes of this polynomial follow lexicographic order on its three edges. An index from 1 to 23 selects that $`k_0`$ and the sign in the file. Adding 23 reverses the sign on the tested force while retaining the same positive error bound. Index 0 sums the first 23 inequalities. Any sign choices are valid.

### Conditioning on the opposite square corner

For each root choose $`k_0=1`$, the opposite corner of its reference square. Put $`[l,r]=I_{ik}`$ and let

```math
\phi(v)=\sigma T_m\left(\frac{2v-l-r}{r-l}\right),\qquad m=0,\ldots,4.
```

Here $`T_m`$ is a Chebyshev polynomial of the first kind. Thus $`|\phi|\le1`$. Multiply (1) by $`\phi(v)`$. The important simplification is

```math
(1-v^2)h(v)=\frac{1+v}{2\sqrt{2-2v}} .
```

This avoids approximating the singular derivative on the widest diagonal interval. [`forcecond.py`](../Certificates/labelled/forcecond.py) checks a one-sided polynomial bound of degree ten,

```math
b(v)\ge\frac{(1+v)\phi(v)}{2\sqrt{2-2v}} .
```

For each remaining pair it verifies (2) with degree at most $`8-m`$ for $`p_{ij}`$ and ten for $`q_{ij}`$. These coefficients are in [`forcecond.json`](../Certificates/labelled/forcecond.json), again in ascending powers with scale $`10^{18}`$.

For every $`j\ne i,k`$ use

```math
q_{ij}(u)+\frac{b(v)}{22}
 +\phi(v) p_{ij}(u)(w-uv).
 \tag{4}
```

The sum is nonnegative by (1), the upper bound on the self term and $`|\phi(v)(w-uv)|\le1`$. The degree is at most $`(8-m)+m+2=10`$. Index $`2m`$ selects the negative sign and index $`2m+1`$ the positive sign.

### Projections weighted by the product error

[`forcecenter.py`](../Certificates/labelled/forcecenter.py) uses the test $`\phi(v)=(v-b)/B`$ where $`b`$ is the rounded reference product on $`ik`$, $`[l,r]=I_{ik}`$ and $`B=\max(b-l,r-b)>0`$. The target $`k=k(i)`$ is never the opposite corner in this family. Once more $`|\phi|\le1`$. For a chosen target label sum the following over $`j\ne i,k`$ and all $`i`$.

```math
\phi(v)p_{ij}(u)(w-uv)+q_{ij}(u)D_{ij}(v)
 +\frac{\phi(v)p_{ik}(v)(1-v^2)+q_{ik}(v)}{22}.
```

Here $`p`$ has degree seven. Away from the diagonal, take $`D_{ij}=1`$ and the degree-ten $`q`$ from the preceding section for $`m=1`$. On a diagonal $`ij`$, use the degree-eight $`q`$ and its matching $`p`$ from [`forcecenter.json`](../Certificates/labelled/forcecenter.json) with

```math
D_{ij}(v)=\frac{d+(v-b)^2/d}{2B},
 \qquad d=\begin{cases}0.08 & b>0.60,\\0.25& b\le0.60.\end{cases}
```

Then $`D_{ij}(v)\ge |\phi(v)|`$ by a square, and $`q_{ij}(u)D_{ij}(v)`$ still has total degree at most ten. Thus (1) and (2) give nonnegativity. This adjustment reduces the effect of the large diagonal error near the target product.

The three tags sum these inequalities over the target label sets $`(8,12,16)`$, $`(6,9,11,13,14,17,19,20,23)`$ and $`(13,19)`$ respectively.

### Checking the radial comparisons

Put $`s=\sqrt{2-2t}`$, so $`t=1-s^2/2`$. For both $`d=\pm1`$, inequality (2) follows by nonnegativity of

```math
s^3\big(q_{ij}(1-s^2/2)+d p_{ij}(1-s^2/2)\big)-d .
```

The check for the diagonal term uses

```math
s\,b(1-s^2/2)-\frac{1+(1-s^2/2)}{2}\phi(1-s^2/2).
```

All denominators cleared here are positive. Integer square roots of the scaled squared chord endpoints give an enclosing chord interval, using an extra unit at its upper endpoint. The standard [univariate checker](../Certificates/pair/univariate.py) or its integer version in `forcecond.py` proves positivity on that whole interval. Specifically, after changing the variable to $`t\in[0,1]`$ in a degree-$`n`$ polynomial $`\sum a_jt^j`$, the Bernstein coefficients are

```math
\sum_{j=0}^k a_j\binom{k}{j}/\binom{n}{j},\qquad 0\le k\le n.
```

Positive coefficients imply positivity on the interval. The integer implementation clears a common denominator and at each midpoint subdivision scales the child coefficients by $`2^n`$. Thus the additions and shifts in the test preserve the required signs exactly.

These comparisons are executed when the polynomial rows are requested.

The [last check](../Certificates/forcecuts/verify.py) separately verifies the loss at the [stationary reference](#2-the-octahedral-orbit-and-optimal-alignment) by integer balls. It applies the labelled permutations to the generator in the certified enclosure. For (3), twice the sum of all directed $`q`$ values bounds the slack of each signed cut. Multiplying by 23 bounds the aggregate. For (4), use twice each non-diagonal $`q`$ and the larger of the two exact self-term overestimates on a diagonal. The [replay](../Verification/compact.log) proves aggregate slack below $`3\cdot10^{-10}`$ in the first family and slack below $`10^{-10}`$ for each of the ten conditioned cuts.

For the product-weighted projections, twice the error allowances at one pole, summed over the chosen targets and multiplied by 24, bound the slack on the symmetric reference orbit. The same replay proves slack below $`10^{-9}`$ for each of those tags.

### Use in an energy certificate

For a sum $`C+\sum_T P_T\ge0`$, a nonnegative multiplier allows a lower-bound proof to subtract its multiple from the energy. Here $`C=0`$ in all three families. The [triple adapter](../Certificates/labelled/triplecut.py) changes each variable to the affine coordinate of its own interval and combines the terms exactly. For a solver using these cuts, one must check stationarity of the class under consideration and inclusion of the product intervals before applying the resulting estimate. The univariate fits and sign choices came from numerical searches. Neither their optimality nor the numerical moment estimates enter the inequalities.

## 22. Four-site comparisons using corner triples

These inequalities apply to each square separately, conditional on its diagonal roles. The graph supplies the order of the four vertices. There is no assumption of equal side lengths or nearly equal angles.

### Orientation and roles

Write a square in cyclic order as $`A,B,C,D`$. Capital letters also denote the corresponding unit vectors. Every corner is recorded as an ordered triple with its opposite diagonal first and its vertex last. The four triples are

```math
(A,C,B),\quad(C,A,D),\quad(D,B,A),\quad(B,D,C).
```

The 24 ordered triples in [`starmodel.py`](../Certificates/labelled/starmodel.py) are the translates of $`(0,1,4)`$ under the signed coordinate permutations of the reference. The checker verifies the four-corner rule at each translate. These choices just fix labels.

Write $`x=A\cdot C`$, $`y=B\cdot D`$. The roles of these diagonals are $`r`$ and $`s=r\mathbin{\mathrm{xor}}1`$, respectively, with supports from [`roles.py`](../Certificates/labelled/roles.py). Hence the first two displayed triples use row $`r`$, and the other two row $`s`$. For each of these triples the normalized coordinates correspond to the three products in positions $`(1,2),(1,3),(2,3)`$. This order lets the checker add a different polynomial at each of the four corners, retaining the common diagonal assignment.

### Angular matrices

Consider the vertex $`A`$ and the three incident rays to $`C,B,D`$, in that order. Write $`u_i`$ for their products with $`A`$, $`t_{ij}`$ for the product of their endpoint vectors, and $`z_i`$ for the complex coordinate of the orthogonal projection of endpoint $`i`$ to $`A^\perp`$. In particular $`u_0=x`$. For $`k=0,\ldots,5`$, the real symmetric matrix

```math
M_{(i,a),(j,b)}
 = T_a(\widehat u_i)T_b(\widehat u_j)
    \operatorname{Re}(z_i^k\overline{z_j}^k),
 \qquad 0\le a,b\le 5-k,
```

is positive semidefinite. Each entry is a real inner product of planar vectors. For $`k=0`$ the zeroth powers are 1, including at a zero projection, and we keep just one of the identical constant slots. Hats denote affine normalization to $`[-1,1]`$ in the appropriate diagonal interval or side interval. The real part is calculated from $`u_i,u_j,t_{ij}`$ by the circle recurrence in [the main proof](#17-labelled-energy-inequalities). Its degree is at most $`2k`$. All entries have degree at most ten.

The new fact needed for the computation is that the **sum of these matrices at $`A`$ and $`C`$** can be evaluated entirely from the corner triples, including the two triples of the opposite role. At $`C`$ the ray order is $`A,D,B`$. For each matrix entry the sums use the following two triples and axis choices. Axes are numbered from zero.

| Ray pair | Corner triples | Axes for the two spoke products |
|---|---|---|
| $`0,1`$ | $`(A,C,B)`$ and $`(C,A,D)`$ | $`0,1`$ |
| $`0,2`$ | $`(C,A,D)`$ and $`(A,C,B)`$ | $`0,2`$ |
| $`1,2`$ | $`(D,B,A)`$ and $`(B,D,C)`$ | $`2,1`$ |
| $`i,i`$ | $`(A,C,B)`$ and $`(C,A,D)`$ | $`i,i`$ |

For the diagonal row $`i=2`$ the two values occur in reverse vertex order, which has no effect on the sum. The third axis supplies the endpoint product except on the diagonal, where $`t_{ii}=1`$. Exchanging the roles similarly gives the two matrices rooted at $`B,D`$. This is an identity of polynomials for each individual square. No equality of its two same-role corner values is used.

### Projecting a linear combination of diagonal sums

Set $`U=A+C`$, $`V=B+D`$, $`W=aU+bV`$ for arbitrary real $`a,b`$. Let $`h_r`$ be the upper product endpoint of the role of $`x`$. We use either $`t=0`$ or $`t=(1+h_r)^{-1}`$. Then

```math
|W|^2-t\big((W\cdot A)^2+(W\cdot C)^2\big)\ge0
```

provided $`|x|\le h_r`$. Indeed the nonzero eigenvalues of $`AA^T+CC^T`$ are $`1\pm x`$ when the vectors are independent. The same norm formula holds in the dependent case. For the six intervals, the lower endpoint is at least $`4(.54)^2/1.811-1>-.356`$ and the upper endpoint is at least $`.509`$.

To expand the resulting two-by-two matrix use corner coordinates $`(d,u,v)`$ with $`d`$ the diagonal. Set $`H=1+d`$ and $`S=u+v`$. For a role-$`r`$ corner use the matrix on the left below, and for a role-$`s`$ corner the matrix on the right.

```math
\begin{pmatrix}
 H-tH^2 & S/2-tHS\\
 S/2-tHS & 0
 \end{pmatrix}
 \qquad
 \begin{pmatrix}
 0&S/2\\
 S/2&H-tS^2
 \end{pmatrix}.
```

Summing the four matrices gives the quadratic form above. In particular $`U\cdot V`$ is the sum of the four side products, the same whether computed from role $`r`$ or role $`s`$. The two occurrences of $`S^2`$ in role $`s`$ are $`(A\cdot V)^2`$ and $`(C\cdot V)^2`$. Take both choices of the projected diagonal for positive $`t`$, and use $`t=0`$ just once per scenario.

### Verification

There are six angular orders on six roles and three two-by-two matrices on each of three scenarios. The checker constructs the 45 matrices symbolically, storing each entry as its separate contributions on the individual roles. It takes the matrix inner product with an exact factor product from the witness, counting each off-diagonal entry twice. These contributions are subtracted before the ordinary signed residual transfer in [`cornercheck.py`](../Certificates/labelled/cornercheck.py). The sum of the subtracted terms is nonnegative on each square with the selected assignment. The flat interval and Chebyshev checks continue to apply directly to the resulting corner polynomials.

[`check_star_algebra.py`](../Certificates/labelled/check_star_algebra.py) cross-checks the expansion on a fixed rational sample. This diagnostic is independent of the positivity argument.

### Bounds by side orbit

The command option `--shell a,b,c` declares three rational lower bounds in the orbits represented by $`04,08,0\,12`$. They have sizes 24, 12 and 24. The 24 edges in the first orbit are the square sides. The bounds require their own angular comparisons.

If a nonedge has $`m>0`$ common neighbors on the 60-edge graph, let $`L`$ be the sum of the $`2m`$ corresponding incident lower bounds. The endpoint sum has dot product at least $`L`$ with the common-neighbor sum, whose squared norm is at most $`m(1+(m-1).811)`$. By Cauchy the product of the endpoints is at least

```math
\frac{L^2}{2m(1+(m-1).811)}-1.
```

This gives $`4a^2/1.811-1`$ on a square diagonal.

The two roles for each side split its interval at $`.60`$, or at its midpoint if its lower endpoint is already at least $`.60`$. The verifier uses the smaller credit. Both roles together cover the full interval.

## 23. The final bound and equality

### Scope

Let $`Y`$ be a global minimizer, $`G=YY^T`$, and $`X`$ the stationary 24-point orbit in [the local proof](#2-the-octahedral-orbit-and-optimal-alignment). Write $`S=XX^T`$. Suppose a triangulation $`D`$ of the hull has a labelling as the 60 reference edges $`H`$ and a diagonal in each of the six quadrilaterals. Suppose the side products in the orbits of $`(0,4),(0,8),(0,12)`$ are at least $`.60,.57,.57`$, respectively. The orbits have sizes 24, 12 and 24. The 24 edges of the first orbit are the sides of the six quadrilaterals.

The other premises are the energy ceiling $`U=223.347074052`$, the $`.811`$ product cap, the $`.84`$ covering bound, the hull nonedge and crossing bounds, and the $`2.68`$ corner test. Their uses are detailed below. There is no assumption on the number of active diagonals, the sum of their excesses, or how many side products fall on either side of $`.60`$. This comparison does not require any separate interval restrictions on the diagonals. It does use stationarity of $`Y`$.

**Conclusion.** Every minimizer satisfying these premises is congruent to $`X`$. Write $`\|\cdot\|`$ for the Euclidean norm over unordered pairs. The exact replay verifies $`\|\tau-S\|<10^{-9}`$ and

```math
E(Y)-\frac{573}{477803}\|G-\tau\|^2
 \ge 223.346429715121538322.
```

The energy ceiling and the triangle inequality imply $`\|G-S\|<.733001`$. The [stationary comparison](#3-a-uniqueness-region-from-the-stationary-equations) applies since $`.733001<1.04`$. The lower bound exceeds the required threshold $`U-(573/477803)(1.04-10^{-9})^2`$ by more than $`.00065276`$.

### Exact computation

The [last command](../Certificates/allroles.sh) reads [the expanded-factor source](../Certificates/labelled/final24.xz) and [the role data](../Certificates/labelled/final24.split.json). It runs after the independently checked supplementary inequalities.

The exact replay gave triple residual loss below $`.000211697`$ and ordinary pair loss below $`.000000008202`$. Both losses are charged in the stated bound. Role-specific losses enter the signed credit calculation below.

### Geometry used in the comparison

In this section the labels and rounded products are regenerated from integer coordinates by [`config.py`](../Certificates/labelled/config.py). Its graph called `K` is the fixed 60-edge graph $`H`$ in this calculation. Its graph $`F`$ adds both diagonals in all six squares. The actual hull graph satisfies $`H\subset D\subset F`$. In particular the 32 triangular faces of $`H`$ have supporting planes of height above $`.84`$. The origin lies inside the hull. Every edge of $`D`$ has product above $`.4112`$, hence at least one diagonal product per square exceeds $`.4112`$.

* On a nonedge with common neighbors in $`H`$, the [endpoint sum estimate](#22-four-site-comparisons-using-corner-triples) gives the lower bound. On a diagonal this is $`4(.60)^2/1.811-1`$. Every product of distinct vertices is below $`.811`$.
* Outside $`F`$ an arc with product at least $`.516`$ would have to cross a side or pass through an intermediate vertex. Crossing contradicts the mixed $`.516/.54`$ test. In the second case the intermediate vertex has product at least $`\sqrt{(1+.516)/2}>.811`$ with the nearer endpoint. Thus every such product is below $`.516`$. A nonedge with no common neighbor in $`F`$ has no common neighbor in $`D`$, so it has product below $`.251`$. With just one in $`F`$ the product is at most $`.486`$ by the bounds for zero or one in $`D`$.
* For a square let $`x\le y`$ be its diagonal products. The corner bound gives a convex quadrilateral, so the two diagonal arcs cross. Use $`x\le.509`$ when $`y\ge.542`$, $`x\le.516`$ when $`.54\le y\le.542`$, and $`x\le.521`$ otherwise. These follow from the three [crossing tests](#7-crossings-and-exposed-edges). The six supports of [`roles.py`](../Certificates/labelled/roles.py) allow either placement of these two roles in each scenario.
* For the three nonedge orbits of $`(0,9),(0,13),(0,14)`$, [`roles.py`](../Certificates/labelled/roles.py) enumerates all $`2^6`$ choices of diagonal edges in $`D`$. In the middle orbit twelve pairs have no common neighbor in $`D`$, twelve have one. In each of the other two orbits, twelve pairs have one common neighbor and twelve have two. A pair in the middle orbit with one common neighbor has incident products at least $`.54`$ and $`.4112`$, in some order. Its product is above $`-.546`$ by the spherical triangle inequality. These are the only fixed role counts used.
* For a vertex, successive spokes of $`H`$ delimit four triangles and one square sector. Each angle is at least $`\arccos(.758)`$ by the endpoint test in [`angles.py`](../Certificates/labelled/angles.py). Two nonconsecutive spokes have both complementary spans at least twice this, hence the cosine of their smaller angle is below $`.15`$. For the two bounding rays of a square sector its cosine is at least $`\cos(2.68)>-.905`$. If $`u,v`$ are spoke products and $`w`$ the rim product, these estimates respectively give

```math
.15(2-u^2-v^2)/2+uv-w\ge0,\qquad
 .905(2-u^2-v^2)/2+w-uv\ge0.
```

Both follow from the arithmetic-geometric mean inequality. The other special polynomial weight is $`(1-.84^2)\Delta-2(.84)^2(1-u)(1-v)(1-w)`$ on an actual triangular face, where $`\Delta`$ is its Gram determinant. This weight is nonnegative by the face-height test.

### Signs and transfers

Use the [labelled three-point comparison](#17-labelled-energy-inequalities) with the 24 root labels distinct. The finite permutation group compresses the factors. The exact replay expands and checks all 276 pairs and 2,024 triples. No symmetry of $`Y`$ is used.

For a supplementary inequality $`C+\sum_T p_T\ge0`$ and multiplier $`\mu\ge0`$, subtract $`\mu p_T`$ when bounding each triple residual from below. Returning to the original residual therefore contributes at least $`-\mu C`$ to the sum. The 88 inequalities comprise the two [area comparisons](#15-convexity-and-area-of-the-quadrilaterals) including the quartic correction in `solid2.py`, the centroid and harmonic frame tests from [Section 18](#18-harmonic-moment-inequalities), the [joint quartic bound](#20-a-joint-estimate-for-three-moments) and 59 [stationarity tests](#21-polynomial-bounds-from-the-tangent-forces). The centroid polynomial uses $`8.47G-G^2\succeq0`$, since the degree-one frame estimate gives $`\lambda_{\max}(G)\le8.452`$. In the centroid test take the quadratic form on the all-ones vector. Its constant is $`24(8.47-1)`$. The pair polynomial $`(2\cdot8.47-4)t-2t^2`$ is shared among its 22 triples. The mixed term on a triple is $`-2(uv+vw+wu)`$, giving exactly [the checker polynomial](../Certificates/labelled/centroid.py). The force tests use both signs in all 23 fixed directions, ten signed tests at the opposite square corner and three tests weighted by the product error. The verifier checks the radial error envelopes on the wider $`.54`$ intervals and inclusion of the actual intervals. In particular every force error allowance enters with the positive sign in its nonnegative inequality.

On a square diagonal and two sides the triple checker uses the role-specific factors in [`cornercheck.py`](../Certificates/labelled/cornercheck.py). It subtracts weighted sums of squares and the 45 [four-site matrices](#22-four-site-comparisons-using-corner-triples) by their separate entries. For equal-area transfers it subtracts a nonnegative multiple of the upper area bound for the two triangles on one diagonal minus the lower bound on the other two. This difference is nonnegative for each assignment because both decompositions give the same spherical area. The corner area polynomials carry the same factor $`1/2`$ throughout.

Extract the three pure univariate polynomials from each remaining corner expression. Bound the mixed residual by its constant Chebyshev coefficient minus the absolute sum of the others. Transfer that signed constant to the diagonal with its pure polynomial. On a side the two pure polynomials have opposite roles of a single scenario. Choose one of the six possible sums as a common polynomial. Bound every difference from the chosen sum by the univariate coefficient test, and add the least of these bounds to the chosen sum. This is a valid lower polynomial for the two side contributions on every possible assignment. Thus, writing $`Q_e`$ for any resulting pure transfer on a pair, the sum of the triple residuals includes a lower contribution $`+\sum_e Q_e`$. Accordingly subtract $`Q_e`$ from the pair polynomial to be minorized.

For each nonnegative ratio multiplier the verifier adds the corresponding multiple of $`r(1+x)+r^{-1}(1+y)`$ to the diagonal pair polynomials and subtracts that multiple of the sum of the four side products from the side polynomials. The net increase is nonnegative, by the square of the difference of the two diagonal sums after rescaling by $`\sqrt r`$ and $`1/\sqrt r`$. These polynomials are evaluated for one common assignment prior to taking minima.

Finally the checker derives a signed credit on every supported role by the [chord calculation](#17-labelled-energy-inequalities). The smaller of the two credits on each of the 60 sides is valid. For the six squares it uses the minimum of the six sums of opposite-role credits on each square. For each of the three other orbits with two equal populations it sums the second credits and the twelve smallest differences of first minus second credits. These minima are simultaneous lower bounds, including when the assignments of different orbits are correlated.

### Summing the bound

Write $`M=\sum_j\mu_j C_j`$ for the weighted external constants, $`L_e`$ for the ratio adjustments, and $`q_e`$ for the signed pair credits, taking $`q_e=-\epsilon_e`$ on ordinary pairs. By the preceding calculations,

```math
\begin{aligned}
 \sum_T A_T &\ge \sum_T c_T + \sum_e Q_e-M,\\
 \sum_e L_e &\ge 0,\qquad
 f(t_e)\ge K_e-Q_e+L_e+q_e.
\end{aligned}
```

Here the corner constants already transferred into $`Q_e`$ count zero in $`\sum c_T`$. The nonnegative terms can be discarded only after summing the corresponding matrices or compatible roles. Substitution into the identity of Section 17 yields

```math
 E(Y)-P\ge \sum_T c_T-R_0-Z_0-M+\sum_e q_e.
```

The role minimizations lower bound the last sum. In particular a signed constant credited to a corner polynomial is counted just once.

The option `--all-roles` requires zero price data and adds no lower-count bonus for a large diagonal or a small side. The two retained metadata fields `active` and `low_edge` select the subinterval coordinates only. The multiplier of the optional monotone one-variable area transfer is zero. No conclusion relies on the discovery objective or on the quality of its numerical fit.

The following numbers summarize the computation. Lower bounds have been rounded down and losses rounded up. The signed role credit includes the costs of its own chord comparisons.

| Quantity | Certified bound |
|:---|---:|
| Triple residual loss | at most 0.0002116964222660 |
| Ordinary pair loss | at most 0.0000000082010095 |
| Signed credit over 144 role-dependent pairs | at least 1.524178897702507928 |
| Penalized energy | at least 223.346429715121538322 |

For a numerical check on the implication alone let $`B_*=223.346429715121538322`$ and $`c_*=573/477803`$. The two inequalities

```math
0<U-B_*<c_*(.733001-10^{-9})^2,\qquad
16(.37)^2-(.37)^4>2(1.04)^2
```

use only rational arithmetic. The first converts the penalized lower bound to the required Gram distance by the triangle inequality, and the second is the displacement threshold for the stationary lemma.

### Conclusion

A minimizer exists by compactness, since a finite trial precludes collisions in the limit. Sections 4 to 16 give a labelling with the hypotheses of the present section. They apply equally to a hull with coplanar faces. The penalized inequality puts that labelling within the stationary radius. Section 3 now gives $`E(Y)\ge E(X)`$, with equality only if the squared displacement after alignment vanishes. Minimality gives the reverse inequality. Consequently $`X`$ is globally minimizing and unique up to orthogonal transformations and relabelling.
