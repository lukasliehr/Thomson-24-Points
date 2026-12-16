# Sources and scope

The [manuscript](AnalyticArguments/PROOF.md) derives the inequalities used in this repository. All numerical witnesses needed for compact verification are specific to 24 points. Earlier computations inform the methods. None of their conclusions about optimal configurations is a premise here.

## Earlier computations

* **15 points.** The [graph reduction](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/PROOF.md) and [energy comparison](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/ENERGY.md) motivate distinguishing the graph given by a product threshold from a planar map and testing marked cases modulo relabelling.
* **16 points.** The [shorter reference argument](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/PROOF.md), [stationary comparison](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/stationary) and [count inequalities](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/bounds) motivate the marked-pair elimination, use of the tangent equations and integer count restrictions.
* **18 points.** Sections 1–2, 8–12 and 14–16 of the [mathematical proof](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md) develop the separation, map, labelled three-point and local methods. The [verification guide](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/VERIFY.md) explains the two routes using regenerated or recorded factors.

## Mathematical background

* Henry Cohn and Jeechul Woo, [Three-point bounds for energy minimization](https://arxiv.org/abs/1103.0485). The rooted positive kernels used throughout the proof belong to this framework.
* R. H. Hardin and N. J. A. Sloane, [McLaren’s Improved Snub Cube and Other New Spherical Designs in Three Dimensions](https://arxiv.org/abs/math/0207211). This gives context for closely related 24-point orbits. Here the generator is isolated by its Coulomb force equations, without a design assumption.
* Katherine Xie, Jie Wu and Xiaohui Xie, [The Thomson problem for eleven points](https://arxiv.org/abs/2612.10505). Their passage from a global energy estimate to a quantitative local result offers a comparison for the localization argument.

## Code and method provenance

The integer polynomial machinery in [pair](Certificates/pair/) and [bounds/ref](Certificates/bounds/ref/) descends from the 15- and 16-point checkers through the 18-point [separation](https://github.com/lukasliehr/Thomson-18-Points/tree/df53ccf91e3eb253ad31dd84a2e85274766072ff/Certificates/separation) and [count](https://github.com/lukasliehr/Thomson-18-Points/tree/df53ccf91e3eb253ad31dd84a2e85274766072ff/Certificates/counts) implementations. This includes the integer Bernstein subdivision in [bern.cpp](Certificates/bounds/ref/bern.cpp).

[check16.py](Certificates/labelled/check16.py) is the typed-certificate verifier from the [18-point bridge](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/Certificates/N18/bridge/check16.py). The format name is retained for compatibility. The [24-point driver](Certificates/labelled/check.py) supplies the labels, intervals and squared-distance penalty. [jointcheck.py](Certificates/labelled/jointcheck.py) accounts for side and diagonal roles and the supplementary inequalities.

The numerical searches also drew on the associated 20-point work. The mixed crossing, two-blocker and supporting-plane arguments build on parallel work on 23 points. The proof here includes the required derivations and has no runtime dependence on those projects. The manuscript layout and diagram tools adapt the [18-point typesetting workflow](https://github.com/lukasliehr/Thomson-18-Points/tree/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments).

The census uses its own [inverse-move proof](AnalyticArguments/PROOF.md#11-exhaustive-generation-of-the-triangulations) and [generator](Certificates/maps/census.cpp). The supplementary checks use a different small-order enumeration, alternate arithmetic for area and Bernstein comparisons, and a second expansion of the terminal witness. See [Verification](Verification/README.md) for what they test and which ingredients are shared.
