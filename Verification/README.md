# Verification records

The two full replays ran from separate clean working directories on 16 December 2026 on an AMD EPYC 9355P. Each used twelve workers and three concurrent graph streams with four OpenMP threads per stream. The jobs overlapped on a shared server. These times measure replay including compilation. The original search for coefficients is separate.

| Run | Wall time | Transcript |
|:---|---:|:---|
| Full compact replay | 19 min 29.879 s | [compact.log](compact.log) |
| Full direct replay | 18 min 14.021 s | [direct.log](direct.log) |
| Orbit and local estimates only | 13.716 s | [local.log](local.log) |
| Unfiltered census with internal consistency checks | 2 min 26.814 s | [census.log](census.log) |
| Supplementary arithmetic checks with stored factors | 4 min 52.738 s | [audit.log](audit.log) |

Both full runs returned zero. They verify the same [manifest](../Certificates/SHA256SUMS), whose SHA-256 is `51baaebde37091d5401edf39d835f5289584225d8298be06dd59cc6cb3455a0d`. The timing wrapper printed UTC times around the local server timestamps. The last `real` entry in each transcript is the elapsed time for the whole command. The direct run used the nine files identified by [archive.sha256](../Witnesses/archive.sha256). The compact run recorded matching hashes for its five regenerated binary files.

## Case accounting

Run from the root of the checkout with Python assertions enabled.

~~~bash
python -B Verification/coverage.py Verification/compact.log Verification/direct.log
~~~

The [coverage program](coverage.py) enumerates graph automorphisms by extending partial bijections that preserve adjacency and nonadjacency. The main code propagates a triangular face through the dual graph. The additional check reconstructs the physical marks and their orbits, matches graph keys, checks that the binary paths form a complete prefix code at every required root, and verifies all six switches. For the last forest it walks both children at every split. It also checks the stage counts and the rational inequalities converting the energy bound to a displacement bound.

The [coverage transcript](coverage.log) records equality of the case addresses, rounded excesses and node counts between both routes. A positive integer in the final column below is the floor of a certified energy excess times one billion. The exact rational excess is used for acceptance. The six successful assignment switches require no energy inequality.

| Case | Roots | Inequalities | Minimum excess in billionths |
|:---|---:|---:|---:|
| Other triangulation | 149 | 149 | 994,665 |
| Single side below .54 | 143 | 203 | 144,171 |
| Two sides below .54 | 9 | 179 | 18,433 |
| Quadrilateral corner | 32 | 32 | 2,035,868 |
| Quadrilateral side | 64 | 69 | 184,598 |
| Unchosen diagonal on the two ambiguous hulls | 6 | 6 | 542,173 |
| Common side | 96 | 145 | 36,437 |
| Assignment-dependent side | 4 | 317 | 26,498 |
| **Total** | **503** | **1,100** | **18,433** |

The coverage program checks the correspondence with recorded output. The primary replay proves the continuous inequalities on the reconstructed domains. Reading the transcripts alone does not establish those inequalities.

## Additional checks

* [census.sh](census.sh) builds the same graph generator with `AUDIT` and without the final filters. It checks the degree and link invariants on each visit and compares the full count of 126,234,135 classes against [census.csv](census.csv). The columns after the two degree counts separate graphs with neither type of adjacency, a pair of adjacent degree-four vertices only, a pair of adjacent degree-seven vertices only, or both. The three jobs partition the search after order 19. Counts up to that order therefore appear in each job.
* [The small census](audit/geometry/census.py) compares a general vertex-split search with the two restricted moves, using full canonical adjacency sets and no automorphism pruning during generation. The sets agree at each order through 16. At order 24 the rationale for exhaustiveness is still the induction in [Section 11](../AnalyticArguments/PROOF.md#11-exhaustive-generation-of-the-triangulations).
* [The crossing audit](audit/geometry/crossings.py) shares the harmonic and radial kernels with the main calculation. It assembles the crossing terms and performs tensor Bernstein conversion and subdivision by a different integer method.
* [The face calculation](audit/bulk/face.py) uses 88-bit dyadic intervals, integer square roots and alternating arctangent sums. [The chord comparison](audit/bulk/compare_tables.py) constructs 15,120 shared and 17,920 individual control rows directly from [binomial formulas](audit/bulk/controls.py) and compares every coefficient.
* [The stored-factor replay](audit/bulk/individual.py) uses NumPy integer products and Python integer sums. In the absence of the first input stream it reconstructs the ordered list with the [positions of the first 2,349 exclusions](audit/bulk/first-split.txt) and checks the result against the stream digest. This tests the records independently of the C++ integer bound. Both full replays generate the stream directly.
* [The second terminal implementation](audit/terminal.py) works from the integer factors with FLINT rational polynomials. It verifies 2,463 four-site matrix entries and 119,416 force-polynomial combinations and expands all pair and triple residuals. It shares the labels, supplementary inequality definitions and radial envelopes. It does not use the main labelled verifier or its routines for signed credits. Both calculations give the same 18-place lower bound, 223.346429715121538322.

To repeat all the supplementary arithmetic checks, including the individual passes, run `bash Witnesses/fetch.sh` followed by `bash Verification/audit.sh`. Without the factors that script reports the skipped individual comparison. The additional checks provide ways to detect implementation or transcription errors. Their scope is narrower than a second independent proof of the theorem.
