# Verifying the 24-point proof

Read [the proof](AnalyticArguments/PROOF.md) together with the [certificate guide](Certificates/README.md). The proofs of the geometric implications and of completeness of the inverse moves are in the manuscript. The full runs check the numerical inequalities, build the lists and verify all transitions between them. The commands below start in the root of a clean checkout.

## Environment

The recorded runs used little-endian Linux on an AMD EPYC 9355P. Use Bash, GNU core utilities, GNU xargs, a C++20 compiler invoked as `g++` with OpenMP and signed 128-bit integers, and an x86-64-v3 capable processor. The driver uses signed right shifts with C++20 semantics. The shared-factor verifier uses exact integers represented in binary64 within a checked range. The builds use neither fast math nor relaxed floating-point flags.

| Component | Tested version | Use |
|:---|:---|:---|
| GCC | 15.3.0 | C++20 and OpenMP |
| Python | 3.12.16 | Standard library, including lzma and ctypes |
| python-flint | 0.8.0 | Arb interval enclosures and the optional second terminal check |
| gmpy2 | 2.3.2 | Rational arithmetic in the main labelled verifier |
| NumPy | 2.5.5 | Compact factor reconstruction and supplementary checks |

With a system compiler and Python installed, a suitable Python environment can be prepared with

~~~bash
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
~~~

Leave assertions on. The direct route needs only the first two Python packages in [requirements.txt](requirements.txt). The full proof can run offline once the dependencies and, for the direct route, the witnesses are present. No external graph generator, conic solver or typesetting software is required for verification.

## Full replay

### Compact

~~~bash
WORKERS=12 THREADS_PER_PART=4 bash check.sh
~~~

This route uses just the checkout. The compact generator numerically proposes integer graph factors. The separately invoked verifier recomputes every lower bound from those factors using exact arithmetic and checks the ordered list of survivors. Reconstructed factors may vary with hardware, compiler and libraries. If a batch cannot be reproduced with the required acceptance and coverage, use the direct route.

### Direct

~~~bash
bash Witnesses/fetch.sh
WORKERS=12 THREADS_PER_PART=4 bash check.sh --direct
~~~

This uses the [stored factors](Witnesses/README.md) for all 63,243 individual exclusions. It skips the optimizer. Give `--direct` a directory argument to use an existing extraction, for example `bash check.sh --direct /path/to/archive` with `area/pass0.bin` under that directory. The supplied hash lists are checked again. Both routes use the same generator, three shared sweeps and angular and terminal comparisons.

### Resources and success criterion

The [launcher](check.sh) creates an isolated directory under `TMPDIR`, defaulting to `/tmp`. Allow at least 3 GB of temporary space on a filesystem that permits executables. The three graph streams alone use 1,190,218,992 bytes. Generated files and binaries are removed when the launcher exits. If necessary use a private scratch directory as follows.

~~~bash
mkdir -p "$HOME/thomson24-scratch"
TMPDIR="$HOME/thomson24-scratch" bash check.sh
~~~

`WORKERS` controls independent Python workers. The shared sweeps use three simultaneous processes, each with `THREADS_PER_PART` OpenMP threads. The defaults are 8 and 3. A full replay must return exit status zero and print

~~~text
PASS. All essential comparisons for the N=24 uniqueness argument verified.
~~~

Check the [recorded times and logs](Verification/README.md). The time to find the stored witnesses is separate from replay. The solution uses no inferred sign from a numerical solver. Trial data are checked by integer or rational arithmetic, fixed-point interval bounds or outward-rounded Arb balls. The main sources of trust are the mathematical derivations, the verification code, compiler, runtime and arithmetic libraries. Hashes identify the tested inputs. They cannot establish completeness of a list by themselves.

## Smaller checks

| Command | Scope |
|:---|:---|
| `bash check.sh --local` | Orbit, energy enclosure, symmetry and neighborhood estimates. Standard Python only. |
| `python -B Verification/coverage.py` | Independently reconstruct the necessary marked cases and check all angular trees. |
| `python -B Verification/coverage.py Verification/compact.log Verification/direct.log` | Also compare case identifiers, margins and node counts recorded in the two runs. |
| `bash Verification/audit.sh` | Small-order census, crossings, face inequality, chord tables and second terminal expansion. Includes the recorded-factor check when installed. |
| `bash Verification/census.sh` | Full unfiltered enumeration with consistency checks at every order, using three processes. |

These supplementary checks have their own scope. Neither the local result nor the terminal estimate by itself establishes global minimality.

## Manuscript

[The PDF](AnalyticArguments/Thomson24.pdf) and [the SVG](AnalyticArguments/configuration.svg) are included. Their source is [PROOF.md](AnalyticArguments/PROOF.md). To rebuild both, install the separate [document dependencies](AnalyticArguments/requirements.txt) and run `python AnalyticArguments/pdf.py`. The rendering script uses Pandoc for the mathematical markup, Typst for the body, and ReportLab for the diagram and running heads. Intermediate rendering files go under `AnalyticArguments/tmp/pdfs/`.
