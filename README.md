# One and four

**Nearest midpoint pairs for permutation X-rays**  
Michael S. Moniz · Solo Artificial Intelligence Laboratory · 21 December 2026  
Open preprint · Version 1.0 · [ORCID](https://orcid.org/0009-0002-7869-5183)

[Zenodo DOI 10.5281/zenodo.25508004](https://doi.org/10.5281/zenodo.25508004) · [Read the paper](paper/SAIL_One_and_Four_v1_0.pdf) · [Worked example](https://suposystem.ai/research/one-and-four/) · [Repository](https://github.com/mikesupo/one-and-four)

For every order at least 16 there is an integer X-ray of a doubly stochastic
matrix that no permutation realizes. Its nearest midpoint pair of X-rays is
unique. One member comes from just one permutation and the other from at
least four. Every mixture supported on nearest participants gives the unique
permutation half the mass. At order 19 the optimal minimum probability on
all 40 participants is 3/164. Although the optimal mixtures have four degrees
of freedom, the distribution on the 13 X-rays is fixed.

## Changes after manuscript review

Neon reviewed the written mathematics of v0.4 with selected hand calculations.
The review was separate from proof development. It was internal and AI-assisted.
The review credit, version and licensing information have been updated. All mathematical
statements and arguments are unchanged. See REVIEW.md for coverage.

The supplementary script checks/labels19.py reconstructs the 13 histogram
classes using the eight target labels. It takes no list of allowed cells or
participating boards as input. Its log is evidence/labels19.log.

## What changed from v0.3 to v0.4

The first two theorem statements retain their scope. The paper now teaches
the distinction between uniqueness of the nearest pair of histograms and
uniqueness of realizing permutations using a prior example. Section 7 adds
the optimal probability theorem for order 19, its complete 13-class table,
and the minimum length for equal-weight lists. Appendix D separates the
published order-12 example from our enumeration of it. Appendix E gives
the verification boundary, contributor credits and sources.

## Proof map

| Claim | Key entry points | Scope |
| --- | --- | --- |
| Every order from 16 and the midpoint witnesses | AllOrders, Midpoints, Nearest | Family and distance bounds |
| Forced side and at least four partners | One, Switch, Half | Uniqueness, four switches and half weight |
| Real mixtures and the farther pair | ClaudeNNReal, ClaudeReal22 | Repetitions, zero terms and positive support |
| Cells, ranks and full positivity | HCount, HDim, ClaudeBridge, ClaudeRank23, ClaudeDirected23, ClaudePositive24 | Both ranks and actual support |
| Participation and dimensions | ClaudeBirkhoff24, ClaudeKernel25, ClaudeFiber25, ClaudeFace25, ClaudeJoint25, Check26 | Full fiber, smallest face, one joint mixture |
| Theorem 3 | Roster19, Balance19, ClaudeFloor24, Profile19, ClaudeOptimal26 | The 40 probabilities, histogram distribution and affine dimension |
| Minimum list length | Slots19.optimum | All natural multiplicity requirements |
| Appendices A and B | LocalCounts, Expansion, checks/participants.py, checks/coefficient.py | Selected formal lemmas and finite checks. The general enumeration arguments are written proofs. |
| Appendices C and D | checks/freecount.py, checks/census19.py, checks/controls19.py, checks/comparison12.py | Finite tests only |

Board numbers in the supplement start at one in Roster19.roster order. Lean
indexes Fin 40 from zero. The two conventions differ by one. The special Q
is board 4. Board 26 receives 29/164 in Theorem 3. The four directions of
variation in board probabilities are different from the eight directions
in the matrix fiber and the three directions in the projected face.

## Integrity and computation

Use Python 3.12 with assertions enabled, from the directory containing
this file. The scripts use only the Python standard library, except the
optional PDF renderer. No command below contacts an external service.

```text
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --counts
```

The first command checks every listed hash and the saved dependency reports.
The second also repeats the exact counts including the order-ten census.
Run the following separately for a shorter inspection of the new claims.

```text
python -I -B -X utf8 checks/comparison12.py
python -I -B -X utf8 checks/order19.py
python -I -B -X utf8 checks/labels19.py
python -I -B -X utf8 checks/paper.py
```

The complete counting run is saved in `evidence/counts.log`. The scripts
independently count from antidiagonals and extract a polynomial coefficient
for Table B.2. The three changes in controls19.py are intentional regression
tests on isolated copies in memory. No source is changed. The scripts
compare the reported order-12 matrix in integer quarters against its
printed counts, then perform two exact enumerations. The calculations
beyond that matrix and vector are ours.

## Lean replay

Use Lean 4.19.0 (commit prefix 6caaee842e94). Set LEAN_EXE to its absolute
executable path, or put that version of lean on PATH. The following rebuilds
the 38 standard-library files and rejects two deliberately altered copies.

```text
python -I -B -X utf8 proof/replay.py
```

For all 55 files use an existing built copy of Mathlib v4.19.0 at commit
c44e0c8ee63ca166450922a373c7409c5d26b00b, including the dependencies
in its lake-manifest.json. Set MATHLIB_PATH to the absolute roots
containing the compiled modules, separated by the system path separator.
Typically these are the checkout’s .lake/build/lib/lean directory and
the corresponding directories inside .lake/packages/*/. Each root
must be the parent of a module tree, such as Mathlib/ or Batteries/.
A merged tree works as well. Keep unrelated projects off that path.

```text
python -I -B -X utf8 proof/independent.py
```

This creates a fresh temporary directory, builds in dependency order,
then checks the printed dependencies in a fixed order. The logs may
list completed files in a different order. Omitting the staging
flag used to wait for external dependencies makes a missing dependency
an immediate error. `proof/replay.py --mathlib` is a serial alternative.
The scripts do not install or authenticate third-party software.

The Linux run used the source closure reported by Claude. In a separate
Windows run Astra checked the Mathlib and eight package revisions and
their tracked files, reused 1,561 available dependency objects and built
213 missing modules locally. All 55 project sources were compiled in
a fresh directory. The MATHLIB_PATH for that run contained one merged
dependency tree. Logs are in `evidence/dependencies.log`,
`evidence/lean-std.log` and `evidence/lean-full.log`.

The 126 standard-library and 151 Mathlib reports matched. NNRealCandidate
was compiled as a separate cross-check with two further reports. These
are dependency reports for selected declarations, not a theorem count.
The matching reports contain only the standard axioms propext,
Classical.choice and Quot.sound, or subsets of those. A historical
status comment in a source file may predate the successful replay.

## Rebuilding the paper

The included PDF is the reading copy. The source in `paper/manuscript.txt`
uses one section per page, dollar signs for inline mathematics, vertical
bars for table columns and an @boards marker for Figure 1. To typeset
a separate copy, copy the paper folder to a working directory, install
ReportLab 4.4.9 and point SAIL_FONTS at licensed Calibri, Georgia,
Cambria and Consolas files with the filenames in typeset.py. Run
`python -B -X utf8 typeset.py` in the copy. Different fonts can affect
line breaks. Author and version are part of the manuscript.

## Attribution and scope

Michael S. Moniz directed the work. Appendix E and [the review record](REVIEW.md)
describe the AI assistance, internal review and limits of formal coverage.
This preprint has not undergone external peer review. No priority claim is made.
See [the literature comparison](LITERATURE.md) for related results.

The paper, figures and documentation use CC BY-NC-SA 4.0. The Lean and Python
code, verification data and logs use Apache 2.0. See [NOTICE.md](NOTICE.md).
