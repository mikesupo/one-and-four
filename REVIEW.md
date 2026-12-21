# One and four · Preprint review

Michael S. Moniz · Solo Artificial Intelligence Laboratory · 21 December 2026

The v1.0 preprint
retains the statements and proofs of v0.4. Changes to the paper are confined
to the version and licensing information and the description of the internal reviews.

## Manuscript reading

Neon reviewed v0.2.1 and returned to v0.4. The reviewer had no role in
developing the proofs, code or formalization. All three earlier concerns were
resolved in v0.4.

- Section 2 states why the two corner ranges are disjoint.
- Section 6.4 supplies both inclusions in the smallest-face argument.
- Appendix E distinguishes the Lean results, written arguments and finite
  computations.

The verdict was “Ready for preprint.” The reading covered Theorems 1–3,
Propositions A and B and the comparison in Appendix D. It included selected
hand calculations, among them the smallest case, the rank argument, the
order-19 aggregate identities and coefficient checks for m = 4, 5, 6.
Neon accounted for the ten boards with corner counts (2,0) or (0,2).
The remaining 30 boards with counts (1,1) were not individually enumerated
by hand. Neon did not inspect the source archive, run Lean, execute the
counting programs or check the original references. This was an internal
AI-assisted review. External peer review and priority are not claimed.

## Independent reconstruction of the order-19 table

The additional program `checks/labels19.py` uses no board roster, list of
permitted cells or witness construction. It compares its counts with the
manuscript and checks the supplied class masses. The reasoning behind this
test is as follows.

1. Any permutation used with positive weight must avoid every zero label
   of the target because all histogram entries are nonnegative. The eight
   remaining labels in order are (5, 6, 12, 16, 20, 24, 31, 32).
2. Assign one unused column to each row, trying every cell with one of
   those labels. This visits 690,909 permutations giving 2,130 different
   histograms. The largest dot product with (0, 0, −2, −3, −3, −2, 0, 0)
   is −20. The target also scores −20. Linearity forces every positive term
   to attain this maximum.
3. Exactly 40 permutations attain it. Their histogram multiplicities match
   all 13 rows of Section 7.1. Splitting the stated class masses uniformly
   among the members of each class gives a positive weight on each of the
   40 permutations. The program verifies normalization and all eight target
   coordinates using integer arithmetic. This proves sufficiency as well
   as necessity for participation in this finite instance.

| Corner counts | Boards | Histogram classes with multiplicities |
| --- | ---: | --- |
| (2,0) | 6 | J × 4, K × 2 |
| (1,1) | 30 | A × 2, C × 1, D × 2, E × 4, F × 8, G × 2, P × 4, Q × 1, U × 2, V × 4 |
| (0,2) | 4 | B × 4 |

The two nearest histograms P and Q have four and one realizing permutations
respectively. The same program checks the identities for lists of 164 and
55 terms and recovers the 16 maximizing permutations at order 16.
See `evidence/labels19.log` for the output.

## Other verification

The v0.4 finite suite was rerun at prepublication. All 63 parameter triples
for m = 4 through 10 agreed with the coefficient calculation. The order-10
comparison found zero mismatches in 149,190 cases. The original calculation
files and logs are retained unchanged. The new check runs alongside them
with `python -I -B -X utf8 verify.py --counts`.

The 55 Lean sources are byte-for-byte identical to the ones checked in the
earlier Linux and Windows builds. The saved dependency reports were checked
again. Instructions for a fresh compiler replay are in README.md. Propositions
A and B have written proofs and selected formal steps. The numerical work in
Appendices C and D is finite in scope.

For the Appendix D comparison, all 144 entries of the order-12 matrix in
Li, Liu and Yao, [1], §5, p. 16 (arXiv:2608.01442v2) were checked in
quarter units against `checks/comparison12.py`. The authors, title and scope
of the tournament reference [5] were checked against the abstract of
arXiv:2606.21532. These checks are separate from Neon's manuscript review.
