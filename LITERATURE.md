# Literature and scope check

Michael S. Moniz · One and four · Literature check for v0.4 · 21 December 2026

## Closest comparison located

Bangzheng Li, Yuewei Liu and Yuan Yao, [Binary X-rays of doubly stochastic matrices](https://arxiv.org/abs/2608.01442v2), v2, 4 September 2026. See §3 on duality and §5 on the binary qualification. The [display on page 16](https://borowiecki.dev/pdf/2608.01442#page=16) gives an order-12 doubly stochastic matrix and a nonbinary integer X-ray that no permutation realizes. It establishes a precedent for the underlying obstruction.

The matrix was inspected in the typeset article. Multiplying by four gives integral entries. Every row and column then sums to four. All 23 diagonal counts agree with four times the displayed vector. Column reversal sends the original diagonal index i − j to the one-based label 12 + i − j. The nonzero counts in increasing label order are 1, 1, 5, 1, 3, 1.

The following are our own calculations in checks/comparison12.py. Two exact enumerations give 143 permutations confined to the six labels and 40 histograms. Two linear tests leave four participating histograms, each paired with its opposite displacement. The nearest two have one and two realizations. The other two lie at distance four. These additional observations are attributed to our calculation in Appendix D.

## How to describe the contribution

Lead with the joint result for the specified family. For every n at least 16 it has maximum multiplicity three, strict proper prefix inequalities, one forced nearest permutation and at least four partners. Give the two geometric dimensions, the counting results with their proof boundary, and the separate order-19 optimization result. The optimal distribution over histograms is unique even though six of the individual board probabilities can vary.

Avoid a first-example claim for nonbinary fractional feasibility without a permutation, a first-example claim for uniqueness of the nearest histogram pair, or an implication that this family resolves the binary realization problem. Simply appending fixed points to the earlier example extends the obstruction while losing strict proper prefix inequalities.

## Other sources checked

- [Bebeacua, Mansour, Postnikov and Severini](https://doi.org/10.1016/j.endm.2005.05.063) develop permutation X-rays and their degeneracy. The [author-hosted paper](https://math.mit.edu/~apost/papers/xray.pdf) introduces the terminology in §2.
- [Brualdi and Fritscher](https://doi.org/10.1016/j.laa.2014.02.037) discuss Hankel and Toeplitz X-rays and special classes.
- [Nordh](https://arxiv.org/abs/1707.03928) relates binary Hankel X-rays to extremal Skolem sets.
- [Davis and Schroeder](https://arxiv.org/abs/2606.21532) give tournament constructions related to X-rays.
- The adjacent [Kelly–Qi preprint](https://arxiv.org/abs/2612.15764) surfaced through its discussion of binary X-rays and tournament scores. Its stated main problem concerns Borda outcomes.

## Limits

The check used public metadata, indexed text, a direct reading of the order-12 display, and searches under diagonal and antidiagonal sums, projections of the Birkhoff polytope, degeneracy, prescribed displacements, extremal Skolem multisets and fractional realization. Targeted web queries also included GitHub, arXiv, Zenodo, MathOverflow and public AI mathematics indexes such as AFTD, Hexagon and Cairn Commons. Several searches returned little usable material. These were indexed searches, not complete repository inspections.

The material reviewed did not establish a prior statement of the full combination of results in this manuscript. This is a bounded search finding. Historical priority remains unconfirmed. Neon reviewed the internal consistency of Appendix D without consulting the external articles. The underlying matrix and histogram were checked separately against [1].
