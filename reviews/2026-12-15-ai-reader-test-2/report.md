GPT-6 (Codex) read these supplied bytes as fresh reader 2; I did not help write the supplied text.
Scope: all 1,241 source lines, all 18 PDF pages as extracted text, reader-brief.md, and changes.md; preparation assumed only the spectral theorem and elementary real analysis.
SHA-256 paper.tex: 622ca62aba7155864d7bef41c74294dbf04f2d6608acd720628b897e454e7708
SHA-256 paper.pdf: fa0b963ac42a515be7a62db3ddd9af41d21fa4656d33b56968f184b09324b2a6
SHA-256 changes.md: a67099ee859c61958e88e1154ce7bcb993673fdcc1f5b68f4e4fc32fa1e285e8
Verdict: no theorem-level gap or incorrect constant found after the reconstructions below; one literal smoothness-description error (R13/C21) has an immediate repair. This is a mathematical reading, not a formal verification.
Page one: theorem, proof idea, spectral-group picture in the source, and hand-worked endpoint example are present and mathematically consistent. PDF text only: no visual layout check claimed.
Open reader marks R01-R33 are individually located and completed in marks.txt; they remain requests for exposition in the supplied paper, not unresolved proof claims.
R01-R12 concern block/kernel algebra and window cancellation; R13-R18 smoothness, Fourier averaging, tails and assembly; R19-R26 operator domains and C25; R27-R33 endpoint limits and reduction.
No older manuscript, other review, live paper, source snapshot, Lean file, external literature, network, git, squad, outside contact, or .env was accessed; searches explicitly excluded .env. No novelty or formalization-status claim was verified.
Hash timing deviation: first changes.md reading and initial hashing were launched concurrently, so hash-before-first-read ordering for changes.md is not certified. Both paper files were hashed before reading; final hashes equal the initial hashes.

| ID | Mathematical verdict on the supplied passage and reason |
| --- | --- |
| C01 | correct: determinant, projection-square formula, limiting distance 1/2, and endpoint Q=0 agree. |
| C02 | correct: both Schur signs and missing-side cases work; self-adjoint cross terms have zero real part. |
| C03 | correct: Gram products, positive denominators, and entrywise geometric-series limits give kernel positivity. |
| C04 | correct: beta*h <= a/4 makes the interior lower diagonal nonnegative. |
| C05 | correct: 4H-2hL=-L^2+3L+2>0 on [1,sqrt(6)] gives denominator <=3. |
| C06 | correct: b<3/10, p<=9/20, denominator <=1+L and lambda>=L/20 follow in the stated range. |
| C07 | correct: U respects dependencies; the rank-one Gram projection and weighted Cauchy-Schwarz give the inverse bound without self-adjointness. |
| C08 | correct: the discarded coefficient is nonnegative; substitutions and D(m)>=4L/25 yield 4/375>1/100. |
| C09 | correct: independent exact expansion reproduces both polynomials and 16445/72, 8903/24; endpoint weakening is in the right direction. |
| C10 | correct: matrix inequalities, signed equality and trace pairing give the stated residual and gain 1/225. |
| C11 | correct: group invariance bounds P(B-c) by a*q; (H-a)>=1/2 gives q^2<=3/4. |
| C12 | correct: the window integral, exhaustive missing-window/improved-term cases and reciprocal loss give eta_M=kappa_M/4. |
| C13 | correct: the weighted square expansion and other/own mass bounds give 3Z>=1/4 and the penalty. |
| C14 | correct in the repaired supplied formulation: vanishing at abs(u)>=1 and the Fourier derivative estimate prove separation and the tail split. |
| C15 | correct: layer integrals, 72C0^2/M, reverse triangle inequality, gamma and the two directed projection norms assemble consistently. |
| C16 | correct: labelled approximants and reducing finite spans preserve the hypotheses; resolvent/calculus limits transfer the bound. |
| C17 | correct: countable boundary support, equality pairs, branch selection, strong limit and final projection inequalities work. |
| C18 | correct: finite-stage grouping, two-by-two formula, lower Schur sign, coefficients/determinant and finite-list kernel limits check. |
| C19 | correct: small/large-width comparisons, J_c feature rule, discarded squares, monotone hard-range replacements and concavity check. |
| C20 | correct: complex trace-index swap, old spectral lower bound, reciprocal loss and minimizing eigenvector identities check. |
| C21 | error (local wording, R13): odd bump derivatives also contain u, so they are not polynomials solely in (1-u^2)^(-1) times the exponential. The corrected smoothness statement, Gaussian ODE, domination and Fourier identity are valid. |
| C22 | correct: exact tail identities use only legitimate commutations; total masses and the minimizing-vector assembly give the claimed norms. |
| C23 | correct: tail majorant, finite reducing spans, strong perturbation convergence, countable spectral tests and bounded-calculus remainder bound check. |
| C24 | correct: ramps, inverse-domain bound, equality products, normalized pairs, full-window branch exclusion and resolvent reduction check. |
| C25 | correct: circle inverse, Fejer frequency counts, mass one, geometric-sum tail bound and two-stage uniform approximation prove resolvent-algebra density. |
