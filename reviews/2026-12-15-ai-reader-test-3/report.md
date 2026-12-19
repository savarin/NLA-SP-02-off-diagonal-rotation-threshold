GPT-6 read the refreshed paper as reader 3, the third and final reader.
I did not help write this revision or contribute text or mathematical suggestions to it; this check is independent of its assembly.
Completed reading: all 1,379 source lines, all 20 PDF pages rendered and read visually, and all 46 lines of changes.md, from scratch after hashing.
Earlier exposure: original paper.tex lines 1–340, a fragment of 341, and 1210–1369; original changes.md in full (44 lines); original PDF metadata only. Intervening source output was truncated.
An initial broad inventory exposed filenames only; administrative instructions and the PDF skill were also read. No other manuscript/review contents or Lean files were read.
No network, git, squad, outside contact, or .env access; the initial filename search explicitly excluded .env and its variants. Only these two review outputs were written.
Change verdicts concern mathematics in the replacement text, not claims about earlier edits, reviews, literature, or formalization history.
Replacement SHA-256 hashes, computed before reading and confirmed afterward:
`paper.tex`: `9ab853cfe22d1c5c402a04f60c416bff78566f7897b980683682c9416336df51`
`paper.pdf`: `80c3bd8c8e91b83f2ec8f77f5ecb0d7a82113874b97ff2be7dcb581747a08296`
`changes.md`: `7ad665349de93ed7b61f1b6f6ebaf30af9e0032da7f238826a0c8b63276ed0af`
The three original pre-read hashes are retained verbatim in marks.txt.
Mathematical verdict: no error found in the written proof for separated nonempty closed spectral sets, bounded self-adjoint off-diagonal V, the stated open range, or the endpoint limiting projection. C01–C29 are correct on these bytes; C30's external provenance is unclear.
Page one passes: theorem, proof idea, picture, and hand calculation are present and consistent; the endpoint roots exclude both eigenvalues from the open window. All 20 rendered pages were legible; no material layout defect was observed.
Remaining exposition marks R01–R08: adjoint norms, tensor-free Gram product, own-tail sum, unperturbed complement, cutoff convergence, domain-preserving cuts, zero positive form, and lower-side reflection. Each is checked and nonblocking; details are in marks.txt. C30 is the only unverified provenance item.

| ID | Verdict and reason for the supplied mathematics |
| --- | --- |
| C01 | Correct: the projection polynomial gives the angle formula, limit 1/2, and endpoint jump to 1. |
| C02 | Correct: opposite Schur cross terms cancel in the real part; missing sides and both strict products are handled. |
| C03 | Correct: Gram products and finite-list limits justify kernel order; the denominator identity and geometric series are valid (R02). |
| C04 | Correct: beta*h <= a/4 gives the second diagonal bound; the determinant has the required sign. |
| C05 | Correct: 4H - 2hL = -L^2 + 3L + 2 > 0 on the stated interval; the denominator is at most 3. |
| C06 | Correct: b < 3/10, p <= 9/20, and m >= 2LH imply lambda >= L/20 > 1/100. |
| C07 | Correct: dependencies are preserved; a basis of eigenvectors gives invertibility without normality; the feature projection and weighted norm bound are valid. |
| C08 | Correct: the discarded term is nonnegative; the inverse bound has the correct direction; the coefficient is at least 4/375. |
| C09 | Correct: both exact polynomial expansions and rational bounds check; concavity transfers the endpoint bounds with the displayed divisions. |
| C10 | Correct: the signed Gram identity, real-symmetric trace pairing, and residual coefficients give gain 1/225. |
| C11 | Correct: group invariance permits the factor q on P(B-c)z; (H-a) >= 1/2 yields q^2 <= 3/4. |
| C12 | Correct: the interval integral and gap/improved-window alternatives give kappa_M > 0 and eta_M = kappa_M/4. |
| C13 | Correct: own and other masses total at most 3Z; weighted square expansion gives the penalty and Z >= 1/12. |
| C14 | Correct in its repaired present form: the bump vanishes for abs(u) >= 1; its integrable Fourier moment gives the separation estimate. |
| C15 | Correct: layer moments, reverse triangle, M = 1728*C0^2, and the two directed projection bounds give a strict uniform margin. |
| C16 | Correct: labelled approximants and reducing compressions retain the gap; strong continuous calculus passes the bound to unbounded operators (R04–R05). |
| C17 | Correct: countable boundary mass reduces to explicit pairs; their projections converge and the strong limit reduces B (R06–R08). |
| C18 | Correct: finite grouping, the projection formula, Schur signs, coefficient determinant, and positive-kernel limits agree. |
| C19 | Correct: denominator comparisons, rational feature action, discarded squares, and concave scalar replacements preserve all directions. |
| C20 | Correct: complex trace pairing is real and nonnegative; the spectral lower bound, reciprocal loss, and minimizing-vector equations check. |
| C21 | Correct: three integrations by parts and Gaussian regularization establish the Fourier identity with valid domination and normalization. |
| C22 | Correct: the exact tail identities and total masses give all three moment bounds and the minimizing-vector assembly (R03). |
| C23 | Correct: the domain majorant is integrable; strong resolvents, rational support tests, and bounded-calculus remainders justify the passage. |
| C24 | Correct: ramps, inverse domains, equality supports, normalized reducing pairs, full-window branch selection, and strong Cauchy limits are consistent. |
| C25 | Correct: the circle inverse, frequency counts, unit Fejer mass, geometric tail estimate, and uniform approximation prove resolvent-algebra density. |
| C26 | Correct: the listed block, label, window, Gram, inverse, scalar, and cancellation completions check; the adjoint norm identity is R01. |
| C27 | Correct: the bump induction, Gaussian domination, finite spectral averaging, direct-sum contraction, and minimum argument retain their constants. |
| C28 | Correct: adjoint domains, circle signs, periodic integrals, exterior resolvent, cutoff decomposition, and full-window selector are valid (R04–R05). |
| C29 | Correct: the nearest-point gap forces equality supports; domain reduction, signed decomposition, and boundary projection order follow (R06–R08). |
| C30 | Unclear as external provenance: file existence/status and an annotations-only diff cannot be established from these permitted inputs. No Lean/source snapshot, build, or axioms were audited; this is not a mathematical objection. |
Every verdict above attaches only to the three replacement hashes; none certifies a later revision or a completed formal proof. No fourth reader was used or requested.
