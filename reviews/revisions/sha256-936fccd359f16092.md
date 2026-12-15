# Matrix catalog map: Sections 2–5

All declarations below are in namespace `Proof`, except the public target in `NLA.SP02`.
The current `lean/AxiomAudit.lean` enumerates 542 named Proof theorems and all six public targets.
The statements in the independent Challenge retain all catalog hypotheses; no localization is assumed there.

| Source step | Declaration or file | Checked scope |
|---|---|---|
| loc: compressed Schur form | `SchurOperator`, `SchurReduction` | actual old projections, inverse, eigenvector elimination |
| loc: signs and cross cancellation | `signed_schur_kernel_zero` | self-adjoint signed quadratic argument |
| loc: directional test | `directional_schur_eigenvector_zero` | positive same-side distance certificates |
| loc: finite nearest distances | `positive_product_certificate`, `directional_product_eigenvector_zero` | missing sides included |
| loc: closed neighborhoods | `offDiagonal_spectral_localization` | δ(1+δ)=‖V‖², normalized gap ≥1 |
| loc: canonical groups | `SpectralGroups` | finite σ-left signatures, nonempty hulls, hull distance ≥2 |
| loc: strict perturbed bands | `localized_eigenvalue_in_groupBand`, `offDiagonal_group_cover` | a≤|r|<h+1/2 strip exclusion |
| first and second | `spectral_rows_two_bounds` | actual matrix norm inequalities in real spectral Gram coordinates |
| third | `spectral_rows_signed_identity` | actual Hermitian/off-diagonal signed identity |
| one: kernel pairing | `single_group_gram_bound` | full finite Gram matrix pairing |
| one: actual moment bound | `single_group_band_moment` | vectors in the actual perturbed band projection |
| one: zero-complement case | `old_range_new_band_zero` | H>a implies group vector zero |
| tel: finite strict variant | `reciprocal_windows_around` | strict loss from finite bounded disjoint intervals |
| Section 5 assembly | `window_cancellation_zero`, `canonical_group_cancellation_zero` | weighted cancellation of all rows |
| first defect | `canonical_defect_zero_of_cover` | old range and complementary new range intersection zero |
| both defects | `catalog_normalized_of_group_covers` | swapped old split; disjoint half-neighborhoods |
| normalized catalog | `off_diagonal_threshold_normalized` | no localization hypothesis remains |
| arbitrary d | `Rescale`, `Proof.off_diagonal_threshold` | positive rescaling, independent of eigenvalue ordering |
| public target | `NLA.SP02.off_diagonal_threshold` | faithful Challenge type, no proof hole |

## Finite route versus uniform route

The finite reciprocal sum is strictly less than 1/τ because a finite union of bounded windows leaves
an unbounded tail uncovered. This loss depends on the configuration; it supplies no uniform η_M.
Complete cancellation forces every complementary old coefficient of every group vector to vanish.
The old-range/new-band zero lemma then eliminates the group vectors. No quantitative nonzero-mass
bound or group norm minimizer is needed. Derivation written before implementation: [finite-catalog-route.md](finite-catalog-route.md).
Real Gram matrices are real parts of the manuscript's complex matrices, preserving the real kernel pairing.

The quantitative Section 4–6 inputs, matrix uniform theorem and scaled endpoint sharpness are assembled.
All six matrix/operator targets are closed; only the limiting endpoint projection Q_* theorem remains outside Lean.
The full current routes and scope are in [BLUEPRINT](../BLUEPRINT.md).
