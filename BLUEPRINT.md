# Blueprint

## Target

All six Challenge targets are proved in Solution. Solution, Proof and Spectral have zero holes.
Challenge has six intentional theorem holes and no definition holes. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`; all 542 named Proof theorems and six public targets were audited.
All six targets pass Comparator with NanoDa and Lean's default kernel: see the README's Verification section and
[verification/](verification/).

The operator results cover any complex Hilbert space and possibly unbounded self-adjoint A.
A + V is defined on dom A. Representations exist, and every representing pair with the two zero blocks is tested.
One nonnegative theta below one precedes the Hilbert space, operators, split and every d > 0.
Sharpness is proved for every d > 0 by the scaled 2 by 2 example, including both zero blocks, Q = 0 and gap one.

### Remaining mathematical scope

The limiting endpoint projection Q_* is not formalized. The open-window endpoint failure is formalized.
The two questions about the optimal universal theta and optimal norm-dependent bound remain questions.
No separate general perturbed-spectrum-containment theorem is used or advertised by the operator proof.

## Proof route

**Paper argument** includes the finite coefficient and real-Gram representations of the kernel and spectral rows.
**Finite route** is the configuration-dependent catalog defect proof, using strict uncovered tails.
The operator proof uses the paper's finite-approximation route with the explicitly recorded modifications below.

### Source and representation facts

- Matrix catalog defects: `GroupDefect`, `CanonicalDefect`, `ProjectionGap`, `Main`, `Rescale`; finite route.
- The matrix uniform theorem follows the paper's quantitative estimates and absolute margin.
- Fourier convention in `arb`: Mathlib exp(-2 pi i t xi), with flows rescaled by 2 pi; absorbed in C_0.
- Complex Gram rows are represented by their real parts; the determinant identity is applied to real coefficient rows.
- Spectral-library and generic-helper provenance: `support/spectral-port-hashes.json`,
  `support/operator-foundation-sources.json`.

### Operator passage: supporting declarations and route differences

| Step | Declaration or module under Proof.Operator | Relation to paper |
|---|---|---|
| Operator definitions and spectrum | `OperatorDefs`, inline copies in Challenge | SP-01 definitions; failure of a bounded everywhere two-sided inverse |
| Common self-adjoint domain | `boundedPerturbation_isSelfAdjoint` | Paper adjoint-domain argument; generic SP-01 helper reused |
| Existence and uniqueness | `canonicalPVM_represents`; intrinsic PVM uniqueness in Spectral | Licensed spectral theorem and Stone library; no SP-02 premise |
| Old-point approximation | `labelApprox`, `tendsto_labelApprox_on_domain` | Paper approximation route; nearest old points replace interval grids |
| Finite spectral pieces | `realSimpleIntegral_proj_eq`, `realSimpleIntegral_eigenvalue_mem_range` | Paper pushforward/eigenvector argument |
| Reducing finite spans | `reducingSpace`, `reducingProjection`, `compression_apply_of_mem` | Paper reducing compression; finite sets replace a dense sequence |
| Net core convergence | `tendsto_finitePerturbations` | Directed set N × Finset E; eventual exactness on x and Vx |
| Finite covers | `Proof.uniform_bound_of_finite_spectral_cover` | Paper matrix theorem; allows unused old labelled points |
| Matrix block transfer | `block_spectralProjection_model`, `finite_block_projection_bound` | Paper orthonormal coordinates, zero blocks and compressed norm |
| Complement | `complement_piece_eigenvalue`, `compression_complement_projection_zero` | Paper unchanged old pieces; no dom A preservation assumption |
| Full compression bound | `compression_window_bound` | Paper block/complement norm argument; same universal theta |
| Common physical radius | `Proof.physicalLocalizationRadius`, `offDiagonal_spectral_localization_gap` | Paper directional-product localization, arbitrary d and a common norm majorant |
| Resolvent convergence | `tendsto_resolventPlus_of_core` | Paper plus-i inverse identity, arbitrary filters |
| Compactified calculus | `tendsto_onePointCalculus_of_core` | Stone-Weierstrass replaces the paper's explicit Fejer density calculation |
| Bounded continuous calculus | `tendsto_bounded_integral_of_core` | Paper cutoff estimate; powers of the Cayley pole coordinate give C0 cutoffs |
| Common selector | `compression_selector_eq` | Full old sigma selector equals the finite old-label window on every compression |
| Limit window | `projection_bound_of_core_selectors`, `windowSelector_idempotent` | Paper's revised scalar-idempotence argument; vectorwise null sets suffice |
| Arbitrary representation | `uniform_bound` | Intrinsic Borel uniqueness; no favorable representation chosen |
| Public uniform quantifiers | `Solution.operator_off_diagonal_threshold_uniform` | C and theta chosen before E and all data |

## Key lemmas

Each row: the paper's label and argument, then where Lean proves it.

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| main, matrix catalog consequence (Finite route) | `lean/Proof/Main.lean`, `lean/Solution.lean` | `NLA.SP02.off_diagonal_threshold` | closed for every d>0 |
| main, uniform matrix assertion (Paper) | `lean/Proof/UniformMain.lean`, `lean/Solution.lean` | `NLA.SP02.off_diagonal_threshold_uniform` | closed for every dimension and d>0 |
| endpoint 2×2 example (Paper, scaled) | `lean/Proof/Sharpness.lean`, `lean/Solution.lean` | `NLA.SP02.off_diagonal_threshold_sharp` | closed for every d>0 |
| loc (Paper Schur/sign argument) | `lean/Proof/SpectralLocalization.lean`, `lean/Proof/GroupLocalization.lean` | `offDiagonal_spectral_localization`, `localized_eigenvalue_in_groupBand` | checked |
| par (Paper groups/parameters) | `lean/Proof/GroupParameters.lean`, `lean/Proof/SpectralGroups.lean`, `lean/Proof/GroupBands.lean` | `GroupParameters.ofHalfWidth`, `SpectralGroups`, `GroupBands` | checked |
| param2 (Paper scalar identities/bounds) | `lean/Proof/GroupParameters.lean` | `GroupParameters` | checked |
| g (Paper Laplace Gram integral) | `lean/Proof/GroupKernel.lean`, `lean/Proof/LaplaceKernel.lean` | `kernelG_closedFormula`, `LaplaceKernel` | checked |
| F (Paper positive geometric series) | `lean/Proof/GroupKernel.lean`, `lean/Proof/KernelPositivity.lean` | `kernelF_inverse`, `KernelPositivity` | checked |
| ids (Paper identities) | `lean/Proof/GroupKernel.lean` | `kernelAB_identity`, `kernelB_identity` | checked |
| kernel, target (Paper case split and gain) | `lean/Proof/FullKernelInequality.lean` | `GroupParameters.kernel_inequality`, `GroupParameters.kernel_inequality_gain` | checked |
| M (Paper expansion) | `lean/Proof/GroupKernel.lean` | `kernel_residual_eq_quadratic` | checked |
| det (Paper determinant/interior case) | `lean/Proof/GroupParameters.lean` | `coefficient_determinant` | checked |
| diag (Paper completion of squares) | `lean/Proof/CoefficientKernel.lean`, `lean/Proof/ExteriorKernel.lean` | `CoefficientKernel`, `ExteriorKernel` | checked |
| hard (Paper concave quadratic/endpoints) | `lean/Proof/HardScalarBound.lean`, `lean/Proof/HardKernel.lean` | `HardScalarBound`, `HardKernel` | checked |
| mult (Paper Gram argument on coefficients) | `lean/Proof/GramEnergy.lean` | `kernel_inverse_multiplier_bound` | checked |
| one (Paper both conclusions) | `lean/Proof/SingleGroupGain.lean`, `lean/Proof/SingleGroupNorm.lean` | `single_group_band_weight_gain`, `single_group_complement_norm` | checked |
| single (Paper gain 1/225 and norm ≥1/2) | `lean/Proof/SingleGroupGain.lean`, `lean/Proof/SingleGroupNorm.lean` | same two declarations | checked |
| first (Paper, real parts of actual complex Gram matrices) | `lean/Proof/SpectralRows.lean` | `spectral_rows_two_bounds` | checked |
| second (Paper, same real-Gram representation) | `lean/Proof/SpectralRows.lean` | `spectral_rows_two_bounds` | checked |
| third (Paper signed identity) | `lean/Proof/SpectralSigned.lean` | `spectral_rows_signed_identity` | checked |
| distance (Paper interval geometry) | `lean/Proof/WindowGeometry.lean` | `canonical_windowMass_bounds`, `canonical_foreign_weight_ge_one` | checked |
| tel (Paper first/next-window cases, finite telescoping) | `lean/Proof/UniformWindowBudget.lean` | `reciprocal_around_uniform_loss` | checked |
| telineq (Paper reciprocal gain and weighted Cauchy–Schwarz) | `lean/Proof/CanonicalQuantCancellation.lean` | `canonical_quantitative_cancellation` | checked |
| nonzero (Paper actual spectral rows, Z≥1/12) | `lean/Proof/CanonicalDistribution.lean` | `canonical_distribution_estimates` | checked |
| penalty (Paper actual rows and η_M) | `lean/Proof/CanonicalDistribution.lean` | `canonical_distribution_estimates` | checked |
| sing (Paper norm-attainer/normal equation) | `lean/Proof/ProjectionSingular.lean` | `exists_projection_norm_attainer`, `spectral_projection_singular_equations` | checked |
| arb (Paper Fourier bump, cancellation, derivative integral) | `lean/Proof/FourierSeparation.lean` | `exists_spectral_separation_constant` | checked |
| ytail (Paper) | `lean/Proof/UniformTails.lean`, `lean/Proof/UniformAssembly.lean` | `uniform_y_tail`, `normalized_attainer_margin` | checked and assembled |
| ztail (Paper cutoff/direct-sum triangle) | `lean/Proof/UniformTails.lean`, `lean/Proof/SpectralTailMoments.lean` | `uniform_group_tail`, `own_row_tail_mass_le` | checked and assembled |
| moments (Paper layer cake) | `lean/Proof/SpectralTailMoments.lean`, `lean/Proof/UniformAssembly.lean` | `spectral_moments_from_tails`, `normalized_attainer_margin` | all three bounds assembled |
| absolute (Paper explicit γ) | `lean/Proof/UniformMargin.lean`, `lean/Proof/UniformAssembly.lean` | `paper_uniform_margin`, `normalized_attainer_margin` | checked and assembled |
| uniform (Paper directed gaps and rescaling) | `lean/Proof/UniformMain.lean` | `uniform_normalized_bound`, `off_diagonal_threshold_uniform` | closed |
| operators, catalog consequence (Paper approximation route) | `lean/Solution.lean` | `NLA.SP02.operator_off_diagonal_threshold` | closed on arbitrary Hilbert spaces |
| operators, uniform assertion (Paper approximation route with directed-net/selector modifications) | `lean/Proof/OperatorUniform.lean`, `lean/Solution.lean` | `NLA.SP02.operator_off_diagonal_threshold_uniform`, `OperatorUniform.uniform_bound` | closed |
| operator 2 by 2 sharpness (Paper example, scaled) | `lean/Proof/OperatorSharpness.lean`, `lean/Solution.lean` | `NLA.SP02.operator_off_diagonal_threshold_sharp` | closed for every d > 0 and every representation |
| endpoint (Paper only: existence, reduction, order bounds and norm bound for Q_*) | none | none | not formalized |

## Pitfalls

Each was met and resolved in the proof.

- A fixed-rank sequence does not approximate identity on an arbitrary Hilbert space; the finite-set net is used.
- The span includes every old piece of every test vector, so its piece projections sum back to that vector.
- Finite covers keep unused old points; a missing label in the reducing block creates no extra hypothesis.
- The finite window uses S_n, while the selector uses full sigma; equality is proved before taking limits.
- The physical radius solves rho(d+rho) = norm(V)^2, avoiding an implicit d = 1 restriction.
- Equality of scalar spectral integrals is proved separately on each vector; a common null set is unnecessary.

## Code mapping

    lean/Challenge.lean            the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► lean/Proof.lean ──► Main · UniformMain · Sharpness · OperatorSharpness · Operator…

### Matrix support modules

The matrix catalog support modules below are under `lean/Proof/`.

| File | Main declarations or role |
|---|---|
| `Defs.lean` | spectralProjection, openNeighborhood, sharpA, sharpV; repeated from Challenge |
| `SpectralProjection.lean` | inner_spectralProjection; spectralProjection_pythagoras, idem, compl, norm_le |
| `ProjectionGap.lean` | matrix_norm_lt_one_of_unit_norm_lt; spectralProjection_gap_lt_one_of_no_defect |
| `OffDiagonal.lean` | offDiagonal_decomposition; offDiagonal_anticommute |
| `GroupParameters.lean` | ofHalfWidth; p_le_nine_eighths_div_H; coefficient_determinant |
| `GroupKernel.lean` | kernelF_inverse; kernelG_closedFormula; kernelAB_identity; kernel_residual_eq_quadratic |
| `CoefficientKernel.lean` | quadratic_kernel_posSemidef; coefficient_posSemidef_interior, exterior_small |
| `LaplaceKernel.lean` | posSemidef_integral_real; cauchy_kernel_posSemidef; kernelG_posSemidef |
| `GeometricKernel.lean` | pointwisePower_posSemidef; reciprocal_kernel_posSemidef and constant remainder |
| `KernelPositivity.lean` | kernelF_posSemidef; kernelA_posSemidef; kernelB_sub_const_posSemidef |
| `KernelInequality.lean` | kernel_inequality_interior; kernel_inequality_exterior_small (a ≤ 1) |
| `KernelScalarBounds.lean` | endpoint polynomial expansions and lower bounds; hardD0_lower |
| `HardScalarBound.lean` | hardD_ge_hardD0; hardD_lower, for 6 ≤ L² and 2L+2 ≤ m ≤ L²+L |
| `LaplaceLowerBound.lean` | cauchy_kernel_rank_one_lower; kernelG_rank_one_lower with exact ρ |
| `GramMultiplier.lean` | gram_weighted_two_term; gram_multiplier_bound for degenerate positive forms |
| `GramEnergy.lean` | multiplier_energy_posSemidef; energy_inequalities; kernel_inverse_multiplier_bound |
| `MultiplierEstimate.lean` | norm-form multiplier bound conditional on its two energy estimates |
| `GramPairing.lean` | sigma_pairing_identity; tau_pairing_identity, not the matrix Gram bounds |
| `WeightedCancellation.lean` | weighted_cancellation_of_reciprocal; finite interval geometry |
| `Penalty.lean` | penalty_upper_bound; both inequalities now assembled in CanonicalDistribution |
| `Cancellation.lean` | cancellation_mass_ne_zero, conditional on positive mass and (penalty) |
| `HardRangeConstants.lean` | hard_coefficient_identity; hard_coefficient_lower ≥ 1/100 |
| `HardKernel.lean` | hard_quadratic_kernel_gain; kernel_inequality_hard, including negative offsets |
| `ExteriorKernel.lean` | far exterior and small-width exterior coefficient gains |
| `FullKernelInequality.lean` | kernel_inequality; kernel_inequality_gain (all real finite nodes) |
| `Main.lean` | off_diagonal_threshold: complete catalog theorem for every positive gap |

`lean/Proof.lean` imports every proof module, directly or through the matrix/operator assembly.
`scripts/checks/AxiomAudit.lean` imports Solution and prints all 542 named Proof theorems plus all six completed
public targets. Challenge has six intentional theorem holes; Solution, Proof and Spectral have none.
Quantitative Sections 4–5,
separation, singular equations, tails, moments, the positive margin, and the uniform projection bound
are assembled. Both the uniform theorem and sharpness cover every d>0.
