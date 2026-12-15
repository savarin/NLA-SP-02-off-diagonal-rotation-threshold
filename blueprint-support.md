# Supporting declarations

The matrix catalog support modules below are under `lean/Proof/`.
The complete matrix and operator scope, routes and remaining endpoint-limit theorem are mapped in [BLUEPRINT](BLUEPRINT.md).
Mathematical reader records are in [reviews](reviews/README.md); completed operator-check facts are in
[the verification record](notes/operator-checkpoint-6.json).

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
`lean/AxiomAudit.lean` imports Solution and prints all 542 named Proof theorems plus all six completed
public targets. Challenge has six intentional theorem holes; Solution, Proof and Spectral have none. Quantitative Sections 4–5,
separation, singular equations, tails, moments, the positive margin, and the uniform projection bound
are assembled. Both the uniform theorem and sharpness cover every d>0.
