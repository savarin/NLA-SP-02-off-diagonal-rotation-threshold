# Matrix quantitative inputs and Section 6

Every named theorem below is exported through Proof.lean and enumerated by AxiomAudit.lean.
All three matrix targets and all three operator targets are complete; Proof and Solution have no holes.

| Module under lean/Proof | Main checked declarations and scope |
|---|---|
| Sharpness | off_diagonal_threshold_sharp; explicit scaled matrices, charpoly roots, Q=0, norm gap 1 |
| SpectralBand | spectral_band_decomposition; actual band vectors parameterized by nodes in (−1,1) |
| SingleGroupGram | single_group_tau_budget; actual Gram energy before the kernel lower bound |
| SingleGroupGain | single_group_band_weight_gain; exact exteriorGain in {0,1/225} |
| SingleGroupNorm | single_group_complement_norm; actual band vector lower bound 1/2 |
| WindowGeometry | canonical_windowMass_bounds; τ≥1/2 and τ≤distance; foreign cost≥1 |
| UniformReciprocal | reciprocal_right_uniform_loss; κ_M>0; weighted_cancellation_from_deficit |
| UniformWindowBudget | reciprocal_around_uniform_loss; uniform_window_cancellation |
| CanonicalQuantCancellation | canonical_quantitative_cancellation; actual canonical windows |
| QuantitativePenalty | group_nonzero_mass; quantitative_group_penalty |
| CanonicalDistribution | canonical_distribution_estimates; actual old spectral rows, Z≥1/12 and penalty |
| FourierKernel | exists_separation_fourier_kernel; Schwartz kernel, mass one, cutoff, first moment |
| SeparationFlow | conjugation_derivative; conjugation_displacement; spectralFlow_diagonal |
| FourierSeparation | separation_average_zero; exists_spectral_separation_constant for arbitrary sets |
| NormAttainer | norm_attainer_normal_equation; adjoint(T)T z=norm(T)² z |
| ProjectionSingular | exists_projection_norm_attainer; spectral_projection_singular_equations |
| SpectralFamily | spectral_family_cutoff_mass; finite orthogonality and Hilbert direct-sum norms |
| UniformTails | uniform_y_tail (4Cρ/t), uniform_new_tail (4C/t), uniform_group_tail (6C/t) |
| TailMoments / SpectralTailMoments | exact C/t² integration and actual spectral-row moment bounds |
| UniformMargin / UniformAssembly | positive explicit gamma and actual normalized norm-attainer margin |
| UniformNormalized / UniformMain | directed gaps, set swap, universal θ, arbitrary positive d |

All matrix uniform arguments in this map follow the paper. Coefficient/real-Gram representations are unchanged.
FourierSeparation uses Mathlib's 2π convention and absorbs that factor into the absolute constant.
The finite catalog route remains separate and cannot imply a dimension-independent θ.
The global foreign-index Fintype instance makes the subtype sums agree across canonical groups;
it changes no mathematical hypothesis. The catalog proof is replayed after that change.

## Completed assembly

SpectralTailMoments instantiates the tails on own-group rows; UniformAssembly connects the actual groups.
spectral_moments_from_tails proves all three displayed (moments) inequalities.
uniform_margin_from_moments obtains mass ≥1/(24M) near σ, with M=1728C₀².
paper_uniform_margin proves (absolute) by the reverse triangle inequality and penalty.
UniformNormalized converts to θ and combines directed gaps; UniformMain swaps sets and rescales d.
normalized_attainer_margin supplies every singular/localization premise from the matrix hypotheses.
The main uniform theorem retains its original statement and is proved with no holes.

Current operator check facts are in [the verification record](operator-checkpoint-6.json).
Independent statement, assembly and paper reader records are preserved in [reviews](../reviews/README.md).
