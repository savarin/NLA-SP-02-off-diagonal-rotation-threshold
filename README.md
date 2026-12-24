# NLA-SP-02: The sharp off-diagonal threshold for spectral-subspace rotation

Let A be a self-adjoint operator, possibly unbounded, on a complex Hilbert space, whose spectrum splits into two
nonempty closed parts at distance at least d > 0, and let V be a bounded self-adjoint operator that maps each part's
spectral subspace into the other's. Then ‖V‖ < √3d/2 implies ‖P − Q‖ ≤ θ, where P is the spectral projection of A
for one part, Q is that of A + V for the points within d/2 of it, and θ < 1 is one constant independent of A, V, d
and the space. The constant √3/2 is sharp: for A = diag(0, d) and V with off-diagonal entries √3d/2, A + V has
eigenvalues −d/2 and 3d/2, so Q = 0 and ‖P − Q‖ = 1. This answers problem SP-02 of OpenProblemsInNLA, a conjecture
of Seelmann, whose 2016 paper gives a sufficient constant just above 0.694; √3/2 was known when the off-diagonal block
has rank one.

## Status

| Part | State |
|---|---|
| Paper | final, 23 pages (`paper/preprint.tex`, SHA-256 `6a96dd52…`). No human review. AI checks only; the last read `c87c03ee…`, and reviews/ lists every change since: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | six theorems; imports only Mathlib; the boundary check passes |
| Lean proof | proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2.1, Spectral groups | `lean/Proof/GroupLocalization.lean` | proved |
| Lemma 3.1, Group parameters and kernels | `lean/Proof/KernelPositivity.lean` | proved |
| Lemma 3.2, Kernel inequality | `lean/Proof/FullKernelInequality.lean` | proved |
| Proposition 4.1, One-group bound | `lean/Proof/SingleGroupGain.lean`, `lean/Proof/SingleGroupNorm.lean` | proved |
| Lemma 5.1, Reciprocal gain | `lean/Proof/CanonicalQuantCancellation.lean` | proved |
| Lemma 5.2, Cancellation budget | `lean/Proof/CanonicalDistribution.lean` | proved |
| Lemma 6.1, Separated spectral supports | `lean/Proof/FourierSeparation.lean` | proved |
| Lemma 6.2, Uniform tails and moments | `lean/Proof/SpectralTailMoments.lean` | proved |
| Proposition 6.3, The uniform matrix bound | `lean/Proof/UniformMain.lean` | proved |
| Proposition 7.1, Passage to operators | `lean/Proof/OperatorUniform.lean` | proved |
| Theorem 8.1, Endpoint limit | none | paper only |
| Theorem 1.1 | `lean/Solution.lean`, from Propositions 6.3 and 7.1 | proved |

Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md). The matrix statements
`off_diagonal_threshold` and `off_diagonal_threshold_sharp` are proved as well; the first by a direct finite argument
rather than the paper's route.

## Main results

Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `NLA.SP02`; one line for each theorem Comparator checks.

- `operator_off_diagonal_threshold`: on any complex Hilbert space, separable or not, for a self-adjoint, possibly
  unbounded `A`, a bounded self-adjoint `V`, a split of the spectrum into closed nonempty `σ ∪ τ` with every gap at
  least `d > 0`, and `‖V‖ < √3 d/2`: both spectral measures exist, and every representing pair for which `V` is
  off-diagonal (`PVP = 0` and `(1 − P)V(1 − P) = 0`) has `‖P − Q‖ < 1`. Here `A + V` has the domain of `A`, and
  the spectrum is where `A − λ` has no bounded, everywhere-defined two-sided inverse.
- `operator_off_diagonal_threshold_uniform`: one `θ < 1`, chosen before the Hilbert space and all the data, with
  `‖P − Q‖ ≤ θ` in the same setting.
- `operator_off_diagonal_threshold_sharp`: for every `d > 0`, an example on `ℂ²` with `‖V‖ = √3 d/2`, both diagonal
  blocks of `V` zero, `Q = 0` and `‖P − Q‖ = 1`, for every representing pair.
- `off_diagonal_threshold`: the first, for Hermitian matrices of every dimension.
- `off_diagonal_threshold_uniform`: the second, for Hermitian matrices of every dimension.
- `off_diagonal_threshold_sharp`: the third, for Hermitian matrices.

## How to check it

`lean/Challenge.lean` is the only file to trust: 141 lines of Lean code (204 with comments) that define spectral
projections, bounded perturbations, the operator spectrum, projection-valued measures and the 2 × 2 example, and state
the six theorems. Everything else is checked by machine:

    lake exe cache get && lake build         # about 1.5 min for the project after the cache
    uv run scripts/check_boundary.py         # the six targets, imports and axioms
    bash scripts/run_comparator.sh           # Comparator with NanoDa; Linux, or LOCAL=1 on macOS
    bash scripts/negative_control.sh         # must reject ‖V‖ < √3·d in place of ‖V‖ < (√3/2)·d

Further checks, each described in its README: [scripts/checks/](scripts/checks/README.md).

## Verification

Each check on record, with its revision and date; full records in [verification/](verification/).

| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |
|---|---|---|---|---|---|---|
| 83e383d | v4.37.0-rc1 | 8,071 jobs, 87 s; peak 5.1 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 125 s; peak 4.0 GiB | baseline accepted; ‖V‖ < √3·d rejected, 174 s | 2026-12-16 |
| 9088c7d | v4.37.0-rc1 | 8,071 jobs, 80 s; peak 4.5 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 114 s; peak 4.0 GiB | baseline accepted; ‖V‖ < √3·d rejected, 162 s | 2026-12-19 |

No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since 9088c7d, so its
runs cover every later commit.

## Novelty and audience

Before this proof the catalog listed SP-02 as partially resolved; it now lists it as Lean verified (pull request
#451). The interval integration in its reciprocal-gain lemma adapts an argument from the SP-01 proof, cited in the
paper. GPT 6.3 Astra constructs the proof. GPT 6.1 Sol formalizes it in Lean. The author directs the research,
verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has
not been established. It has been checked by AI agents; see [reviews/](reviews/README.md). The paper is for readers
who know the spectral theorem and elementary real analysis.

## License

Apache-2.0; see [LICENSE](LICENSE). `lean/Spectral.lean` and `lean/Spectral/` port the spectral and Stone library
`savarin/lean-spectral-theory` (d19e279) through `savarin/NLA-SP-01-subspace-rotation-threshold` (a793523),
Apache-2.0, with copyright and author notices retained; five generic operator files from SP-01 are reused too.
Per-file hashes: [spectral port](support/spectral-port-hashes.json), [operator
helpers](support/operator-foundation-sources.json). No library theorem assumes SP-02.
