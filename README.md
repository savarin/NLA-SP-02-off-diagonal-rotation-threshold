# The sharp off-diagonal threshold for spectral-subspace rotation

Let A be a self-adjoint operator, possibly unbounded, on a complex Hilbert space, whose spectrum splits into two
nonempty closed parts at distance at least d > 0, and let V be a bounded self-adjoint operator that maps each part's
spectral subspace into the other's. Then ‖V‖ < √3d/2 implies ‖P − Q‖ ≤ θ, where P is the spectral projection of A
for one part, Q is that of A + V for the points within d/2 of it, and θ < 1 is one constant independent of A, V, d
and the space. The constant √3/2 is sharp: for A = diag(0, d) and V with off-diagonal entries √3d/2, A + V has
eigenvalues −d/2 and 3d/2, so Q = 0 and ‖P − Q‖ = 1. Seelmann conjectured √3/2; the best earlier proved constant
was just above 0.694.

## Status

| Part | State |
|---|---|
| Paper | 23 pages (`paper/paper.tex`, SHA-256 `c87c03ee…`); AI audits only, the last a fresh reader of this revision: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | six theorems; imports only Mathlib; the boundary check passes |
| Lean proof | all six proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |

| Paper | Lean file | Proof |
|---|---|---|
| Theorem 1.1, one θ < 1 for all operators | `operator_off_diagonal_threshold_uniform` in `lean/Solution.lean` | proved |
| Theorem 1.1, the catalog's form ‖P − Q‖ < 1 | `operator_off_diagonal_threshold` in `lean/Solution.lean` | proved |
| Theorem 1.1, √3/2 cannot be increased | `operator_off_diagonal_threshold_sharp` in `lean/Solution.lean` | proved |
| Proposition 6.3, the uniform matrix bound | `off_diagonal_threshold_uniform` in `lean/Solution.lean`, from `lean/Proof/UniformMain.lean` | proved |
| Proposition 7.1, passage to operators | `lean/Proof/OperatorUniform.lean` | proved |
| Theorem 8.1, the endpoint limit Q_* at ‖V‖ = √3d/2 | none | paper only |

The matrix statements `off_diagonal_threshold` and `off_diagonal_threshold_sharp` are proved as well; the first by a
direct finite argument rather than the paper's route.

## Main results (namespace `NLA.SP02`)

- `operator_off_diagonal_threshold`: on any complex Hilbert space, separable or not, for a self-adjoint, possibly
  unbounded `A`, a bounded self-adjoint `V`, a split of the spectrum into closed nonempty `σ ∪ τ` with every gap at
  least `d > 0`, and `‖V‖ < √3 d/2`: both spectral measures exist, and every representing pair for which `V` is
  off-diagonal (`PVP = 0` and `(1 − P)V(1 − P) = 0`) has `‖P − Q‖ < 1`. Here `A + V` has the domain of `A`, and
  the spectrum is where `A − λ` has no bounded, everywhere-defined two-sided inverse.
- `operator_off_diagonal_threshold_uniform`: one `θ < 1`, chosen before the Hilbert space and all the data, with
  `‖P − Q‖ ≤ θ` in the same setting.
- `operator_off_diagonal_threshold_sharp`: for every `d > 0`, an example on `ℂ²` with `‖V‖ = √3 d/2`, both diagonal
  blocks of `V` zero, `Q = 0` and `‖P − Q‖ = 1`, for every representing pair.
- `off_diagonal_threshold`, `off_diagonal_threshold_uniform`, `off_diagonal_threshold_sharp`: the Hermitian-matrix
  versions, for every dimension.

## How to check it

`lean/Challenge.lean` is the only file to trust; everything else is checked by machine:

    lake exe cache get && lake build
    python3 scripts/check_boundary.py comparator.json   # six targets, imports and axioms
    bash scripts/run_comparator.sh                       # Comparator with NanoDa; Linux, or LOCAL=1
    bash scripts/negative_control.sh                     # must reject a changed statement

## Verification

The checks ran on a clean tree whose 150 Lean and build files (Lean sources, Lake files, toolchain, scripts,
Comparator configurations and `certificates/`) have SHA-256
`fdecc56707ea04ccd0226e92cac7975a1338167b6fe123d8338d31339f81413d`, the same set as in this commit ([input
manifest](notes/verification-inputs.json)). README, formalization.yaml, BLUEPRINT, reviews and paper are outside that
set.

| Check | Result | Time and sampled group peak |
|---|---|---|
| full cached build | 8,071 jobs; passed | 8.25 s; 1.6 GiB |
| boundary check | all six targets; passed | 8.04 s; 1.6 GiB |
| negative control | baseline accepted; changed statement rejected; Challenge restored | 230.27 s; 4.0 GiB |
| Comparator, local, no sandbox | NanoDa and Lean's default kernel accept all six targets | 145.02 s; 4.0 GiB |
| axioms of named theorems | 542 Proof theorems and the six targets; standard three only | 9.15 s; 1.6 GiB |

All ran on macOS on 2026-12-15 with Lean v4.37.0-rc1, under a two-hour, 8 GiB process-group limit that no check
reached. Full commands, times, individual-process memory, kernel outputs and all 548 axiom reports:
[final receipt](notes/final-check.json) and [raw outputs](notes/final-check/). No protected remote check is claimed.
Earlier revision-specific measurements remain in [the operator checkpoint](notes/operator-checkpoint-6.json).

## Novelty and audience

Before this proof the catalog listed SP-02 as partially resolved: the threshold was known when the off-diagonal block
has rank one. GPT 6.3 Astra constructs the proof. GPT 6.1 Sol formalizes it in Lean. The author directs the research,
verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has
not been established. It has been checked by AI agents; see [reviews/](reviews/README.md). The paper is for graduate
students who know the spectral theorem and elementary real analysis.

`lean/Spectral.lean` and `lean/Spectral/` port the spectral and Stone library `savarin/lean-spectral-theory` (d19e279)
through `savarin/NLA-SP-01-subspace-rotation-threshold` (a793523), Apache-2.0, with copyright and author notices
retained. Five generic operator files from SP-01 are reused too. Per-file hashes: [spectral
port](notes/spectral-port-hashes.json), [operator helpers](notes/operator-foundation-sources.json). No library theorem
assumes SP-02.

## License

Apache-2.0; see [LICENSE](LICENSE).
