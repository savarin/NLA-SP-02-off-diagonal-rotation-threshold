# Operator statement and catalog correspondence

Recorded before the operator proofs. Matrix targets and their wording are retained unchanged.
The catalog is SP-02 in OpenProblemsInNLA; the operator definitions match SP-01 (a793523).

| Catalog object or quantifier | Lean statement |
|---|---|
| Complex Hilbert space | E with NormedAddCommGroup, InnerProductSpace ℂ, CompleteSpace |
| Possibly unbounded self-adjoint A | A : E →ₗ.[ℂ] E, IsSelfAdjoint A (equality with densely defined adjoint) |
| Bounded self-adjoint V | V : E →L[ℂ] E, IsSelfAdjoint V, operator norm |
| A+V | boundedPerturbation A V, domain exactly A.domain, value A x + V x |
| Real spectrum | operatorSpectrum: failure of an everywhere bounded two-sided inverse |
| Resolvent | R maps every vector into A.domain and satisfies both inverse identities |
| Split | operatorSpectrum A = σ ∪ τ; both sets nonempty and closed |
| Positive gap | d>0 and every cross distance at least d; no ordering assumption |
| Spectral measure | Inline OperatorPVM: orthogonal projections and strong countable additivity on Borel sets |
| Represents A | Scalar measures give projection coefficients, exact second-moment domain, first moment of A |
| Off-diagonal | PVP=0 and (1−P)V(1−P)=0 with P=EA.proj σ for the representing EA being tested |
| New projection | EB.proj (openNeighborhood σ (d/2)), using strict distance and B=A+V |
| Catalog conclusion | Both representing measures exist; every off-diagonal representing pair has norm gap <1 |
| Uniform conclusion | One 0≤θ<1 precedes the Hilbert space, A,V, split,d and both representing measures |
| Sharpness | For every d>0 an example on ℂ², both block equations, norm √3d/2, Q=0 and norm gap 1 |

Existence is a separate conjunct and does not assume off-diagonality: a bounded self-adjoint
perturbation is self-adjoint on the original domain, so the spectral theorem applies to both operators.
The norm bound tests every representing pair and imposes the two block equations on that pair.
Thus the statement does not select a favorable representation or assume that representations exist.
Borel uniqueness, already in the licensed library, identifies these projections with the catalog's.
The moment representation is equivalent to equality with the coordinate unbounded spectral integral.

The catalog assumes separability. The formal boundary and revised paper cover every complex Hilbert space,
with no finite-dimensional, compact-resolvent, eigenbasis, finite-rank, or bounded-spectrum premise.
The uniform theorem is universe-polymorphic; theta is chosen before E, not after a dimension or operator.

Proof closure: `dbc6d89` proves all three operator targets and retains all three matrix targets.
The original sequential compression was replaced by N × Finset E, ordered componentwise.
Each finite span contains all piece components of every test vector; once it contains x and Vx,
the compressed perturbation agrees exactly with V on x. Core convergence and bounded continuous
calculus pass the same matrix theta to the full-set selector. Scalar idempotence identifies the final window.
Every representing pair is handled by intrinsic Borel uniqueness. No conditional transfer is a public result.

Challenge retains six intentional theorem holes as the independent boundary. Solution, Proof and Spectral have none.
All six targets passed local NanoDa and Lean default kernels; standard axioms only.
Facts: `notes/operator-checkpoint-6.json`; statement and assembly reader records are preserved under `reviews/`.
Only the limiting endpoint projection Q_* stays outside the formalization.
