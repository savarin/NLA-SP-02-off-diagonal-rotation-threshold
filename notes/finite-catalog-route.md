# Finite catalog route: preimplementation plan

Written before implementation; the completed scope is in [block-2-map.md](block-2-map.md).

Prior work: the audited manuscript Sections 2–5, the complete block-1 kernel inequality, and
SP-01's spectral-projection definitions. This is the user's requested catalog target first.
The source review accepts the kernel pairing and reciprocal integral argument; no outside contact is used.

For the finite catalog statement, use the following exact simplification of Section 5.
Every group hull [c_i−h_i,c_i+h_i] is bounded. Its window is [l_i,r_i]=[c_i−H_i,c_i+H_i].
For an old point s in its own window k, τ=−w_k(s)>0. For every other window,
1/w_i(s)=1/(l_i−s)−1/(r_i−s), with the signs interpreted on the corresponding side.
Sorting the finitely many windows on either side telescopes these reciprocal differences.
The sum is strictly less than 1/(s−l_k)+1/(r_k−s)=1/τ: an unbounded tail remains uncovered.
This strict loss may depend on the finite configuration; no uniform constant is claimed.

Suppose a defect vector z has (I−P)z=0 and z=Σ_i z_i is its new group decomposition.
Set y_i=(I−P)z_i. For each old spectral point s, Σ_i E_s y_i=0.
Weighted Cauchy–Schwarz and the strict reciprocal loss make
Σ_{i≠k} w_i(s)‖E_s y_i‖²−τ‖E_s y_k‖² nonnegative, and zero only if every component is zero.
The sum of the one-group kernel bounds makes the total at most zero. Therefore all y_i vanish.
For y_i=0, z_i lies in ran P, where (A−c_i) has norm bounded below by H_i; but
P(B−c_i)z_i=(A−c_i)z_i and the group support bounds ‖(B−c_i)z_i‖ by a_i‖z_i‖.
Since H_i>a_i, z_i=0. Thus z=0. This avoids the quantitative mass estimate and group norm minimizer.
Swap the old sets, identify the complementary new projections by localization, and use the
already-checked two-defect-space strict-gap lemma.

For Section 4 use real Gram matrices ⟨x_i,x_j⟩_ℝ on the underlying real Hilbert space of ℂ^n.
Their entries are real parts of the source's complex Gram entries. The norm bounds, signed
identity, real symmetric kernel pairing, and squared norm of a sum are unchanged. This avoids
an unnecessary real-to-complex positivity transport; no matrix estimate is assumed in the target.

Gate: the weakest target is the finite catalog form, not a uniform θ. The strongest risks are
constructing the groups/localization and deriving the actual Gram inequalities, not the scalar
cancellation implication. These remain obligations until their matrix constructions are checked.
The finite tail argument cannot prove the uniform theorem; Section 6 is still required for that.
