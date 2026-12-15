# Section 6 preimplementation plan

Completed in block 3: UniformMain connects this whole argument to the public uniform theorem.

Follow the paper's Fourier argument. Mathlib's transform uses exp(−2πitξ), so use flows at
2πt/l and absorb 2π in C₀. This is a normalization change, not an alternate proof route.

The checked separation theorem constructs a Schwartz kernel by inverse transform of a smooth bump,
expands the conjugation in two spectral bases, cancels separated Fourier modes, and bounds the
remaining integral by the first absolute moment times the Sylvester error.

For the singular vector, use a norm-attainer of PF. The normal equation for T=PF gives
F P z=q²z when Fz=z. Projection algebra and Pythagoras give the other two (sing) identities.
When ‖PF‖>0, contraction inequalities force a unit norm-attainer to lie in ran F.
The zero norm case already has the required directed angle bound.

For tails, apply separation first to old far sets and the localized new sigma projection.
For the group-family tail, split each z_i at the new far set T_(t/2). Orthogonality of the
new group bands bounds the first parts jointly; separation bounds the second parts jointly.
Take the triangle inequality in the finite Hilbert direct sum to obtain 6C₀/t.

Then integrate squared tails to obtain the three (moments) estimates, use Section 5's checked
nonzero/penalty estimates, and derive the explicit positive gamma in (absolute).
Normalize back to arbitrary d>0 with Rescale; exchange old sets and combine directed gaps.
