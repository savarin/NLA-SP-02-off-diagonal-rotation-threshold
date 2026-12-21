# Paper

*A uniform angle bound at the off-diagonal perturbation threshold*

A preprint dated 15 December 2026, not peer reviewed: [preprint.pdf](preprint.pdf), 23 pages.
[BLUEPRINT.md](../BLUEPRINT.md) maps each step to its Lean file.

## Highlights

- **The question and answer.** Seelmann conjectured that bounded self-adjoint perturbations of norm below (√3/2)d,
  off-diagonal for a split of the spectrum into two closed parts at distance d, never turn a spectral subspace by
  a right angle; the catalog lists it as SP-02. The paper proves it, also for unbounded operators, and the
  threshold is sharp (Section 1).
- **The angle.** Positive kernels control the vectors of each perturbed spectral group, and a bound on cancellation
  between groups, adapting SP-01's interval argument, gives one bound ‖P − Q‖ ≤ θ < 1 on the distance between the
  old and new spectral projections across the whole open range (Sections 1 and 3–6).
- **Left open.** Section 9 asks for the smallest θ, in particular whether 1/2 works. At ‖V‖ = (√3/2)d the
  projection for the prescribed spectral window can fail; Section 8 proves the bound for a limiting projection Q*
  instead, on paper only (Section 1).

## Contents

- **1** The question and the answer
- **2** Locating the new eigenvalues
- **3** Positive kernels for one group
- **4** The old spectral distribution of one new group
- **5** How much can different groups cancel?
- **6** A uniform bound for matrices
- **7** Arbitrary self-adjoint operators
- **8** The limiting projection at equality
- **9** Questions left by the bound
- AI disclosure

## Files

| File | What it is |
|---|---|
| [preprint.pdf](preprint.pdf) | the paper, 23 pages |
| [preprint.tex](preprint.tex) | its source, SHA-256 `6a96dd52…` |
| [refs.bib](refs.bib) | the references |
| [style.sty](style.sty) | the style shared by papers made from the template |
| [figures/number-line.tex](figures/number-line.tex) | a figure's source |

Build the PDF here with `latexmk -pdf preprint.tex`.

## Checks

Who checked this paper, what each audit read, and what changed since: [reviews/](../reviews/README.md).
