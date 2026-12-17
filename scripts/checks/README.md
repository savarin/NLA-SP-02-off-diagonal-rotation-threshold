# Further checks

Scripts beyond the four in the README: controls that must reject a changed statement or altered data,
and numerical checks of a claim (a constant, a sign, an example), which are evidence, never proof. Each
script says in its docstring what it tests, prints what it checked, and exits with a nonzero status if a
check fails. The paper cites a numerical check only as evidence, by its path. Give every file here, and
every extra file in `scripts/` (such as a build helper CI needs), one line below: its name and what it
does.

- `generate_axiom_audit.py` writes `AxiomAudit.lean`, one `#print axioms` line for each of the named Proof theorems
  and the six targets; `lake env lean scripts/checks/AxiomAudit.lean` then prints their axioms, which must be only
  `propext`, `Classical.choice` and `Quot.sound`.
- `AxiomAudit.lean`, the generated audit file.
