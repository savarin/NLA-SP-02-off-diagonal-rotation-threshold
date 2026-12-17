#!/usr/bin/env python3
"""Write scripts/checks/AxiomAudit.lean: `#print axioms` for every named Proof theorem and the six targets.

Run after `lake build`:   uv run scripts/checks/generate_axiom_audit.py && lake env lean scripts/checks/AxiomAudit.lean
Every line it prints must list only propext, Classical.choice and Quot.sound.
"""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2]
names = []
for path in sorted((root / "lean/Proof").glob("*.lean")):
    blocks = []
    for line in path.read_text().splitlines():
        match = re.match(r"^(namespace|section)\s+(\S+)", line)
        if match:
            blocks.append(match.groups())
        elif re.match(r"^end(?:\s|$)", line):
            if blocks:
                blocks.pop()
        match = re.match(r"^(?:protected\s+)?(?:theorem|lemma)\s+([^\s({:]+)", line)
        if match:
            prefix = ".".join(name for kind, name in blocks if kind == "namespace")
            names.append(prefix + "." + match.group(1))
assert len(names) == len(set(names))
text = "module\n\npublic import Solution\n\nset_option linter.style.header false\n\n"
text += "/-! Axiom audit of every exported Proof theorem and completed public target. -/\n\n"
text += "".join(f"#print axioms {name}\n" for name in names)
targets = re.findall(r"^theorem ((?:operator_)?off_diagonal_threshold(?:_sharp|_uniform)?)\b",
                     (root / "lean/Solution.lean").read_text(), re.MULTILINE)
text += "".join(f"#print axioms NLA.SP02.{name}\n" for name in targets)
(root / "scripts/checks/AxiomAudit.lean").write_text(text)
print(f"Generated {len(names)} Proof theorem checks and {len(targets)} completed public targets.")
