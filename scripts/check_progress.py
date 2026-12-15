#!/usr/bin/env python3
"""Offline source inventory; kernel type equality is checked by Comparator."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("boundary", ROOT / "scripts/check_boundary.py")
boundary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boundary)
paths = sorted(p for p in (ROOT / "lean").rglob("*.lean") if p.name != ".env")
clean = {p: boundary.strip_comments(p.read_text()) for p in paths}
counts = {
    "Challenge": len(re.findall(r"\bsorry\b", clean[ROOT / "lean/Challenge.lean"])),
    "Solution": len(re.findall(r"\bsorry\b", clean[ROOT / "lean/Solution.lean"])),
    "Proof": sum(len(re.findall(r"\bsorry\b", s)) for p, s in clean.items()
                 if p.parent.name == "Proof"),
    "Spectral": sum(len(re.findall(r"\bsorry\b", s)) for p, s in clean.items()
                    if "Spectral" in p.relative_to(ROOT / "lean").parts),
}
assert counts == {"Challenge": 6, "Solution": 0, "Proof": 0, "Spectral": 0}, counts
assert all(p.read_text().splitlines()[0] == "module" for p in paths)
for p, s in clean.items():
    assert not re.search(r"\b(?:admit|native_decide|axiom)\b", s), str(p)
all_config = json.loads((ROOT / "comparator.json").read_text())
proved_config = json.loads((ROOT / "comparator-proved.json").read_text())
implemented = ["NLA.SP02." + name for name in re.findall(
    r"^theorem ((?:operator_)?off_diagonal_threshold(?:_sharp|_uniform)?)\b",
    clean[ROOT / "lean/Solution.lean"], re.MULTILINE)]
assert set(implemented) == set(proved_config["theorem_names"])
assert set(implemented) <= set(all_config["theorem_names"])
hashes = {name: hashlib.sha256((ROOT / "paper" / name).read_bytes()).hexdigest()
          for name in ("paper.tex", "paper.pdf")}
change = json.loads((ROOT / "scripts/negative-control.json").read_text())
assert (ROOT / "lean/Challenge.lean").read_text().count(change["before"]) == 1
sha = hashlib.sha256()
for p in paths:
    sha.update(str(p.relative_to(ROOT)).encode() + b"\0" + p.read_bytes() + b"\0")
print(json.dumps({
    "sorry_counts": counts,
    "lean_lines": sum(len(p.read_text().splitlines()) for p in paths),
    "lean_source_sha256": sha.hexdigest(), "paper_sha256": hashes,
    "module_first": True, "implemented_targets": implemented,
    "open_targets": sorted(set(all_config["theorem_names"]) - set(implemented)),
    "boundary_type_equality": "Requires Comparator; not certified by this static inventory."
}, indent=2))
