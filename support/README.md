# Support

What the result needs beyond the paper, the Lean and the run records: certificate data and its checker, the
provenance of a vendored library, records of earlier checks. Each file is named here with what it is. A file that
must differ from the template is listed under "Differences from the template", with the reason.

- `spectral-port-hashes.json`: for each of the 28 files of `lean/Spectral`, its SHA-256 in the source and here.
  The library comes from `savarin/lean-spectral-theory` (d19e279, Apache-2.0) through
  `savarin/NLA-SP-01-subspace-rotation-threshold` (a793523); the only change is `module` moved to the first line.
- `operator-foundation-sources.json`: the same record for the five generic operator files reused from SP-01
  (a793523), such as `lean/Proof/OperatorDefs.lean`.

Records written before 2026-12-19 name these two files under `verification/`, and copies in `reviews/revisions/`
name them under `notes/`.

## Differences from the template

- `lean/Spectral`: the spectral and Stone library for unbounded self-adjoint operators, built as its own Lake
  library. It is SP-01's library with `module` moved to the first line; `spectral-port-hashes.json` records each
  file's hash in SP-01 (a793523) and here.
