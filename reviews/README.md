# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-ai-<kind>[-<n>].md` after what was checked, not the tool that
ran it (`2026-12-13-ai-reader-test-1.md`). The kinds: `referee` (the written proof, line by line),
`mathematics-check` (every derivation of the paper), `reader-test` (a fresh reader of the paper),
`statement-review` (the Lean statement against the problem), `lean-review` (the Lean proof's structure)
and `records-audit` (the public records). A human audit uses `human` in place of `ai`. Anything else an
audit produced or read, such as parts, input lists or scripts, goes in a folder of the same name beside
it, `2026-12-13-ai-reader-test-1/`. Each audit says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256. If that revision is not a commit of
   this repository, keep a byte-for-byte copy in `revisions/`, so anyone can check the hash. A cited
   file that is someone else's is linked at a fixed commit instead; one that is lost, or must not be
   published, says so with its reason. Both go in a `| SHA-256 | File | Where |` table under
   `## Cited files kept elsewhere`, after this folder's other sections.
3. **Who**: the reviewer as the subject, by model or name ("GPT 6.1 Sol read…"), and whether they
   took any part in writing the text they checked.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

After the audits, list what changed in the paper since the last one, so that no audit is credited
with text it never read. A record kept in `revisions/` beside the copies, such as the author's notes on
what changed between readings or the list of files a reader was given, is listed under
`## Records kept with the revisions`, one line each: `` - `revisions/<file>`: what it is ``.

An example verdict line:

> Correct. Read `paper/preprint.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Reader test 1](2026-12-15-ai-reader-test-1.md), 12-14 | matrix paper (`acb51080…`) | no obstruction; one support-set wording error |
| [Reader test 2](2026-12-15-ai-reader-test-2.md), 12-14 | matrix paper (`622ca62a…`) | no theorem-level gap; one wording error with an immediate repair |
| [Reader test 3](2026-12-15-ai-reader-test-3.md), 12-14 | matrix paper (`9ab853cf…`) | no mathematical error; the provenance of one inserted passage unclear |
| [Reader test 4](2026-12-15-ai-reader-test-4.md), 12-14 | matrix paper (`21e95eb1…`) | correct; all eight insertions correct |
| [Reader test 5](2026-12-15-ai-reader-test-5.md), 12-14 | matrix paper (`f5e88367…`) | no error in the changed passages; two exposition marks |
| [Statement review](2026-12-15-ai-statement-review.md), 12-15 | `lean/Challenge.lean` (`afb5b6c0…`) | correct: the operator statements faithfully extend the catalog |
| [Lean review](2026-12-15-ai-lean-review.md), 12-15 | 14 Lean files (`7f1c7590…`) | correct: no gap, circular premise or unused bridge |
| [Reader test 6](2026-12-15-ai-reader-test-6.md), 12-15 | final 23-page paper (`c87c03ee…`) | correct: no gap in the paper or any changed passage |
| [Records audit](2026-12-15-ai-records-audit.md), 12-15 | the factual records ([inputs](2026-12-15-ai-records-audit/records-audit-inputs.json)) | correct after repairs |

Each audit was a fresh GPT 6.1 Sol agent with no part in writing what it checked. The statement review and the Lean review read Lean
source; the kernel checks are in the README's Verification section. The runtime told the agents only that they were
based on GPT-6, so the frozen copies and JSON input records name them "GPT-6" or "Codex"; Codex's session logs record
GPT 6.1 Sol for all nine. No human has reviewed any revision.

The original report that each of reader tests 1 to 5 summarizes, the file its record cites by SHA-256, is kept
byte for byte as `report.md` in that test's folder (added 19 December 2026).

## What changed since the last audit

The paper is the revision reader test 6 read (`c87c03ee…`), with the one line below added. After the records
audit, the final-check receipts were added; then the README, formalization.yaml, this index and the reader lines of
the audit records were rewritten to name the model. On 2026-12-16 the records were rewritten to the template's
standard, with a new verification run. No audit has read those edits.

On 20 December 2026 the files `paper/paper.tex` and `paper/paper.pdf` became `paper/preprint.tex` and
`paper/preprint.pdf`, and page one's foot gained one line: "Preprint, 15 December 2026. Not peer reviewed." Audits
name the paper by its old file name.

## Supporting files

The audited revisions are kept byte for byte in [revisions/](revisions/), named by SHA-256, with
[a manifest](revisions/manifest.json); revisions/ also keeps the input manifests and the recorded facts of reader tests
1–5. Each audit's exact inputs, reconstructions and checks are in the folder of the same name beside it.

File names follow the template's standard since 2026-12-16 (reader tests 1–5 were `historical-reader-test-<n>`, reader
test 6 `operator-paper-reader-test`, and the statement, Lean and records reviews `operator-statement-review`,
`operator-assembly-review` and `public-records-audit`). Their contents are unchanged except relative links; the JSON
input records and the frozen copies keep the paths as they were when each audit ran.

## Records kept with the revisions

- `revisions/historical-input-manifest.json`: the list of every input reader tests 1–5 were given, with its SHA-256
- `revisions/matrix-source-inputs-manifest.json`: the list of the Lean sources the fifth reader read, with their SHA-256
- `revisions/historical-reader-facts.json`: each of reader tests 1–5 in brief: model, verdict and the files it read
