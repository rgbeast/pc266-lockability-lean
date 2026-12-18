# PC-266 work log

Selected milestones in UTC, reconstructed from development records.
This is a summary of work with OpenAI Codex. The raw session is private.

## 17 December 2026

* Checked the v1 source and PDF of arXiv:2612.26590. Tested the local
  identities and state normalization in Python. The finite examples could
  not establish the asymptotic bound.
* 18:25–18:56. Formalized the signed expansion, interpolation, truncation
  and collective test. Treated the singular Gram case separately. Fixed a
  binder conflict and increased the instance search size for nested types.
* 19:00–22:02. Developed finite instrument, parallel decoder, Eve security,
  initial capacity and stopping proofs. A marginal key test alone did not
  check secrecy against Eve. Added the quantum block test.
* From 22:02. Studied public transcript simulation. A public copy of a key
  bit gives a counterexample to reconstruction after grouping.
* By 23:56. Checked conditional results on prefixes, branch overlap and
  variable metrics. The nine-module log reached 896 dependency reports.

## 18 December 2026

* Extended the stopping argument to discrete CP instruments with private
  Kraus indices. Checked the same protocol class before and after discard.
* 01:25–01:45. Added an explicit unbounded-loss corollary and four CP
  rate and capacity equivalences. Restarted interrupted compilation and
  stopped duplicate jobs. Ran `lean -j1 -o Closure.olean Closure.lean`
  with output in a build directory, then `lean -j1 Branching.lean` using
  compiled imports. The 64 earlier Branching reports matched. Five new
  reports use only propext, Classical.choice and Quot.sound.
* 01:45–01:58. Audited 965 reports with `bash audit-log.sh verification.txt`.
  Revised the paper to distinguish formal implications and open comparisons.
* 02:02–02:03. Rechecked the public bundle with `python3 -I check.py`,
  `python3 -I state_check.py` and the log audit. Both outputs matched the
  archived files. All 16 small codes normalized and Eq. (12) passed on
  256 register blocks. These are auxiliary tests for an expert-reviewed problem.
