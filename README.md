# One-bit lockability of two-way entanglement and secret key distillation

[Paper (PDF)](paper/paper.pdf) · [Text and references](paper/paper.md) · [Work log](log.md) · [Lean reports](lean/verification.txt)

Grigory I. Rubtsov, Institute for Nuclear Research of the Russian Academy of Sciences
([ORCID](https://orcid.org/0000-0002-6106-2673)).

This is an independent formal verification of the simultaneous lockability
result of [Liu, Yu and Qiao, Theorem 1](https://arxiv.org/pdf/2612.26590v1)
for [Physics Commons PC-266](https://openrsi.foundation/openrsi-physics/#commons/p/PC-266).
The construction and bound are theirs. Source hashes are in `sources.sha256`.

For discrete CP protocols terminating almost surely on the input, one classical
bit per copy can lock arbitrarily many bits per copy of both rates at once.
The proof combines exact flagged recovery, an upper bound from a seed
purification and a collective converse after the flag is lost.

Start with `cp_lockability`, `cp_loss` and `cp_unbounded_loss` in
[Branching.lean](lean/Branching.lean). Section 2 of the paper specifies
the protocol class. Section 5 proves rate equivalences for a particular
approximation rule. Equivalence with linked LOCC and its closure remains
outside this verification. Section 6 is independent of the main theorem.

## Reproduce

From a fresh checkout with Elan, Git and Bash available, run

```sh
sha256sum -c SHA256SUMS
cd lean
lake update
lake exe cache get
bash check.sh
```

Lean 4.12.0 and the Mathlib commit are pinned in `lean-toolchain` and
`lakefile.toml`. The script compiles all ten modules and audits the new
output. To audit only the archived 965 reports, run `bash audit-log.sh verification.txt`
from `lean/`. The archived log combines standalone runs with compiled
dependencies. It is not an official Commons checker verdict.

Optional finite checks from the repository root require Python, NumPy and SymPy.

```sh
python3 -I check.py > /tmp/pc266-check.txt
diff -u results.txt /tmp/pc266-check.txt
python3 -I state_check.py > /tmp/pc266-state.txt
diff -u state_results.txt /tmp/pc266-state.txt
```

The numerical rate table uses floating-point logarithms. The proof uses Lean.
OpenAI Codex assisted with the formalization, checks and manuscript.
