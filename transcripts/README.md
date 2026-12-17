# Research Transcript

This directory preserves a redacted record of the primary research dialogue behind the BeyondECDLP project, from initial analysis of subexponential Gaussian-sum ECDLP bounds through the Lean 4 formalizations (`GlvNetFwht`) and computational suites (`Exp1`–`Exp21`).

| Record | Question & Scope | Key Sections |
| :--- | :--- | :--- |
| [`01-beyond-ecdlp.md`](01-beyond-ecdlp.md) | Can Eisenstein/cyclotomic homogeneity, FWHT/NTT transforms, Siegel reduction, and streaming RAM break $`L_q[1/2, \sqrt{12}]`$ on prime curves and higher-genus Jacobians? | [Initial fusion](01-beyond-ecdlp.md#1-initial-evaluation-and-glv--fwht--rns-fusion) · [Universal $`c=2`$ barriers](01-beyond-ecdlp.md#3-pushing-to-c--2000-theorem-c-siegel-reduction-and-universal-barriers) · [Genus-2/3 breakthroughs](01-beyond-ecdlp.md#5-first-moment-extraction-external-audits-and-genus-23-breakthroughs) |

## How to read

- Speakers are labeled **User** and **Assistant**. Timestamps (`+HH:MM:SS`) measure elapsed wall time since the investigation goal was first set and include pauses between sessions.
- Click the `<details>` blocks (`Show N intermediate progress updates`) to inspect interim progress updates emitted while running Lean proofs or C# benchmarks.
- Messages are preserved in chronological order, including tentative hypotheses and false starts that were later refined or falsified. For final, machine-verified statements and exact benchmarks, consult the [preprint](../preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md), [`lean/beyond-ecdlp/`](../lean/beyond-ecdlp/), and [`experiments/beyond-ecdlp/RESULTS.md`](../experiments/beyond-ecdlp/RESULTS.md).

## Redaction note

This public edition removes local machine paths, hostnames, private unrelated workspace references, internal filesystem URIs, raw subagent/tool call payloads, bulky attached external logs, and administrative session turns outside the mathematical investigation.
