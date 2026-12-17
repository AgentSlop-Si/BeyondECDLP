<h1 align="center">BeyondECDLP</h1>

<p align="center">
  Eisenstein &amp; Cyclotomic Subexponential Discrete Logarithms: Machine-Verified Barriers on Prime Curves and Streaming Genus-2/3 Thresholds<br>
  <a href="CONTENTS.md">Papers</a> ·
  <a href="lean/">Lean 4</a> ·
  <a href="experiments/">Experiments</a> ·
  <a href="scripts/">Build guides</a> ·
  <a href="transcripts/">Transcripts</a>
</p>

## What problem does this project solve?

In late 2026, Zhang introduced a deterministic $`L_q[1/2, \sqrt{12}]`$ elliptic-curve discrete logarithm algorithm built on elliptic nets and Gaussian summation, alongside concurrent $`L_q[1/2, 2]`$ variants by Kiltz and Burkett. Asymptotic subexponential bounds carry large hidden exponents ($`2^{6s+1}`$), petabyte-scale tables ($`O(4^s)`$), and unquantified outer rounding penalties, leaving two urgent questions unanswered:

1. **Can algebraic acceleration break 256-bit prime curves such as Bitcoin's `secp256k1`**, once every exponential factor and outer constant is squeezed out?
2. **What happens on higher-genus hyperelliptic curves** equipped with higher-rank cyclotomic automorphisms (genus-2 $`y^2 = x^5 + a`$ and genus-3 $`y^2 = x^7 + a`$)?

**BeyondECDLP** resolves both questions with 171 zero-`sorry` Lean 4 theorems, 21 self-contained C# verification suites (`Exp1`–`Exp21`), and a modular pdfLaTeX manuscript.

## What our results actually mean

- **256-bit `secp256k1` remains out of reach of this framework:** Even after squeezing the inner loop from $`2^{6s+1} \to (s+1)4^s`$, eliminating doubling ladders (`J=0`) and binary search, and dropping working RAM to $`512\text{ KB}`$, nine formalized barriers prevent dropping below $`c = 2.000`$ on prime-field genus-1 curves, and full zero-omission accounting (`outerC_exact = 0.2660 > C_crit = 0.146`) leaves 256-bit `secp256k1` at **$`2^{145.7}`$–$`2^{146.5}`$** bit-ops (optimistic) or **$`2^{162.8}`$–$`2^{163.6}`$** (conservative) — still slower than generic Pollard $`\rho`$ ($`2^{142.6}`$) and 6-fold GLV $`\rho`$ ($`2^{141.6}`$).
- **Genus-2 and Genus-3 cyclotomic Jacobians cross below Pollard $`\rho`$ and index calculus at 256–521 bits (conditional on the upstream $`L[1/2]`$ reduction):** Higher-rank $`\zeta_5`$ ($`g=2`$) and $`\zeta_7`$ ($`g=3`$) automorphisms shrink the asymptotic constant to **$`c = \sqrt{2} \approx 1.414`$** and **$`c = \sqrt{4/3} \approx 1.155`$**, reaching **$`2^{118.5}`$–$`2^{132.0}`$** (genus 2) and **$`2^{109.7}`$–$`2^{120.6}`$** (genus 3) at $`\lvert J \rvert = 2^{256}`$ using **128 KB–8 MB of streaming RAM** (vs. GTD index calculus $`2^{129.6}`$ requiring $`\sim 16\text{ EB}`$ of RAM).
- **Exponential inner-loop and memory collapses:** XOR-convolution FWHT, half-translate $`\rho`$-collapse, Theorem C+ polarization, Tree-First $`O(2^s)`$ streaming / $`O(s^2)`$ DFS, and $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ Siegel reduction cut inner time from $`2^{6s+1} \to (s+1)4^s`$ and tables from petabytes to megabytes.

## Results

### Subexponential Discrete Logarithms (`beyond-ecdlp`)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF][pdf] · [Overview][preprint] · [TeX][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ (CM GLV) / $`L_q[1/2, 2]`$ universal barrier; $145.7$–$`163.6\text{b}`$ at $`n=256`$ (**slower than $`\rho`$**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; $118.5$–$`132.0\text{b}`$ at $`n=256`$ in $`\le 8\text{ MB}`$ RAM<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; $109.7$–$`120.6\text{b}`$ at $`n=256`$ in $`\le 2\text{ MB}`$ RAM | [171 Lean 4 theorems (16 modules)](lean/beyond-ecdlp/)<br>[21 C# verification suites (`Exp1`–`Exp21`)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp21` Zero-Omission Model)

| Bits $`n`$ | Curve / Genus | Optimal $`d^*`$ | Optimistic Cost (Stream RAM) | Conservative Cost (Stream RAM) | Competing Baseline | Practical Verdict |
| :---: | :--- | :---: | :---: | :---: | :--- | :--- |
| `256` | `g=1` (`secp256k1`) | `10 / 8` | `145.7 -> 146.5b` (`512 KB`) | `162.8 -> 163.6b` (`32 MB`) | Rho `142.6b` (GLV `141.6b`) | **Slower than $`\rho`$** |
| `256` | `g=2` ($`y^2=x^5+a`$) | `6 / 6` | `118.5 -> 119.4b` (`128 KB`) | `131.2 -> 132.0b` (`8 MB`) | Rho `142.6b` | **Beats $`\rho`$ by 10.6–23.2b** |
| `256` | `g=3` ($`y^2=x^7+1`$) | `6 / 4` | `109.7 -> 110.6b` (`512 KB`) | `119.7 -> 120.6b` (`2 MB`) | GTD `129.6b` (`~16 EB`), Rho `142.6b` | **Beats GTD & $`\rho`$** |
| `384` | `g=1` prime curve | `10 / 10` | `176.8 -> 177.8b` (`512 KB`) | `197.6 -> 198.6b` (`512 MB`) | Rho `207.2b` | Beats $`\rho`$ by 8.6–29.4b |
| `384` | `g=2` ($`y^2=x^5+a`$) | `8 / 6` | `141.3 -> 142.4b` (`512 KB`) | `156.8 -> 157.9b` (`8 MB`) | Rho `207.2b` | **Beats $`\rho`$ by 49.3–64.8b** |
| `384` | `g=3` ($`y^2=x^7+1`$) | `6 / 6` | `128.3 -> 129.4b` (`512 KB`) | `140.9 -> 141.9b` (`32 MB`) | GTD `187.7b`, Rho `207.2b` | **Beats GTD by 45.8–58.3b** |
| `521` | `g=1` prime curve | `12 / 10` | `204.7 -> 205.8b` (`2 MB`) | `229.4 -> 230.6b` (`512 MB`) | Rho `276.1b` | Beats $`\rho`$ by 45.5–70.3b |
| `521` | `g=2` ($`y^2=x^5+a`$) | `8 / 8` | `162.5 -> 163.7b` (`512 KB`) | `179.1 -> 180.4b` (`128 MB`) | Rho `276.1b` | **Beats $`\rho`$ by 95.7–112.4b** |
| `521` | `g=3` ($`y^2=x^7+1`$) | `8 / 6` | `146.2 -> 147.4b` (`2 MB`) | `159.7 -> 160.9b` (`32 MB`) | GTD `249.4b`, Rho `276.1b` | **Beats GTD by 88.5–102.0b** |

*On 521-bit genus-3 curves, tuning digit blocks $`d=4 \to 6`$ trims `-19.92b` off the outer schedule (`104.88 -> 84.96b`), yielding `-15.29b` Optimistic (`-16.22b` at $`d=8`$) and `-11.19b` Conservative net total cost. Download and open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally to explore the formulas interactively.*

## Honest Scope & Verification Status

- **What Lean 4 proves:** All 171 declarations across 16 modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses, nine prime-curve $`c=2`$ barriers, streaming/DFS space bounds, Kummer/Coble gate counts, and unified finite-$`(n,d)`$ comparisons.
- **What remains external:** The upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett remain external hypotheses outside the formalized Lean kernel. All subexponential comparisons on genus-2 and genus-3 curves are conditional on those upstream reductions holding for the cleared-denominator indicators.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp21 (unified Kummer/Coble & finite-(n,d) budget audit)
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 21
```

To check the Lean 4 proofs (`leanprover/lean4:v4.34.1`):

```bash
cd lean/beyond-ecdlp
lake build GlvNetFwht
lake env lean audit_glvnet_axioms.lean
```

---

[Contents](CONTENTS.md) · [Version history](history.md) · [Transcripts](transcripts/) · [Licenses](LICENSE)

[pdf]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/paper.pdf
[preprint]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md
[tex]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/build/main.tex
[zip]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/hexagon-source.zip
[guide]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/proof-guide.md
[cost]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html
