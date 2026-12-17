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

**BeyondECDLP** resolves both questions with 181 zero-`sorry` Lean 4 theorems (17 modules), 22 self-contained C# verification suites (`Exp1`–`Exp22`), and a modular pdfLaTeX manuscript (v1.2).

## What our results actually mean

- **Prime-curve $`c=2.000`$ persists, and Conservative / discrete `secp256k1` remains slower than Pollard $`\rho`$:** Even after squeezing the inner loop via Theorem D ($`2^s`$ Riemann XOR-convolution & zero-ambiguity gradient duplication) and cyclotomic $`\Phi_{210}`$ multiplicative-character annihilation (`8.75×`, while strictly rejecting non-improving $`Y^*`$ and post-HKZ steps in `Exp22`), nine formalized barriers keep $`c \ge 2.000`$ unbroken on prime-field genus-1 curves. Under zero-omission accounting (`outerC_exact = 0.2660`), Conservative `secp256k1` ($`S_{\mathrm{macro}} = 2g + 2d`$) remains slower than 6-fold GLV $`\rho`$ ($`2^{141.6}`$) at **$`2^{146.9}`$–$`2^{148.8}`$** (plus $`+13.54\text{b}`$ under discrete radix rounding), whereas Optimistic $`g=0`$ free-$`Y`$ `secp256k1` crosses below GLV $`\rho`$ on paper at **$`2^{136.5}`$–$`2^{137.2}`$** bit-ops (`137.3`–`138.0b` at $`C_{\mathrm{cons}} = 0.2907`$)—a conditional theoretical threshold only, still physically unbreakable and contingent on Zhang's external $`L[1/2]`$ reduction.
- **Genus-2 and Genus-3 cyclotomic Jacobians crush Pollard $`\rho`$ and index calculus at 256–521 bits (conditional on the upstream $`L[1/2]`$ reduction):** Higher-rank $`\zeta_5`$ ($`g=2`$) and $`\zeta_7`$ ($`g=3`$) automorphisms shrink the asymptotic constant to **$`c = \sqrt{2} \approx 1.414`$** and **$`c = \sqrt{4/3} \approx 1.155`$**, reaching **$`2^{109.2}`$–$`2^{118.4}`$** (genus 2, $`\le 30.4\text{ MB}`$) and **$`2^{100.2}`$–$`2^{108.3}`$** (genus 3, $`\le 123.7\text{ MB}`$) at $`\lvert J \rvert = 2^{256}`$ (vs. GTD index calculus $`2^{129.6}`$ requiring $`\sim 16\text{ EB}`$ of RAM).
- **Exponential inner-loop and memory collapses:** XOR-convolution FWHT, half-translate $`\rho`$-collapse, Theorem C+ polarization, Tree-First $`O(2^s)`$ streaming ($`\le 512\text{ MB}`$ even at $`n=521`$ Cons) / $`O(s^2)`$ DFS, Theorem D $`2^s`$ Riemann convolution, cyclotomic $`\Phi_{210}`$ character annihilation, and $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ Siegel reduction cut inner time from $`2^{6s+1} \to O(2^s)`$ and petabyte tables to kilobytes/megabytes.

## Results

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.2)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF][pdf] · [Overview][preprint] · [TeX][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ (CM GLV) / $`L_q[1/2, 2]`$ universal barrier; Opt $`136.5\text{–}137.2\text{b}`$ ($`g=0`$) vs.\ Cons $`146.9\text{–}148.8\text{b}`$ at $`n=256`$ (**GLV $`\rho`$: `141.6b`**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; $`109.2\text{–}118.4\text{b}`$ at $`n=256`$ in $`\le 30.4\text{ MB}`$ RAM<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; $`100.2\text{–}108.3\text{b}`$ at $`n=256`$ in $`\le 123.7\text{ MB}`$ RAM | [181 Lean 4 theorems (17 modules)](lean/beyond-ecdlp/)<br>[22 C# verification suites (`Exp1`–`Exp22`)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp22` v1.2 Zero-Omission Model)

| Bits $`n`$ | Curve / Genus | Optimal $`d^*`$ | `Exp21` U0 Opt / Cons | Tier-A Cert (Opt / Cons) | Tier-B Meas/Hyb (Opt / Cons) | ThmD RAM (Opt / Cons) | Competing Baseline |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `256` | `g=1` (`secp256k1`) | `10 / 8` | `145.7 / 162.8b` | `137.2 / 148.8b` | `136.5 / 146.9b` | `2.1 MB / 136.1 MB` | GLV $`\rho`$ `141.6b` (Gen `142.6b`) |
| `256` | `g=2` ($`y^2=x^5+a`$) | `6 / 6` | `118.5 / 131.2b` | `111.3 / 118.4b` | `109.2 / 117.2b` | `485.9 KB / 30.4 MB` | Pollard $`\rho`$ `142.6b` |
| `256` | `g=3` ($`y^2=x^7+1`$) | `6 / 6` | `109.7 / 119.7b` | `101.0 / 108.3b` | `100.2 / 107.3b` | `1.9 MB / 123.7 MB` | GTD `129.6b` (`~16 EB`), $`\rho`$ `142.6b` |
| `384` | `g=1` prime curve | `12 / 12` | `176.8 / 197.6b` | `166.7 / 181.7b` | `164.5 / 178.5b` | `12.4 MB / 49.8 GB` | GLV $`\rho`$ `206.2b` (Gen `207.2b`) |
| `384` | `g=2` ($`y^2=x^5+a`$) | `8 / 8` | `141.3 / 156.8b` | `132.1 / 141.8b` | `131.5 / 140.1b` | `2.8 MB / 711.3 MB` | Pollard $`\rho`$ `207.2b` |
| `384` | `g=3` ($`y^2=x^7+1`$) | `6(8) / 6` | `128.3 / 140.9b` | `119.6 / 126.7b` | `118.4 / 125.6b` | `11.3 MB / 183.5 MB` | GTD `187.7b`, $`\rho`$ `207.2b` |
| `521` | `g=1` prime curve | `14 / 14` | `204.7 / 229.4b` | `194.8 / 212.9b` | `192.4 / 208.3b` | `136.0 MB / 2.1 TB` | GLV $`\rho`$ `275.1b` (Gen `276.1b`) |
| `521` | `g=2` ($`y^2=x^5+a`$) | `10 / 8` | `162.5 / 179.1b` | `152.0 / 162.7b` | `149.9 / 161.1b` | `14.9 MB / 963.8 MB` | Pollard $`\rho`$ `276.1b` |
| `521` | `g=3` ($`y^2=x^7+1`$) | `8 / 8` | `146.2 / 159.7b` | `135.7 / 145.3b` | `133.9 / 143.7b` | `15.3 MB / 3.8 GB` | GTD `249.4b`, $`\rho`$ `276.1b` |

*At $`n=521`$ Cons ($`2.1\text{ TB}`$ native $`2^s`$ Theorem D RAM), Theorem C+ Tree-First ($`U_5`$) keeps working memory at $`\le 512\text{ MB}`$. Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser to compare `Exp22` Tier-A/B against `Exp21` interactively.*

## Honest Scope & Verification Status

- **What Lean 4 proves:** All 181 declarations across 17 modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,294` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses (including Theorem D and cyclotomic $`\Phi_R`$ annihilation), nine prime-curve $`c=2`$ barriers, streaming/DFS space bounds, Kummer/Coble gate counts, and unified finite-$`(n,d)`$ comparisons.
- **What remains external:** The upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett—as well as deterministic zero-crossing certification for Tier-B hybrid homotopy at $`s \ge 16`$—remain external or empirically audited hypotheses outside the formalized Lean kernel. All subexponential comparisons on genus-1/2/3 curves are conditional on those upstream reductions holding for the cleared-denominator indicators.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp22 (gated v1.2 Theorem D + Cyclotomic R=210 ablation & Master Table)
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 22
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
