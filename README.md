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

**BeyondECDLP** resolves both questions with **182 zero-`sorry` Lean 4 theorems** (17 modules), **22 self-contained C# verification suites** (`Exp1`–`Exp22`, including `15/15` end-to-end live prime-curve key recoveries), and a modular pdfLaTeX manuscript (v1.2).

## What our results actually mean

- **Prime-curve $`c=2.000`$ persists, and Conservative / discrete `secp256k1` remains slower than Pollard $`\rho`$:** Even after squeezing the inner loop via Theorem D ($`2^s`$ Riemann XOR-convolution & zero-ambiguity gradient duplication) and cyclotomic $`\Phi_{210}`$ multiplicative-character annihilation (`8.75×`, while strictly rejecting non-improving $`Y^*`$ and post-HKZ steps in `Exp22`), nine formalized barriers keep $`c \ge 2.000`$ unbroken on prime-field genus-1 curves. Under zero-omission accounting (`outerC_exact = 0.2660`), Conservative `secp256k1` ($`S_{\mathrm{macro}} = 2g + 2d`$) remains slower than 6-fold GLV $`\rho`$ ($`2^{141.6}`$) at **$`2^{146.9}`$–$`2^{148.8}`$** (plus $`+13.54\text{b}`$ under discrete radix rounding), whereas Optimistic $`g=0`$ free-$`Y`$ `secp256k1` crosses below GLV $`\rho`$ on paper at **$`2^{136.5}`$–$`2^{137.2}`$** bit-ops (`137.3`–`138.0b` at $`C_{\mathrm{cons}} = 0.2907`$, `13.1 MB` sequential peak RAM)—a conditional theoretical threshold only, still physically unbreakable and contingent on Zhang's external $`L[1/2]`$ reduction.
- **Genus-2 and Genus-3 cyclotomic Jacobians crush Pollard $`\rho`$ and index calculus at 256–521 bits (conditional on the upstream $`L[1/2]`$ reduction):** Higher-rank $`\zeta_5`$ ($`g=2`$) and $`\zeta_7`$ ($`g=3`$) automorphisms shrink the asymptotic constant to **$`c = \sqrt{2} \approx 1.414`$** and **$`c = \sqrt{4/3} \approx 1.155`$**, reaching **$`2^{109.2}`$–$`2^{118.4}`$** (genus 2, $`\le 74.4\text{ MB}`$ `SeqPeak` RAM) and **$`2^{100.2}`$–$`2^{108.3}`$** (genus 3, $`\le 309.5\text{ MB}`$ `SeqPeak` RAM) at $`\lvert J \rvert = 2^{256}`$ (vs. GTD index calculus $`2^{129.6}`$ requiring $`\sim 16\text{ EB}`$ of RAM).
- **Exponential inner-loop collapses & honest Peak-$`B_{J^*}`$ RAM vs. $`O(s^2)`$ DFS:** XOR-convolution FWHT, half-translate $`\rho`$-collapse, Theorem C+ polarization, Theorem D $`2^s`$ Riemann convolution, cyclotomic $`\Phi_{210}`$ character annihilation, and $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ Siegel reduction collapse inner time from $`2^{6s+1} \to O(2^s)`$. Auditing peak top-of-ladder working precision $`B_{J^*} = b_{\mathrm{acc}} + 2^{J^*}\Delta_0`$ shows native 3-buffer sequential Theorem D stays $`859\text{ KB}`$–$`309.5\text{ MB}`$ across most `256`–`384`-bit schedules while climbing to `27.8 TB` `SeqPeak` (`37.1 TB` `SimPeak`) at `521 g=1 Cons`; under a strict **`512 MB` RAM cap**, the scheduler automatically falls back to `U5` Tree-First (`124.2`–`136.1 MB`) or Schur-Split `O(s^2)` DFS (`<= 1.0 MB`, e.g., `230.9b` for `521 g=1 Cons` vs. `275.1b` GLV $`\rho`$).

## Asymptotic Time & Space Complexity

| Regime / Curve Family | Asymptotic Time | Stage-2 Rank & Memory Regime | Concrete Peak Space Notes |
| :--- | :--- | :--- | :--- |
| Generic $`E/\mathbb{F}_q`$ (Zhang baseline) | $`L_q[1/2, \sqrt{12}]`$ | Dense $`O(4^s)`$ / $`2^{6s+1}`$ inner | Petabyte-scale tables at $`s \ge 24`$ |
| CM $`E/\mathbb{F}_p: y^2=x^3+7`$ (`ScheduleGLV`) | $`L_q[1/2, \sqrt{6}]`$ | 2-chain Eisenstein GLV, $`\delta=2`$ | Universal barrier blocks $`c < 2.000`$ on $`g=1`$ |
| Radial Padded-Plateau (`ScheduleTwo`) | $`L_q[1/2, 2.000]`$ | Closed-form Z-transform | $`O(1)`$ (`0 B` lookup, `24 B` Hensel Stage 1) |
| Cyclotomic Genus-2 $`y^2=x^5+a`$ ($`\zeta_5`$) | $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$ | Rank-4 4-chain, $`\delta=4`$ | $`859\text{ KB}\text{–}74.4\text{ MB}`$ `SeqPeak` at $`\lvert J \rvert=2^{256}`$ |
| Cyclotomic Genus-3 $`y^2=x^7+1`$ ($`\zeta_7`$) | $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$ | Rank-6 6-chain, $`\delta=6`$ | $`6.5\text{–}309.5\text{ MB}`$ `SeqPeak` at $`\lvert J \rvert=2^{256}`$ |
| Native Theorem D Simultaneous | — | $`O(g \cdot 2^s \cdot B_{J^*})`$ bits | `(2+2g)·2^s·2·(B_{J*}/8)` B (`17.5 MB` @ `256 g=1 Opt`, `37.1 TB` @ `521 g=1 Cons`) |
| Native Theorem D Sequential (3-buf) | — | $`O(2^s \cdot B_{J^*})`$ bits | `3·2^s·2·(B_{J*}/8)` B (`13.1 MB` @ `256 g=1 Opt`, `27.8 TB` @ `521 g=1 Cons`) |
| Theorem C+ Tree-First ($`U_5`$) | $`O((s+1)4^s \cdot b_{\mathrm{acc}})`$ inner | $`O(2^s \cdot b_{\mathrm{acc}})`$ bits | `4·2^s·2·(b_{acc}/8)` B (`136.1 MB` @ `256 g=1 Cons`, `124.2 MB` @ `521 g=3 Cons`) |
| Schur-Split DFS (`Exp15`) | $`+0.69\text{b}`$ vs. $`U_5`$ | $`O(s^2 \cdot b_{\mathrm{acc}})`$ registers | `(4s^2+12s)·(b_{acc}/8)` B (`<= 1.0 MB` across all `n<=521` configs) |

## Results

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.2)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF][pdf] · [Overview][preprint] · [TeX][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ (CM GLV) / $`L_q[1/2, 2]`$ universal barrier; Opt $`136.5\text{–}137.2\text{b}`$ ($`g=0`$, `13.1 MB` `SeqPeak`) vs.\ Cons $`146.9\text{–}148.8\text{b}`$ at $`n=256`$ (**GLV $`\rho`$: `141.6b`**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; $`109.2\text{–}118.4\text{b}`$ at $`n=256`$ in $`\le 74.4\text{ MB}`$ `SeqPeak` RAM<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; $`100.2\text{–}108.3\text{b}`$ at $`n=256`$ in $`\le 309.5\text{ MB}`$ `SeqPeak` RAM | [182 Lean 4 theorems (17 modules)](lean/beyond-ecdlp/)<br>[22 C# suites (`Exp1`–`Exp22`, `15/15` live keys solved)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp22` v1.2 Zero-Omission Model & Peak-$`B_{J^*}`$ RAM)

| Bits $`n`$ | Curve / Genus | Optimal $`d^*`$ | `Exp21` U0 Opt / Cons | Tier-A Cert (Opt / Cons) | Tier-B Meas/Hyb (Opt / Cons) | `SeqPeak@B_{J*}` (Opt / Cons) | `<= 512 MB` Cap Tier-B (Opt / Cons) | Competing Baseline |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `256` | `g=1` (`secp256k1`) | `10 / 8` | `145.7 / 162.8b` | `137.2 / 148.8b` | `136.5 / 146.9b` | `13.1 MB / 628.4 MB` | `136.5b(10) / 157.6b(8U5)` | GLV $`\rho`$ `141.6b` (Gen `142.6b`) |
| `256` | `g=2` ($`y^2=x^5+a`$) | `6 / 6` | `118.5 / 131.2b` | `111.3 / 118.4b` | `109.2 / 117.2b` | `859.0 KB / 74.4 MB` | `109.2b(6) / 117.2b(6)` | Pollard $`\rho`$ `142.6b` |
| `256` | `g=3` ($`y^2=x^7+1`$) | `6 / 6` | `109.7 / 119.7b` | `101.0 / 108.3b` | `100.2 / 107.3b` | `6.5 MB / 309.5 MB` | `100.2b(6) / 107.3b(6)` | GTD `129.6b` (`~16 EB`), $`\rho`$ `142.6b` |
| `384` | `g=1` prime curve | `12 / 12` | `176.8 / 197.6b` | `166.7 / 181.7b` | `164.5 / 178.5b` | `62.1 MB / 404.9 GB` | `164.5b(12) / 195.0b(10DFS)` | GLV $`\rho`$ `206.2b` (Gen `207.2b`) |
| `384` | `g=2` ($`y^2=x^5+a`$) | `8 / 8` | `141.3 / 156.8b` | `132.1 / 141.8b` | `131.5 / 140.1b` | `7.2 MB / 2.6 GB` | `131.5b(8) / 142.4b(6)` | Pollard $`\rho`$ `207.2b` |
| `384` | `g=3` ($`y^2=x^7+1`$) | `8(6) / 6` | `128.3 / 140.9b` | `119.6 / 126.7b` | `118.4 / 125.6b` | `17.4 MB / 595.1 MB` | `118.4b(8) / 132.3b(4)` | GTD `187.7b`, $`\rho`$ `207.2b` |
| `521` | `g=1` prime curve | `14 / 14` | `204.7 / 229.4b` | `194.8 / 212.9b` | `192.4 / 208.3b` | `576.1 MB / 27.8 TB` | `201.7b(14U5) / 230.9b(14DFS)` | GLV $`\rho`$ `275.1b` (Gen `276.1b`) |
| `521` | `g=2` ($`y^2=x^5+a`$) | `10 / 8` | `162.5 / 179.1b` | `152.0 / 162.7b` | `149.9 / 161.1b` | `33.8 MB / 5.0 GB` | `149.9b(10) / 174.5b(8DFS)` | Pollard $`\rho`$ `276.1b` |
| `521` | `g=3` ($`y^2=x^7+1`$) | `8 / 8` | `146.2 / 159.7b` | `135.7 / 145.3b` | `133.9 / 143.7b` | `32.1 MB / 11.3 GB` | `133.9b(8) / 155.2b(6U5)` | GTD `249.4b`, $`\rho`$ `276.1b` |

*Notes: Simultaneous Theorem D `SimPeak` equals `4/3 × SeqPeak` (`g=1`), `2 × SeqPeak` (`g=2`), and `8/3 × SeqPeak` (`g=3`), reaching `37.1 TB` (`37,997b` peak precision) at `521 g=1 Cons`. Under the `512 MB` cap, `DFS` uses `818.2 KB` (`384 g=1 Cons`), `1.0 MB` (`521 g=1 Cons`), and `144.3 KB` (`521 g=2 Cons`), while `U5` uses `136.1 MB` (`256 g=1 Cons`), `136.0 MB` (`521 g=1 Opt`), and `124.2 MB` (`521 g=3 Cons`). Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser to explore `n in [140, 2048]`, view the interactive scaling graph, toggle the `512 MB` RAM Cap, and compare `Exp22` vs. `Exp21`.*

### Live Key Recovery Examples (`Exp22` Part H & Higher-Genus Suites)

To verify there are no cancellation bugs or missing modular constraints end-to-end, [`Exp22` Part H](experiments/beyond-ecdlp/RESULTS.md) recovers **15/15 live keys** across three prime-order curves $`E/\mathbb{F}_p: y^2 = x^3 + 7`$ and passes **3/3 outside-ball negative controls** (`M0 mod p == 0`, `maxRoundErr = 5.62e-7`) using full `StangeNet3D` + nonzero $`p\cdot r(v)`$ noise + 4 cyclotomic CRT primes $`\{19, 31, 37, 61\}`$ + damped radial $`\rho^*`$ + Theorem D gradient duplication:

| Curve & Order | Parameters & Base Point | Tested Live Targets ($`Q = [k_{\mathrm{true}}]P`$, all $`[k_{\mathrm{rec}}]P == Q`$) | Negative Control & `CRT_M0` |
| :--- | :--- | :--- | :--- |
| $`E/\mathbb{F}_{43}: y^2=x^3+7`$ ($`N=31`$) | `M_rad=4, P_rad=18`, `P=(2,31)` | `k=19 -> Q=(37,36)`, `k=24 -> Q=(25,18)`, `k=29 -> Q=(7,7)`, `k=20 -> Q=(40,25)`, `k=4 -> Q=(21,25)` (**5/5**) | `1/1` outside-ball PASSED (`CRT_M0=2538`) |
| $`E/\mathbb{F}_{67}: y^2=x^3+7`$ ($`N=79`$) | `M_rad=13, P_rad=42`, `P=(2,22)` | `k=6 -> Q=(11,20)`, `k=29 -> Q=(63,12)`, `k=52 -> Q=(17,30)`, `k=63 -> Q=(26,37)`, `k=7 -> Q=(16,63)` (**5/5**) | `1/1` outside-ball PASSED (`CRT_M0=10721`) |
| $`E/\mathbb{F}_{79}: y^2=x^3+7`$ ($`N=67`$) | `M_rad=12, P_rad=40`, `P=(1,18)` | `k=5 -> Q=(42,54)`, `k=44 -> Q=(35,8)`, `k=6 -> Q=(59,12)`, `k=35 -> Q=(8,19)`, `k=64 -> Q=(15,71)` (**5/5**) | `1/1` outside-ball PASSED (`CRT_M0=10113`) |

Additional verified live-curve solvers: **25/25** 2D GLV+Stange keys ([`Exp19`](experiments/beyond-ecdlp/Exp19_FirstMomentMultiSIAndGenus23.cs)), **12/12** 4D genus-2 keys (`Exp19`), and **10/10** 6D genus-3 keys ([`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs)). Reproduce all `15/15` `Exp22` keys directly via:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 22
```

## Honest Scope & Verification Status

- **What Lean 4 proves:** All **182** declarations across **17** modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,294` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses (including Theorem D, peak-$`B_{J^*}`$ vs. sequential 3-buffer RAM bounds, and cyclotomic $`\Phi_R`$ annihilation), nine prime-curve $`c=2`$ barriers, streaming/DFS space bounds, Kummer/Coble gate counts, and unified finite-$`(n,d)`$ comparisons.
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
