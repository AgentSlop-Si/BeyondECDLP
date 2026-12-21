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

**BeyondECDLP** resolves both questions with **194 zero-`sorry` Lean 4 theorems** (18 modules), **23 self-contained C# verification suites** (`Exp1`–`Exp23`, including **`45/45` end-to-end live prime-curve key recoveries** and `5/5` negative controls across `Exp22`–`Exp23`), and a modular pdfLaTeX manuscript (`v1.3` local source release; `paper.pdf` builds automatically in CI upon push).

## What our results actually mean

- **Empirical vs. Analytic Boundary:**
  - **Measured Micro-Benchmarks:** Exact `320`-bit $`LDL^{\mathsf T}`$ Multi-$`S_I`$ Siegel Gram–Schmidt profiles measured through $`s=22`$ (`GS12..22`), **`45/45` live key recoveries** across $`E/\mathbb{F}_{43..3001}`$, Gaudry $`\mathbb{P}^3`$ / Coble $`\mathbb{P}^7`$ gate counts, Kiltz Lemma A.1 modular-form $`\mathbb{Q}`$-ranks (`6..45`), and Stange EDS $`\Theta(m^2)`$ heights (`204.5b` at $`m=14`$).
  - **Analytic Finite-$`(n, d)`$ Tables:** Projections for $`n = 140..2048`$ combine measured inner/outer parameters under explicit Stage-1 assumptions and retire all opaque v1.2 `2*outerC*sqrt(n)` multipliers in favor of itemized Stirling, RNS, NTT-pad, and lift-tree prefactors.
- **Prime-curve $`c=2.000`$ persists, and Reviewer Stress-Test `secp256k1` stays slower than GLV $`\rho`$:** Combining `Exp22`'s Theorem D & $`\Phi_{210}`$ with v1.3 inner/outer upgrades ($`U_{7a/7b}`$ one-shot $`\mathrm{Sp}_{2s}(\mathbb{Z})`$, `[a;b]` quad-deriv, $`4`$-fold quadrant folding `289 -> 81`, `k=0` cut, `TopRec`, ellipsoid $`2/(s+2)`$ adaptive precision, Karatsuba; $`U_8`$ mod-$`p`$-safe Packed-Moment; $`U_9`$ Mixed-Radix `+13.56b -> +0.59b`), 15 formalized barriers (including Kiltz Lemma A.1 $`\Theta(B^2)`$ rank, Case-2 rationality failure, Diophantine $`\ge 0.9922`$, Witt $`E^2`$ $`6144^s`$ obstruction, Puzzle #140 `82.1b` Kangaroo floor, and EDS $`\Theta(m^2)`$ height) hold $`c \ge 2.000`$ unbroken. Under **Reviewer Stress-Test P2** (exact $`2gd`$-dim hexagonal $`A_2^{gd}`$ Chernoff + $`0.50n`$ tail + 1-sided Kiltz + real `GS12..22`), 256-bit `secp256k1` sits at **$`145.1\text{–}145.8\mathrm{b}`$ Opt** / **$`156.3\text{–}156.5\mathrm{b}`$ Cons** (Strict Upstream P3: `211.0–219.6b`), vs. **6-fold GLV $`\rho`$ (`141.6b`)**; only Paper Optimistic P1 reaches `139.0/139.7b` (physically unbreakable & conditional). On Puzzle #140, all tiers (`>= 94.5b`) exceed Kangaroo (`82.1b`). *Fenced Caveat:* Unbuilt blind Stage-1 $`E^2`$ linear-in-$`z_j`$ Kummer speculations are excluded from all v1.3 cost tables.
- **Genus-2 and Genus-3 Stress-Test wins ($`256\text{–}2048`$ bits):** Higher-rank $`\zeta_5`$ ($`g=2, c=\sqrt{2}`$) and $`\zeta_7`$ ($`g=3, c=\sqrt{4/3}`$) Jacobians retain decisive margins even under Reviewer Stress-Test P2—reaching **`118.3b` Opt / `125.8b` Cons** (`-16.8b` vs. Pollard $`\rho`$`142.6b`) in genus 2 and **`111.1b` Opt / `116.5b` Cons** (`-13.1b` vs. GTD `129.6b`, $`\sim 16\text{ EB}`$ RAM) in genus 3 at $`\lvert J \rvert = 2^{256}`$, subject to Zhang's upstream Stage-1 hypothesis. Under a strict **`512 MB` RAM cap**, execution falls back cleanly to `U5` Tree-First or $`O(s^2)`$ Schur-Split DFS (`237.3b` at `521 g=1 Cons`, `335.1b` at `2048 g=2 Cons`).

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

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.3)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF (v1.2 CI)][pdf] · [Overview][preprint] · [TeX (v1.3)][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ / $`L_q[1/2, 2]`$; P1 Opt `139.0/139.7b`, **P2 Stress-Test** `145.1/145.8b` Opt / `156.3/156.5b` Cons, P3 Strict `211.0/219.6b` (**GLV $`\rho`$: `141.6b`**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; P2 Stress `118.3–125.9b` at $`n=256`$ (`-16.8b` vs. $`\rho`$)<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; P2 Stress `111.1–116.5b` at $`n=256`$ (`-13.1b` vs. GTD `129.6b`) | [194 Lean 4 theorems (18 modules)](lean/beyond-ecdlp/)<br>[23 C# suites (`Exp1`–`Exp23`, `45/45` live keys solved)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp23` v1.3 Itemized 3-Tier Sensitivity & `n = 140..2048`)

| Bits $`n`$ | Genus $`g`$ | P1 Opt (B/A, $`d^*`$) | P1 Cons (B/A, $`d^*`$) | P2 Stress Opt (B/A, GS) | P2 Stress Cons (B/A) | P2 `<= 512 MB` (Opt / Cons) | P3 Strict Upst (Opt / Cons) | Baseline |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `140` | `1` | `108.4 / 109.4 (6)` | `115.6 / 116.3 (6)` | `114.0 / 115.0 (6M)` | `121.2 / 121.9 (6)` | `114.0 / 121.2` | `170.3 / 176.9b` | `82.1b` (Kangaroo) |
| `140` | `2` | `95.5 / 96.5 (4)` | `100.2 / 101.0 (4)` | `99.6 / 100.4 (4M)` | `104.1 / 104.9 (4)` | `99.6 / 104.1` | `145.7 / 152.1b` | `83.7b` (Rho) |
| `140` | `3` | `94.5 / 95.5 (4)` | `99.6 / 100.3 (4)` | `97.9 / 99.0 (4M)` | `102.9 / 103.6 (4)` | `97.9 / 102.9` | `137.7 / 142.0b` | `76.3b` (GTD) |
| `256` | `1` | `139.0 / 139.7 (10)` | `149.7 / 149.9 (8)` | `145.1 / 145.8 (10M)` | `156.3 / 156.5 (8)` | `145.1 / 156.6` | `211.0 / 219.6b` | `141.6b` (GLV $`\rho`$) |
| `256` | `2` | `114.0 / 114.8 (6)` | `121.9 / 121.6 (6)` | `118.3 / 119.1 (6M)` | `125.9 / 125.8 (6)` | `118.3 / 125.9` | `169.4 / 178.2b` | `142.6b` (Rho) |
| `256` | `3` | `107.4 / 108.2 (4)` | `112.2 / 112.9 (4)` | `111.1 / 111.9 (4M)` | `115.8 / 116.5 (4)` | `111.1 / 115.8` | `160.9 / 167.5b` | `129.6b` (GTD) |
| `384` | `1` | `166.9 / 167.7 (12)` | `180.1 / 181.1 (10)` | `173.1 / 173.9 (12M)` | `187.0 / 188.1 (12)` | `173.1 / 206.0DFS` | `241.5 / 259.1b` | `206.2b` (GLV $`\rho`$) |
| `384` | `2` | `133.1 / 133.8 (8)` | `143.3 / 143.5 (8)` | `136.7 / 137.4 (8M)` | `146.7 / 147.0 (8)` | `136.7 / 149.1` | `191.2 / 200.2b` | `207.2b` (Rho) |
| `384` | `3` | `121.6 / 122.4 (6)` | `129.8 / 129.5 (6)` | `124.6 / 125.2 (6M)` | `132.4 / 132.2 (6)` | `124.6 / 132.4` | `179.6 / 186.1b` | `187.7b` (GTD) |
| `521` | `1` | `193.3 / 193.9 (12)` | `207.1 / 208.8 (12)` | `200.0 / 200.3 (14M)` | `214.3 / 216.0 (12)` | `200.0 / 237.3DFS` | `279.3 / 296.6b` | `275.1b` (GLV $`\rho`$) |
| `521` | `2` | `152.8 / 153.5 (8)` | `162.7 / 163.1 (8)` | `155.8 / 156.4 (10M)` | `166.7 / 167.0 (8)` | `155.8 / 174.5` | `226.8 / 235.6b` | `276.1b` (Rho) |
| `521` | `3` | `136.4 / 137.1 (8)` | `145.8 / 145.7 (6)` | `138.1 / 138.8 (8M)` | `147.9 / 148.7 (8)` | `138.1 / 148.8` | `212.3 / 218.9b` | `249.4b` (GTD) |
| `1024` | `1` | `266.3 / 266.8 (18)` | `284.8 / 288.2 (16)` | `273.4 / 274.0 (18M)` | `293.0 / 296.5 (18)` | `282.8 / 324.4DFS` | `378.3 / 395.6b` | `527.6b` (GLV $`\rho`$) |
| `1024` | `2` | `204.9 / 205.2 (12)` | `218.2 / 220.2 (12)` | `206.4 / 206.7 (14M)` | `220.4 / 222.4 (12)` | `207.2 / 246.1DFS` | `322.3 / 333.0b` | `528.6b` (Rho) |
| `1024` | `3` | `180.5 / 180.6 (10)` | `191.8 / 193.2 (10)` | `180.9 / 181.1 (12M)` | `192.6 / 194.0 (10)` | `181.3 / 216.2DFS` | `306.4 / 317.3b` | `474.9b` (GTD) |
| `2048` | `1` | `375.4 / 376.6 (24)` | `400.5 / 409.5 (22)` | `382.4 / 383.6 (26E)` | `409.2 / 419.2 (24)` | `408.0DFS / 453.8DFS` | `584.2 / 601.4b` | `1040.6b` (GLV $`\rho`$) |
| `2048` | `2` | `282.2 / 283.0 (18)` | `300.0 / 303.7 (16)` | `281.5 / 282.2 (18M)` | `301.2 / 305.1 (18)` | `302.3DFS / 335.1DFS` | `507.5 / 520.4b` | `1041.6b` (Rho) |
| `2048` | `3` | `243.4 / 243.8 (14)` | `258.6 / 260.6 (12)` | `241.3 / 242.0 (16M)` | `257.1 / 260.2 (14)` | `257.4 / 287.3DFS` | `476.5 / 487.3b` | `932.1b` (GTD) |

*Reconciled $`\lvert G \rvert = 2^{256}`$ literature benchmarks (`Exp23` Part F.3): Cypher Stack `~577b`, Burkett `>267.5b`, Chai–Fan / bare Zhang `~234b`, Kiltz $`E^4`$ `>228.1b`, v1.3 P3 Strict Upstream `211.0/219.6b`, v1.3 P2 Stress-Test `145.8/156.5b`, **GLV $`\rho`$`141.6b`**, v1.3 P1 Opt `139.7b`, Genus-2 P2 Cons `125.8b`, Genus-3 P2 Cons `116.5b`. Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser to inspect itemized prefactors, switch presets (`P1`/`P2`/`P3`/`v1.2`/`v1.1`), toggle the `512 MB` RAM Cap, and view the live `140..2048` graph.*

### Live Key Recovery Examples (`45/45` Verified Keys across `Exp22` & `Exp23`)

[`Exp23` Part D](experiments/beyond-ecdlp/Exp23_V13InnerUpgradesAndBarriers.cs) extends [`Exp22` Part H](experiments/beyond-ecdlp/Exp22_Riemann2sAndCyclotomic.cs) (`15/15` keys + `3/3` negative controls on $`E/\mathbb{F}_{43}, E/\mathbb{F}_{67}, E/\mathbb{F}_{79}`$) by scaling Theorem D + Mod-$`p`$-Safe `U8` Packed-Moment to larger prime-order curves $`E/\mathbb{F}_{1009}`$ ($`N=967`$) and $`E/\mathbb{F}_{3001}`$ ($`N=3079`$), recovering **30/30 live keys** (`20x` 2D + `10x` 4D `d=2, k=2` multi-block keys) and **2/2 outside-ball negative controls** (`maxErr = 9.28e-6`):

| Curve & Order | Regime | Sample Recovered Live Targets ($`Q = [k_{\mathrm{true}}]P`$, all $`[k_{\mathrm{rec}}]P == Q`$) | Pass Count |
| :--- | :--- | :--- | :--- |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 2D Packed (`L_pack`) | `k=568 -> (322,197)`, `425 -> (654,14)`, `282 -> (955,256)` (`v=(-4,-4)..(-4,-2)`) | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 2D Packed (`L_pack`) | `k=2184 -> (2475,2497)`, `1637 -> (902,1685)`, `1090 -> (403,179)` | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 4D `d=2, k=2, Y=5` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=852`, `L=(-6,-1) -> k=137` | **5/5** |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 4D `d=2, k=2, Y=7` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=1289`, `L=(-6,-1) -> k=539` | **5/5** |
| $`E/\mathbb{F}_{43,67,79}`$ | `Exp22` Part H | `E/F_43 (N=31)`, `E/F_67 (N=79)`, `E/F_79 (N=67)` (`maxRoundErr = 5.62e-7`) | **15/15** + `3/3` neg |

Additional verified live-curve solvers: **25/25** 2D GLV+Stange keys ([`Exp19`](experiments/beyond-ecdlp/Exp19_FirstMomentMultiSIAndGenus23.cs)), **12/12** 4D genus-2 keys (`Exp19`), and **10/10** 6D genus-3 keys ([`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs)). Reproduce all `30/30` `Exp23` keys and 3-tier audits via:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 23
```

## Honest Scope & Verification Status

- **What Lean 4 proves:** All **194** declarations across **18** modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,295` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses (Theorem D, peak-$`B_{J^*}`$ vs. sequential 3-buffer RAM bounds, cyclotomic $`\Phi_R`$ annihilation, and v1.3 upgrades `U7`–`U9`), Exact $`A_2^{gd}`$ volume duality, 15 prime-curve barriers, streaming/DFS space bounds, Kummer/Coble gate counts, and 3-tier finite-$`(n,d)`$ comparisons.
- **What remains external:** The upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett, deterministic zero-crossing certification for Tier-B hybrid homotopy at $`s \ge 16`$, and any speculative blind Stage-1 $`E^2`$ encoding (fenced out of v1.3 tables) remain outside the formalized Lean kernel. All subexponential comparisons on genus-1/2/3 curves are conditional on those upstream Stage-1 reductions holding for the cleared-denominator indicators.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp23 (v1.3 upgrades U7-U9, GS12..22, 6 barriers, 30/30 keys, & 3-tier tables)
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 23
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
