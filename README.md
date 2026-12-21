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

In late 2026, Zhang introduced a deterministic $`L_q[1/2, \sqrt{12}]`$ elliptic-curve discrete logarithm algorithm built on elliptic nets and Gaussian summation, alongside concurrent $`L_q[1/2, 2]`$ variants by Kiltz and Burkett (and recent BSD/height preprints). Asymptotic subexponential bounds carry large hidden exponents ($`2^{6s+1}`$), petabyte-scale tables ($`O(4^s)`$), and unquantified outer rounding penalties, leaving two urgent questions unanswered:

1. **Can algebraic acceleration break 256-bit prime curves such as Bitcoin's `secp256k1`**, once every exponential factor and outer constant is squeezed out?
2. **What happens on higher-genus hyperelliptic curves** equipped with higher-rank cyclotomic automorphisms (genus-2 $`y^2 = x^5 + a`$ and genus-3 $`y^2 = x^7 + a`$)?

**BeyondECDLP v1.4** resolves both questions with **208 zero-`sorry` Lean 4 theorems** (19 modules), **24 self-contained C# verification suites** (`Exp1`–`Exp24`, including **`45/45` end-to-end live prime-curve key recoveries** and `5/5` negative controls across `Exp22`–`Exp23`), and a modular pdfLaTeX manuscript (`v1.4` local source release; `paper.pdf` reflects the v1.2 CI build until push).

## What our results actually mean

- **Empirical vs. Analytic Boundary:**
  - **Measured Micro-Benchmarks:** Exact `320`-bit $`LDL^{\mathsf T}`$ Multi-$`S_I`$ Siegel Gram–Schmidt profiles measured through $`s=28`$ (`GS12..28`), **`45/45` live key recoveries** across $`E/\mathbb{F}_{43..3001}`$, Gaudry $`\mathbb{P}^3`$ / Coble $`\mathbb{P}^7`$ gate counts, $`\Phi_{30030}`$ 3-prime NTT in `0.345 s`, Kiltz $`A_2`$ column map (`289.9x/col`), and Stange EDS $`\Theta(m^2)`$ heights (`817.4b` on smooth lift at $`m=18`$).
  - **Analytic Finite-$`(n, d)`$ Tables:** Strict worst-case projections for $`n = 140..2048`$ combine measured inner/outer parameters under explicit Stage-1 assumptions, using itemized Stirling/ball, RNS, NTT-pad, and lift-tree prefactors (`18/18` Optimistic rows use measured `GS12..28`, retiring `0.96^{s-12}` through $`s=28`$). Random-key Expected-Time Dyadic ordering (`U10`) is reported separately from worst-case bounds.
- **Prime-curve $`c=2.000`$ persists, and Reviewer Stress-Test `secp256k1` stays slower than GLV $`\rho`$:** Combining Theorem D, adaptive primorial conductors ($`\Phi_{210} / \Phi_{2310} / \Phi_{30030}`$, up to `10.427x`), v1.3 inner/outer upgrades (`U7`–`U9`), and v1.4 unconditional improvements (exact $`A_{2g}^{gd}`$ Voronoi-ball Stirling removal with optimal Poisson $`\lambda=1.0`$, 1-sided shifted dyadic $`[0, Y)`$, adaptive $`J \in \{0,4\}`$, top-level DC split, hub negation invariance + `3-Eis-Square`, and `GS28_SQ`), 23 formalized barriers (`9` v1.0–v1.2 + `6` v1.3 + `8` v1.4, incl. OpenAI Dec 19 BSD height wall, $`K`$-step staircase conservation, Cauchy–Schwarz Diophantine floor, Chebyshev/Remez blowup, Poincar\'e smooth-lift $`\Theta(n^2)`$ height, odd-cycle $`B=601`$ $`D_w^*=1`$ scope $`B\le 257`$, 140b GLV Minkowski wall, and `100.0%` flat $`49\times 49`$ blind DFT on $`E/\mathbb{F}_{1009}`$) hold $`c \ge 2.000`$ unbroken. Under **Reviewer Stress-Test P2**, 256-bit `secp256k1` sits at **$`142.6\text{–}143.3\mathrm{b}`$ Opt** / **$`154.3\text{–}154.5\mathrm{b}`$ Cons** (Strict Upstream P3: `211.0–219.6b`), vs. **6-fold GLV $`\rho`$ (`141.6b`)** (and Upgraded Kiltz $`E^4 + A_2`$ sits at `189.6b`); only Paper Optimistic P1 reaches `136.5/137.3b` (physically unbreakable & conditional). On Puzzle #140, all worst-case tiers (`>= 88.4b`) exceed Kangaroo (`82.1b`). *Fenced Caveat:* Unbuilt blind Stage-1 $`E^2`$ directions remain strictly excluded from all v1.4 tables.
- **Genus-2 and Genus-3 Stress-Test wins ($`256\text{–}2048`$ bits):** Higher-rank $`\zeta_5`$ ($`g=2, c=\sqrt{2}`$) and $`\zeta_7`$ ($`g=3, c=\sqrt{4/3}`$) Jacobians retain wide margins even under Reviewer Stress-Test P2—reaching **`115.5b` Opt / `123.0b` Cons** (`-19.6b` vs. Pollard $`\rho`$`142.6b`) in genus 2 and **`106.9b` Opt / `112.3b` Cons** (`-17.3b` vs. GTD `129.6b`, $`\sim 16\text{ EB}`$ RAM) in genus 3 at $`\lvert J \rvert = 2^{256}`$, subject to Zhang's upstream Stage-1 hypothesis. Under a strict **`512 MB` RAM cap**, execution falls back cleanly to `U5` Tree-First or $`O(s^2)`$ Schur-Split DFS (`234.2b` at `521 g=1 Cons`, `329.5b` at `2048 g=2 Cons`).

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

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.4)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF (v1.2 CI)][pdf] · [Overview][preprint] · [TeX (v1.4)][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ / $`L_q[1/2, 2]`$; P1 Opt `136.5/137.3b`, **P2 Stress-Test** `142.6/143.3b` Opt / `154.3/154.5b` Cons, Upgraded Kiltz $`E^4 + A_2`$ `189.6b`, P3 Strict `211.0/219.6b` (**GLV $`\rho`$: `141.6b`**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; P2 Stress `115.5–123.0b` at $`n=256`$ (`-19.6b` vs. $`\rho`$)<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; P2 Stress `106.9–112.3b` at $`n=256`$ (`-17.3b` vs. GTD `129.6b`) | [208 Lean 4 theorems (19 modules)](lean/beyond-ecdlp/)<br>[24 C# suites (`Exp1`–`Exp24`, `45/45` live keys solved)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp24` v1.4 Strict Worst-Case 3-Tier Sensitivity & `n = 140..2048`)

| Bits $`n`$ | Genus $`g`$ | P1 Opt (B/A, $`d^*`$) | P1 Cons (B/A, $`d^*`$) | P2 Stress Opt (B/A, GS) | P2 Stress Cons (B/A) | P2+Shift (O) | P2 `<= 512 MB` (O/C) | P3 Strict Upst (O/C) | Baseline |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `140` | `1` | `106.9 / 107.9 (6)` | `114.2 / 114.8 (6)` | `112.6 / 113.6 (6M)` | `119.8 / 120.5 (6)` | `106.6b` | `112.6 / 119.8` | `170.3 / 176.9b` | `82.1b` (Kangaroo) |
| `140` | `2` | `93.2 / 94.2 (4)` | `97.9 / 98.7 (4)` | `97.4 / 98.2 (4M)` | `101.8 / 102.7 (4)` | `93.0b` | `97.4 / 101.8` | `145.7 / 152.1b` | `83.7b` (Rho) |
| `140` | `3` | `90.3 / 91.3 (4)` | `95.4 / 96.1 (4)` | `93.7 / 94.8 (4M)` | `98.7 / 99.4 (4)` | `88.4b` | `93.7 / 98.7` | `137.7 / 142.0b` | `76.3b` (GTD) |
| `256` | `1` | `136.5 / 137.3 (10)` | `147.8 / 148.0 (8)` | `142.6 / 143.3 (10M)` | `154.3 / 154.5 (8)` | `133.7b` | `142.6 / 154.7` | `211.0 / 219.6b` | `141.6b` (GLV $`\rho`$) |
| `256` | `2` | `111.2 / 112.0 (6)` | `119.1 / 118.9 (6)` | `115.5 / 116.3 (6M)` | `123.1 / 123.0 (6)` | `109.9b` | `115.5 / 123.1` | `169.4 / 178.2b` | `142.6b` (Rho) |
| `256` | `3` | `103.2 / 104.0 (4)` | `108.0 / 108.7 (4)` | `106.9 / 107.6 (4M)` | `111.6 / 112.3 (4)` | `103.1b` | `106.9 / 111.6` | `160.9 / 167.5b` | `129.6b` (GTD) |
| `384` | `1` | `163.9 / 164.7 (12)` | `177.6 / 178.5 (10)` | `170.2 / 170.9 (12M)` | `184.1 / 185.5 (12)` | `160.4b` | `170.2 / 203.4DFS` | `241.5 / 260.1b` | `206.2b` (GLV $`\rho`$) |
| `384` | `2` | `129.8 / 130.5 (8)` | `140.0 / 140.2 (8)` | `133.4 / 134.1 (8M)` | `143.4 / 143.8 (8)` | `126.1b` | `133.4 / 146.3` | `191.2 / 200.2b` | `207.2b` (Rho) |
| `384` | `3` | `116.9 / 117.7 (6)` | `125.1 / 124.8 (6)` | `119.9 / 120.5 (6M)` | `127.6 / 127.5 (6)` | `114.2b` | `119.9 / 127.6` | `179.6 / 186.1b` | `187.7b` (GTD) |
| `521` | `1` | `190.0 / 190.2 (14)` | `204.0 / 206.4 (12)` | `196.4 / 196.7 (14M)` | `211.2 / 213.5 (12)` | `186.4b` | `196.4 / 234.2DFS` | `279.3 / 297.6b` | `275.1b` (GLV $`\rho`$) |
| `521` | `2` | `149.1 / 149.9 (10)` | `159.4 / 159.8 (8)` | `152.0 / 152.6 (10M)` | `163.4 / 163.7 (8)` | `141.3b` | `152.0 / 171.6` | `226.8 / 235.6b` | `276.1b` (Rho) |
| `521` | `3` | `131.1 / 131.8 (8)` | `141.1 / 140.9 (6)` | `132.9 / 133.6 (8M)` | `142.7 / 143.5 (8)` | `125.0b` | `132.9 / 144.1` | `212.3 / 218.9b` | `249.4b` (GTD) |
| `1024` | `1` | `261.6 / 262.0 (18)` | `280.6 / 286.2 (16)` | `268.7 / 269.3 (18M)` | `288.3 / 294.5 (18)` | `258.1b` | `279.1 / 320.1DFS` | `378.0 / 395.9b` | `527.6b` (GLV $`\rho`$) |
| `1024` | `2` | `200.5 / 200.8 (12)` | `213.7 / 217.3 (12)` | `201.5 / 201.8 (14M)` | `215.9 / 219.6 (12)` | `189.9b` | `202.7 / 241.6DFS` | `322.0 / 332.8b` | `528.6b` (Rho) |
| `1024` | `3` | `174.7 / 174.9 (10)` | `186.2 / 188.2 (10)` | `174.6 / 174.9 (12M)` | `186.9 / 188.9 (10)` | `164.7b` | `175.5 / 210.5DFS` | `306.4 / 317.5b` | `474.9b` (GTD) |
| `2048` | `1` | `368.8 / 370.7 (26)` | `394.7 / 407.1 (24)` | `375.6 / 378.0 (26M)` | `403.0 / 416.7 (24)` | `364.5b` | `401.8DFS / 448.3DFS` | `584.0 / 601.4b` | `1040.6b` (GLV $`\rho`$) |
| `2048` | `2` | `276.2 / 276.9 (18)` | `294.4 / 300.5 (16)` | `275.4 / 276.1 (18M)` | `295.1 / 301.9 (18)` | `264.4b` | `296.2DFS / 329.5DFS` | `507.2 / 520.3b` | `1041.6b` (Rho) |
| `2048` | `3` | `236.5 / 236.9 (14)` | `251.8 / 255.8 (14)` | `233.9 / 234.6 (16M)` | `250.3 / 255.5 (14)` | `221.7b` | `251.4 / 280.8DFS` | `476.2 / 487.2b` | `932.1b` (GTD) |

*Reconciled $`\lvert G \rvert = 2^{256}`$ literature benchmarks (`Exp24` Part F.3): Cypher Stack `~577.0b`, Kiltz $`E^4`$ baseline `274.2b` (comp-sum `228.1b`), Burkett `>267.5b`, Chai–Fan / bare Zhang `~234.0b`, v1.4 P3 Strict Upstream `211.0/219.6b`, Upgraded Kiltz $`E^4 + A_2`$ `189.6b` (`290x/col`), v1.4 P2 Stress Cons `154.5b`, v1.4 P2 Stress Opt `143.3b` (`142.6b` Tier-B), **GLV $`\rho`$`141.6b`**, v1.4 P1 Opt `137.3b` (`136.5b` Tier-B), Genus-2 P2 Cons `123.0b`, Genus-3 P2 Cons `112.3b`. Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser to inspect itemized prefactors, toggle random-key Expected Dyadic ordering (`U10`), switch presets (`P1`/`P2`/`P3`/`v1.3`/`v1.2`), toggle the `512 MB` RAM Cap, and view the live `140..2048` graph.*

### Live Key Recovery Examples (`45/45` Verified Keys across `Exp22` & `Exp23`)

[`Exp23` Part D](experiments/beyond-ecdlp/Exp23_V13InnerUpgradesAndBarriers.cs) extends [`Exp22` Part H](experiments/beyond-ecdlp/Exp22_Riemann2sAndCyclotomic.cs) (`15/15` keys + `3/3` negative controls on $`E/\mathbb{F}_{43}, E/\mathbb{F}_{67}, E/\mathbb{F}_{79}`$) by scaling Theorem D + Mod-$`p`$-Safe `U8` Packed-Moment to larger prime-order curves $`E/\mathbb{F}_{1009}`$ ($`N=967`$) and $`E/\mathbb{F}_{3001}`$ ($`N=3079`$), recovering **30/30 live keys** (`20x` 2D + `10x` 4D `d=2, k=2` multi-block keys) and **2/2 outside-ball negative controls** (`maxErr = 9.28e-6`):

| Curve & Order | Regime | Sample Recovered Live Targets ($`Q = [k_{\mathrm{true}}]P`$, all $`[k_{\mathrm{rec}}]P == Q`$) | Pass Count |
| :--- | :--- | :--- | :--- |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 2D Packed (`L_pack`) | `k=568 -> (322,197)`, `425 -> (654,14)`, `282 -> (955,256)` (`v=(-4,-4)..(-4,-2)`) | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 2D Packed (`L_pack`) | `k=2184 -> (2475,2497)`, `1637 -> (902,1685)`, `1090 -> (403,179)` | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 4D `d=2, k=2, Y=5` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=852`, `L=(-6,-1) -> k=137` | **5/5** |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 4D `d=2, k=2, Y=7` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=1289`, `L=(-6,-1) -> k=539` | **5/5** |
| $`E/\mathbb{F}_{43,67,79}`$ | `Exp22` Part H | `E/F_43 (N=31)`, `E/F_67 (N=79)`, `E/F_79 (N=67)` (`maxRoundErr = 5.62e-7`) | **15/15** + `3/3` neg |

Additional verified live-curve solvers: **25/25** 2D GLV+Stange keys ([`Exp19`](experiments/beyond-ecdlp/Exp19_FirstMomentMultiSIAndGenus23.cs)), **12/12** 4D genus-2 keys (`Exp19`), and **10/10** 6D genus-3 keys ([`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs)). Reproduce all `21/21` `Exp24` v1.4 checks and 3-tier audits via:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 24
```

## Honest Scope & Verification Status

- **What Lean 4 proves:** All **208** declarations across **19** modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,296` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses (Theorem D, peak-$`B_{J^*}`$ vs. sequential 3-buffer RAM bounds, cyclotomic $`\Phi_R`$ annihilation up to $`\Phi_{30030}`$, v1.3 `U7`–`U9`, and v1.4 $`U_{10}`$ dyadic ordering / Exact $`A_2^{gd}`$ $`\lambda=1.0`$ / DC split / hub negation & `3-Eis-Square` / Kiltz $`A_2`$ column map), 23 prime-curve barriers (`h=1, D_w^*=1` scoped to $`B \le 257`$), streaming/DFS space bounds, Kummer/Coble gate counts, and 3-tier finite-$`(n,d)`$ comparisons.
- **What remains external:** The upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett, deterministic zero-crossing certification for Tier-B hybrid homotopy at $`s \ge 16`$, and any speculative blind Stage-1 $`E^2`$ encoding (fenced out of v1.4 tables and obstructed by `Exp24`'s `100.0%` flat $`49\times 49`$ 2D DFT on $`E/\mathbb{F}_{1009}`$) remain outside the formalized Lean kernel.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp24 (v1.4 unconditional upgrades, GS28, Kiltz A2, U10, 8 barriers, & 3-tier tables)
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 24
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
