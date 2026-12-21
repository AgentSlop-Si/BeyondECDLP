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

**BeyondECDLP v1.4.1** resolves both questions with **212 zero-`sorry` Lean 4 theorems** (19 modules), **24 self-contained C# verification suites** (`Exp1`–`Exp24`, including **`45/45` end-to-end live prime-curve key recoveries** and `5/5` negative controls across `Exp22`–`Exp23`), and a modular pdfLaTeX manuscript (`v1.4.1` local source release; `paper.pdf` reflects the v1.2 CI build until push).

## What our results actually mean

- **Empirical vs. Analytic Boundary:**
  - **Measured Micro-Benchmarks:** Exact `320`-bit $`LDL^{\mathsf T}`$ Multi-$`S_I`$ Siegel Gram–Schmidt profiles measured through $`s=28`$ (`GS12..28`, `5.73 s`), **`45/45` live key recoveries** across $`E/\mathbb{F}_{43..3001}`$, Gaudry $`\mathbb{P}^3`$ / Coble $`\mathbb{P}^7`$ gate counts, $`\Phi_{30030}`$ 3-prime NTT in `0.345 s`, Kiltz $`A_2`$ column map (`289.9x/col`), `[A.4]` checks (`Herm err=4.28e-14`, `C_L=1.570<=2.1`, `2x half-inv=1.27e-14`, `z=0 self-sq=5.00e-16`), and Stange EDS $`\Theta(m^2)`$ heights (`817.4b` on smooth lift at $`m=18`$).
  - **Analytic Finite-$`(n, d)`$ Tables:** Strict worst-case projections for $`n = 140..2048`$ combine measured inner/outer parameters under explicit Stage-1 assumptions, using itemized Stirling/ball, RNS, NTT-pad, and lift-tree prefactors (`18/18` Optimistic rows use measured `GS12..28`, retiring `0.96^{s-12}` through $`s=28`$). Random-key Expected-Time Dyadic ordering (`U10`, scoped to spatial $`[0, Y)^d`$ shifted-dyadic partitions—not telescoping Kiltz Appendix C Gaussian edge-smoothing strips) is reported separately from worst-case bounds.
- **Prime-curve $`c=2.000`$ persists, and Reviewer Stress-Test `secp256k1` stays slower than GLV $`\rho`$:** Combining Theorem D, adaptive primorial conductors ($`\Phi_{210} / \Phi_{2310} / \Phi_{30030}`$, up to `10.427x`), v1.3 inner/outer upgrades (`U7`–`U9`), v1.4 unconditional improvements (exact $`A_{2g}^{gd}`$ Voronoi-ball Stirling removal with optimal Poisson $`\lambda=1.0`$, 1-sided shifted dyadic $`[0, Y)`$, adaptive $`J \in \{0,4\}`$, top-level DC split, hub negation invariance + `3-Eis-Square`, and `GS28_SQ`), and **v1.4.1's seven unconditional hidden-work reductions** (exact $`q_g`$ Poisson-dual ball period `M_fix` + Hermitian `0.5x` halving, Lorentzian–Dirichlet adaptive precision, `effBdir`-sized Role-2 CRT, additive Stage-1 accounting `S1A`, `z=0` self-square FWHT, `2x` half-coset central inversion, and half-integer union Chernoff with monotonic Tier-B fallback for $`s > 14`$), 23 formalized barriers (`9` v1.0–v1.2 + `6` v1.3 + `8` v1.4, incl. OpenAI Dec 19 BSD height wall, $`K`$-step staircase conservation, Cauchy–Schwarz Diophantine floor, Chebyshev/Remez blowup, Poincar\'e smooth-lift $`\Theta(n^2)`$ height, odd-cycle $`B=601`$ $`D_w^*=1`$ scope $`B\le 257`$, 140b GLV Minkowski wall, and `100.0%` flat $`49\times 49`$ blind DFT on $`E/\mathbb{F}_{1009}`$) hold $`c \ge 2.000`$ unbroken. Under v1.4.1 **Reviewer Stress-Test P2**, 256-bit Conservative (`s=18`) `secp256k1` sits at **$`143.8\text{–}143.9\mathrm{b}`$** (Strict Upstream P3: `209.2–217.7b`), still slower than **6-fold GLV $`\rho`$ (`141.6b`)** (and Upgraded Kiltz $`E^4 + A_2`$ stays untouched at `189.6b`), while additive Stage-1 pulls conditional Optimistic (`s=12`) P2 to `132.7–133.0b` (`137.25b` under legacy Stage-1 multiplier `S1M`) and Paper Optimistic P1 to `127.4–127.7b` (physically unbreakable). On Puzzle #140, all $`g=1`$ worst-case tiers (`>= 96.7b`) stay well above Kangaroo (`82.1b`). *Fenced Caveat:* Unbuilt blind Stage-1 $`E^2`$ directions remain strictly excluded from all v1.4.1 tables.
- **Genus-2 and Genus-3 Stress-Test wins ($`256\text{–}2048`$ bits):** Higher-rank $`\zeta_5`$ ($`g=2, c=\sqrt{2}`$) and $`\zeta_7`$ ($`g=3, c=\sqrt{4/3}`$) Jacobians widen their margins under v1.4.1 Reviewer Stress-Test P2—reaching **`106.4b` Opt / `113.1b` Cons** (`-29.5b` vs. Pollard $`\rho`$`142.6b`) in genus 2 and **`98.8b` Opt / `103.6b` Cons** (`-26.0b` vs. GTD `129.6b`, $`\sim 16\text{ EB}`$ RAM) in genus 3 at $`\lvert J \rvert = 2^{256}`$, subject to Zhang's upstream Stage-1 hypothesis. Under a strict **`512 MB` RAM cap**, execution falls back cleanly to `U5` Tree-First or $`O(s^2)`$ Schur-Split DFS (`224.7b` at `521 g=1 Cons`, `321.9b` at `2048 g=2 Cons`).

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

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.4.1)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF (v1.2 CI)][pdf] · [Overview][preprint] · [TeX (v1.4.1)][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ / $`L_q[1/2, 2]`$; P1 Opt `127.4/127.7b`, **P2 Stress-Test** `132.7/133.0b` Opt / `143.8/143.9b` Cons (`137.25b` legacy S1M), Upgraded Kiltz $`E^4 + A_2`$ `189.6b`, P3 Strict `209.2/217.7b` (**GLV $`\rho`$: `141.6b`**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; P2 Stress `106.4–113.1b` at $`n=256`$ (`-29.5b` vs. $`\rho`$)<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; P2 Stress `98.8–103.6b` at $`n=256`$ (`-26.0b` vs. GTD `129.6b`) | [212 Lean 4 theorems (19 modules)](lean/beyond-ecdlp/)<br>[24 C# suites (`Exp1`–`Exp24`, `45/45` live keys solved)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp24` v1.4.1 Strict Worst-Case 3-Tier Sensitivity & `n = 140..2048`)

| Bits $`n`$ | Genus $`g`$ | P1 Opt (B/A, $`d^*`$) | P1 Cons (B/A, $`d^*`$) | P2 Stress Opt (B/A, GS) | P2 Stress Cons (B/A) | P2+Shift (O) | P2 `<= 512 MB` (O/C) | P3 Strict Upst (O/C) | Baseline |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `140` | `1` | `97.7 / 98.1 (6)` | `104.5 / 104.7 (6)` | `102.7 / 103.0 (6M)` | `109.5 / 109.7 (6)` | `96.7b` | `102.7 / 109.5` | `168.5 / 175.0b` | `82.1b` (Kangaroo) |
| `140` | `2` | `86.2 / 86.5 (4)` | `90.6 / 90.9 (4)` | `88.7 / 89.0 (4M)` | `93.1 / 93.4 (4)` | `84.3b` | `88.7 / 93.1` | `145.0 / 151.3b` | `83.7b` (Rho) |
| `140` | `3` | `84.3 / 84.7 (4)` | `89.0 / 89.1 (4)` | `85.8 / 86.1 (4M)` | `90.4 / 90.5 (4)` | `80.5b` | `85.8 / 90.4` | `137.6 / 141.9b` | `76.3b` (GTD) |
| `256` | `1` | `127.4 / 127.7 (10)` | `138.3 / 138.5 (8)` | `132.7 / 133.0 (10M)` | `143.8 / 143.9 (10)` | `123.4b` | `132.7 / 144.0` | `209.2 / 217.7b` | `141.6b` (GLV $`\rho`$) |
| `256` | `2` | `104.0 / 104.3 (6)` | `110.6 / 110.7 (6)` | `106.4 / 106.7 (6M)` | `113.0 / 113.1 (6)` | `100.9b` | `106.4 / 113.0` | `168.7 / 177.3b` | `142.6b` (Rho) |
| `256` | `3` | `97.2 / 97.6 (4)` | `101.7 / 102.0 (4)` | `98.8 / 99.2 (4M)` | `103.3 / 103.6 (4)` | `94.9b` | `98.8 / 103.3` | `160.9 / 167.3b` | `129.6b` (GTD) |
| `384` | `1` | `155.2 / 155.4 (12)` | `167.4 / 167.6 (10)` | `160.6 / 160.8 (12M)` | `173.6 / 173.7 (10)` | `150.2b` | `160.6 / 193.9DFS` | `239.6 / 256.6b` | `206.2b` (GLV $`\rho`$) |
| `384` | `2` | `123.2 / 123.5 (8)` | `132.1 / 132.3 (8)` | `125.0 / 125.3 (8M)` | `133.9 / 134.1 (8)` | `117.6b` | `125.0 / 137.0` | `190.6 / 199.4b` | `207.2b` (Rho) |
| `384` | `3` | `110.9 / 111.1 (6)` | `117.4 / 117.6 (6)` | `111.7 / 111.9 (6M)` | `118.3 / 118.4 (6)` | `106.0b` | `111.7 / 118.3` | `179.5 / 185.9b` | `187.7b` (GTD) |
| `521` | `1` | `180.1 / 180.4 (14)` | `194.3 / 194.4 (12)` | `185.5 / 185.7 (14M)` | `200.7 / 200.7 (12)` | `175.8b` | `185.5 / 224.7DFS` | `277.4 / 294.4b` | `275.1b` (GLV $`\rho`$) |
| `521` | `2` | `141.5 / 141.6 (10)` | `151.5 / 151.6 (8)` | `142.4 / 142.5 (10M)` | `153.3 / 153.4 (10)` | `132.0b` | `142.4 / 162.1` | `226.1 / 234.7b` | `276.1b` (Rho) |
| `521` | `3` | `125.4 / 125.7 (8)` | `134.1 / 134.2 (8)` | `125.1 / 125.4 (8M)` | `133.8 / 133.9 (8)` | `117.2b` | `125.1 / 135.5` | `212.3 / 218.8b` | `249.4b` (GTD) |
| `1024` | `1` | `252.3 / 252.6 (18)` | `271.6 / 272.8 (16)` | `258.0 / 258.2 (20M)` | `278.0 / 280.2 (18)` | `247.4b` | `268.4 / 311.2DFS` | `376.2 / 393.1b` | `527.6b` (GLV $`\rho`$) |
| `1024` | `2` | `193.1 / 193.2 (12)` | `206.4 / 206.5 (12)` | `192.6 / 192.6 (14M)` | `207.2 / 207.3 (12)` | `181.3b` | `194.0 / 233.5DFS` | `321.3 / 331.9b` | `528.6b` (Rho) |
| `1024` | `3` | `167.9 / 168.1 (10)` | `178.9 / 179.1 (10)` | `165.8 / 166.1 (12M)` | `177.7 / 177.8 (10)` | `155.6b` | `166.7 / 202.5DFS` | `306.3 / 316.8b` | `474.9b` (GTD) |
| `2048` | `1` | `359.6 / 359.8 (24)` | `384.8 / 392.5 (24)` | `365.4 / 365.5 (26M)` | `392.1 / 401.2 (24)` | `354.0b` | `392.0DFS / 438.3DFS` | `582.2 / 599.0b` | `1040.6b` (GLV $`\rho`$) |
| `2048` | `2` | `269.1 / 269.1 (18)` | `287.1 / 288.7 (16)` | `266.8 / 266.9 (20M)` | `286.2 / 288.6 (18)` | `255.4b` | `288.5DFS / 321.9DFS` | `506.5 / 519.0b` | `1041.6b` (Rho) |
| `2048` | `3` | `230.4 / 230.6 (14)` | `245.7 / 246.3 (14)` | `225.4 / 225.6 (16M)` | `242.0 / 242.8 (14)` | `213.3b` | `242.7 / 273.5DFS` | `476.0 / 486.6b` | `932.1b` (GTD) |

*Reconciled $`\lvert G \rvert = 2^{256}`$ literature benchmarks (`Exp24` Part F.3): Cypher Stack `~577.0b`, Kiltz $`E^4`$ baseline `274.2b` (comp-sum `228.1b`), Burkett `>267.5b`, Chai–Fan / bare Zhang `~234.0b`, v1.4.1 P3 Strict Upstream `209.2/217.7b`, Upgraded Kiltz $`E^4 + A_2`$ `189.6b` (`290x/col`), v1.4.1 P2 Stress Cons `143.9b`, **GLV $`\rho`$`141.6b`**, v1.4.1 P2 Stress Opt `133.0b` (`132.7b` Tier-B), v1.4.1 P1 Opt `127.7b` (`127.4b` Tier-B), Genus-2 P2 Cons `113.1b`, Genus-3 P2 Cons `103.6b`. Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser to inspect itemized prefactors, toggle random-key Expected Dyadic ordering (`U10`), switch presets (`P1`/`P2`/`P3`/`v1.4`/`v1.3`/`v1.2`), select Stage-1 accounting (`S1A` vs. `S1M`), toggle the `512 MB` RAM Cap, and view the live `140..2048` graph.*

### Live Key Recovery Examples (`45/45` Verified Keys across `Exp22` & `Exp23`)

[`Exp23` Part D](experiments/beyond-ecdlp/Exp23_V13InnerUpgradesAndBarriers.cs) extends [`Exp22` Part H](experiments/beyond-ecdlp/Exp22_Riemann2sAndCyclotomic.cs) (`15/15` keys + `3/3` negative controls on $`E/\mathbb{F}_{43}, E/\mathbb{F}_{67}, E/\mathbb{F}_{79}`$) by scaling Theorem D + Mod-$`p`$-Safe `U8` Packed-Moment to larger prime-order curves $`E/\mathbb{F}_{1009}`$ ($`N=967`$) and $`E/\mathbb{F}_{3001}`$ ($`N=3079`$), recovering **30/30 live keys** (`20x` 2D + `10x` 4D `d=2, k=2` multi-block keys) and **2/2 outside-ball negative controls** (`maxErr = 9.28e-6`):

| Curve & Order | Regime | Sample Recovered Live Targets ($`Q = [k_{\mathrm{true}}]P`$, all $`[k_{\mathrm{rec}}]P == Q`$) | Pass Count |
| :--- | :--- | :--- | :--- |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 2D Packed (`L_pack`) | `k=568 -> (322,197)`, `425 -> (654,14)`, `282 -> (955,256)` (`v=(-4,-4)..(-4,-2)`) | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 2D Packed (`L_pack`) | `k=2184 -> (2475,2497)`, `1637 -> (902,1685)`, `1090 -> (403,179)` | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 4D `d=2, k=2, Y=5` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=852`, `L=(-6,-1) -> k=137` | **5/5** |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 4D `d=2, k=2, Y=7` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=1289`, `L=(-6,-1) -> k=539` | **5/5** |
| $`E/\mathbb{F}_{43,67,79}`$ | `Exp22` Part H | `E/F_43 (N=31)`, `E/F_67 (N=79)`, `E/F_79 (N=67)` (`maxRoundErr = 5.62e-7`) | **15/15** + `3/3` neg |

Additional verified live-curve solvers: **25/25** 2D GLV+Stange keys ([`Exp19`](experiments/beyond-ecdlp/Exp19_FirstMomentMultiSIAndGenus23.cs)), **12/12** 4D genus-2 keys (`Exp19`), and **10/10** 6D genus-3 keys ([`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs)). Reproduce all `22/22` `Exp24` v1.4.1 checks and 3-tier audits via:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 24
```

## Honest Scope & Verification Status

- **What Lean 4 proves:** All **212** declarations across **19** modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,296` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses (Theorem D, peak-$`B_{J^*}`$ vs. sequential 3-buffer RAM bounds, cyclotomic $`\Phi_R`$ annihilation up to $`\Phi_{30030}`$, v1.3 `U7`–`U9`, v1.4 $`U_{10}`$ dyadic ordering / Exact $`A_2^{gd}`$ $`\lambda=1.0`$ / DC split / hub negation & `3-Eis-Square` / Kiltz $`A_2`$ column map, and v1.4.1 `2x` central inversion / `z=0` self-square FWHT / Hermitian `0.5x` / `k=0` CRT modulus independence), 23 prime-curve barriers (`h=1, D_w^*=1` scoped to $`B \le 257`$), streaming/DFS space bounds, Kummer/Coble gate counts, and 3-tier finite-$`(n,d)`$ comparisons.
- **What remains external:** The upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett, deterministic zero-crossing certification for Tier-B hybrid homotopy at $`s \ge 16`$, and any speculative blind Stage-1 $`E^2`$ encoding (fenced out of v1.4.1 tables and obstructed by `Exp24`'s `100.0%` flat $`49\times 49`$ 2D DFT on $`E/\mathbb{F}_{1009}`$) remain outside the formalized Lean kernel.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp24 (v1.4.1 unconditional upgrades, GS28, Kiltz A2, U10, 8 barriers, & 3-tier tables)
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
