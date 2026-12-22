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

**BeyondECDLP v1.4.3** resolves both questions with **219 zero-`sorry` Lean 4 theorems** (19 modules), **24 self-contained C# verification suites** (`Exp1`–`Exp24`, with `Exp24` passing `31/31` v1.4.3 checks in `26.66 s` and **`45/45` end-to-end live prime-curve key recoveries** + `5/5` negative controls across `Exp22`–`Exp23`), and a modular pdfLaTeX manuscript (`v1.4.3` local source release; `paper.pdf` reflects the v1.2 CI build until push).

## What our results actually mean

- **Empirical vs. Analytic Boundary:**
  - **Measured Micro-Benchmarks:** Exact `320`-bit $`LDL^{\mathsf T}`$ Multi-$`S_I`$ Siegel Gram–Schmidt profiles + Schnorr–Euchner $`\lambda_1^2`$ measured across all 7 anchors $`s \in \{12, 16, 18, 20, 22, 28, 30\}`$ (`GS12..30`, `18.57 s` for `s=20,28,30`), **`45/45` live key recoveries** across $`E/\mathbb{F}_{43..3001}`$, Gaudry $`\mathbb{P}^3`$ / Coble $`\mathbb{P}^7`$ gate counts, $`\Phi_{30030}`$ 3-prime NTT in `0.345 s`, Kiltz $`A_2`$ column map (`289.9x/col`), `[A.4]` checks, `[A.5]` checks, `[A.6]` v1.4.3 live checks (`1600b` complex DC-split passing both `theta=-269.6b` & `G=-268.2b` at `297b` while `0.75` fails `G=-210.0b`, `640b` shared NTT `12` vs `24` transforms, `y^2=x^7+1 (-1,0)` 2-torsion across 5 primes, `2588/2588` signed-balanced bijections, `31#/37#` primorial gaps `<= 0.00397b`), and Stange EDS $`\Theta(m^2)`$ heights (`817.4b` on smooth lift at $`m=18`$).
  - **Analytic Finite-$`(n, d)`$ Tables:** Strict worst-case projections for $`n = 140..2048`$ combine measured inner/outer parameters under explicit Stage-1 assumptions, using itemized Stirling/ball, RNS, NTT-pad, and lift-tree prefactors (`18/18` Optimistic rows use measured `GS12..30`, retiring `0.96^{s-12}` across the entire table through $`s=30`$). Random-key Expected-Time Dyadic ordering (`U10`, scoped to spatial $`[0, Y)^d`$ shifted-dyadic partitions—not telescoping Kiltz Appendix C Gaussian edge-smoothing strips) is reported separately from worst-case bounds.
- **Prime-curve $`c=2.000`$ persists, and `secp256k1` remains physically unbreakable:** Combining Theorem D, adaptive primorial conductors ($`\Phi_{210..7420738134810}`$, up to `13.45x`), v1.3 inner/outer upgrades (`U7`–`U9`), v1.4–v1.4.2 unconditional reductions (exact $`A_{2g}^{gd}`$ Voronoi-ball $\lambda=1$, 1-sided shifted dyadic $`[0, Y)`$, `M_fix` + Hermitian `0.5x`, Lorentzian–Dirichlet adaptive precision, `effBdir`-sized CRT, additive `S1A`, `z=0` self-square, `2x` central inversion, 2-step `k=0,1` collapse, Sussman `3/4` WHT, partial-coord + Kangaroo, spatial `kB=0`, exact Dirichlet gap, odd `d`), and **v1.4.3's six full-pipeline unconditional upgrades** (exact `1.00x` complex DC-split retiring the `0.75` heuristic on both $`\theta`$ and $`G`$, shared forward-NTT reuse cutting transforms to $`\frac{4}{3}(1+k_B)`$, single linear-combo + `y^2=x^7+1` `(-1,0)` 2-torsion collapsing `isoFactor` to `3`, signed-balanced `Y+1` packing + optimal `c*` Kangaroo balancing + `U8` packed-moment fix, live `GS20_SQ`/`GS30_SQ` + $`\lambda_1^2`$ + `1`/`2`-buffer RAM collapse + RAM-aware $`J^*`$, and `31#/37#` primorials + expanded $`\rho^*`$ grid), 23 formalized barriers hold $`c \ge 2.000`$ unbroken. Under v1.4.3 **Reviewer Stress-Test P2**, 256-bit Conservative (`d=9, s=20`) `secp256k1` sits at **$`139.7\text{–}140.0\mathrm{b}`$** (`1.6–1.9b` below **6-fold GLV $`\rho`$ (`141.6b`)** on paper conditional on Zhang's Stage-1 assumption and additive `S1A`; Optimistic `d=10, s=12` P2 sits at `129.4–129.8b`, Paper Optimistic P1 at `123.0–123.3b`, while Strict Upstream P3 `205.8–214.5b` and Upgraded Kiltz $`E^4 + A_2`$ `189.6b` remain $> 48\mathrm{b}$ above GLV $`\rho`$; all remain completely physically unbreakable). On 140b, $`g=1`$ tiers ($`\ge 87.4\mathrm{b}`$ on a 140-bit prime curve; actual $`p=256\mathrm{b}`$ Puzzle #140 floor $`\sim 133.4\mathrm{b}`$ via the GLV Minkowski wall) stay well above Kangaroo (`82.1b`). *Fenced Caveat:* Unbuilt blind Stage-1 $`E^2`$ directions remain strictly excluded from all v1.4.3 tables.
- **Genus-2 and Genus-3 Stress-Test wins ($`256\text{–}2048`$ bits):** Higher-rank $`\zeta_5`$ ($`g=2, c=\sqrt{2}`$) and $`\zeta_7`$ ($`g=3, c=\sqrt{4/3}`$) Jacobians widen their margins under v1.4.3 Reviewer Stress-Test P2—reaching **`101.5b` Opt / `109.1b` Cons** (`-33.5b` vs. Pollard $`\rho`$`142.6b`) in genus 2 and **`90.5b` Opt / `96.6b` Cons (`96.4b` Tier-B)** (`-33.0b` vs. GTD `129.6b`, $`\sim 16\text{ EB}`$ RAM) in genus 3 at $`\lvert J \rvert = 2^{256}`$, subject to Zhang's upstream Stage-1 hypothesis. Under a strict **`512 MB` RAM cap**, RAM-aware $`J^*`$ + `bufCnt <= 2` keep Stage 2 in `ThmD` longer or fall back cleanly to `U5` / $`O(s^2)`$ Schur-Split DFS (`214.0b` at `521 g=1 Cons`, `315.0b` at `2048 g=2 Cons`).

## Asymptotic Time & Space Complexity

| Regime / Curve Family | Asymptotic Time | Stage-2 Rank & Memory Regime | Concrete Peak Space Notes |
| :--- | :--- | :--- | :--- |
| Generic $`E/\mathbb{F}_q`$ (Zhang baseline) | $`L_q[1/2, \sqrt{12}]`$ | Dense $`O(4^s)`$ / $`2^{6s+1}`$ inner | Petabyte-scale tables at $`s \ge 24`$ |
| CM $`E/\mathbb{F}_p: y^2=x^3+7`$ (`ScheduleGLV`) | $`L_q[1/2, \sqrt{6}]`$ | 2-chain Eisenstein GLV, $`\delta=2`$ | Universal barrier blocks $`c < 2.000`$ on $`g=1`$ |
| Radial Padded-Plateau (`ScheduleTwo`) | $`L_q[1/2, 2.000]`$ | Closed-form Z-transform | $`O(1)`$ (`0 B` lookup, `24 B` Hensel Stage 1) |
| Cyclotomic Genus-2 $`y^2=x^5+a`$ ($`\zeta_5`$) | $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$ | Rank-4 4-chain, $`\delta=4`$ | $`859\text{ KB}\text{–}74.4\text{ MB}`$ `SeqPeak` at $`\lvert J \rvert=2^{256}`$ |
| Cyclotomic Genus-3 $`y^2=x^7+1`$ ($`\zeta_7`$) | $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$ | Rank-6 6-chain, $`\delta=6`$ | $`6.5\text{–}309.5\text{ MB}`$ `SeqPeak` at $`\lvert J \rvert=2^{256}`$ |
| Native Theorem D Simultaneous | — | $`O(g \cdot 2^s \cdot B_{J^*})`$ bits | `(2+2g)·2^s·2·(B_{J*}/8)` B (`17.5 MB` @ `256 g=1 Opt`, `37.1 TB` @ `521 g=1 Cons`) |
| Native Theorem D Sequential (`bufCnt`) | — | $`O(2^s \cdot B_{J^*})`$ bits | `bufCnt·2^s·2·(B_{J*}/8)` B (`bufCnt=1` at `kB=0`, `2` at `kB>=1` in v1.4.3 vs. `3` legacy; capped `<= 512 MB`) |
| Theorem C+ Tree-First ($`U_5`$) | $`O((s+1)4^s \cdot b_{\mathrm{acc}})`$ inner | $`O(2^s \cdot b_{\mathrm{acc}})`$ bits | `4·2^s·2·(b_{acc}/8)` B (`136.1 MB` @ `256 g=1 Cons`, `124.2 MB` @ `521 g=3 Cons`) |
| Schur-Split DFS (`Exp15`) | $`+0.69\text{b}`$ vs. $`U_5`$ | $`O(s^2 \cdot b_{\mathrm{acc}})`$ registers | `(4s^2+12s)·(b_{acc}/8)` B (`<= 1.0 MB` across all `n<=521` configs) |

## Results

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.4.3)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF (v1.2 CI)][pdf] · [Overview][preprint] · [TeX (v1.4.3)][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ / $`L_q[1/2, 2]`$; P1 Opt `123.0/123.3b`, **P2 Stress-Test** `129.4/129.8b` Opt (`d=10`) / `139.7/140.0b` Cons (`d=9`), Upgraded Kiltz $`E^4 + A_2`$ `189.6b`, P3 Strict `205.8/214.5b` (**GLV $`\rho`$: `141.6b`**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; P2 Stress `101.5–109.1b` at $`n=256`$ (`-33.5b` vs. $`\rho`$)<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; P2 Stress `90.5–96.6b` (`96.4b` B) at $`n=256`$ (`-33.0b` vs. GTD `129.6b`) | [219 Lean 4 theorems (19 modules)](lean/beyond-ecdlp/)<br>[24 C# suites (`Exp1`–`Exp24` `31/31`, `45/45` live keys solved)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp24` v1.4.3 Strict Worst-Case 3-Tier Sensitivity & `n = 140..2048`)

| Bits $`n`$ | Genus $`g`$ | P1 Opt (B/A, $`d^*`$) | P1 Cons (B/A, $`d^*`$) | P2 Stress Opt (B/A, GS) | P2 Stress Cons (B/A) | P2+Shift (O/C) | P2 `<= 512 MB` (O/C) | P3 Strict Upst (O/C) | Baseline |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `140` | `1` | `91.6 / 92.0 (7)` | `99.4 / 99.8 (7)` | `97.6 / 98.0 (7M)` | `105.4 / 105.7 (7)` | `87.4 / 97.5b` | `97.6 / 105.4` | `164.4 / 172.1b` | `82.1b` (Kangaroo) |
| `140` | `2` | `74.9 / 75.2 (5)` | `80.5 / 80.7 (5)` | `78.8 / 79.2 (5M)` | `84.1 / 84.4 (5)` | `70.0 / 76.7b` | `78.8 / 84.1` | `131.1 / 137.6b` | `83.7b` (Rho) |
| `140` | `3` | `68.4 / 68.8 (4)` | `72.9 / 73.2 (4)` | `72.1 / 72.4 (4M)` | `76.4 / 76.7 (4)` | `64.5 / 69.1b` | `72.1 / 76.4` | `122.5 / 126.7b` | `76.3b` (GTD) |
| `256` | `1` | `123.0 / 123.3 (10)` | `133.0 / 133.3 (9)` | `129.4 / 129.8 (10M)` | `139.7 / 140.0 (9)` | `118.6 / 130.9b` | `129.4 / 140.5` | `205.8 / 214.5b` | `141.6b` (GLV $`\rho`$) |
| `256` | `2` | `97.4 / 97.8 (7)` | `104.6 / 104.9 (6)` | `101.5 / 101.8 (7M)` | `108.9 / 109.1 (6)` | `90.5 / 99.3b` | `101.5 / 108.9` | `158.6 / 167.2b` | `142.6b` (Rho) |
| `256` | `3` | `87.0 / 87.4 (6)` | `92.6 / 92.9 (5)` | `90.5 / 90.8 (6M)` | `96.4 / 96.6 (5)` | `80.6 / 87.8b` | `90.5 / 96.4` | `147.8 / 154.3b` | `129.6b` (GTD) |
| `384` | `1` | `150.6 / 150.7 (12)` | `162.6 / 162.7 (11)` | `157.5 / 157.6 (12M)` | `169.8 / 169.9 (11)` | `145.8 / 160.1b` | `157.5 / 176.6` | `236.3 / 253.1b` | `206.2b` (GLV $`\rho`$) |
| `384` | `2` | `117.1 / 117.4 (8)` | `125.8 / 126.0 (8)` | `121.1 / 121.4 (9M)` | `129.9 / 130.1 (8)` | `108.7 / 120.0b` | `121.1 / 130.4` | `186.4 / 194.6b` | `207.2b` (Rho) |
| `384` | `3` | `103.2 / 103.5 (7)` | `110.1 / 110.2 (6)` | `106.2 / 106.5 (7M)` | `113.5 / 113.8 (6)` | `94.3 / 103.0b` | `106.2 / 113.5` | `174.9 / 181.0b` | `187.7b` (GTD) |
| `521` | `1` | `175.5 / 175.7 (13)` | `189.2 / 189.4 (12)` | `182.7 / 183.0 (14M)` | `197.0 / 197.1 (13)` | `171.2 / 187.0b` | `182.7 / 214.0` | `269.5 / 285.3b` | `275.1b` (GLV $`\rho`$) |
| `521` | `2` | `135.1 / 135.4 (9)` | `144.9 / 145.1 (9)` | `138.7 / 138.8 (10M)` | `148.9 / 149.0 (9)` | `125.9 / 138.1b` | `138.7 / 152.5` | `222.4 / 230.8b` | `276.1b` (Rho) |
| `521` | `3` | `118.0 / 118.2 (8)` | `125.7 / 125.9 (7)` | `120.5 / 120.7 (8M)` | `128.9 / 129.1 (7)` | `107.5 / 118.2b` | `120.5 / 130.7` | `207.0 / 212.5b` | `249.4b` (GTD) |
| `1024` | `1` | `247.7 / 247.9 (18)` | `266.0 / 266.2 (17)` | `255.4 / 255.6 (19M)` | `274.8 / 274.9 (18)` | `242.7 / 263.3b` | `261.3 / 305.6DFS` | `373.9 / 390.5b` | `527.6b` (GLV $`\rho`$) |
| `1024` | `2` | `186.6 / 186.9 (13)` | `199.8 / 199.9 (12)` | `189.1 / 189.2 (14M)` | `203.0 / 203.1 (13)` | `175.0 / 191.8b` | `189.1 / 226.6DFS` | `318.6 / 329.1b` | `528.6b` (Rho) |
| `1024` | `3` | `160.4 / 160.6 (10)` | `171.0 / 171.2 (10)` | `161.3 / 161.6 (11M)` | `172.8 / 173.0 (10)` | `148.2 / 161.5b` | `161.3 / 195.1DFS` | `302.3 / 312.8b` | `474.9b` (GTD) |
| `2048` | `1` | `354.6 / 354.7 (25)` | `379.5 / 379.7 (23)` | `362.8 / 362.8 (27M)` | `389.3 / 389.3 (24)` | `349.1 / 377.2b` | `386.2DFS / 432.5DFS` | `580.4 / 597.1b` | `1040.6b` (GLV $`\rho`$) |
| `2048` | `2` | `262.8 / 263.1 (17)` | `280.6 / 280.7 (16)` | `263.2 / 263.3 (19M)` | `282.3 / 282.4 (18)` | `249.0 / 269.6b` | `277.4 / 315.0DFS` | `503.5 / 515.9b` | `1041.6b` (Rho) |
| `2048` | `3` | `222.8 / 223.0 (14)` | `237.3 / 237.4 (13)` | `221.1 / 221.3 (16M)` | `237.0 / 237.1 (14)` | `205.8 / 224.4b` | `228.6 / 265.9DFS` | `472.5 / 483.0b` | `932.1b` (GTD) |

*Note on Puzzle #140 & Reconciled $`\lvert G \rvert = 2^{256}`$ benchmarks (`Exp24` Part F.3): Row `n=140` above models a 140-bit prime curve; actual Bitcoin Puzzle #140 ($`p=256\mathrm{b}`$ `secp256k1`, $`W=2^{139}`$, 1D $`r=1`$ via GLV Minkowski wall) sits at **P2 Opt floor `~133.4b` (`d=11`)** vs. Kangaroo `82.1b`. Reconciled $`\lvert G \rvert = 2^{256}`$ benchmarks: Cypher Stack `~577.0b`, Kiltz $`E^4`$ baseline `274.2b` (comp-sum `228.1b`), Burkett `>267.5b`, Chai–Fan / bare Zhang `~234.0b`, v1.4.3 P3 Strict Upstream `205.8/214.5b`, Upgraded Kiltz $`E^4 + A_2`$ `189.6b` (`290x/col`), **GLV $`\rho`$`141.6b`**, v1.4.3 P2 Stress Cons `140.0b` (`139.7b` B, `d=9, s=20`), v1.4.3 P2 Stress Opt `129.8b` (`129.4b` B), v1.4.3 P1 Opt `123.3b` (`123.0b` B), Genus-2 P2 Cons `109.1b`, Genus-3 P2 Cons `96.6b` (`96.4b` B). Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser (`cscript` parity: `failCount=0`, `maxDiff_F1=0.0000b`, `maxDiff_F2=0.0000b`) to inspect itemized prefactors, toggle random-key Expected Dyadic ordering (`U10`), switch presets (`P1`/`P2`/`P3`/`v1.4.2`/`v1.4.1`/`v1.4`/`v1.3`/`v1.2`), select Stage-1 accounting (`S1A` vs. `S1M`), toggle the `512 MB` RAM Cap, and view the live `140..2048` graph.*

### Live Key Recovery Examples (`45/45` Verified Keys across `Exp22` & `Exp23`)

[`Exp23` Part D](experiments/beyond-ecdlp/Exp23_V13InnerUpgradesAndBarriers.cs) extends [`Exp22` Part H](experiments/beyond-ecdlp/Exp22_Riemann2sAndCyclotomic.cs) (`15/15` keys + `3/3` negative controls on $`E/\mathbb{F}_{43}, E/\mathbb{F}_{67}, E/\mathbb{F}_{79}`$) by scaling Theorem D + Mod-$`p`$-Safe `U8` Packed-Moment to larger prime-order curves $`E/\mathbb{F}_{1009}`$ ($`N=967`$) and $`E/\mathbb{F}_{3001}`$ ($`N=3079`$), recovering **30/30 live keys** (`20x` 2D + `10x` 4D `d=2, k=2` multi-block keys) and **2/2 outside-ball negative controls** (`maxErr = 9.28e-6`):

| Curve & Order | Regime | Sample Recovered Live Targets ($`Q = [k_{\mathrm{true}}]P`$, all $`[k_{\mathrm{rec}}]P == Q`$) | Pass Count |
| :--- | :--- | :--- | :--- |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 2D Packed (`L_pack`) | `k=568 -> (322,197)`, `425 -> (654,14)`, `282 -> (955,256)` (`v=(-4,-4)..(-4,-2)`) | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 2D Packed (`L_pack`) | `k=2184 -> (2475,2497)`, `1637 -> (902,1685)`, `1090 -> (403,179)` | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 4D `d=2, k=2, Y=5` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=852`, `L=(-6,-1) -> k=137` | **5/5** |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 4D `d=2, k=2, Y=7` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=1289`, `L=(-6,-1) -> k=539` | **5/5** |
| $`E/\mathbb{F}_{43,67,79}`$ | `Exp22` Part H | `E/F_43 (N=31)`, `E/F_67 (N=79)`, `E/F_79 (N=67)` (`maxRoundErr = 5.62e-7`) | **15/15** + `3/3` neg |

Additional verified live-curve solvers: **25/25** 2D GLV+Stange keys ([`Exp19`](experiments/beyond-ecdlp/Exp19_FirstMomentMultiSIAndGenus23.cs)), **12/12** 4D genus-2 keys (`Exp19`), and **10/10** 6D genus-3 keys ([`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs)). Reproduce all `31/31` `Exp24` v1.4.3 checks and 3-tier audits via:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 24
```

## Honest Scope & Verification Status

- **What Lean 4 proves:** All **219** declarations across **19** modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,296` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses (Theorem D, peak-$`B_{J^*}`$ vs. sequential RAM bounds, cyclotomic $`\Phi_R`$ annihilation up to $`\Phi_{7420738134810}`$, v1.3 `U7`–`U9`, v1.4–v1.4.2 reductions, plus v1.4.3 exact `1.00x` DC-split gradient identity, shared forward-NTT reuse count, single linear-combo + `y^2=x^7+1` 2-torsion collapse, and signed-balanced packing / buffer collapse / `31#,37#` primorials), 23 prime-curve barriers (`h=1, D_w^*=1` scoped to $`B \le 257`$), streaming/DFS space bounds, Kummer/Coble gate counts, and 3-tier finite-$`(n,d)`$ comparisons.
- **What remains external:** The upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett, deterministic zero-crossing certification for Tier-B hybrid homotopy at $`s \ge 16`$, and any speculative blind Stage-1 $`E^2`$ encoding (fenced out of v1.4.3 tables and obstructed by `Exp24`'s `100.0%` flat $`49\times 49`$ 2D DFT on $`E/\mathbb{F}_{1009}`$) remain outside the formalized Lean kernel.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp24 (v1.4.3 unconditional upgrades, GS20/GS30+lam1^2, Kiltz A2, U10, 8 barriers, & 3-tier tables)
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
