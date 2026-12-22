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

**BeyondECDLP v1.4.2** resolves both questions with **215 zero-`sorry` Lean 4 theorems** (19 modules), **24 self-contained C# verification suites** (`Exp1`–`Exp24`, with `Exp24` passing `25/25` v1.4.2 checks in `84.30 s` and **`45/45` end-to-end live prime-curve key recoveries** + `5/5` negative controls across `Exp22`–`Exp23`), and a modular pdfLaTeX manuscript (`v1.4.2` local source release; `paper.pdf` reflects the v1.2 CI build until push).

## What our results actually mean

- **Empirical vs. Analytic Boundary:**
  - **Measured Micro-Benchmarks:** Exact `320`-bit $`LDL^{\mathsf T}`$ Multi-$`S_I`$ Siegel Gram–Schmidt profiles measured through $`s=28`$ (`GS12..28`, `5.79 s`), **`45/45` live key recoveries** across $`E/\mathbb{F}_{43..3001}`$, Gaudry $`\mathbb{P}^3`$ / Coble $`\mathbb{P}^7`$ gate counts, $`\Phi_{30030}`$ 3-prime NTT in `0.345 s`, Kiltz $`A_2`$ column map (`289.9x/col`), `[A.4]` checks (`Herm err=4.28e-14`, `C_L=1.570<=2.1`, `2x half-inv=1.27e-14`, `z=0 self-sq=5.00e-16`), `[A.5]` v1.4.2 checks (`Sussman 3/4 WHT 0 err / 0.7708 ratio / maxGuard=+0.14b`, `2-step k=0,1 collapse <= 4.02e-15`, `explicit Role-2 primorial primes maxAvgGap=+0.0382b / maxWorst=+0.0717b`), and Stange EDS $`\Theta(m^2)`$ heights (`817.4b` on smooth lift at $`m=18`$).
  - **Analytic Finite-$`(n, d)`$ Tables:** Strict worst-case projections for $`n = 140..2048`$ combine measured inner/outer parameters under explicit Stage-1 assumptions, using itemized Stirling/ball, RNS, NTT-pad, and lift-tree prefactors (`18/18` Optimistic rows use measured `GS12..28`, retiring `0.96^{s-12}` through $`s=28`$). Random-key Expected-Time Dyadic ordering (`U10`, scoped to spatial $`[0, Y)^d`$ shifted-dyadic partitions—not telescoping Kiltz Appendix C Gaussian edge-smoothing strips) is reported separately from worst-case bounds.
- **Prime-curve $`c=2.000`$ persists, and `secp256k1` remains physically unbreakable:** Combining Theorem D, adaptive primorial conductors ($`\Phi_{210..6469693230}`$, up to `10.427x`), v1.3 inner/outer upgrades (`U7`–`U9`), v1.4 unconditional improvements (exact $`A_{2g}^{gd}`$ Voronoi-ball Stirling removal with optimal Poisson $`\lambda=1.0`$, 1-sided shifted dyadic $`[0, Y)`$, adaptive $`J \in \{0,4\}`$, top-level DC split, hub negation invariance + `3-Eis-Square`, and `GS28_SQ`), **v1.4.1's** seven unconditional hidden-work reductions (exact $`q_g`$ Poisson-dual ball period `M_fix` + Hermitian `0.5x` halving, Lorentzian–Dirichlet adaptive precision, `effBdir`-sized Role-2 CRT, additive Stage-1 accounting `S1A`, `z=0` self-square FWHT, `2x` half-coset central inversion, and half-integer union Chernoff with monotonic Tier-B fallback for $`s > 14`$), and **v1.4.2's** seven further unconditional reductions (2-step parity-coset collapse skipping $`k=0,1`$, Sussman $`\frac{3}{4}N\log_2 N + \frac{N}{4}`$ shift-adder WHT, partial-coordinate extraction + $`2g`$-D Kangaroo finish, spatial $`k_B=0`$ cell scan + `1` follow-up cell on disjoint boxes, exact explicit-prime Dirichlet gap retiring `+1.00b`, extended primorials up to $`R = 6{,}469{,}693{,}230`$, and odd block counts $`d`$), 23 formalized barriers (`9` v1.0–v1.2 + `6` v1.3 + `8` v1.4, incl. OpenAI Dec 19 BSD height wall, $`K`$-step staircase conservation, Cauchy–Schwarz Diophantine floor, Chebyshev/Remez blowup, Poincar\'e smooth-lift $`\Theta(n^2)`$ height, odd-cycle $`B=601`$ $`D_w^*=1`$ scope $`B\le 257`$, 140b GLV Minkowski wall, and `100.0%` flat $`49\times 49`$ blind DFT on $`E/\mathbb{F}_{1009}`$) hold $`c \ge 2.000`$ unbroken. Under v1.4.2 **Reviewer Stress-Test P2**, 256-bit Conservative (`d=9, s=20`) `secp256k1` sits at **$`140.2\text{–}140.5\mathrm{b}`$** (edging `1.1–1.4b` below **6-fold GLV $`\rho`$ (`141.6b`)** on paper conditional on Zhang's Stage-1 assumption and additive `S1A`; Optimistic `d=10, s=12` P2 sits at `129.9–130.3b`, Paper Optimistic P1 at `123.3–123.6b`, while Strict Upstream P3 `206.3–214.8b` and Upgraded Kiltz $`E^4 + A_2`$ `189.6b` remain $> 48\mathrm{b}$ above GLV $`\rho`$; all remain completely physically unbreakable). On 140b, $`g=1`$ tiers ($`\ge 87.7\mathrm{b}`$ on a 140-bit prime curve; actual $`p=256\mathrm{b}`$ Puzzle #140 floor $`\sim 133.4\mathrm{b}`$ via the GLV Minkowski wall) stay well above Kangaroo (`82.1b`). *Fenced Caveat:* Unbuilt blind Stage-1 $`E^2`$ directions remain strictly excluded from all v1.4.2 tables.
- **Genus-2 and Genus-3 Stress-Test wins ($`256\text{–}2048`$ bits):** Higher-rank $`\zeta_5`$ ($`g=2, c=\sqrt{2}`$) and $`\zeta_7`$ ($`g=3, c=\sqrt{4/3}`$) Jacobians widen their margins under v1.4.2 Reviewer Stress-Test P2—reaching **`103.3b` Opt / `110.4b` Cons** (`-32.1b` vs. Pollard $`\rho`$`142.6b`) in genus 2 and **`92.9b` Opt / `99.0b` Cons (`98.8b` Tier-B)** (`-30.6b` vs. GTD `129.6b`, $`\sim 16\text{ EB}`$ RAM) in genus 3 at $`\lvert J \rvert = 2^{256}`$, subject to Zhang's upstream Stage-1 hypothesis. Under a strict **`512 MB` RAM cap**, execution falls back cleanly to `U5` Tree-First or $`O(s^2)`$ Schur-Split DFS (`220.7b` at `521 g=1 Cons`, `320.0b` at `2048 g=2 Cons`).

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

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.4.2)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF (v1.2 CI)][pdf] · [Overview][preprint] · [TeX (v1.4.2)][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] | **Genus 1 (`secp256k1`):** $`L_q[1/2, \sqrt{6}]`$ / $`L_q[1/2, 2]`$; P1 Opt `123.3/123.6b`, **P2 Stress-Test** `129.9/130.3b` Opt (`d=10`) / `140.2/140.5b` Cons (`d=9`), Upgraded Kiltz $`E^4 + A_2`$ `189.6b`, P3 Strict `206.3/214.8b` (**GLV $`\rho`$: `141.6b`**)<br>**Genus 2 ($`y^2=x^5+a`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{2}]`$; P2 Stress `103.3–110.4b` at $`n=256`$ (`-32.1b` vs. $`\rho`$)<br>**Genus 3 ($`y^2=x^7+1`$):** $`L_{\lvert J \rvert}[1/2, \sqrt{4/3}]`$; P2 Stress `92.9–99.0b` (`98.8b` B) at $`n=256`$ (`-30.6b` vs. GTD `129.6b`) | [215 Lean 4 theorems (19 modules)](lean/beyond-ecdlp/)<br>[24 C# suites (`Exp1`–`Exp24` `25/25`, `45/45` live keys solved)](experiments/beyond-ecdlp/) |

### Concrete Cryptographic Size Comparison (`Exp24` v1.4.2 Strict Worst-Case 3-Tier Sensitivity & `n = 140..2048`)

| Bits $`n`$ | Genus $`g`$ | P1 Opt (B/A, $`d^*`$) | P1 Cons (B/A, $`d^*`$) | P2 Stress Opt (B/A, GS) | P2 Stress Cons (B/A) | P2+Shift (O/C) | P2 `<= 512 MB` (O/C) | P3 Strict Upst (O/C) | Baseline |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `140` | `1` | `92.1 / 92.6 (7)` | `99.7 / 100.0 (7)` | `98.3 / 98.7 (8M)` | `105.9 / 106.2 (7)` | `87.7 / 97.8b` | `98.3 / 105.9` | `164.9 / 172.6b` | `82.1b` (Kangaroo) |
| `140` | `2` | `76.4 / 76.8 (5)` | `82.0 / 82.3 (5)` | `80.4 / 80.8 (5M)` | `85.9 / 86.1 (5)` | `71.5 / 77.9b` | `80.4 / 85.9` | `132.7 / 139.1b` | `83.7b` (Rho) |
| `140` | `3` | `71.0 / 71.4 (4)` | `75.4 / 75.7 (4)` | `75.0 / 75.4 (4M)` | `79.2 / 79.5 (4)` | `67.0 / 71.6b` | `75.0 / 79.2` | `125.1 / 129.3b` | `76.3b` (GTD) |
| `256` | `1` | `123.3 / 123.6 (10)` | `133.4 / 133.7 (9)` | `129.9 / 130.3 (10M)` | `140.2 / 140.5 (9)` | `119.0 / 131.1b` | `129.9 / 140.9` | `206.3 / 214.8b` | `141.6b` (GLV $`\rho`$) |
| `256` | `2` | `98.9 / 99.3 (7)` | `105.9 / 106.1 (6)` | `103.3 / 103.4 (7M)` | `110.4 / 110.4 (6)` | `91.8 / 100.7b` | `103.3 / 110.4` | `160.0 / 168.7b` | `142.6b` (Rho) |
| `256` | `3` | `89.4 / 89.8 (6)` | `94.9 / 95.3 (5)` | `92.9 / 93.2 (6M)` | `98.8 / 99.0 (5)` | `83.1 / 90.1b` | `92.9 / 98.8` | `150.3 / 156.6b` | `129.6b` (GTD) |
| `384` | `1` | `151.0 / 151.1 (12)` | `163.0 / 163.1 (11)` | `158.0 / 158.2 (12M)` | `170.3 / 170.4 (11)` | `146.0 / 160.4b` | `158.0 / 177.3` | `236.6 / 253.5b` | `206.2b` (GLV $`\rho`$) |
| `384` | `2` | `118.4 / 118.7 (8)` | `127.1 / 127.3 (7)` | `122.6 / 123.0 (8M)` | `131.4 / 131.8 (8)` | `109.9 / 121.2b` | `122.6 / 131.9` | `188.2 / 196.2b` | `207.2b` (Rho) |
| `384` | `3` | `105.7 / 106.0 (7)` | `112.3 / 112.5 (6)` | `109.0 / 109.2 (7M)` | `115.8 / 116.1 (6)` | `96.8 / 105.2b` | `109.0 / 115.8` | `177.5 / 183.6b` | `187.7b` (GTD) |
| `521` | `1` | `175.8 / 176.1 (14)` | `189.5 / 189.7 (13)` | `183.1 / 183.3 (14M)` | `197.2 / 197.3 (13)` | `171.4 / 187.3b` | `183.1 / 220.7DFS` | `269.9 / 285.5b` | `275.1b` (GLV $`\rho`$) |
| `521` | `2` | `136.5 / 136.8 (9)` | `146.1 / 146.3 (9)` | `140.2 / 140.4 (10M)` | `150.2 / 150.3 (9)` | `127.2 / 139.6b` | `140.2 / 154.0` | `223.9 / 232.3b` | `276.1b` (Rho) |
| `521` | `3` | `120.4 / 120.6 (8)` | `128.1 / 128.3 (7)` | `123.1 / 123.4 (8M)` | `131.5 / 131.7 (8)` | `109.9 / 120.6b` | `123.1 / 133.2` | `209.7 / 215.5b` | `249.4b` (GTD) |
| `1024` | `1` | `248.1 / 248.3 (18)` | `266.4 / 266.5 (17)` | `255.9 / 256.0 (20M)` | `275.2 / 275.4 (18)` | `243.1 / 263.6b` | `266.1 / 308.6DFS` | `374.4 / 391.2b` | `527.6b` (GLV $`\rho`$) |
| `1024` | `2` | `188.0 / 188.3 (13)` | `200.9 / 201.0 (12)` | `190.4 / 190.5 (14M)` | `204.4 / 204.5 (12)` | `176.3 / 193.1b` | `190.8 / 230.8DFS` | `320.2 / 330.6b` | `528.6b` (Rho) |
| `1024` | `3` | `162.6 / 162.8 (10)` | `173.4 / 173.6 (10)` | `163.8 / 164.0 (12M)` | `175.3 / 175.4 (11)` | `150.4 / 163.6b` | `163.8 / 200.5DFS` | `304.8 / 315.4b` | `474.9b` (GTD) |
| `2048` | `1` | `355.1 / 355.2 (25)` | `379.8 / 379.9 (23)` | `363.2 / 363.2 (26M)` | `389.7 / 389.7 (24)` | `349.4 / 377.5b` | `390.4DFS / 436.4DFS` | `580.8 / 597.7b` | `1040.6b` (GLV $`\rho`$) |
| `2048` | `2` | `264.1 / 264.4 (18)` | `281.8 / 282.0 (16)` | `264.6 / 264.7 (19M)` | `283.8 / 283.8 (18)` | `250.4 / 270.9b` | `287.0DFS / 320.0DFS` | `505.1 / 517.5b` | `1041.6b` (Rho) |
| `2048` | `3` | `225.2 / 225.3 (14)` | `239.6 / 239.7 (13)` | `223.3 / 223.6 (16M)` | `239.5 / 239.6 (15)` | `208.1 / 226.6b` | `240.8 / 271.9DFS` | `475.2 / 485.6b` | `932.1b` (GTD) |

*Note on Puzzle #140 & Reconciled $`\lvert G \rvert = 2^{256}`$ benchmarks (`Exp24` Part F.3): Row `n=140` above models a 140-bit prime curve; actual Bitcoin Puzzle #140 ($`p=256\mathrm{b}`$ `secp256k1`, $`W=2^{139}`$, 1D $`r=1`$ via GLV Minkowski wall) sits at **P2 Opt floor `~133.4b` (`d=11`)** vs. Kangaroo `82.1b`. Reconciled $`\lvert G \rvert = 2^{256}`$ benchmarks: Cypher Stack `~577.0b`, Kiltz $`E^4`$ baseline `274.2b` (comp-sum `228.1b`), Burkett `>267.5b`, Chai–Fan / bare Zhang `~234.0b`, v1.4.2 P3 Strict Upstream `206.3/214.8b`, Upgraded Kiltz $`E^4 + A_2`$ `189.6b` (`290x/col`), **GLV $`\rho`$`141.6b`**, v1.4.2 P2 Stress Cons `140.5b` (`140.2b` B, `d=9, s=20`), v1.4.2 P2 Stress Opt `130.3b` (`129.9b` B), v1.4.2 P1 Opt `123.6b` (`123.3b` B), Genus-2 P2 Cons `110.4b`, Genus-3 P2 Cons `99.0b` (`98.8b` B). Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser (`cscript` parity: `failCount=0`, `F1_maxDiff=0.004977b`, `F2_maxDiff=0.049824b`) to inspect itemized prefactors, toggle random-key Expected Dyadic ordering (`U10`), switch presets (`P1`/`P2`/`P3`/`v1.4.1`/`v1.4`/`v1.3`/`v1.2`), select Stage-1 accounting (`S1A` vs. `S1M`), toggle the `512 MB` RAM Cap, and view the live `140..2048` graph.*

### Live Key Recovery Examples (`45/45` Verified Keys across `Exp22` & `Exp23`)

[`Exp23` Part D](experiments/beyond-ecdlp/Exp23_V13InnerUpgradesAndBarriers.cs) extends [`Exp22` Part H](experiments/beyond-ecdlp/Exp22_Riemann2sAndCyclotomic.cs) (`15/15` keys + `3/3` negative controls on $`E/\mathbb{F}_{43}, E/\mathbb{F}_{67}, E/\mathbb{F}_{79}`$) by scaling Theorem D + Mod-$`p`$-Safe `U8` Packed-Moment to larger prime-order curves $`E/\mathbb{F}_{1009}`$ ($`N=967`$) and $`E/\mathbb{F}_{3001}`$ ($`N=3079`$), recovering **30/30 live keys** (`20x` 2D + `10x` 4D `d=2, k=2` multi-block keys) and **2/2 outside-ball negative controls** (`maxErr = 9.28e-6`):

| Curve & Order | Regime | Sample Recovered Live Targets ($`Q = [k_{\mathrm{true}}]P`$, all $`[k_{\mathrm{rec}}]P == Q`$) | Pass Count |
| :--- | :--- | :--- | :--- |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 2D Packed (`L_pack`) | `k=568 -> (322,197)`, `425 -> (654,14)`, `282 -> (955,256)` (`v=(-4,-4)..(-4,-2)`) | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 2D Packed (`L_pack`) | `k=2184 -> (2475,2497)`, `1637 -> (902,1685)`, `1090 -> (403,179)` | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 4D `d=2, k=2, Y=5` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=852`, `L=(-6,-1) -> k=137` | **5/5** |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 4D `d=2, k=2, Y=7` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=1289`, `L=(-6,-1) -> k=539` | **5/5** |
| $`E/\mathbb{F}_{43,67,79}`$ | `Exp22` Part H | `E/F_43 (N=31)`, `E/F_67 (N=79)`, `E/F_79 (N=67)` (`maxRoundErr = 5.62e-7`) | **15/15** + `3/3` neg |

Additional verified live-curve solvers: **25/25** 2D GLV+Stange keys ([`Exp19`](experiments/beyond-ecdlp/Exp19_FirstMomentMultiSIAndGenus23.cs)), **12/12** 4D genus-2 keys (`Exp19`), and **10/10** 6D genus-3 keys ([`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs)). Reproduce all `25/25` `Exp24` v1.4.2 checks and 3-tier audits via:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 24
```

## Honest Scope & Verification Status

- **What Lean 4 proves:** All **215** declarations across **19** modules in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,296` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}`. They certify the algebraic identities, clock inequalities, Stage-2 collapses (Theorem D, peak-$`B_{J^*}`$ vs. sequential 3-buffer RAM bounds, cyclotomic $`\Phi_R`$ annihilation up to $`\Phi_{6469693230}`$, v1.3 `U7`–`U9`, v1.4 $`U_{10}`$ dyadic ordering / Exact $`A_2^{gd}`$ $`\lambda=1.0`$ / DC split / hub negation & `3-Eis-Square` / Kiltz $`A_2`$ column map, v1.4.1 `2x` central inversion / `z=0` self-square FWHT / Hermitian `0.5x` / `k=0` CRT modulus independence, and v1.4.2 2-step parity collapse / Sussman `3/4` shift-adder WHT / partial-coord extraction + spatial `kB=0` dominance), 23 prime-curve barriers (`h=1, D_w^*=1` scoped to $`B \le 257`$), streaming/DFS space bounds, Kummer/Coble gate counts, and 3-tier finite-$`(n,d)`$ comparisons.
- **What remains external:** The upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett, deterministic zero-crossing certification for Tier-B hybrid homotopy at $`s \ge 16`$, and any speculative blind Stage-1 $`E^2`$ encoding (fenced out of v1.4.2 tables and obstructed by `Exp24`'s `100.0%` flat $`49\times 49`$ 2D DFT on $`E/\mathbb{F}_{1009}`$) remain outside the formalized Lean kernel.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp24 (v1.4.2 unconditional upgrades, GS28, Kiltz A2, U10, 8 barriers, & 3-tier tables)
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
