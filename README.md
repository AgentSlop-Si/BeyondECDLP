<h1 align="center">BeyondECDLP</h1>

<p align="center">
  Eisenstein &amp; Cyclotomic Subexponential Discrete Logarithms: Machine-Verified Barriers on Prime Curves and Streaming Genus-2/3 Thresholds<br>
  <a href="CONTENTS.md">Papers</a> ·
  <a href="SOUNDNESS.md">Soundness</a> ·
  <a href="lean/">Lean 4</a> ·
  <a href="experiments/">Experiments</a> ·
  <a href="scripts/">Build guides</a> ·
  <a href="transcripts/">Transcripts</a>
</p>

## What problem does this project solve?

In late 2026, Zhang introduced a deterministic $`L_q[1/2, \sqrt{12}]`$ elliptic-curve discrete logarithm algorithm built on elliptic nets and Gaussian summation, alongside concurrent $`L_q[1/2, 2]`$ variants by Kiltz and Burkett (and recent BSD/height preprints). Asymptotic subexponential bounds carry large hidden exponents ($`2^{6s+1}`$), petabyte-scale tables ($`O(4^s)`$), and unquantified outer rounding penalties, leaving two urgent questions unanswered:

1. **Can algebraic acceleration break 256-bit prime curves such as Bitcoin's `secp256k1`**, once every exponential factor and outer constant is squeezed out?
2. **What happens on higher-genus hyperelliptic curves** equipped with higher-rank cyclotomic automorphisms (genus-2 $`y^2 = x^5 + a`$ and genus-3 $`y^2 = x^7 + a`$)?

**BeyondECDLP v1.7.0** separates three verification layers under an explicit [`SOUNDNESS.md`](SOUNDNESS.md) contract:

1. **Unconditional verified components, CM $`E^2`$ Stage-1 compression, & Five Obstructions ([`Exp26`](experiments/beyond-ecdlp/Exp26_CmE2SingleSumAndBarriers.cs) `4/4 PASS` & [`Exp27`](experiments/beyond-ecdlp/Exp27_BurkettEndToEndAndEsObstruction.cs) `6/6 PASS`):** **237 named user theorems** (**284 public locked theorems**, `905` local declarations across `22` submodules / `23` modules, `3,299` Lake jobs; zero-`sorry`, zero-axiom-escape, kernel-replayed via [`ReplayGlvNetFwht.lean`](lean/beyond-ecdlp/ReplayGlvNetFwht.lean) & locked via [`claims.lock`](lean/beyond-ecdlp/claims.lock)), `O(s \cdot 2^s)` streaming Theorem D Stage-2, and a pure-CPU CM $`E^2`$ Single-Sum + Burkett $`D=4\to 2\to 1`$ pipeline (`9` coords in `1` sum, `28/28` small CM + `5/5` 256-bit `secp256k1` 4D-LLL keys, `18/18` blind CPU keys across `Exp26`+`Exp27` + `2/2` neg controls, companion RTX 4060 Ti PTX GPU verifying `3/3` blind 16-bit keys on `E/F_54679` with `CPU==GPU exact=True`, exact $`3D/9D^2`$ formal doubling with `0` mismatches, `76` smooth $`E_S/\mathbb{F}_{79}`$ & `72` $`\mathbb{F}_{79^2}`$ $`S`$-fibers with `0` held-out errors). Live unaccelerated $`D_L(Z)`$ summation stays $`O(r)`$, and `Exp26`–`Exp27` isolate **Five Stage-1 Obstructions** (`b^4 >= 216.01b` / `b^3 >= 194.17b` / Voronoi `b^2 >= 172.23b` Burkett box-shrinking floors, Northcott $\hat h > 0$, $`E_S`$ distinct-denom / Bulgaru $`H \ge 4Y^6`$, Kiltz $`E^4`$ `6997.2b`, and Obstruction #5 cross-scalar order $\mathrm{ord}(g_{01}) \ge (p-1)/6 = 9113$ on $`E/\mathbb{F}_{54679}`$), leaving `secp256k1` **unbroken unconditionally**.
2. **Track A — Zero-Black-Box End-to-End Fused ([`Exp25`](experiments/beyond-ecdlp/Exp25_Stage1EndToEndFused.cs), `20/20 PASS in 4.52 s`):** Fuses Wu (`2612.03842v1`) Rank-4 CM $`E_S`$ Stage-1 + Theorem D Stage-2 (`310.48b` ops / `319.08b` bit-ops @ `49.0 GB`, `330.77b` @ `512 MB`, deterministic crossover `1,840b` vs. GLV $`\rho`$`141.62b`; companion RTX 4060 Ti GPU `10/10 PASS in 2.91 s`).
3. **Track B — Fenced Stage-1-Oracle-Conditional Reference ([`Exp24`](experiments/beyond-ecdlp/Exp24_V14UnconditionalUpgradesAndBarriers.cs), `31/31 PASS in 26.66 s`):** Stage-2 sensitivity assuming an unbuilt $`1\times`$-precision $`Y^4`$ Stage-1 oracle (`129.8b` Opt / `140.0b` Cons on `secp256k1`). All **27 self-contained C# suites** (`Exp1`–`Exp27`, **`68/68` live CPU keys + `8/8` GPU blind keys** across `Exp22`–`Exp27`, `+8/8` neg controls, checked by [`verify_all.ps1`](scripts/beyond-ecdlp/verify_all.ps1) with `6/6` killed C# mutants and `3/3` refused planted Lean faults) are CPU-portable (`paper.pdf` reflects the v1.2 CI build until push).

## What our results actually mean

- **Layer 1 & Five Stage-1 Obstructions (`Exp26`–`Exp27`) vs. Two-Track Boundary (Zero-Black-Box Track A vs. Stage-1-Oracle Track B):**
  - **CM $`E^2`$ Single-Sum & End-to-End Burkett (`Exp26`–`Exp27`):** On prime-order $`y^2=x^3+7`$ with $\gcd(r,p-1)=1$, Stage-1 compresses from $`E^4`$ (`81` coords, `6144` fiber, $`e_r`$ probes) to `9` coords in one $`E^2`$ sum (`28/28` small CM + `5/5` 256-bit `secp256k1` 4D-LLL, `18/18` blind CPU keys incl. `3/3` Burkett $`D=4\to 2\to 1`$ keys on $`E/\mathbb{F}_{43}`$ + `3/3` RTX 4060 Ti 16-bit GPU keys on `E/F_54679`, `0` mismatches on `3D/9D^2` formal doubling, $`76`$ $`E_S/\mathbb{F}_{79}`$ & $`72`$ $`\mathbb{F}_{79^2}`$ fibers). Five Stage-1 obstructions keep zero-oracle prime-field Stage-1 evaluators above Pollard $`\rho`$ at `256` bits (Burkett floors `>= 216.01b` (`b^4`, `c=3.6981`), `>= 194.17b` (`b^3`, `c=3.2947`), and Voronoi `>= 172.23b` (`b^2`, `c=2.8284`); plus Obstruction #5 cross-scalar order $\mathrm{ord}(g_{01}) \ge (p-1)/6 = 9113$ on $`E/\mathbb{F}_{54679}`$).
  - **Track A — Zero-Black-Box End-to-End Fused (`Exp25`):** Fuses Wu (`2612.03842v1`) Rank-4 CM Weierstrass Stage-1 on 1D $`E_S`$ directly with BeyondECDLP Theorem D ($`2^s`$ Riemann XOR-convolution) Stage-2 — zero external Stage-1 black boxes and zero CLT (`0/2401` mismatches on $`E/\mathbb{F}_{73}`$, `0/200` on $`E/\mathbb{F}_{1693}`$, `2/2` fused Nodal-Tate $`E_S \to`$ Theorem D $`\to S=1`$ probes, and **`5/5` blind 2-prime CRT keys recovered on $`E/\mathbb{F}_{1693}`$** + negative control; plus RTX 4060 Ti PTX GPU verification across `923,521` probes on $`E/\mathbb{F}_{220939}`$ and `4,194,304` Theorem D cosets). On 256-bit `secp256k1`, Track A reaches **`310.48b` ops / `319.08b` bit-ops (`49.0 GB` RAM)** (`330.77b` at `512 MB` cap), strictly beating Wu Det $`16^s`$ (`379.27b`) and Wu LV $`4^s`$ (`329.49b`) and cutting the deterministic crossover vs. Pollard $`\rho`$ from `2,400b` to **`1,840b` bit-ops / `1,872b` ops (`2,384b` @ `512 MB`)**, while remaining $> 177\mathrm{b}$ slower than **6-fold GLV $`\rho`$ (`141.62b`)**.
  - **External Audits (`Exp25` Part B):** Independent `BigInteger` audits confirm Bulgaru (`2612.02875v1`) Thms 3.2 (`1911.64b`), 3.3 (`570.70b` Voronoi / `234.73b` $\kappa=1$ seesaw floors), & 5.3 ($`H \ge 4Y^6`$), Zhang unit-step $\Omega_3/\Omega_5$ Galois traces ($\deg_S = 22$ / $137$), Khandaker (`2612.03686v1`: `6997.2b` unmodified Kiltz / `112.20b` Table 3 zero-Stage-1 oracle), and Cypher Stack (`709.15b`).
  - **Track B — Fenced Stage-1-Oracle-Conditional Reference (`Exp24`):** Evaluates itemized 3-tier `P1..P3` Stage-2 + outer sensitivity across $`n = 140..2048`$ **assuming a hypothetical $`1\times`$-precision $`Y^4`$ Stage-1 oracle** (`18/18` Optimistic rows use measured `320`-bit `GS12..30` profiles through $`s=30`$; random-key `U10` applies only to spatial shifted-dyadic $`[0, Y)`$ covers, never Kiltz Appendix C smoothing strips). Under **Reviewer Stress-Test P2**, 256-bit `secp256k1` sits at **`139.7–140.0b` Cons / `129.4–129.8b` Opt**, **P1 Opt** at `123.0–123.3b`, **P3** at `205.8–214.5b` (all physically unbreakable), and actual $`p=256\mathrm{b}`$ Puzzle #140 sits at `~133.4b >> 82.1b` Kangaroo. On **genus 2 ($`c=\sqrt{2}`$) & genus 3 ($`c=\sqrt{4/3}`$)**, Track B Stress-Test P2 reaches `101.5–109.1b` and `90.5–96.6b` at $`\lvert J \rvert = 2^{256}`$, explicitly conditional on Zhang's Stage-1 hypothesis and resolving Bulgaru (`2612.02875v1` Sec 7.2)'s three-nodal Siegel-theta obstruction on maximally degenerate genus-2 curves. *Fenced Caveat:* Unbuilt blind Stage-1 $`E^2`$ directions remain strictly excluded.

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

### Subexponential Discrete Logarithms (`beyond-ecdlp`, v1.7.0)

| Preprint | Asymptotic Constant &amp; Scope | Lean 4 &amp; Verification |
| :--- | :--- | :--- |
| **Eisenstein and Cyclotomic Subexponential Discrete Logarithms**<br>[PDF (v1.2 CI)][pdf] · [Overview][preprint] · [TeX (v1.7.0)][tex] · [Hexagon ZIP][zip] · [Proof guide][guide] · [Cost guide][cost] · [Soundness][sound] | **Unconditional Compression (`Exp26`–`Exp27`):** CM $`E^2`$ Single Sum (`9` coords, 1 sum, `0` $`e_r`$) + end-to-end Burkett $`b=3`$ ($`D=4\to 2\to 1`$) formal doubling + **Five Stage-1 Obstructions** (Burkett floors `>= 216.01b / 194.17b / 172.23b`, Northcott, $`E_S`$ / Bulgaru $`H \ge 4Y^6`$, Kiltz `6997.2b`, Obstruction #5 $\mathrm{ord}(g_{01}) \ge (p-1)/6 = 9113$)<br>**Track A (Zero-Black-Box Fused `Exp25`):** Wu Rank-4 CM $`E_S`$ Stage-1 + Theorem D Stage-2 reaches **`310.48b` ops / `319.08b` bit-ops (`49.0 GB`)** on `secp256k1` (`330.77b` @ `512 MB`, crossover **`1,840b` bit-ops / `1,872b` ops** vs. **GLV $`\rho`$`141.62b`**)<br>**Track B (Fenced Stage-1-Oracle Reference `Exp24`):** P1 Opt `123.0/123.3b`, P2 Stress `129.4/129.8b` Opt / `139.7/140.0b` Cons, P3 `205.8/214.5b` (hypothetical $`Y^4`$ oracle); Genus 2 (`101.5–109.1b`) &amp; Genus 3 (`90.5–96.6b`) conditional on Bulgaru Sec 7.2 | [237 named / 284 locked Lean 4 theorems (22 submodules)](lean/beyond-ecdlp/)<br>[27 C# suites (`Exp27` `6/6`, `Exp26` `4/4`, `Exp25` `20/20`, `Exp24` `31/31`, `68/68` CPU + `8/8` GPU keys, `6/6` mutants killed)](experiments/beyond-ecdlp/) |

### Track A: Zero-Black-Box End-to-End Fused Scoreboard (`Exp25` Part C, 100% Deterministic)

| Bits $`n`$ | Wu $`16^s`$ Det | Wu $`4^s`$ LV | Fused Ops (100% Det) | Fused BitOps (100% Det) | `512 MB` Cap | GLV-$`\rho`$ | Working RAM (cap) | $`(d^*, s^*, J^*, p)`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `140` | `280.62b` | `241.78b` | **`226.59b`** | **`234.53b`** | `234.53b` | `82.75b` | `496.0 MB` | `(9, 22, 4, 0)` |
| `256` | `379.27b` | `330.42b` | **`310.48b`** | **`319.08b`** | `330.77b` | `141.62b` | `49.0 GB` | `(12, 28, 4, 0)` |
| `384` | `465.46b` | `408.32b` | **`384.05b`** | **`393.11b`** | `421.75b` | `206.20b` | `1.0 TB` | `(14, 32, 4, 0)` |
| `521` | `543.31b` | `479.18b` | **`451.45b`** | **`460.88b`** | `502.91b` | `275.15b` | `21.8 TB` | `(16, 36, 5, 0)` |
| `768` | `662.64b` | `587.70b` | **`554.26b`** | **`564.17b`** | `628.63b` | `399.20b` | `1.9 PB` | `(19, 42, 5, 0)` |
| `1024` | `768.35b` | `683.93b` | **`647.29b`** | **`657.58b`** | `744.85b` | `527.62b` | `9.8 PB` | `(20, 44, 5, 0)` |
| `1536` | `947.40b` | `847.30b` | **`821.63b`** | **`832.45b`** | `937.38b` | `784.20b` | `28.3 PB` | `(21, 46, 5, 1)` |
| `2048` | `1099.77b` | `986.55b` | **`986.51b`** | **`997.71b`** | `1107.57b` | `1040.62b` | `18.4 PB` | `(24, 52, 6, 8)` |

*Deterministic Crossovers vs. Pollard $`\rho`$: Fused Ops (`32 PiB` / Unlim vs. $`2^{n/2}`$) `= 1,872b / 1,680b` (vs. Wu Det `2,400b`, LV `1,920b`); Fused BitOps (`32 PiB` / Unlim vs. GLV-$`\rho`$) `= 1,840b / 1,664b`; `512 MB` Desktop vs. GLV-$`\rho`$ `= 2,384b`.*

### Track B: Fenced Stage-1-Oracle-Conditional Reference (`Exp24` `P1..P3`, `n = 140..2048`)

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

*Note on Puzzle #140 & Reconciled $`\lvert G \rvert = 2^{256}`$ benchmarks (`Exp26`–`Exp27`, `Exp25` Part C.3, & `Exp24` Part F.3): Track A Zero-Black-Box ladder at $`\lvert G \rvert = 2^{256}`$: Unmodified Kiltz $`E^4`$ (Khandaker) `6997.2b` > Bulgaru Thm 3.2 Chai–Fan `1911.6b` (`1878.1b` at $`h_0=9`$) > Cypher Stack `709.15b` > Bulgaru Thm 3.3 seesaw floor `>= 570.70b` Voronoi (`>= 234.73b` $\kappa=1$) > Wu Det $`16^s`$ `379.27b` / LV $`4^s`$ `329.49b` > **Fused Wu Stage-1 + v1.5 Thm-D Stage-2 `310.48b` ops / `319.08b` bit-ops (`49.0 GB`, `330.77b` @ `512 MB`)** > CM $`E^2`$ + Burkett prime-field floors `>= 216.01b` (`b^4`) / `194.17b` (`b^3`) / `172.23b` (`b^2` Voronoi) (`>= 2^{108.2} B` RAM, $`c \ge 3.70`$) > Semaev $`f_4`$ Fröberg heuristic `170.7b` > **GLV $`\rho`$`141.62b`** (real-world `secp256k1` remains unbroken unconditionally). Fenced Track B Stage-1-Oracle Reference: P3 Strict `205.8/214.5b`, Upgraded Kiltz $`E^4 + A_2`$ `189.6b`, P2 Cons `140.0b`, P2 Opt `129.8b`, P1 Opt `123.3b`, Khandaker Table 3 `112.20b` ops, Genus-2 P2 Cons `109.1b`, Genus-3 P2 Cons `96.6b` (genus-2/3 conditional on resolving Bulgaru Sec 7.2). Open [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) locally in any browser (`cscript` parity: `FAIL_COUNT=0`) to inspect both Track A and Track B.*

### Live Key Recovery Examples (`68/68` CPU Verified Keys across `Exp22`–`Exp27`, + `8/8` GPU PTX)

[`Exp27`](experiments/beyond-ecdlp/Exp27_BurkettEndToEndAndEsObstruction.cs) adds **3/3 blind Burkett Sec. 4.1 (`b=3, H_b=2`, `D=4->2->1`) CM $`E^2`$ keys** on $`E/\mathbb{F}_{43}`$ (`+1/1` neg control), and [`Exp26`](experiments/beyond-ecdlp/Exp26_CmE2SingleSumAndBarriers.cs) adds **15/15 blind CM $`E^2`$ Single-Sum CPU keys** (`5/5` each on $`E/\mathbb{F}_{43,67,79}`$ + `1/1` neg control; companion scratch RTX 4060 Ti PTX GPU verifying `3/3` blind 16-bit keys on $`E/\mathbb{F}_{54679}`$, plus `28/28` small CM + `5/5` random 256-bit `secp256k1` 4D-LLL recoveries from $(\rho_1,\rho_2) \bmod p$ with zero $e_r$ probes). Together with [`Exp25`](experiments/beyond-ecdlp/Exp25_Stage1EndToEndFused.cs) (**5/5 blind 2-prime CRT Stage-1+Stage-2 keys** on $`E/\mathbb{F}_{1693}`$, `+1/1` neg control, + GPU `5/5` on $`E/\mathbb{F}_{220939}`$) and [`Exp23`](experiments/beyond-ecdlp/Exp23_V13InnerUpgradesAndBarriers.cs) + [`Exp22`](experiments/beyond-ecdlp/Exp22_Riemann2sAndCyclotomic.cs) (`45/45` Stage-2 keys + `5/5` neg controls), total verified live prime-curve recoveries reach **68/68 CPU** and **8/8 GPU** (`+8/8` neg controls):

| Curve & Order | Regime | Sample Recovered Live Targets ($`Q = [k_{\mathrm{true}}]P`$, all $`[k_{\mathrm{rec}}]P == Q`$) | Pass Count |
| :--- | :--- | :--- | :--- |
| $`E/\mathbb{F}_{43}`$ | Blind Burkett $`b=3`$, $`D=4\to 2\to 1`$ (`Exp27`) | `3/3` blind factored $`K_D^{(E)} \times K_D^{(E)}`$ (`k* in {3,7,11}`, unshifted `V_4/V_2`) | **3/3** + `1/1` neg |
| $`E/\mathbb{F}_{43,67,79}`$ & `secp256k1` | Blind CM $`E^2`$ Single Sum (`Exp26`) | `15/15` blind $`D_L(Z)\in R^9`$ CPU (`k=3,7,11,17,23`) + `28/28` small & `5/5` 256b `secp256k1` 4D-LLL | **15/15** (+33 4D-LLL) + `1/1` neg |
| $`E/\mathbb{F}_{54679}`$ (`RTX 4060 Ti` GPU) | Blind CM $`E^2`$ Single Sum (local GPU) | `r=54277`, $`b=7`$ non-QR (`CPU==GPU exact=True`), blind `16`-bit keys in `2.83 s` | **3/3** |
| $`E/\mathbb{F}_{1693}`$ ($`\lvert E \rvert=1729`$) | Blind 2-Prime CRT (`Exp25`) | `ell=19, r=7,13` ($`y^2=x^3+7`$, zero secret in solver): `x_rec = 2, 5, 7, 11, 16` | **5/5** + `1/1` neg |
| $`E/\mathbb{F}_{220939}`$ (`RTX 4060 Ti` GPU) | Blind 2-Prime CRT (`Exp25_GpuPtx`) | `ell=61, r=13,31` (`923,521` GPU probes/key in `16.43 ms`): `x_rec = 5, 17, 29, 43, 55` | **5/5** + `1/1` neg |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 2D Packed (`L_pack`) | `k=568 -> (322,197)`, `425 -> (654,14)`, `282 -> (955,256)` (`v=(-4,-4)..(-4,-2)`) | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 2D Packed (`L_pack`) | `k=2184 -> (2475,2497)`, `1637 -> (902,1685)`, `1090 -> (403,179)` | **10/10** + `1/1` neg |
| $`E/\mathbb{F}_{1009}`$ ($`N=967`$) | 4D `d=2, k=2, Y=5` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=852`, `L=(-6,-1) -> k=137` | **5/5** |
| $`E/\mathbb{F}_{3001}`$ ($`N=3079`$) | 4D `d=2, k=2, Y=7` | `L=(-6,-6) -> v=(-1,-1,-1,-1) -> k=1289`, `L=(-6,-1) -> k=539` | **5/5** |
| $`E/\mathbb{F}_{43,67,79}`$ | `Exp22` Part H | `E/F_43 (N=31)`, `E/F_67 (N=79)`, `E/F_79 (N=67)` (`maxRoundErr = 5.62e-7`) | **15/15** + `3/3` neg |

Additional verified live-curve solvers: **25/25** 2D GLV+Stange keys ([`Exp19`](experiments/beyond-ecdlp/Exp19_FirstMomentMultiSIAndGenus23.cs)), **12/12** 4D genus-2 keys (`Exp19`), and **10/10** 6D genus-3 keys ([`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs)). Reproduce `Exp27` (or `Exp26` / `Exp25`, or run the full verification suite via [`verify_all.ps1`](scripts/beyond-ecdlp/verify_all.ps1)) via:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 27
.\scripts\beyond-ecdlp\verify_all.ps1
```

## Honest Scope & Verification Status

- **What Lean 4 proves:** All **237 named user theorems** (**284 public locked theorems**, `905` local declarations across **22 submodules / 23 modules**) in [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/README.md) compile under Lean 4.34.1 (`3,299` jobs, zero warnings) with zero `sorry` and depend exclusively on `{propext, Classical.choice, Quot.sound}` — guarded by [`SOUNDNESS.md`](SOUNDNESS.md), [`ScanGlvNetFwht.lean`](lean/beyond-ecdlp/ScanGlvNetFwht.lean) (`audit` & [`claims.lock`](lean/beyond-ecdlp/claims.lock)), and from-scratch kernel replay via [`ReplayGlvNetFwht.lean`](lean/beyond-ecdlp/ReplayGlvNetFwht.lean). They certify the algebraic identities, clock inequalities, Stage-2 collapses (Theorem D, peak-$`B_{J^*}`$ vs. sequential RAM bounds, cyclotomic $`\Phi_R`$ annihilation up to $`\Phi_{7420738134810}`$, v1.3 `U7`–`U9`, v1.4–v1.4.3 reductions), v1.5.0 Wu Rank-4 $`E_S`$ factorization & Bulgaru Thm 3.2/5.3 + Track A dominance theorems ([`Stage1WuWeierstrassAndAudit.lean`](lean/beyond-ecdlp/GlvNetFwht/Stage1WuWeierstrassAndAudit.lean)), v1.6.0 CM $`E^2`$ compression & Stage-1 walls ([`CmE2SingleSumAndStage1Walls.lean`](lean/beyond-ecdlp/GlvNetFwht/CmE2SingleSumAndStage1Walls.lean)), v1.7.0 Burkett Voronoi corner bounds, $`b=3`$ sign identity, $`b^4/b^3/b^2`$ equilibria, 2D cross-scalar parallelogram law, $`\mathbb{Z}_2^2`$-Galois $`E_S`$ descent, & 5 Stage-1 obstructions ([`BurkettEndToEndAndEsObstruction.lean`](lean/beyond-ecdlp/GlvNetFwht/BurkettEndToEndAndEsObstruction.lean)), 23 prime-curve barriers (`h=1, D_w^*=1` scoped to $`B \le 257`$), streaming/DFS space bounds, Kummer/Coble gate counts, and 3-tier finite-$`(n,d)`$ comparisons.
- **What remains external:** Subexponential evaluation of the compressed CM $`E^2`$ single sum $`D_L(Z)`$ without encountering the **Five Stage-1 Obstructions** (`Exp26`–`Exp27`: Burkett box-shrinking `>= 216.01b` / `194.17b` / `172.23b`, Northcott $\hat h > 0$, $`E_S`$ distinct-denominator / Bulgaru $`H \ge 4Y^6`$, Kiltz $`E^4`$ moduli blowup, and Obstruction #5 cross-scalar order $\mathrm{ord}(g_{01}) \ge (p-1)/6 = 9113$), the upstream single-tape Turing-machine reductions of Zhang, Kiltz, Burkett, and Wu, deterministic zero-crossing certification for Tier-B hybrid homotopy at $`s \ge 16`$, speculative unbuilt Stage-1 oracles (strictly excluded from unconditional claims), and resolving Bulgaru (`2612.02875v1` Sec 7.2)'s three-nodal Siegel-theta obstruction on maximally degenerate genus-2 curves remain outside the formalized Lean kernel.
- *Provenance:* Daniyar Kuttymbek set the research objective, guided the cryptanalytic targets, and checked the headline claims. AI models contributed substantially to the algebraic derivations, Lean 4 formalization, C# experiments, and manuscript drafting. Independent review is welcome. See [`transcripts/`](transcripts/) for the redacted development log.

## Reproduction

Run `make list` on Linux/macOS or use the [reproduction guide](scripts/beyond-ecdlp/README.md) on Windows:

```powershell
# Verify the Hexagon pdfLaTeX source bundle and SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Compile and run Exp27 / Exp26 / Exp25, or run the full verification & mutation suite
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 27
.\scripts\beyond-ecdlp\verify_all.ps1
```

To check the Lean 4 proofs (`leanprover/lean4:v4.34.1`):

```bash
cd lean/beyond-ecdlp
lake build GlvNetFwht
lake env lean audit_glvnet_axioms.lean
lake env lean --run ScanGlvNetFwht.lean -- audit GlvNetFwht
lake env lean --run ScanGlvNetFwht.lean -- lock-check GlvNetFwht claims.lock
lake env lean --run ReplayGlvNetFwht.lean
```

---

[Contents](CONTENTS.md) · [Soundness](SOUNDNESS.md) · [Version history](history.md) · [Transcripts](transcripts/) · [Licenses](LICENSE)

[pdf]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/paper.pdf
[preprint]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md
[tex]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/build/main.tex
[zip]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/hexagon-source.zip
[guide]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/proof-guide.md
[cost]: preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html
[sound]: SOUNDNESS.md
