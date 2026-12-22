# Experimental Suites (`Exp1`–`Exp27`)

[Main overview](../../README.md) · [Preprint](../../preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md) · [Lean 4 proofs](../../lean/beyond-ecdlp/README.md) · [Full logged results (`RESULTS.md`)](RESULTS.md)

Every `Exp*.cs` file is a standalone single-file C# test suite requiring only the .NET Framework compiler (`csc.exe`) or Mono and `System.Numerics.dll`. Together they stress-test every algebraic identity, numerical stabilization trick, barrier counterexample, streaming memory reduction, and finite-size bit-op/RAM budget reported in the paper.

## Suites by Milestone

### 1. GLV Homogeneity, FWHT/NTT Acceleration, and Eisenstein Shells (`Exp1`–`Exp6`)
- [`Exp1_GlvEllipticNet.cs`](Exp1_GlvEllipticNet.cs) — Verifies $`\mathbb{Z}[\omega]`$ elliptic-net homogeneity and two-chain $`\Omega_{\mathrm{GLV}}`$ ($`L_q[1/2, \sqrt{6}]`$), plus 7/7 live 2D GLV DLP recoveries.
- [`Exp2_GaussianFwhtRns.cs`](Exp2_GaussianFwhtRns.cs) — XOR-convolution FWHT, Half-Translate $`\rho`$-Collapse (`Theorem A & B`), and 30-bit RNS–CRT stabilization (`2^{6s+1} -> O(2^{3s})`).
- [`Exp3_EisensteinShells.cs`](Exp3_EisensteinShells.cs) — Eisenstein $`3B^2`$ valence ($`0.5625\times`$), exact $`\mathbb{Q}`$ minimal shell radii $`H_{\min}(B,h)`$ ($`h=1,2,3`$), and $`3 \nmid B`$ integer weights ($`D_w = 1`$).
- [`Exp4_RankAndNttLift.cs`](Exp4_RankAndNttLift.cs) — Shell coupling rank $`\le h_1`$ decoupling and Stage-1 RNS–NTT Newton inversion / Hensel interpolation ($`868.7\times`$ speedup).
- [`Exp5_MacroAttack.cs`](Exp5_MacroAttack.cs) — Macro-block nodal rank audit, smooth-$`\ell`$ CRT splitting, and Witt-isotropic Poisson dimension halving.
- [`Exp6_DeepShellsAndD1.cs`](Exp6_DeepShellsAndD1.cs) — Exhaustive 59-case SNF/HNF minimal-shell sweep ($`h=1..6`$), settling the $`h \sim \sqrt{n}`$ discrete shell asymptotic growth.

### 2. Witt Cutoffs, Sign Problem, MPS Entanglement, and Hypercube Polarization (`Exp7`–`Exp10`)
- [`Exp7_HybridWittLadder.cs`](Exp7_HybridWittLadder.cs) — Proves exact `Witt beats 8^s iff m <= 31` boundary and hybrid Stage-2 tree benchmarks.
- [`Exp8_SmoothModulusAttack.cs`](Exp8_SmoothModulusAttack.cs) — Smooth-modulus coset conservation ($`q^{2r}(2m')^r=(2m)^r`$), Word-RAM $`O(N)`$ WHT accounting, and Theorem B's $`2^s`$-frequency wall.
- [`Exp9_Frontier2ABC.cs`](Exp9_Frontier2ABC.cs) — Exponential Monte Carlo sign-problem wall, Tate MPS entanglement barrier, and discrete shell interval comparisons.
- [`Exp10_PolarizationAndGls.cs`](Exp10_PolarizationAndGls.cs) — Theorem C hypercube polarization (`8^s -> (2s+1)4^s`), 4D $`\mathbb{F}_{p^2}`$ GLS nets, and $`(\log_2 L)^d`$ corner obstructions.

### 3. Theorem C+, Siegel Reduction, Radial Filtering, and $`c=2`$ Barriers (`Exp11`–`Exp14`)
- [`Exp11_RadialWeilAndAmortizedC.cs`](Exp11_RadialWeilAndAmortizedC.cs) — Theorem C+ (`(s+1)4^s`), radial sphere/ball isolation (`1557x`), and the $`\Omega(p-1)`$ Weil-restriction degree wall.
- [`Exp12_SiegelAndPlateau.cs`](Exp12_SiegelAndPlateau.cs) — $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ `SiegelReduce` (`rho_sign: 4.28e9 -> 1.012`), 3-zone padded plateau filtering, and Voronoi $`\pi_Y = 3+\omega`$ radix.
- [`Exp13_RadialPlateauAndBkzSiegel.cs`](Exp13_RadialPlateauAndBkzSiegel.cs) — Multi-coordinate radial plateau (`ScheduleTwo`, $`c=2.000`$), `J=0` ladder elimination, and Bernstein/Lagrange 4-square bandwidth floors.
- [`Exp14_SiegelKleinAndAnisotropic.cs`](Exp14_SiegelKleinAndAnisotropic.cs) — Siegel–Klein importance sampling ($`2^{2b}`$ wall), Schur-Split dominance, Hankel complex-damped barrier, and Parseval sparsity walls.

### 4. Streaming RAM, Block-Arrow Stars, and Zero-Omission Prime-Curve Budgets (`Exp15`–`Exp17`)
- [`Exp15_SpaceCollapseAndAlgebraicFilters.cs`](Exp15_SpaceCollapseAndAlgebraicFilters.cs) — Tree-First $`O(2^s)`$ streaming (`32 GB -> 3.06 MB`), Schur-Split DFS (`<64 KB`), $`O(1)`$ Hensel–Lagrange (`24 B`), and Runge / CP-rank walls.
- [`Exp16_BlockArrowAndNodeBatch.cs`](Exp16_BlockArrowAndNodeBatch.cs) — Tate $`\Theta(m^2)`$ node degree, Block-Arrow Partial Siegel star decoupling ($`0`$ cross-branch fill-in), and `Primal` crossovers.
- [`Exp17_GenuineHubAndSeparableRank4.cs`](Exp17_GenuineHubAndSeparableRank4.cs) — Genuine Tate matrix hub-coset audits, zero-omission `secp256k1` budgets, quartic incidence $`\Omega(p^{1/3})`$ wall, and genus-2 $`\zeta_5`$ rank-4 $`m^2`$ scaling.

### 5. First-Moment Extraction, Kiltz/Burkett Audits, Genus-2/3 Solvers, Gated v1.2–v1.4.3 Upgrades, Track A Fusion, CM $`E^2`$ Single Sum, & Obstruction #5 (`Exp18`–`Exp27`)
- [`Exp18_ShellElimAndGenus2Net.cs`](Exp18_ShellElimAndGenus2Net.cs) — `l_nu` / $`g=0`$ macro shrink, shell-elimination dichotomy, and live genus-2 cleared 4-chain Kummer indicators.
- [`Exp19_FirstMomentMultiSIAndGenus23.cs`](Exp19_FirstMomentMultiSIAndGenus23.cs) — Single-pass symplectic first-moment gradient extraction (`25/25` solved), Multi-$`S_I`$ ellipsoid boosts, codimension-2 $`\Theta`$-isolation (`12/12` genus-2 DLP), and Kiltz/Burkett audits.
- [`Exp20_Genus23MacroCobleAndSpace.cs`](Exp20_Genus23MacroCobleAndSpace.cs) — Exact $`S_{\mathrm{macro}}`$ dichotomy and live genus-3 Mumford/Coble 6-chain indicator + codimension-3 $`\Theta`$-isolation (`10/10` 6D genus-3 DLP).
- [`Exp21_KummerCobleGatesAndDOpt.cs`](Exp21_KummerCobleGatesAndDOpt.cs) — Instrumented Gaudry $`\mathbb{P}^3`$ ($`H_4`$) & Coble $`\mathbb{P}^7`$ ($`H_8`$) op counts, itemized $`g=0`$ $`\mathrm{outerC}_{\mathrm{exact}}`$, and unified finite-$`(n,d)`$ Master Table (`7/7 checks PASSED in 0.06 s`).
- [`Exp22_Riemann2sAndCyclotomic.cs`](Exp22_Riemann2sAndCyclotomic.cs) — One-by-one gated ablation of $`\Phi_{210}`$ character annihilation (`8.75x`), Dirichlet/Chernoff $`\rho^*=1.50`$ add-only FWHT, rejected odd-$`Y^*`$ & post-HKZ controls, Cayley-optimal Reused-FWHT, Theorem D length-$`2^s`$ Riemann convolution/gradient duplication, Peak-$`B_{J^*}`$ RAM + `512 MB` cap audit, & `15/15` end-to-end live key recoveries (`16/16 checks PASSED in 4.59 s`).
- [`Exp23_V13InnerUpgradesAndBarriers.cs`](Exp23_V13InnerUpgradesAndBarriers.cs) — Full v1.3 suite (`18/18 checks PASSED in 124.72 s`): `U7a`/`U7b`, Exact Hexagonal $`A_2^{gd}`$ Chernoff (`0.50n` tail) & `320`-bit Multi-$`S_I`$ (`GS12..22`), `U8` Mod-$`p`$-safe Packed-Moment, `U9` Mixed-Radix, **`30/30` live keys** on $`E/\mathbb{F}_{1009}`$ & $`E/\mathbb{F}_{3001}`$ + `2/2` neg controls, 6 verified barriers, & itemized 3-tier sensitivity.
- [`Exp24_V14UnconditionalUpgradesAndBarriers.cs`](Exp24_V14UnconditionalUpgradesAndBarriers.cs) — Full v1.4 / v1.4.1 / v1.4.2 / v1.4.3 suite (`31/31 checks PASSED in 26.66 s`, strictly Category A+B): adds `[A.6]` v1.4.3 full-pipeline reductions (exact `1.00x` complex DC-split retiring the `0.75` heuristic on both $`\theta`$ and $`G`$, shared forward-NTT reuse cutting transforms to $`\frac{4}{3}(1+k_B)`$, single linear-combo + `y^2=x^7+1` `(-1,0)` 2-torsion collapsing `isoFactor` to `3`, signed-balanced `Y+1` packing + optimal `c*` Kangaroo balancing + `U8` packed-moment fix, live `GS20_SQ`/`GS30_SQ` + $`\lambda_1^2`$ anchors across `GS12..30` in `18.57 s` + `1`/`2`-buffer RAM collapse + RAM-aware $`J^*`$, and `31#/37#` primorials + expanded $`\rho^*`$ grid) alongside `[A.5]` v1.4.2, `[A.4]` v1.4.1, 1-sided shifted dyadic $`[0, Y)`$, `U10` expected ordering, Kiltz $`E^4 + A_2`$ (`289.9x/col`, `274.2b -> 189.6b`), exact $`A_{2g}^{gd}`$ ball + $`\lambda=1.0`$, $`\Phi_{2310..7420738134810}`$, DC split, hub negation + `3-Eis-Square`, 8 barriers (`E.1`–`E.8`), & v1.4.3 strict worst-case 3-tier tables (`18/18` Opt rows `[M]` $`s \le 30`$).
- [`Exp25_Stage1EndToEndFused.cs`](Exp25_Stage1EndToEndFused.cs) — Full v1.5.0 blind zero-black-box Stage-1 + Stage-2 suite (`20/20 checks PASSED in 4.52 s`, CPU-portable for reviewers; local RTX 4060 Ti PTX GPU verification passed `10/10` in `2.91 s`): blind Wu (`2612.03842v1`) Rank-4 CM $`E_S`$ Stage-1 (`0/2401` on $`E/\mathbb{F}_{73}`$, `0/200` on $`E/\mathbb{F}_{1693}`$, `5/5` Eq.(7) Tate derivatives, `5/5` nodal polynomiality), `2/2` live fused Nodal-Tate $`E_S \to`$ Cyclotomic CRT + Theorem D $`2^s`$ FWHT $`\to S=1`$, `5/5` blind 2-prime CRT key recoveries on $`E/\mathbb{F}_{1693}`$ (+ neg controls), Zhang unit-step $\Omega_3/\Omega_5$ Galois traces (`deg_S=22 / 137`), independent Bulgaru (`2612.02875v1`) Thm 3.2/3.3/5.3 & Sec 7.2 audit, Track A Zero-Black-Box scoreboard (`310.48b` ops / `319.08b` bit-ops @ `49.0 GB` on `secp256k1`, crossovers `1840b / 1872b / 2384b`), and Track A vs. Track B $`2^{256}`$ reconciliation.
- [`Exp26_CmE2SingleSumAndBarriers.cs`](Exp26_CmE2SingleSumAndBarriers.cs) — Pure-CPU v1.6.0 CM $`E^2`$ Single-Sum Stage-1 compression, $`3D/9D^2`$ Riemann–Roch formal doubling, & four Stage-1 obstructions suite (`4/4 checks PASSED in 5.02 s`; zero unbuilt cost projections): `28/28` small CM + `5/5` 256-bit `secp256k1` 4D-LLL recoveries from $(\rho_1,\rho_2)\bmod p$ (`0` $`e_r`$ probes), `15/15` blind single-sum $`D_L(Z)\in R^9`$ CPU recoveries on $`E/\mathbb{F}_{43,67,79}`$ (+ neg control; companion RTX 4060 Ti GPU `3/3` on $`E/\mathbb{F}_{54679}`$, $`b=7`$ non-QR, `CPU==GPU exact=True`), $`K_2/K_4`$ + $`D=4\to 2\to 1`$ formal doubling (`0` mismatches; Burkett prime-field floor `>= 216.0b` ops / `>= 2^{108.2} B` RAM, $`c \ge 3.70`$), & measured 1D $`E_S`$ degrees (`deg_S=4, 12, 24`).
- [`Exp27_BurkettEndToEndAndEsObstruction.cs`](Exp27_BurkettEndToEndAndEsObstruction.cs) — Pure-CPU v1.7.0 end-to-end Burkett $`b=3`$ ($`D=4\to 2\to 1`$) formal doubling on CM $`E^2`$, split-nodal $`E_S`$ Galois descent, & Stage-1 Obstruction #5 suite (`6/6 checks PASSED`): `[27.1]` Burkett Sec. 3 Voronoi corner floors $`H_{\min}(b) = \frac{d}{4}(b-1)^2`$ (`b in {3..17}`, explicit `b=7` bit-mask), `[27.2]` factored $`K_D^{(E)} \times K_D^{(E)}`$ blind recovery of `3/3` keys (`k* in {3,7,11}`) on $`E/\mathbb{F}_{43}`$ (`0` mismatches + negative control), `[27.3]` audited prime-field $`n=256..2048`$ floors (`b^4 >= 216.01b`, `b^3 >= 194.17b`, `b^2 >= 172.23b`), `[27.4]`–`[27.5]` `76` smooth $`E_S/\mathbb{F}_{79}`$ fibers (`deg_S K_E = 3`) & `72` $`\mathbb{F}_{79^2}`$ $`S`$-fibers (`0` held-out errors), and `[27.6]` Stage-1 Obstruction #5 showing exact cross-scalar $`g_{01}`$ order `>= 9113 = (p-1)/6` on $`E/\mathbb{F}_{54679}`$.

## Running any experiment (Windows / .NET Framework)

From the repository root, run `Exp27` (or any experiment `1`..`27`, or `-All`) via the runner script, or run the full [`verify_all.ps1`](../../scripts/beyond-ecdlp/verify_all.ps1) suite:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 27
.\scripts\beyond-ecdlp\verify_all.ps1
```

Or compile and run manually inside this directory:

```powershell
C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize+ /warnaserror+ /reference:System.Numerics.dll /out:Exp27.exe Exp27_BurkettEndToEndAndEsObstruction.cs
.\Exp27.exe
```
