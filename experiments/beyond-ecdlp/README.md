# Experimental Suites (`Exp1`–`Exp24`)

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

### 5. First-Moment Extraction, Kiltz/Burkett Audits, Genus-2/3 Solvers, & Gated v1.2–v1.4.2 Upgrades (`Exp18`–`Exp24`)
- [`Exp18_ShellElimAndGenus2Net.cs`](Exp18_ShellElimAndGenus2Net.cs) — `l_nu` / $`g=0`$ macro shrink, shell-elimination dichotomy, and live genus-2 cleared 4-chain Kummer indicators.
- [`Exp19_FirstMomentMultiSIAndGenus23.cs`](Exp19_FirstMomentMultiSIAndGenus23.cs) — Single-pass symplectic first-moment gradient extraction (`25/25` solved), Multi-$`S_I`$ ellipsoid boosts, codimension-2 $`\Theta`$-isolation (`12/12` genus-2 DLP), and Kiltz/Burkett audits.
- [`Exp20_Genus23MacroCobleAndSpace.cs`](Exp20_Genus23MacroCobleAndSpace.cs) — Exact $`S_{\mathrm{macro}}`$ dichotomy and live genus-3 Mumford/Coble 6-chain indicator + codimension-3 $`\Theta`$-isolation (`10/10` 6D genus-3 DLP).
- [`Exp21_KummerCobleGatesAndDOpt.cs`](Exp21_KummerCobleGatesAndDOpt.cs) — Instrumented Gaudry $`\mathbb{P}^3`$ ($`H_4`$) & Coble $`\mathbb{P}^7`$ ($`H_8`$) op counts, itemized $`g=0`$ $`\mathrm{outerC}_{\mathrm{exact}}`$, and unified finite-$`(n,d)`$ Master Table (`7/7 checks PASSED in 0.06 s`).
- [`Exp22_Riemann2sAndCyclotomic.cs`](Exp22_Riemann2sAndCyclotomic.cs) — One-by-one gated ablation of $`\Phi_{210}`$ character annihilation (`8.75x`), Dirichlet/Chernoff $`\rho^*=1.50`$ add-only FWHT, rejected odd-$`Y^*`$ & post-HKZ controls, Cayley-optimal Reused-FWHT, Theorem D length-$`2^s`$ Riemann convolution/gradient duplication, Peak-$`B_{J^*}`$ RAM + `512 MB` cap audit, & `15/15` end-to-end live key recoveries (`16/16 checks PASSED in 4.59 s`).
- [`Exp23_V13InnerUpgradesAndBarriers.cs`](Exp23_V13InnerUpgradesAndBarriers.cs) — Full v1.3 suite (`18/18 checks PASSED in 124.72 s`): `U7a`/`U7b`, Exact Hexagonal $`A_2^{gd}`$ Chernoff (`0.50n` tail) & `320`-bit Multi-$`S_I`$ (`GS12..22`), `U8` Mod-$`p`$-safe Packed-Moment, `U9` Mixed-Radix, **`30/30` live keys** on $`E/\mathbb{F}_{1009}`$ & $`E/\mathbb{F}_{3001}`$ + `2/2` neg controls, 6 verified barriers, & itemized 3-tier sensitivity.
- [`Exp24_V14UnconditionalUpgradesAndBarriers.cs`](Exp24_V14UnconditionalUpgradesAndBarriers.cs) — Full v1.4 / v1.4.1 / v1.4.2 suite (`25/25 checks PASSED in 84.30 s`, strictly Category A+B): adds `[A.5]` v1.4.2 reductions (2-step parity-coset collapse skipping $`k=0,1`$, Sussman $`\frac{3}{4}N\log_2 N + \frac{N}{4}`$ shift-adder WHT, partial-coordinate extraction + $`2g`$-D Kangaroo finish, spatial $`k_B=0`$ scan + `1` cell on disjoint boxes, exact explicit-prime Dirichlet gap eliminating `+1.00b`, extended primorials up to $`R=6{,}469{,}693{,}230`$, odd block counts $`d`$), `[A.4]` & seven v1.4.1 unconditional reductions (exact $`q_g`$ dual period `M_fix` + `0.5x` Hermitian radial DFT, Lorentzian–Dirichlet adaptive precision, `effBdir`-sized Role-2 CRT, additive Stage-1 `S1A`, `z=0` self-square FWHT, `2x` central inversion, half-integer union Chernoff with monotonic Tier-B fallback for $`s > 14`$) alongside 1-sided shifted dyadic $`[0, Y)`$, `U10` expected-time dyadic ordering (`33.22b -> 17.92b`, truncated Las Vegas `9.44b`; scoped to spatial partitions vs. Kiltz Appendix C smoothing), Kiltz $`E^4 + A_2`$ (`289.9x/col`, `274.2b -> 189.6b`), exact $`A_{2g}^{gd}`$ ball Stirling removal + optimal Poisson $`\lambda=1.0`$, $`\Phi_{2310}`$ (`9.625x`) & $`\Phi_{30030}`$ (`10.427x`, `0.345 s` NTT), adaptive $`J \in \{0,4\}`$, DC split (`1.87e-15`), hub negation + `3-Eis-Square`, `320`-bit `GS28_SQ` (`s=28`, `5.79 s`, `maxD0^2=1.927`, `MeasUB128=75.38b`), 8 barriers (`E.1`–`E.8`), & v1.4.2 strict worst-case 3-tier tables (`18/18` Opt rows `[M]`).

## Running any experiment (Windows / .NET Framework)

From the repository root, run `Exp24` (or any experiment `1`..`24`, or `-All`) via the runner script:

```powershell
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 24
```

Or compile and run manually inside this directory:

```powershell
C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize+ /warnaserror+ /reference:System.Numerics.dll /out:Exp24.exe Exp24_V14UnconditionalUpgradesAndBarriers.cs
.\Exp24.exe
```
