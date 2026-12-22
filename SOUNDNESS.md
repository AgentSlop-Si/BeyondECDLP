# Soundness and Verification Boundary

This repository adopts the verification structure of [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes) (specifically `notes/000007-verified-ml-dsa/SOUNDNESS.md` and `tools/{lean,check,mutate}`): every claim in `BeyondECDLP` is assigned an explicit epistemic status, tied directly to named Lean 4.34.1 theorems or executable C# checks, and guarded by kernel replay, statement locking, planted-fault controls, and mutation testing.

## Epistemic Terms

| Term | Meaning |
| :--- | :--- |
| **proved** | A named Lean 4.34.1 theorem in `lean/beyond-ecdlp/GlvNetFwht/` compiled without `sorry`, checked by `ScanGlvNetFwht.lean` (`audit` and `claims.lock`) for `{propext, Classical.choice, Quot.sound}` only (no `opaque`, `partial`, `unsafe`, `@[extern]`, `@[implemented_by]`, or `sorryAx`), and replayed from scratch through Lean's kernel via `ReplayGlvNetFwht.lean`. |
| **checked** | Verified deterministically across a full script run by [`verify_all.ps1`](scripts/beyond-ecdlp/verify_all.ps1) (Hexagon ZIP & SHA-256 checksums, markdown link/math lint, `Exp25`–`Exp27` execution, `lake build` + `audit_glvnet_axioms.lean` + `Scan` + `Replay` + 3 planted Lean faults, 6/6 killed C# code mutants, and `results/check-full.txt` hash verification; HTML calculator parity is separately checked via `cscript`). |
| **tested** | Executed with zero failures on concrete finite instances in standalone C# suites [`Exp1`–`Exp27`](experiments/beyond-ecdlp/README.md) (compiled with `/warnaserror+`) or local RTX 4060 Ti PTX GPU kernels. |
| **argued** | Derived mathematically on paper in the LaTeX manuscript [`build/main.tex`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/build/main.tex) without full end-to-end mechanized Turing-machine formalization. |
| **assumed** | Explicit hypothesis external to our Lean kernel and executable test harnesses (`A1`–`A5`). |
| **trusted** | Toolchain, compiler, or kernel component whose soundness is relied upon (`T1`–`T6`). |

---

## Claim Ledger

| Claim / Layer | Epistemic Status | Lean 4 Theorems | C# Verification / Tests | Scope & Caveats |
| :--- | :--- | :--- | :--- | :--- |
| **Stage-2 Collapse (`Theorem D`, `Theorem C+`, `U1`–`U10`, Stream/DFS RAM, Exact $A_{2g}^{gd}$)** | **proved** (algebraic & space identities) + **tested** | [`Riemann2sAndCyclotomic.lean`](lean/beyond-ecdlp/GlvNetFwht/Riemann2sAndCyclotomic.lean), [`V13UpgradesAndBarriers.lean`](lean/beyond-ecdlp/GlvNetFwht/V13UpgradesAndBarriers.lean), [`V14UnconditionalUpgradesAndBarriers.lean`](lean/beyond-ecdlp/GlvNetFwht/V14UnconditionalUpgradesAndBarriers.lean) | [`Exp22`](experiments/beyond-ecdlp/Exp22_Riemann2sAndCyclotomic.cs)–[`Exp24`](experiments/beyond-ecdlp/Exp24_V14UnconditionalUpgradesAndBarriers.cs) (`45/45` Stage-2 CPU keys + `GS12..30`) | Tier-B hybrid homotopy zero-crossing certification for $s \ge 16$ relies on **tested** Multi-$S_I$ profiles & assumption `A2`. |
| **CM $E^2$ Single-Sum Stage-1 Compression & $9D^2$ Formal Doubling** | **proved** (algebraic & RR dim identities) + **tested** | [`CmE2SingleSumAndStage1Walls.lean`](lean/beyond-ecdlp/GlvNetFwht/CmE2SingleSumAndStage1Walls.lean), [`BurkettEndToEndAndEsObstruction.lean`](lean/beyond-ecdlp/GlvNetFwht/BurkettEndToEndAndEsObstruction.lean) (`burkett_sec41_mod3_sign_identity`) | [`Exp26`](experiments/beyond-ecdlp/Exp26_CmE2SingleSumAndBarriers.cs) (`4/4`: `28/28` + `5/5` 4D-LLL, `15/15` blind CPU + `3/3` GPU keys, `0` $K_2/K_4$ mismatch), [`Exp27`](experiments/beyond-ecdlp/Exp27_BurkettEndToEndAndEsObstruction.cs) (`[27.1]`, `[27.2]`: `3/3` blind `D=4->2->1` keys on $E/\mathbb{F}_{43}$) | Live $D_L(Z)$ Stage-1 evaluation remains $O(r)$ without unproved black boxes (`A1`, `A3`). |
| **Track A: Zero-Black-Box Fused Wu Rank-4 CM $E_S$ + Theorem D** | **proved** (algebraic identities & dominance) + **tested** + **argued** (asymptotic scaling) | [`Stage1WuWeierstrassAndAudit.lean`](lean/beyond-ecdlp/GlvNetFwht/Stage1WuWeierstrassAndAudit.lean) (6 thms) | [`Exp25`](experiments/beyond-ecdlp/Exp25_Stage1EndToEndFused.cs) (`20/20`: `0/2401` on $E/\mathbb{F}_{73}$, `0/200` + `5/5` blind CRT keys on $E/\mathbb{F}_{1693}$, GPU `923,521` probes on $E/\mathbb{F}_{220939}$, `310.48b` ops / `319.08b` bit-ops @ `256b`, crossover `1840b`/`1872b`) | Asymptotic `n=256..2048` bit-op totals inherit calibrated Wu Stage-1 resource counting (`A1`). `secp256k1` remains $> 177\mathrm{b}$ slower than GLV-$\rho$ (`141.62b`). |
| **Five Stage-1 Obstructions & `c = 2.000` Prime-Curve Barriers (`Exp11`–`Exp27`)** | **proved** (lower-bound & rank/degree identities) + **tested** | `V13UpgradesAndBarriers.lean`, `V14UnconditionalUpgradesAndBarriers.lean`, `CmE2SingleSumAndStage1Walls.lean`, [`BurkettEndToEndAndEsObstruction.lean`](lean/beyond-ecdlp/GlvNetFwht/BurkettEndToEndAndEsObstruction.lean) (Thms 1, 3, 4, 5, 6) | [`Exp27`](experiments/beyond-ecdlp/Exp27_BurkettEndToEndAndEsObstruction.cs) (`[27.1]`, `[27.3]`–`[27.6]`: Voronoi floor $H_{\min}(b) \ge \frac{d}{4}(b-1)^2$, `b^4/b^3/b^2` floors `>=216.01b/194.17b/172.23b`, $\deg_S K_E(S)=3$, $\deg_S \mathcal{S}_{\mathrm{trace}} \in \{4, 14\}$, $\mathrm{ord}(g_{01}) \ge (p-1)/6 = 9113$ on $E/\mathbb{F}_{54679}$) | Prime-order `secp256k1` remains unbroken unconditionally. Note `000211` partition-rank analogy relates bilinear phase $\Theta(p)$ order to obstruction against low-rank $F_p$ separation. |
| **Track B: Fenced Stage-1-Oracle-Conditional Sensitivity (`P1..P3`, Genus-2/3)** | **tested** (Stage-2 & finite models) + **assumed** (`A3`, `A4`) | [`Genus23MacroAndSpace.lean`](lean/beyond-ecdlp/GlvNetFwht/Genus23MacroAndSpace.lean), [`KummerCobleAudit.lean`](lean/beyond-ecdlp/GlvNetFwht/KummerCobleAudit.lean), `V14UnconditionalUpgradesAndBarriers.lean` | [`Exp20`](experiments/beyond-ecdlp/Exp20_Genus23MacroCobleAndSpace.cs), [`Exp21`](experiments/beyond-ecdlp/Exp21_KummerCobleGatesAndDOpt.cs), [`Exp24`](experiments/beyond-ecdlp/Exp24_V14UnconditionalUpgradesAndBarriers.cs) (`31/31`), `cost-guide.html` | Strictly conditional on hypothetical $1\times$-precision $Y^4$ Stage-1 oracle (`A3`). Genus-2 (`101.5–109.1b`) & genus-3 (`90.5–96.6b`) remain conditional on Bulgaru Sec 7.2 (`A4`). |

---

## Explicit Assumptions (`A1`–`A5`)

1. **`A1` (External Single-Tape TM Reductions):** The upstream single-tape Turing-machine reductions of Zhang (`2026`), Kiltz (`2612.03048v1`), Burkett (`2026`), and Wu (`2612.03842v1`) are cited as external constructions rather than mechanized end-to-end inside Lean 4.
2. **`A2` (Tier-B Hybrid Homotopy Sign Stability at $s \ge 16$):** Stage-2 Optimistic rows at $s \in [16, 30]$ rely on **tested** $320$-bit Multi-$S_I$ + Schnorr–Euchner $\lambda_1^2$ lattice profiles; **Conservative** (`1.00x` full `Thm C+`/`D`) avoids `A2` completely.
3. **`A3` (Track B Hypothetical Stage-1 Oracle):** Track B (`Exp24` `P1..P3`) assumes a hypothetical $1\times$-precision $Y^4$ Stage-1 evaluator. As shown by the **Five Stage-1 Obstructions (`Exp26`–`Exp27`)**, no known unconditional Stage-1 algorithm realizes `A3` on prime-order curves.
4. **`A4` (Genus-2/3 Multi-Nodal Stage-1 Lifting):** Genus-2 ($\zeta_5$) and genus-3 ($\zeta_7$) Track B wins require resolving Bulgaru (`2612.02875v1` Sec. 7.2)'s codimension-2 Kummer locus and three-nodal Siegel-theta obstruction on maximally degenerate genus-2 fibers.
5. **`A5` (Hardware Execution Environment):** Bit-op and RAM models count abstract ring/bit operations without modeling physical DRAM/cache contention or OS-level side-channel timing.

---

## Trusted Computing Base (`T1`–`T6`)

1. **`T1` — Lean 4.34.1 Kernel & Lake 5.0.0** (`leanprover/lean4:v4.34.1`) and its C++ typechecker, verified independently via `ReplayGlvNetFwht.lean` (`Kernel.Environment.replay`).
2. **`T2` — Mathlib Commit `d13f23b723b8a846827a245b89c10fc7d3f11612`** imported read-only as external axioms-free theory context.
3. **`T3` — [`ScanGlvNetFwht.lean`](lean/beyond-ecdlp/ScanGlvNetFwht.lean) & [`ReplayGlvNetFwht.lean`](lean/beyond-ecdlp/ReplayGlvNetFwht.lean)** (standalone Lean 4.34.1 verifier tools, validated against 3 planted faults in `verify_all.ps1`).
4. **`T4` — Microsoft `.NET Framework 4.x` (`csc.exe` `/warnaserror+`) & `System.Numerics.BigInteger`**, cross-checked by 6 killed mutants in `verify_all.ps1`.
5. **`T5` — Local RTX 4060 Ti PTX Driver (`nvcuda.dll`)** for companion scratch GPU runs (`CPU==GPU exact=True`).
6. **`T6` — Windows PowerShell 5.1 & `build_hexagon_zip.ps1`** for deterministic SHA-256 archival and `results/check-full.txt` record verification.
