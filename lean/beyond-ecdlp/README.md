# Lean 4 Formalization (`GlvNetFwht`)

[Preprint](../../preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md) · [Experiments](../../experiments/beyond-ecdlp/README.md) · [Reproduction](../../scripts/beyond-ecdlp/README.md)

The `GlvNetFwht` package formalizes **225 theorems across 20 modules** under `leanprover/lean4:v4.34.1` (`3,297` Lake build jobs, zero warnings), verified by [`audit_glvnet_axioms.lean`](audit_glvnet_axioms.lean) to depend exclusively on Lean's standard axioms `{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0 admit`, `0 native_decide`).

## Module inventory and verification boundary

| Module | Thms | What Lean checks | What lies outside Lean scope |
| :--- | :---: | :--- | :--- |
| [`RateSqrtSix.lean`](GlvNetFwht/RateSqrtSix.lean) | 30 | Eisenstein $`B_{\mathrm{eis}}`$ covering bounds, `ScheduleGLV` ($`\sqrt{6}`$), `ScheduleTwo` ($`2`$), `ScheduleGLS` ($`\sqrt{3}`$), `ScheduleSqrtTwo` ($`\sqrt{2}`$), and `rate_hierarchy_strict` | External end-to-end single-tape TM reductions from Zhang/Kiltz/Burkett |
| [`AlgebraicFusions.lean`](GlvNetFwht/AlgebraicFusions.lean) | 24 | $`D_v`$ quadratic identity, `divPoly_P3/P4_glv_hom`, odd associate existence, Eisenstein $`3B^2`$ Gram & $`3 \mid B`$ denominator forcing, XOR-conv FWHT, and Theorem A | Runtime floating-point rounding tolerances tested in `Exp2` |
| [`WittHybrid.lean`](GlvNetFwht/WittHybrid.lean) | 12 | Witt isotropic elimination, $`m \le 31`$ cutoff vs. $`8^s`$, smooth $`q^{2r}(2m')^r=(2m)^r`$ conservation, Theorem B frequency bijection | Concrete modulus-$`m`$ benchmark timings |
| [`FrontierBarriers.lean`](GlvNetFwht/FrontierBarriers.lean) | 7 | Monte Carlo sign-problem sample LB, MPS flat Gram spectrum, $`c^* = \sqrt{\alpha\beta}`$ master rate | Heuristic non-diagonalizable tensor ansätze |
| [`HypercubePolarization.lean`](GlvNetFwht/HypercubePolarization.lean) | 5 | Half-axis scaling and pure-cross complex hypercube polarization (Theorem C) | Hardware cache/memory hierarchy effects |
| [`RadialAndWeil.lean`](GlvNetFwht/RadialAndWeil.lean) | 8 | Exact radial damped sphere/ball weights, Theorem C+ $`(s+1)4^s`$, Weil $`\Omega(p-1)`$ Frobenius degree barrier | Multi-variable polynomial ideals beyond univariate Weil degree |
| [`SiegelAndPlateau.lean`](GlvNetFwht/SiegelAndPlateau.lean) | 8 | $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ domain inequalities, 3-zone padded plateau, hexagonal Eisenstein Voronoi division | Worst-case runtime of LLL/BKZ algorithms |
| [`RadialPlateauAndBkz.lean`](GlvNetFwht/RadialPlateauAndBkz.lean) | 8 | Multi-coordinate radial zones, Bernstein bandwidth & Lagrange 4-square floors, hybrid $`J=0`$ ladder elimination | Empirical BKZ gap ratios on random Tate instances |
| [`SiegelKleinAndAnisotropic.lean`](GlvNetFwht/SiegelKleinAndAnisotropic.lean) | 9 | Siegel–Klein variance & $`2^{2b}`$ precision wall, Schur-Split dominance, Hankel, anisotropic, and Parseval sparsity walls | Non-separable multi-parameter mechanisms without Parseval sparsity |
| [`SpaceAndAlgebraicFilters.lean`](GlvNetFwht/SpaceAndAlgebraicFilters.lean) | 8 | Tree-First $`O(2^s)`$ streaming identity, $`O(1)`$ Hensel–Lagrange & radial space, Runge & Eckart–Young CP-rank barriers | System-level memory allocator overhead |
| [`BlockArrowAndNodeLift.lean`](GlvNetFwht/BlockArrowAndNodeLift.lean) | 8 | Tate $`\Theta(m^2)`$ nodal degree, $`G[\lambda_k,r]`$ bilinear rank, Block-Arrow star factorization, `Primal` $`b_{\mathrm{req}} \le 4s`$ | Empirical star sparsity verification (checked in `Exp17`/`Exp21`) |
| [`GenuineHubAndRank4.lean`](GlvNetFwht/GenuineHubAndRank4.lean) | 8 | Hub-coset reduction, genus-2 $`\zeta_5`$ rank-4 $`c=\sqrt{2}`$, $`\Omega(p^{1/3})`$ quartic plane-section incidence wall | End-to-end genus-2 Turing-machine formalization |
| [`ShellElimAndGenus2Net.lean`](GlvNetFwht/ShellElimAndGenus2Net.lean) | 8 | Disconnected $`l_\nu`$ / $`g=0`$ macro shrink, shell-elimination dichotomy, Kummer $`K_4`$ weights, 4-chain telescoping, Baker loop obstruction | Concrete `CantorAdd` field-level coordinate algebra |
| [`FirstMomentAndGenus2Isolation.lean`](GlvNetFwht/FirstMomentAndGenus2Isolation.lean) | 10 | Symplectic gradient pullback, Multi-$`S_I`$ det boost, Chernoff–Theta ellipsoid UB, genus-2 $`\Theta`$-isolation, $`\zeta_7`$ rank-6, Kiltz/Burkett walls | Kiltz/Burkett underlying single-tape Turing-machine reductions |
| [`Genus23MacroAndSpace.lean`](GlvNetFwht/Genus23MacroAndSpace.lean) | 10 | $`S_{\mathrm{macro}}`$ dichotomy, $`2^{256}`$ zero-omission budgets (`outerC_g3 = 0.303`), $`\det M = -Y_{123}`$, 6-chain telescoping, Coble $`\mathbb{P}^7`$ vs. GTD | External upstream reduction for genus-3 Coble curves |
| [`KummerCobleAudit.lean`](GlvNetFwht/KummerCobleAudit.lean) | 8 | Gaudry $`H_4`$ & Coble $`H_8`$ involutions, Stage-1 $`\le 2^{46}`$ dominance, AM-GM schedule opt, $`n=521`$ $`d=6`$ gain, radix slack | Runtime execution of live Gaudry/Coble arithmetic (`Exp21`–`Exp22`) |
| [`Riemann2sAndCyclotomic.lean`](GlvNetFwht/Riemann2sAndCyclotomic.lean) | 11 | Theorem D $`2^s`$ XOR-conv (`1 <= s`), gradient $`2AG=P`$, Peak-$`B_{J^*}`$ RAM & $`512\text{ MB}`$ cap, cyclotomic $`\Phi_R`$ annihilation & zero-sum lift, odd-radix parity, Cayley $`(s+1)`$ LB, reused-FWHT ratio, & v1.2 `Exp22` thresholds | Deterministic zero-crossing homotopy certification for $`s \ge 16`$ (`Exp22` Tier-B) & live `Exp22` key runs |
| [`V13UpgradesAndBarriers.lean`](GlvNetFwht/V13UpgradesAndBarriers.lean) | 12 | One-shot $\mathrm{Sp}_{2s}(\mathbb{Z})$ collapse (`U7b`), quad-derivative $2$-cancellation & $4$-fold folding, $`k=0`$ FWHT cut & Karatsuba (`U7a`), ellipsoid $`2/(s+2)`$ shell precision & mantissa refutation, Exact $`A_2^{gd}`$ Chernoff duality, Mod-$`p`$-safe Packed-Moment (`U8`), Mixed-Radix slack (`U9`), Kiltz $\Theta(B^2)$ rank, Case-2 rationality, Diophantine separation, Witt $`E^2`$ root bound & EDS $`\Theta(m^2)`$ height, 140b Kangaroo floor, & v1.3 3-tier reconciliation (`Exp23`) | Live `Exp23` $`E/\mathbb{F}_{1009}, E/\mathbb{F}_{3001}`$ execution & external Stage-1 Turing-machine reductions |
| [`V14UnconditionalUpgradesAndBarriers.lean`](GlvNetFwht/V14UnconditionalUpgradesAndBarriers.lean) | 25 | $`U_{10}`$ monotone expected dyadic rank, $`A_2`$ order-6 column isometry & Kiltz $`E^4`$ cut, $`\lambda=1.0`$ Poisson optimality, shifted dyadic cover & $`\Phi_{210..7420738134810}`$ ratios, top-level DC-split XOR identity, hub negation & `3-Eis-Square` positivity, OpenAI Dec 19 BSD height bound, $`K`$-step staircase, Cauchy–Schwarz LB, rational-exp & Chebyshev/Remez blowup, Poincar\'e $`\Theta(n^2)`$ height, `B=601` / 140b GLV Minkowski wall, blind DFT flatness, v1.4–v1.4.3 3-tier thresholds (`Exp24`), v1.4.1 (`half_coset_central_inversion`, `z0_self_square_fwht_count`, `damped_boxcar_hermitian_conjugate`, `k0_moment_crt_modulus_indep_dB`), v1.4.2 (`two_step_parity_coset_collapse`, `sussman_wht34_gate_count_and_hub_identities`, `partial_coord_extraction_and_spatial_k0_dominance`), & v1.4.3 (`dc_split_gradient_xor_identity`, `shared_ntt_complex_mul_reuse_count`, `single_channel_combo_and_weierstrass_2torsion`, `signed_balanced_packing_bound_and_ram_buf_collapse`) | Live `Exp24` $`320`$-bit `GS12..30` LLL runtime & external Stage-1 Turing-machine reductions |
| [`Stage1WuWeierstrassAndAudit.lean`](GlvNetFwht/Stage1WuWeierstrassAndAudit.lean) | 6 | Wu $`j=0`$ isotropic cross-cancellation (`wu_cm_j0_isotropic_cross_cancel`), Rank-4 $`E_S`$ factorization (`wu_weierstrass_rank4_factorization`), Galois projector specialization (`wu_galois_projector_specialization`), Bulgaru Thm 3.2 deg-4 $`e_0`$ identity (`bulgaru_g1_e0_degree4_identity`), Thm 5.3 $`H \ge 4Y^6`$ bound (`bulgaru_box_isolation_H_ge_4Y6`), & Track A dominance (`fused_wu_beyond_strict_dominance`) | External Wu single-tape TM reduction, live `Exp25` runtime, & Bulgaru Sec 7.2 multi-nodal genus-2 lifting |

## Reproduction

Run Lake from inside `lean/beyond-ecdlp/`:

```bash
cd lean/beyond-ecdlp
lake exe cache get   # optional: download prebuilt Mathlib oleans
lake build GlvNetFwht
lake env lean audit_glvnet_axioms.lean
```
