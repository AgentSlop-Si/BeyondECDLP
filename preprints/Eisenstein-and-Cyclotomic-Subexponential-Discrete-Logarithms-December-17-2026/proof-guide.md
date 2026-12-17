# Proof Guide — Eisenstein and Cyclotomic Subexponential Discrete Logarithms

[Preprint (PDF)](paper.pdf) · [Overview](README.md) · [TeX source](build/main.tex) · [Hexagon ZIP](hexagon-source.zip) · [Interactive cost guide](cost-guide.html) · [Reproduction](../../scripts/beyond-ecdlp/)

This guide explains the main arguments of the paper without burying the structure in notation: where the $`L[1/2, c]`$ constants come from, how the exponential inner loops and petabyte tables collapse, why 256-bit `secp256k1` remains safe against this pipeline, and why rank-4 genus-2 and rank-6 genus-3 hyperelliptic Jacobians cross below both Pollard $`\rho`$ and $`N^{4/9}`$ index calculus.

## 1. Where the asymptotic exponents come from

Subexponential Gaussian-summation discrete logarithm algorithms balance two competing stages controlled by the base radix $`Y`$ and the number of digit blocks $`d`$:

1. **Stage 1 + lattice dimension:** Evaluating and interpolating the divisor-chain or elliptic-net quotients over a subgroup of order $`N \approx 2^n`$ (on a genus-$`g`$ Jacobian, $`p \approx 2^{n/g}`$) across $`d`$ digit blocks, where each term carries $`h_1 = d/\delta`$ active quotient steps ($`\delta = 1`$ for generic single-chain nets, $`\delta = 2`$ for Eisenstein $`\mathbb{Z}[\omega]`$ two-chains, $`\delta = 4`$ for genus-2 $`\zeta_5`$ four-chains, $`\delta = 6`$ for genus-3 $`\zeta_7`$ six-chains). After Stage-1 NTT / Hensel-Lagrange lifting reduces node evaluation to $`O(Y^2)`$ and Theorem C+ + Siegel reduction collapses Stage-2 per-node cost to $`(s+1) 4^s`$, the time exponent simplifies to the trade-off between outer cost $`Y^{2\beta}`$ (in bit/node scaling, governed by covering rate $`\beta`$) and coordinate search $`(n^{1/g})^{h_1} \sim n^{d/\delta}`$ combined with $`4^{O(d)}`$.
2. **Balanced optimum:** Setting the digit-block schedule $`\log_2 Y = \frac{n}{2 g d}`$ gives the unified finite-size trade-off audited in [`Exp21`](../../experiments/beyond-ecdlp/Exp21_KummerCobleGatesAndDOpt.cs) and formalized in [`RateSqrtSix.lean`](../../lean/beyond-ecdlp/GlvNetFwht/RateSqrtSix.lean):
   - Unaccelerated generic elliptic curves ($`\beta = 3`$, $`\delta = 1`$): **$`c = \sqrt{12} \approx 3.464`$** (Zhang).
   - CM Eisenstein $`j=0`$ elliptic curves ($`\beta = 3`$, $`\delta = 2`$ via `Omega_GLV` two-chain): **$`c = \sqrt{6} \approx 2.449`$**.
   - Padded-plateau continuous radial filtering ($`\beta = 2`$, $`\delta = 2`$ via `ScheduleTwo`): **$`c = 2.000`$**.
   - Separable rank-4 genus-2 Jacobians $`y^2 = x^5 + a`$ ($`\varphi_5(x,y) = (\zeta_5 x, y)`$, $`\delta = 4`$): **$`c = \sqrt{2} \approx 1.414`$**.
   - Separable rank-6 genus-3 Jacobians $`y^2 = x^7 + a`$ ($`\varphi_7(x,y) = (\zeta_7 x, y)`$, $`\delta = 6`$): **$`c = \sqrt{4/3} \approx 1.155`$**.

For concrete cryptographic parameters ($`n \in \{256, 384, 521\}`$), the Stage-2 hidden prefactor $`2^{2 \cdot \mathrm{outerC} \cdot \sqrt{n}}`$ and the digit-block schedule $`\frac{2n}{gd} + \frac{d}{2}\log_2 n`$ matter just as much as the asymptotic constant $`c`$.

## 2. How inner-loop overhead and petabyte memory collapse

Raw formulations of Gaussian-sum ECDLP carry enormous hidden exponential factors $`2^{6s+1}`$ in time and $`O(4^s)`$ in memory. Sections 3–4 of the paper remove these overheads through five exact reductions:

1. **XOR-convolution FWHT (`Exp2`):** The doubling recurrence [`eq:double`](build/gaussian.tex) factors into an exact $`\mathbb{F}_2^{2s}`$ XOR convolution computed in $`O(s 2^{2s})`$ float/fixed-point ops (or $`O(2^{2s})`$ Word-RAM ops), stabilized against floating-point cancellation using 30-bit multi-prime RNS–CRT modular butterflies.
2. **Half-translate $`\rho`$-collapse (`Theorem A & B`):** Absorbing the $`2^s`$-point parity average into a shifted rank-$`2s`$ lattice basis $`\widetilde{F}`$ drops per-column work from $`2^{6s+1}`$ to $`O(2^{3s})`$ (`Theorem B`) and computes all $`2^s`$ diagonal entries in one real rank-$`2s`$ call (`Theorem A`, $`O(2^{2s})`$).
3. **Hypercube polarization (`Theorem C+`, `Exp11`):** Splitting off-diagonal shifts via pure-cross hypercube pairs breaks the $`8^s`$ distinct-frequency wall down to $`(s+1)4^s`$ for arbitrary moduli $`m`$ (`> 3855x` measured speedup over $`8^s`$ at $`s=16`$).
4. **Tree-First streaming and Schur-Split DFS (`Exp15`):** Instead of materializing a $`4^s`$ table (which requires `32 GB` at $`s=16`$ and `2 PB` at $`s=24`$), evaluating the Gaussian tree root-to-leaf in reverse order keeps only $`O(2^s)`$ floats in streaming RAM (`3.06 MB` at $`s=16`$), while Schur-Split DFS runs in **$`O(s^2)`$ registers** (`< 64 KB`).
5. **Siegel $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ reduction, Multi-$`S_I`$, Block-Arrow stars, and Gradient Pullback (`Exp12`, `Exp16`, `Exp19`):** Symplectic reduction eliminates the $`J = \lceil \log_2 m \rceil`$ doubling ladder (`J = 0`), greedy partial inversion $`S_I`$ slashes 128-bit reduced-ellipsoid counts by $`+8.05\text{b}`$ ($`s=16`$) and $`+24.72\text{b}`$ ($`s=20`$), genuine Tate/Kummer/Coble Stage-2 matrices exhibit exact zero hub-branch fill-in (Block-Arrow star graph), and pulling back $`\nabla_\zeta \theta`$ recovers secret scalar ratios in one pass ($`v_j^* = M_j M_0^{-1} \bmod p`$), removing the binary search loop.

## 3. Why 256-bit `secp256k1` remains safe against this framework

Section 4 documents two independent walls protecting prime-field elliptic curves such as `secp256k1`:

1. **Asymptotic barrier ($`c \ge 2.000`$):** Deuring's endomorphism theorem restricts prime-field genus-1 curves to imaginary quadratic endomorphism rings of rank at most $2$, blocking $`\zeta_5`$ ($`g=2`$) and $`\zeta_7`$ ($`g=3`$) four-/six-chain compressions. Meanwhile, nine machine-checked obstructions close every tested shortcut below $`c = 2.000`$: the $`\Omega(p-1)`$ Weil-restriction polynomial degree lower bound (`weil_frob_ratio_degree_lb`), Bernstein/Lagrange 4-square bandwidth floors, Hankel complex-damped sparsity bounds, Runge polynomial blowup, Eckart–Young CP/Tensor-Train rank floors, Parseval linear-phase sparsity, Tate $`\Theta(m^2)`$ node-degree scaling, elliptic-quartic incidence bounds ($`F \gtrsim 2^{86.86}`$ on `secp256k1`), and GLV invariance of Kiltz's two-complete-sum optimum.
2. **Zero-omission 256-bit budget (`Exp21`):** Even after switching from discrete shells to continuous $`g=0`$ free-$`Y`$ padded-plateau filtering (`ScheduleTwo`), itemizing every outer multiplier $`\mathrm{outerC}_{\mathrm{exact}} = C_{\mathrm{stirl}} + C_{\mathrm{crt}} + C_{\mathrm{nttPad}} + C_{\mathrm{lift}, g=0} = 0.0662 + 0.0725 + 0.0320 + 0.0953 = 0.2660`$ already exceeds the 256-bit break-even threshold $`C_{\mathrm{crit}} = 0.146`$. That pushes 256-bit `secp256k1` to **$145.7$–$146.5$ bit-ops** (Optimistic) and **$162.8$–$163.6$ bit-ops** (Conservative), strictly behind generic Pollard $`\rho`$ ($`142.6\text{b}`$) and 6-fold GLV $`\rho`$ ($`141.62\text{b}`$).

## 4. Why Genus-2 and Genus-3 curves cross below Pollard $`\rho`$ and GTD

On cyclotomic hyperelliptic Jacobians $`y^2 = x^5 + a`$ ($`g=2`$) and $`y^2 = x^7 + a`$ ($`g=3`$):

- **Algebraic indicators (`Exp18`–`Exp20`):** The degree-1 automorphisms $`\zeta_5`$ and $`\zeta_7`$ act linearly with eigenvalues preserving the differential eigenspaces ($`\det M = -\mathrm{Res}(u,v) = -Y_{123}`$ in genus 3). Clearing denominators makes the 4-chain and 6-chain telescoping identities exact even across vanishing theta-divisor coordinates.
- **Zero-variable $`\Theta`$-isolation:** Unlike genus 1 where $`\Theta = \{O\}`$ is a point, in genus $`g`$ we have $`\dim \Theta = g - 1`$. Intersecting $`g+1`$ fixed translates of $`\Theta`$ isolates $`\{O\}`$ cleanly without introducing extra Stage-2 summation variables.
- **Fast $`\mathbb{P}^3`$ / $`\mathbb{P}^7`$ arithmetic and finite-$`d`$ tuning (`Exp21`):** Using Gaudry's fast squared-Kummer $`\mathbb{P}^3`$ formulas and $`H_8`$-Hadamard Coble $`\mathbb{P}^7`$ arithmetic ($30$ multiplications+squarings per `xDBL`/`xADD`, zero inversions) keeps Stage-1 evaluation below $`2^{46}`$ bit-ops at $`n=256`$ (more than $60$ bits below Stage 2). Optimizing $`d`$ directly per $`(g,n)`$ — e.g. stepping from $`d=4 \to 6`$ on genus-3 $`n=521`$ trims $`19.92\text{b}`$ from the outer schedule for a net $`-11.19\text{b}`$ to $`-15.29\text{b}`$ saving — gives concrete sub-$`\rho`$ and sub-GTD bounds across all tested sizes $`n \in \{256, 384, 521\}`$ in $`\le 32\text{ MB}`$ streaming RAM (vs. $`\sim 16\text{ EB}`$ to $`2^{116}\text{ B}`$ for $`N^{4/9}`$ index calculus).

## 5. Where the formal Lean 4 checks stop

Building `GlvNetFwht` (`lean/beyond-ecdlp/`) verifies **171 theorems across 16 modules** using only Lean's standard axioms `{propext, Classical.choice, Quot.sound}` (`0 sorry`):

- **Certified inside Lean 4:** All algebraic identities (`D_v_eq_sum_sq_sub_cross`, `divPoly_P3_glv_hom`, `genus3_jacobian_matrix_resultant_det`, `gaudry_kummer_hadamard_involution`, `coble_p7_hadamard_h8_involution`, cleared-denominator 4-chain/6-chain telescoping), Theorem A/B/C+ Gaussian collapses, Witt coset bounds, $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ Siegel/Multi-$`S_I`$/first-moment rules, all nine $`c=2`$ barriers, streaming/DFS memory inequalities, exact finite-$`n`$ budget dominance comparisons (`finite_d_genus3_521_d6_beats_d4`, `genus3_coble_p7_budget_and_gtd_beats`), and abstract clock theorems (`ScheduleGLV`, `ScheduleTwo`, `ScheduleGLS`, `ScheduleSqrtTwo`).
- **Outside Lean 4 scope:** The external end-to-end single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett that translate an indicator sum over bounded boxes into worst-case group-order or discrete-logarithm recovery. Our finite-$`(n,d)`$ thresholds combine those upstream reduction hypotheses with our Lean-verified algebraic, Stage-1, Stage-2, and outer-overhead bounds.
