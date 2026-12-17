# Eisenstein and Cyclotomic Subexponential Discrete Logarithms: Universal $c=2$ Prime-Curve Barriers, $O(2^s)$ Streaming Siegel Reduction, and Machine-Verified Genus-2/3 Thresholds

**Daniyar Kuttymbek · Independent Researcher** · [ORCID 0009-0006-3194-2721](https://orcid.org/0009-0006-3194-2721)
17 December 2026 · Research preprint · Version 1.1

[TeX entry point](build/main.tex) · [Hexagon source ZIP](hexagon-source.zip) · [Proof guide](proof-guide.md) · [Interactive cost guide](cost-guide.html) · [Citation](CITATION.cff) · [SHA-256 sums](SHA256SUMS.txt)

Given a base point or divisor class $P$ and target $Q = [x]P$ in an elliptic curve or hyperelliptic Jacobian of genus $g \in \{1, 2, 3\}$ over a finite field $\mathbb{F}_q$ with group order $\approx 2^n$ ($n \in \{256, 384, 521\}$), recent subexponential $L[1/2, c]$ Gaussian-summation proposals claim asymptotic speedups over generic $O(2^{n/2})$ methods. This paper resolves what survives finite-size cryptanalysis once every exponential factor, outer rounding constant, and memory bottleneck is pinned.

## Main results and verification evidence

| Contribution | Result and scope | Evidence |
| :--- | :--- | :--- |
| **1. CM and cyclotomic rate compression** | Eisenstein GLV compresses $L_q[1/2, \sqrt{12}] \to L_q[1/2, \sqrt{6}]$ on $j=0$ curves; radial padded-plateau filtering realizes $L_q[1/2, 2.000]$; cleared-denominator Kummer ($\zeta_5$, $g=2$) and Coble ($\zeta_7$, $g=3$) indicators reach $L_{\lvert J \rvert}[1/2, \sqrt{2}]$ and $L_{\lvert J \rvert}[1/2, \sqrt{4/3}]$. | [Rate hierarchy](../../lean/beyond-ecdlp/GlvNetFwht/RateSqrtSix.lean) · [GLV & FWHT](../../lean/beyond-ecdlp/GlvNetFwht/AlgebraicFusions.lean) · [Live genus-2/3 runs](../../experiments/beyond-ecdlp/Exp18_ShellElimAndGenus2Net.cs) |
| **2. Inner Gaussian collapse and streaming RAM** | Half-translate $\rho$-collapse + RNS–CRT FWHT cuts Stage-2 Gram work from $2^{6s+1}$ to $O(2^{3s})$; Theorem C+ breaks $8^s \to (s+1)4^s$; Tree-First streaming and Schur-Split DFS cut working RAM from $O(4^s)$ to $O(2^s)$ or $O(s^2)$; $\mathrm{Sp}_{2s}(\mathbb{Z})$ Siegel & Multi-$S_I$ eliminate the $J$-ladder; symplectic pullback removes binary search. | [Theorem C+ & space](../../lean/beyond-ecdlp/GlvNetFwht/SpaceAndAlgebraicFilters.lean) · [Siegel & Multi-$S_I$](../../lean/beyond-ecdlp/GlvNetFwht/FirstMomentAndGenus2Isolation.lean) · [Benchmarks](../../experiments/beyond-ecdlp/RESULTS.md) |
| **3. Universal $c=2$ barriers on genus-1 prime curves** | Nine formalized obstructions (Deuring rank-2 bound, Weil $\Omega(p-1)$, Bernstein/Hankel/Runge/Parseval/CP-rank, Tate $\Theta(m^2)$) block $c < 2.000$ on `secp256k1`; itemized $g=0$ outer constant $\mathrm{outerC}_{\mathrm{exact}} = 0.2660 > C_{\mathrm{crit}} = 0.146$ places 256-bit `secp256k1` at $2^{145.7}$–$2^{146.5}$ bit-ops ($> 2^{141.62}$ 6-fold GLV $\rho$). | [Radial & Weil barriers](../../lean/beyond-ecdlp/GlvNetFwht/RadialAndWeil.lean) · [Universal $c=2$ barriers](../../lean/beyond-ecdlp/GlvNetFwht/SiegelKleinAndAnisotropic.lean) · [256-bit audit](../../experiments/beyond-ecdlp/Exp21_KummerCobleGatesAndDOpt.cs) |
| **4. Machine-verified genus-2/3 thresholds ($256$–$521$ bits)** | Instrumented Gaudry $\mathbb{P}^3$ / Coble $\mathbb{P}^7$ budgets show genus-2 ($118.5$–$132.0\mathrm{b}$, $\le 8\text{ MB}$ RAM) and genus-3 ($109.7$–$120.6\mathrm{b}$, $\le 2\text{ MB}$ RAM) beat Pollard $\rho$ ($142.6\mathrm{b}$) and GTD $N^{4/9}$ ($129.6\mathrm{b}$, $\sim 16\text{ EB}$ RAM) at $\lvert J \rvert = 2^{256}$–$2^{521}$. | [Genus-2/3 thresholds](../../lean/beyond-ecdlp/GlvNetFwht/Genus23MacroAndSpace.lean) · [Kummer/Coble audit](../../lean/beyond-ecdlp/GlvNetFwht/KummerCobleAudit.lean) · [Full Exp21 audit](../../experiments/beyond-ecdlp/Exp21_KummerCobleGatesAndDOpt.cs) |

Notice the sharp cryptographic boundary: all 171 theorems across 16 modules in [`lean/beyond-ecdlp/GlvNetFwht/`](../../lean/beyond-ecdlp/GlvNetFwht/) certify the algebraic identities, barrier theorems, streaming space bounds, Kummer/Coble gate counts, and finite-$n$ threshold inequalities without `sorry`; the external upstream single-tape Turing-machine reductions of Zhang, Kiltz, and Burkett remain cited hypotheses outside the Lean kernel.

## Reading, compiling, and Hexagon submission

- **[`proof-guide.md`](proof-guide.md)** gives a conceptual walkthrough of how the exponents $\sqrt{12} \to \sqrt{6} \to 2 \to \sqrt{2} \to \sqrt{4/3}$ emerge, why `secp256k1` remains out of reach, and where Lean 4 verification stops.
- **[`cost-guide.html`](cost-guide.html)** is a zero-dependency interactive calculator implementing the exact finite-$(n, d)$ cost and streaming/DFS memory equations from `Exp21`. Download and open it locally in any browser.
- **[`hexagon-source.zip`](hexagon-source.zip)** is a clean pdfLaTeX submission bundle containing all 9 `.tex` source files (`main.tex`, `abstract.tex`, `introduction.tex`, `glv.tex`, `gaussian.tex`, `barriers.tex`, `genus23.tex`, `scope.tex`, `references.tex`) at the archive root for direct upload to [Hexagon](https://hexagonmath.org) or local compilation (`pdflatex main.tex` × 3).
- **[Reproduction scripts](../../scripts/beyond-ecdlp/)** regenerate `hexagon-source.zip`, verify [`SHA256SUMS.txt`](SHA256SUMS.txt), run the 21 C# suites, and build the Lean 4 library.

## Provenance and license

Daniyar Kuttymbek formulated the research questions, cryptanalytic targets, and finite-size verification criteria, and reviewed the structural claims; AI assistants (primarily Gemini / Antigravity) contributed substantially to deriving intermediate algebraic steps, writing and iterating the Lean 4 modules, implementing the `Exp1`–`Exp21` C# verification suites, and drafting the manuscript. Independent human peer review is welcome. See the redacted [`transcripts/`](../../transcripts/) record for the step-by-step development history.

The preprint text, TeX sources, guides, and transcripts are licensed under [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt). The Lean 4 formalizations, C# suites, and build scripts use the [MIT License](../../lean/beyond-ecdlp/LICENSE).
