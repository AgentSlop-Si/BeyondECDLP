# Version history

## 17 December 2026

### BeyondECDLP, version 1.2 (Gated Theorem D, Cyclotomic $`R=210`$, and Lean Module #17)

- **Gated `Exp22` ablation (`Exp22_Riemann2sAndCyclotomic.cs`, 15/15 PASS in `0.90 s`):** Tested each candidate optimization one by one against `Exp21` $`U_0`$ with strict anti-double-counting gates:
  - *Accepted:* $`U_1`$ cyclotomic $`\Phi_{210}`$ multiplicative-character annihilation (`8.75×`, `-1.84b` to `-2.47b` net after explicit Role-2 primes), $`U_2`$ Dirichlet $`\|\hat f\|_1 = O(\log P_{\mathrm{rad}})`$ + Chernoff $`\rho^*=1.50`$ add-only butterfly optimization (`-1.71b` to `-2.05b`), $`U_5`$ Cayley-minimal Theorem C+ Reused-FWHT/partial-IFWHT (`-0.69b`), and $`U_6`$ **Theorem D** length-$`2^s`$ Riemann XOR-convolution & zero-ambiguity gradient duplication ($`2AG=P`$) in Tier-A (certified deterministic SE upper bound) and Tier-B (measured SE $`s\le 14`$ / hybrid homotopy $`s\ge 16`$).
  - *Rejected (`0.00b` credited):* $`U_3`$ `BigInteger` odd-$`Y^*`$ balanced search (`-0.27b` at $`d=10`$ vs.\ `Exp21`'s $`[-Y_0/2, Y_0/2]`$, $`+1.44\text{b}`$ worse for all-odd $`d=11`$) and $`U_{4a}`$ post-Multi-$`S_I`$ HKZ polish (`+0.02b`).
- **Lean 4 Module #17 ([`Riemann2sAndCyclotomic.lean`](lean/beyond-ecdlp/GlvNetFwht/Riemann2sAndCyclotomic.lean)):** Added 10 zero-`sorry` theorems (bringing `GlvNetFwht` to **181 theorems across 17 modules**, `3,294` build jobs, standard axioms `{propext, Classical.choice, Quot.sound}` only), including `riemann_2s_duplication_xor_conv`, `riemann_2s_gradient_duplication`, `cyclotomic_character_annihilation`, `cyclotomic_lift_existence_mod_ell`, `theorem_C_plus_cayley_span_lb`, and `v12_ablation_and_reconciled_256_thresholds`.
- **Reconciled Master Table, TeX & interactive `cost-guide.html`:** Updated modular `.tex` sources, `cost-guide.html` (adding `Exp22` Tier-A/B vs. `Exp21` toggle), and documentation (`256`-bit `secp256k1` Opt `136.5`–`137.2b` vs. Cons `146.9`–`148.8b`, Genus-2 `109.2`–`118.4b`, Genus-3 `100.2`–`108.3b`).

### BeyondECDLP, version 1.1 (Hexagon-ready repository structure)

[Contents](CONTENTS.md#beyond-ecdlp) · [PDF](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/paper.pdf) · [Preprint overview](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md) · [Hexagon source ZIP](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/hexagon-source.zip) · [Proof guide](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/proof-guide.md) · [Interactive cost guide](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html)

Reorganized the repository structure to separate modular publication sources, formal Lean 4 proofs, computational verification suites, reproducible automation scripts, and the redacted research dialogue:

- Split the pdfLaTeX manuscript into 9 modular `.tex` files under `preprints/.../build/`, compiled the 8-page [`paper.pdf`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/paper.pdf) via TeX Live `pdflatex` (GitHub Actions workflow [`.github/workflows/build-paper.yml`](.github/workflows/build-paper.yml)), and packaged `hexagon-source.zip` with `hexagon-source.sha256` and `SHA256SUMS.txt` for direct submission to [Hexagon](https://hexagonmath.org).
- Added a conceptual [`proof-guide.md`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/proof-guide.md), an interactive zero-dependency [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) implementing the exact `Exp21` finite-$`(n,d)`$ and streaming/DFS memory model, and citation metadata [`CITATION.cff`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/CITATION.cff).
- Moved the 16-module Lean 4 formalization into [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/), the 21 C# suites + `RESULTS.md` into [`experiments/beyond-ecdlp/`](experiments/beyond-ecdlp/), build/run scripts + root [`Makefile`](Makefile) into [`scripts/beyond-ecdlp/`](scripts/beyond-ecdlp/), dual licensing (`CC BY 4.0` + `MIT`) into [`LICENSE`](LICENSE) / [`LICENSES/CC-BY-4.0.txt`](LICENSES/CC-BY-4.0.txt), and the redacted conversation record into [`transcripts/01-beyond-ecdlp.md`](transcripts/01-beyond-ecdlp.md).
- Rewrote the root [`README.md`](README.md) so visitors can immediately see the cryptographic problem, why prime-curve `secp256k1` remains safe ($`145.7\text{–}163.6\mathrm{b}`$ vs. Pollard $`\rho`$ `142.6b`), and where genus-2/3 curves achieve sub-$`\rho`$ and sub-GTD thresholds in $`\le 32\text{ MB}`$ streaming memory.

### BeyondECDLP, version 1.0 (Initial standalone public release)

Initial standalone release (`a8fe97c`) publishing the 171 Lean 4.34.1 theorems (`GlvNetFwht`, 16 modules, standard axioms only), `Exp1`–`Exp21` C# verification suites, `RESULTS.md`, and the 6-section manuscript as an isolated repository separated from unrelated private work.
