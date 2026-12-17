# Version history

## 17 December 2026

### BeyondECDLP, version 1.1 (Hexagon-ready repository structure)

[Contents](CONTENTS.md#beyond-ecdlp) · [PDF](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/paper.pdf) · [Preprint overview](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md) · [Hexagon source ZIP](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/hexagon-source.zip) · [Proof guide](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/proof-guide.md) · [Interactive cost guide](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html)

Reorganized the repository structure to separate modular publication sources, formal Lean 4 proofs, computational verification suites, reproducible automation scripts, and the redacted research dialogue:

- Split the pdfLaTeX manuscript into 9 modular `.tex` files under `preprints/.../build/`, compiled the 8-page [`paper.pdf`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/paper.pdf) via TeX Live `pdflatex` (GitHub Actions workflow [`.github/workflows/build-paper.yml`](.github/workflows/build-paper.yml)), and packaged `hexagon-source.zip` with `hexagon-source.sha256` and `SHA256SUMS.txt` for direct submission to [Hexagon](https://hexagonmath.org).
- Added a conceptual [`proof-guide.md`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/proof-guide.md), an interactive zero-dependency [`cost-guide.html`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/cost-guide.html) implementing the exact `Exp21` finite-$`(n,d)`$ and streaming/DFS memory model, and citation metadata [`CITATION.cff`](preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/CITATION.cff).
- Moved the 16-module Lean 4 formalization into [`lean/beyond-ecdlp/`](lean/beyond-ecdlp/), the 21 C# suites + `RESULTS.md` into [`experiments/beyond-ecdlp/`](experiments/beyond-ecdlp/), build/run scripts + root [`Makefile`](Makefile) into [`scripts/beyond-ecdlp/`](scripts/beyond-ecdlp/), dual licensing (`CC BY 4.0` + `MIT`) into [`LICENSE`](LICENSE) / [`LICENSES/CC-BY-4.0.txt`](LICENSES/CC-BY-4.0.txt), and the redacted conversation record into [`transcripts/01-beyond-ecdlp.md`](transcripts/01-beyond-ecdlp.md).
- Rewrote the root [`README.md`](README.md) so visitors can immediately see the cryptographic problem, why prime-curve `secp256k1` remains safe ($145.7$–$`163.6\mathrm{b}`$ vs. Pollard $`\rho`$ `142.6b`), and where genus-2/3 curves achieve sub-$`\rho`$ and sub-GTD thresholds in $`\le 32\text{ MB}`$ streaming memory.

### BeyondECDLP, version 1.0 (Initial standalone public release)

Initial standalone release (`a8fe97c`) publishing the 171 Lean 4.34.1 theorems (`GlvNetFwht`, 16 modules, standard axioms only), `Exp1`–`Exp21` C# verification suites, `RESULTS.md`, and the 6-section manuscript as an isolated repository separated from unrelated private work.
