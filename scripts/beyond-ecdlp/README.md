# Reproducing BeyondECDLP

[Preprint](../../preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/README.md) · [Lean 4 formalization](../../lean/beyond-ecdlp/README.md) · [Experimental suites](../../experiments/beyond-ecdlp/README.md)

## Windows (PowerShell + .NET Framework)

From the repository root:

```powershell
# Verify Hexagon LaTeX ZIP contents and all SHA-256 checksums
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1 -Check

# Regenerate hexagon-source.zip, hexagon-source.sha256, and SHA256SUMS.txt after TeX edits
.\scripts\beyond-ecdlp\build_hexagon_zip.ps1

# Compile and run Exp25 (or pass -Exp 24, -All to run Exp1..Exp25)
.\scripts\beyond-ecdlp\run_experiments.ps1 -Exp 25
```

## Linux / macOS / GNU Make

From the repository root (`RESULT=beyond-ecdlp` is selected by default):

```sh
make list
make check-source
make check-lean
make paper        # compiles build/main.tex x3 via pdflatex into dist/beyond-ecdlp/
```
