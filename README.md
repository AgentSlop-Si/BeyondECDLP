# BeyondECDLP

**Eisenstein and Cyclotomic Subexponential Discrete Logarithms: Universal $c=2$ Prime-Curve Barriers, $O(2^s)$ Streaming Siegel Reduction, and Machine-Verified Genus-2/3 Thresholds**

Author: Daniyar Kuttymbek (ORCID: [0009-0006-3194-2721](https://orcid.org/0009-0006-3194-2721))

## Overview

This repository contains the standalone formal verification, computational experiments, and manuscript for our analysis of subexponential discrete logarithm algorithms on elliptic and hyperelliptic Jacobians (`Exp1`–`Exp21`), combining Lean 4 formal proofs (`GlvNetFwht`) with exact integer/modular arithmetic verification suites.

### Repository Contents

- [`paper/glv_fwht_rns_ecdlp.tex`](paper/glv_fwht_rns_ecdlp.tex) — Full 6-section manuscript detailing the $c=2$ prime-curve barrier, streaming $O(2^s)$ Siegel reduction, Kummer/Coble gate budgets, and optimal digit-block scheduling.
- [`GlvNetFwht.lean`](GlvNetFwht.lean) & `GlvNetFwht/` — 16 Lean 4 modules formalizing **171 theorems** on GLV/Eisenstein two-chain identities, FWHT/NTT Gaussian collapses, Siegel/shell bounds, and genus-2/3 threshold inequalities.
- [`scripts/audit_glvnet_axioms.lean`](scripts/audit_glvnet_axioms.lean) — Machine-checked axiom audit script verifying standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `experiments/` — 21 standalone C# verification suites (`Exp1`–`Exp21`).
- [`RESULTS.md`](RESULTS.md) — Detailed experimental log and measured tables for `Exp1`–`Exp21`.

## Key Verified Cost Summary (`Exp21`)

All thresholds below incorporate the full Stage-1 Kummer/Coble gate overhead (`Exp21`, audited at streaming/DFS RAM):

| Bit Size $n$ | Genus $g$ | Optimal $d^*$ (Opt / Cons) | Optimistic Bit-Ops (Stream / DFS RAM) | Conservative Bit-Ops (Stream / DFS RAM) | Baselines (Rho / GTD) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `256` | `1` | `10 / 8` | `145.7 -> 146.5b` (`512.0 KB / 10.5 KB`) | `162.8 -> 163.6b` (`32.0 MB / 22.5 KB`) | Rho `142.6b` |
| `256` | `2` | `6 / 6` | `118.5 -> 119.4b` (`128.0 KB / 7.5 KB`) | `131.2 -> 132.0b` (`8.0 MB / 18.0 KB`) | Rho `142.6b` |
| `256` | `3` | `6 / 4` | `109.7 -> 110.6b` (`512.0 KB / 10.5 KB`) | `119.7 -> 120.6b` (`2.0 MB / 14.0 KB`) | Rho `142.6b`, GTD `129.6b` (`~16 EB`) |
| `384` | `1` | `10 / 10` | `176.8 -> 177.8b` (`512.0 KB / 10.5 KB`) | `197.6 -> 198.6b` (`512.0 MB / 33.0 KB`) | Rho `207.2b` |
| `384` | `2` | `8 / 6` | `141.3 -> 142.4b` (`512.0 KB / 10.5 KB`) | `156.8 -> 157.9b` (`8.0 MB / 18.0 KB`) | Rho `207.2b` |
| `384` | `3` | `6 / 6` | `128.3 -> 129.4b` (`512.0 KB / 10.5 KB`) | `140.9 -> 141.9b` (`32.0 MB / 22.5 KB`) | Rho `207.2b`, GTD `187.7b` |
| `521` | `1` | `12 / 10` | `204.7 -> 205.8b` (`2.0 MB / 14.0 KB`) | `229.4 -> 230.6b` (`512.0 MB / 33.0 KB`) | Rho `276.1b` |
| `521` | `2` | `8 / 8` | `162.5 -> 163.7b` (`512.0 KB / 10.5 KB`) | `179.1 -> 180.4b` (`128.0 MB / 27.5 KB`) | Rho `276.1b` |
| `521` | `3` | `8 / 6` | `146.2 -> 147.4b` (`2.0 MB / 14.0 KB`) | `159.7 -> 160.9b` (`32.0 MB / 22.5 KB`) | Rho `276.1b`, GTD `249.4b` |

For `n = 521` Genus-3, moving from `d = 4` to `d = 6` trims `-19.92b` off the outer schedule (`104.88 -> 84.96b`), yielding `-15.29b` Optimistic (or `-16.22b` at `d = 8`) and `-11.19b` Conservative net total cost.

## Reproduction

### Lean 4 Formalization (`leanprover/lean4:v4.34.1`)

The `GlvNetFwht` library verifies **171 theorems** across **16 modules** (`3,293` Lake build jobs, `0` warnings, using only standard axioms `{propext, Classical.choice, Quot.sound}`):

```bash
lake exe cache get   # optional: fetch Mathlib olean cache
lake build GlvNetFwht
lake env lean scripts/audit_glvnet_axioms.lean
```

### C# Verification Suites (`Exp1`–`Exp21`)

On Windows with .NET Framework (`csc.exe`), any experiment compiles and runs as a single self-contained file, for example:

```powershell
C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize+ /warnaserror+ /reference:System.Numerics.dll /out:Exp21.exe experiments\Exp21_KummerCobleGatesAndDOpt.cs
.\Exp21.exe
```

(`Exp21` runs `7/7 checks PASSED in 0.06 s` with `0` warnings.)
