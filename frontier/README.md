# Frontier — Curated Best Verified ECDLP Experiments (`Exp1`–`Exp46` Distilled)

This directory contains **only** the current best, verified, zero-shortcut experiments — separated cleanly from outdated, superseded, and retracted runs.

Every `.cs` suite compiles under **C# 5** (`csc.exe /nologo /optimize+ /warnaserror+ /r:System.Numerics.dll`), runs from `$env:TEMP` with immediate `.exe` cleanup, and passes all assertions (CPU-portable suites marked `[CPU]`; companion GPU PTX `sm_89` suites marked `[GPU]`).

---

## Directory Layout

| Folder | Role | Suites |
| :--- | :--- | :---: |
| [`01_best_results/`](01_best_results/README.md) | Master audited scoreboard across all tracks (`n = 140..4096`) | `1` (`[CPU]`) |
| [`02_stage2_optimizations/`](02_stage2_optimizations/README.md) | Best Stage-2 optimizations (`Theorem D`, v1.4.3 `U1`–`U10`, Schur-DFS, Mode A, Shared-`h0`, `GKP-511`, live keys `Exp22`/`Exp23`, GPU `2,640b` RNS `s=24`, plus `Exp7`/`Exp8`/`Exp11`–`Exp14`/`Exp16`/`Exp17` foundations) | `14` (`12 [CPU], 2 [GPU]`) |
| [`03_stage1_wu/`](03_stage1_wu/README.md) | Stage-1 **Wu** (`2612.03842v1` CM `E_S` Rank-4) zero-black-box fusion, hidden-work collapse (`Exp38`–`Exp46`), `L3_cub`, `A_1^8`, `E_8`-Eisenstein, Zero-Shell `g=0` + Gaussian Envelope `P_160`/`I_z`, blind `g=2`, `l_nu` dichotomy, Galois walls & `secp256k1` `Ω_5` | `10` (`4 [CPU], 6 [GPU]`) |
| [`04_stage1_track_b/`](04_stage1_track_b/README.md) | Stage-1 **Track B** (CM `E^2`, GPU 16b `E/F_54679`, Burkett `D=4→2→1`, complex/`p`-adic lift, QRR Hensel, Role-2 `g_01`, `g=2`/`g=3`, Semaev, `Exp1`/`Exp4`/`Exp6`/`Exp18`/`Exp21` foundations, & fenced `A3/A4`) | `14` (`9 [CPU], 5 [GPU]`) |
| [`05_stage1_kiltz/`](05_stage1_kiltz/README.md) | Stage-1 **Kiltz** (`2612.03048v1` `E^4 + A_2` hexagonal column map, unmodified `6,997.2b` audit, live Witt-index & GLV `c=2.000` lock) | `1` (`[CPU]`) |

Total: **40 self-contained frontier suites** (`27 [CPU]` + `13 [GPU]`). See [`EXP1_TO_25_GENIUS_IDEAS.md`](EXP1_TO_25_GENIUS_IDEAS.md) for the complete `Exp1`–`Exp25` idea-extraction catalog, Lean 4 mapping, and transfer audit against `Exp41`/`Exp42`/`Exp43`, and [`EXP44_TO_46_PENDING_BATCH.md`](EXP44_TO_46_PENDING_BATCH.md) for the `Exp44`–`Exp46` design/falsification ledger (now compiled & verified in `Wu_10` and `Frontier01`).

---

## Master `secp256k1` (`n = 256`) Scoreboard

| Track / Result | Asymptotic | `n = 256` Cost | Crossover vs. GLV-`ρ` | Epistemic Status |
| :--- | :--- | :--- | :--- | :--- |
| **6-Fold GLV Pollard's `ρ`** | `O(2^(n/2))` | **`141.62b`** (`128.0b` group ops, `O(1)` RAM) | Baseline | **Unconditional** |
| **Track A — Wu + `Exp44` Opt** (`A_1^8 br-7`, `A_2 2.00x`, `DetMA 180b`, `Teich100`) | `L_p[1/2, 2.000]` | **`252.03b`** (`k=2, d=13, s=15, 2.8 MB`) | **`1,120b`** | **Zero-Black-Box** (Model I) |
| **Track A — Wu + `Exp43` Opt** (`E_8 br-7`, `c*sinh(u)`, `A_2 H_pos=1.68x`) | `L_p[1/2, 2.000]` | `257.30b` (`k=2, d=13, s=15, 2.8 MB`; signed `H_min`: `256.78b`) | `1,168b` | **Zero-Black-Box** (Model I) |
| **Track A — Wu + `Exp43` Cons** (`H_pos`, `32 PiB` / `512 MB`) | `L_p[1/2, 2.000]` | `270.36b` / `276.55b` | `1,392b` | **Zero-Black-Box** (Model I) |
| **Track A — Wu + `Exp42` Opt** (`C7`, Teich `q^e`, `HT-Sn`, `PeHensel041`) | `L_p[1/2, 2.000]` | `269.44b` (`k=3, d=10, s=22, 384.0 MB`; Cons `282.55b / 286.84b`) | `1,264b` | **Zero-Black-Box** (Model I) |
| **Track A — Wu + `Exp41` Opt** (`W4`, Mink+WF, `H_min=2.400x`) | `L_p[1/2, 2.000]` | `280.20b` (`k=3, d=9, s=20, 98.0 MB`; Cons `294.49b`) | `1,344b` | **Zero-Black-Box** (Model I) |
| **Track A — Model II Zero-Shell `g=0` (`Exp46`, `L3_cub` + `P_160`)** | `c = 2√8` (`n<=521`) | **`304.83b`** `OldDP` / **`320.83b`** `Old+2^d` (`D=16, 39.0 MB`) · **`337.05b`** `STRICT ALL` (`D=14, 9.8 MB`) | `> 4096b` | **Zero-Black-Box** (Model II, `Z^s`-safe) |
| **Track A — Model II Shelled `Exp45` (`L3_cub + E_8-Eis`, `DetMA 172b`)** | `L_p[1/2, 2.000]` | `332.79b` `OldDP` / `340.79b` `Old+2^d` / `349.04b` `STRICT ALL` (`68 EB` RAM) | `> 4096b` | **Zero-Black-Box** (Model II, `Z^s`-safe) |
| **Track A — Model II Exact-DP** (`Exp43`, `Sinh2Y`, `E_8`, `GaloisHeight`) | `L_p[1/2, 2.000]` (`c(2^900)=2.554`) | `352.6b` leg. (`354.95b` / `371.03b` `STRICT ALL`, `137 EB` RAM) | `> 4096b` | **Zero-Black-Box** (Model II) |
| **Counterfactual `α = 2.0` Floors** (`E_8 br-7`, `Sinh2Y`, `PeHensel041`) | `L_p[1/2, 2.000]` | Floor A **`151.76b`** / Floor B **`176.93b`** (vs. `159.67b / 180.41b`) | — | **Lower-bound sensitivity** |
| **Track B — CM `E^2` + Burkett** (`b^4 / b^3 / b^2` Voronoi) | `c >= 3.698 / 3.295 / 2.828` | **`>= 216.01b / 194.17b / 172.23b`** (`>= 2^108.2 B` RAM) | — | **Zero-Oracle floor** |
| **Track B — Mixed-Coset Semaev `f_6` MITM** | `O(p^(1-1/h))` | **`155.39b` ops / `169.98b` bit-ops** (RAM `2^157.6 B`; `f_4` XL `~170.7b`) | — | **Heuristic MITM / XL** |
| **Kiltz `E^4 + A_2`** (Zero-Gap + Herm, `289.9x/col`) | `L_p[1/2, 2.000]` | **`189.6b`** (vs. base `274.2b`, unmod `6,997.2b`) | `~440b` | **Kiltz-moduli / `A1, A3`-cond.** |
| **Track B — Fenced `Exp24` v1.4.3** (Prime `g=1`) | `L_p[1/2, 2.000]` | `123.0b` P1 / `129.4b` P2 Opt / `139.7b` Cons | `< 256b` | **Assumes `A3` (`Y^4` oracle)** |
| **Track B — Fenced `Exp24` v1.4.3** (Genus-2 / Genus-3) | `L[1/2, √2]` / `L[1/2, √(4/3)]` | `101.5/108.9b` (`g=2`) / `90.5/96.4b` (`g=3`) | `< 140b` | **Assumes `A3` + `A4` (Bulgaru 7.2)** |

*Key takeaway:* Unconditional prime-order `secp256k1` remains strictly unbroken — every zero-black-box and zero-oracle path stays `> 151b` (`252.03b` `Exp44` Model I Opt at `2.8 MB` RAM, `304.83b` `OldDP` / `337.05b` `STRICT ALL` `Exp46` Zero-Shell Model II at `9.8–39.0 MB` RAM, `189.6b` Kiltz `E^4+A_2`, `>= 172.23b` Burkett Voronoi `b^2`, `~170b` Semaev) vs. `141.62b` 6-fold GLV Pollard's `ρ`. (Subroutine note: `Unboxed-j Even t²` cuts Zhang/Kiltz Appendix D–E `winB + sExtraB` from `641.6b` → `P08* 412.2b` → `411.2b` at `n=256, d=8, g=3`, `-1.0b` vs `Exp42` `P08*`.)

> [!NOTE]
> **`Exp44`–`Exp46` now compiled & live-verified (`Wu_10` + `Frontier01`, `40` frontier suites):** [`EXP44_TO_46_PENDING_BATCH.md`](EXP44_TO_46_PENDING_BATCH.md) archives the full design, live audit receipts, and falsification ledger (`L3_cub`, `A_1^8`, `E_8`-Eisenstein Simplex, honest `2*R`, resonant-spike kill, `P_160`/`I_z(50,432)` envelopes, and `STRICT ALL` lag-free DP audit).

---

## Live Verified Keys Ledger

| Suite | Curves / Target | Distinct Keys Recovered | Notes |
| :--- | :--- | :---: | :--- |
| `Stage2_04` (`Exp22`) | `E/F_43`, `E/F_67`, `E/F_79` | `15/15` | `+3/3` neg controls; `+5/5` `s=4` homotopy |
| `Stage2_05` (`Exp23`) | `E/F_1009`, `E/F_3001` | `30/30` | `20` 2D + `10` 4D `d=2, k=2` Packed-Moment + `2/2` neg controls |
| `Wu_01` (`Exp25`) | `E/F_1693` (2-prime CRT) | `5/5` | Plus `5/5` `E/F_73` hyperplane extractions |
| `Wu_02` (`Exp25_GpuPtx`) | `E/F_220939` (GPU PTX) | `5/5` | `923,521` GPU probes |
| `Wu_04` (`Exp37` P1/P2) | `secp256k1` (`isqrt` sphere) | `3/3` | `16/16` unaligned CRT |
| `Wu_07` (`Exp36` P2A.1) | `E/F_1693` (`g=2` `A_2`-ball) | `5/5` | `0/200` probe mis vs. 2D Kiltz, `+1/1` neg |
| `Wu_08` (`Exp42` P4) | `secp256k1` (`PeHensel041` 4D LLL) | `10/10` | `0` 3D search, `0/100` wrong-sign FP, `1.11 ms` GPU `2^21` check |
| `TrackB_01` (`Exp26`) | `E/F_43`, `E/F_67`, `E/F_79` | `15/15` | Blind CPU CM `E^2` single-sum |
| `TrackB_02` (`Exp27`) | `E/F_43` (Burkett `D=4→2→1`) | `3/3` | `0` finite-difference mismatches |
| `TrackB_06` (`Exp19`) | Toy `y^2=x^3+7` + Genus-2 | `25/25` + `12/12` | `1`-pass 2D & 4D DLP |
| `TrackB_07` (`Exp20`) | Genus-3 Coble (`y^2=x^7+1`) | `10/10` | `1`-pass 6D DLP (`+10/10` tangent jets) |
| `TrackB_08` (`Exp29`) | `E/F_220939` (GPU prober) | `5/5` | Avg `150.0` queries (`4.84*r`) |
| `TrackB_09` (`Exp33` P1B) | `E/F_54679` (GPU 16b CM `E^2`) | `3/3` | `CPU==GPU` exact (also re-verifies `15/15` CPU) |
| `TrackB_10` (`Exp1`) | `E/F_{31..103}` (`y^2=x^3+7`) | `7/7` | Synthetic 2D GLV sphere solves (`Ω_GLV`) |

Total distinct key recoveries listed above: **`146` real-curve keys + `7` synthetic 2D GLV sphere solves = `153` total** (plus `5/5` `E/F_73` hyperplane keys, `15/15` re-verified CPU keys in `TrackB_09`, and blind complex-lift checks in `TrackB_03`).

---

## Companion Formal Proofs & Sibling Verifiers

- **Lean 4 formalization (`BeyondECDLP`):** `scratch/BeyondECDLP/lean/beyond-ecdlp/` (`22` modules under `GlvNetFwht/`, **`237` theorems/lemmas**, **`0` `sorry`s** verified directly on disk).
- **Sibling `FFT/` verifiers (kept in place outside `frontier/`):** [`../VerifyUnitaryCyclicDft.cs`](../VerifyUnitaryCyclicDft.cs) and [`../benchmarks/QrrBtnBenchmark.cs`](../benchmarks/QrrBtnBenchmark.cs).

---

## Quick Run

```powershell
# Run all 40 frontier suites (27 CPU + 13 RTX 4060 Ti PTX GPU)
.\frontier\run_frontier.ps1 -Suite All

# Run only the 27 CPU-portable suites (no GPU needed)
.\frontier\run_frontier.ps1 -Suite All -CpuOnly

# Run one category: Results / Stage2 / Wu / TrackB / Kiltz
.\frontier\run_frontier.ps1 -Suite Wu
.\frontier\run_frontier.ps1 -Suite Kiltz
```

---

## Complete Outdated / Superseded / Retracted Audit (`Exp1`–`Exp41`)

| Historical Suite(s) | Status | Replaced By / Reason |
| :--- | :--- | :--- |
| `BeyondECDLP` `Exp1`, `Exp4`, `Exp6`–`Exp8`, `Exp11`–`Exp14`, `Exp16`–`Exp25` | **Promoted to `frontier/`** | `20` suites covering every unique Stage-2 & Track B mechanism (`TrackB_06..07`, `TrackB_10..14`, `Stage2_01..02`, `Stage2_04..05`, `Stage2_07..14`, `Wu_01`); full map in [`EXP1_TO_25_GENIUS_IDEAS.md`](EXP1_TO_25_GENIUS_IDEAS.md). |
| `BeyondECDLP` `Exp2`, `Exp3`, `Exp5`, `Exp9`, `Exp10` | **Absorbed stepping stones** | `Exp2` Float64/RNS & `8^s` → `Stage2_01/06`; `Exp3` → `TrackB_12`; `Exp5` → `Stage2_07/10/13`; `Exp9` walls → defeated in `Stage2_10/11`; `Exp10` → `Stage2_09`; all unique insights cataloged in [`EXP1_TO_25_GENIUS_IDEAS.md`](EXP1_TO_25_GENIUS_IDEAS.md). |
| Scratch `Exp26` (P2, P3) | **Extracted** | P2 real 256b `secp256k1` `Ω_5` → `Wu_07`; P3 `2,640b` RNS `s=24` + `350b` DC-split → `Stage2_06` (P1/P4 superseded). |
| Scratch `Exp27`–`Exp28` | **Superseded** | Early diagnostics & Semaev `h=3,4` sweeps superseded by `Wu_01..07`, `TrackB_05`, `TrackB_08`. |
| Scratch `Exp29` | **Promoted to `frontier/`** | Copied verbatim into `TrackB_08` (cuspidal pencil, binary chain, GPU `M_fix`, Tate `q^17`, adaptive prober). |
| Scratch `Exp32`, `Exp33`, `Exp34`, `Exp35` | **Extracted (Shortcuts Retracted)** | Unique verified parts extracted into `Wu_07` (`Exp32` P1B/2A, `Exp35` P3A) and `TrackB_09` (`Exp33` P1B, `Exp34` P1A/3A/3B/4A); QRR 1-div & 1s-prefix **retracted** in `Exp38`. |
| Scratch `Exp36` | **Extracted (`233.6b` Bug Retracted)** | Track A `233.6b` bug **retracted** in `Exp37`; surviving `f_4/f_6` → `TrackB_05`, blind `g=2` `A_2`-ball → `Wu_07`. |
| Scratch `Exp37` | **Extracted (Shortcuts Retracted)** | `useQrr1Div`/`use1sPrefix` **retracted** in `Exp38`; surviving `isqrt` sphere + `G_B^hex` Sturm + Paper 14 → `Wu_04`. |
| Scratch `Exp39` | **Extracted (`3.49x` Shell Retracted)** | Low-`d` `3.49x` shell average **retracted** by `Exp40` (`2.400x` at `d=9`); surviving Unit-Padé (`6.750x`) → `Wu_04`. |
| Scratch `Exp41` (`GL-Comb` sub-test) | **Kept (honest falsification)** | Non-nested `GL-Comb` explicitly falsified inside `Wu_06` & `Stage2_03`; replaced by verified nested `GKP-511 Hybrid`. |
| Scratch `Gate1A`, `Gate1B`, `probe*`, `test_parts`, `Exp*.exe` | **Archival / Redundant** | `Gate1A` superseded by `BeyondECDLP` `Exp27` (`TrackB_02`); binaries never kept in `frontier/`. |

Original repositories (`FFT/` and `scratch/BeyondECDLP/`) and all historical scratch logs remain **100% untouched**.
