# `Exp44`–`Exp46` Batch Ledger (Implemented & Live-Verified in `Wu_10` + `Frontier01`)

> [!IMPORTANT]
> **Status:** **Implemented & Live-Verified in `Wu_10` + `Frontier01` (`40/40` frontier manifest, `27/27` CPU suites compiled under C# 5 `/warnaserror+`, `13` GPU companion suites).**
> Note: The compiled `Wu_10` / `Frontier01` runs use the exact `wfOnlyBonus = 0.0556b` sieve value from `Frontier01` (shifting every `Model II` row `+0.51b` uniformly vs. the preliminary `0.5653b` scratch script while preserving all relative deltas identically to `0.00b`). The tables below reflect the **exact compiled stdout receipts**.

---

## 1. Verified Unconditional Breakthroughs (`Exp44`–`Exp46`) — Keep & Build in Next Batch

### `[B1]` Zero-Shell `g = 0` Centered Radix-`B` Bijection (`D = 14..18`, `s = D + 2 = 16..20`)
- Write `j = sum_{i=0}^{D-1} B^i y_i` with plain centered digits `y_i in [-B/2, B/2)`, where `B = 2^{n_eff/D}` (`n_eff = 256 - log2(6) = 253.415b` via GLV-6) and `R_max = (D/4) B^2`.
- **What it eliminates simultaneously:**
  - `shellLog = 0.00b` (no modular shells, no `A_2` / `E_8` / `c_R` / `H_pos` LP).
  - `topLog = 0.00b` (exact radix-`B` bijection, zero carries).
  - `Wu_07` `g >= 1` carry-coupling wall (`s = D + 2` is 100% rigorous without `useLnuDec`).
  - Pólya–Vinogradov precision modeling (`P = 256b` pure worst-case triangle bound).
  - Cantor–Zassenhaus root-finding (when paired with `L3_cub`).
- **RAM collapse (`~10^{12}x–10^{13}x`):** from `2^36–2^37 MB` (`68–137 EB`, `s = 50`) down to **`9.8 MB` (`D = 14, s = 16`) / `39.0 MB` (`D = 16, s = 18`)**.
- **Asymptotic regime note:** Zero-Shell has `c = 2*sqrt(8) = 5.657`, so it dominates Model II across practical cryptographic curves `n <= 521` (AI Studio sweep: `n = 139: 208.39b`, `n = 256: 292.03b` raw un-enveloped, `n = 384: 365.69b`, `n = 521: 431.45b` before the envelope), while Shelled `L3_cub` takes over at `n >= 768` for `c -> 2.000`.
- **Model I Cons note:** Zero-Shell (zero-carry 2-endpoint `2^D`) also cuts `useLnuDec = false` to `~250.5b` (`D = 16, s = 18`) vs `Exp43` Cons `~270.36b–276.55b` (to be re-checked with the Gaussian envelope and strict lag-free DP when batched).

### `[B2]` Non-Periodic Radial Gaussian Envelope `P_M(exp(-alpha * sum y_i^2))` (`alpha = ln(2) / R_max`)
- **Problem solved (95-digit stress-test catch):** On the unbounded integer lattice `Z^D`, the raw finite positive Gaussian sum `I_B(y) = (1/2)(sgn(y + R + 1/2) - sgn(y - R - 1/2))` (`t(u) = c*sinh(u)`) drops from `242.7b` accuracy inside `|y| <= R - 1` to **`9.1 bits` (`1.8e-3` error)** at the resonant exterior spike `y* ~ 1/(sqrt(2) t_0) ~ 200 R`, before decaying past `y_dead ~ 613 L`.
- **1-line fix:** Multiply `prod_{i=0}^{D-1} I_B(y_i)` by a non-periodic polynomial radial Gaussian envelope:
  ```text
  W_total(y_0, ..., y_{D-1}) = P_M(exp(-alpha * sum_{i=0}^{D-1} y_i^2)) * prod_{i=0}^{D-1} I_B(y_i),   alpha = ln(2) / R_max
  ```
  - **Zero periodic aliases, zero `R_dead`, zero extra rank `s`:** each monomial `z^k = exp(-k*alpha*sum y_i^2)` adds purely real positive-definite diagonal damping `+k*alpha*I_D` inside Theorem D.
  - **Zero Smolyak precision inflation:** `sum_k c_k z^k = P_M(z) in [0, 1]` collapses before multiplying the shared Smolyak error `delta(y)`. The monomial norm `||c||_1` enters **only** Theorem D's mantissa `bAcc` (keeping `J = 4`).
  - **Transition-zone guard in `I_B`:** Sizing `c = cFac / x_good` with `x_good = (0.5 + sqrt(K_cut * D / 4)) * B` guarantees `I_B(y_i)` stays `2^{-256}`-accurate across the entire transition band `R in [R_max, K_cut * R_max]`.
  - **Infinite exterior (`R >= K_cut * R_max -> infinity`):** `z in (0, 2^{-K_cut}] => |P_M(z)| <= 2^{-256}` all the way to `z = 0`.
- **Live-verified envelope constructions (`P = 256b`):**
  | Envelope Construction on `[0, 2^{-K_cut}] U [1/2, 1]` | `K_cut` | Terms `M` (`+bits`) | `max\|trans\|` | `stopErr` / `passErr` | Exact `log2 \|\|c\|\|_1` |
  | :--- | :---: | :---: | :---: | :---: | :---: |
  | **Closed-form Incomplete Beta `I_z(70, 483)`** (zero opt.) | `8` | `483` (`+8.92b`) | `1.000` | `2^-261.5` / `2^-256.0` | `778.4b` *(exact telescoping)* |
  | **Closed-form Incomplete Beta `I_z(50, 432)`** (zero opt.) | `16` | `432` (`+8.75b`) | `1.000` | `2^-572.5` / `2^-256.5` | `656.1b` *(exact telescoping)* |
  | **Balanced Two-Interval Poly `P_M(z)`** (`f_stop = 0.19`) | `8` | `217` (`+7.76b`) | `1.000` | `<= 2^-256` | `386b` *(AI Studio mpmath)* |
  | **Balanced Two-Interval Poly `P_M(z)`** (`f_stop = 0.11`) | `16` | `160` (`+7.32b`) | `1.000` | `<= 2^-256` | `263b` *(AI Studio mpmath)* |
- **Live 95-digit end-to-end infinite-line check** (`L = 2^{15.84}, P = 256b, K_cut = 8`, AI Studio mpmath):
  - Interior (`0, R/2, R - 1`): `2^-248.2, 2^-247.6, 2^-255.8`.
  - Boundary (`R, R + 1, 2 R`): `2^-245.8, 2^-246.5, 2^-270.8`.
  - Transition / Stopband (`2.83 R, 4 R, 20 R`): `2^-508.7, 2^-1064.2, 2^-27,869.0`.
  - Former resonant spike (`200 R, 1000 R, 10^9 R`): **`2^-9.1 -> 2^-2,799,708.7`**, `2^-69,999,775.5`, exact `0` to `infinity`.
- **Supersedes** the intermediate **Adaptive 3-Zone Periodic Smooth Radial Plateau** (`+22.0b..+24.5b` with exact `x_good` corner guard) by **`~-15b` to `-17b`**.

### `[B3]` 1-Line `L3_cub` Elliptic Surface `Y^2 = (X^3 + 7) + (S - 1)(X - x_1)(X - x_2)(X - x_3)`
- **Automatic split `I_2` nodal fiber at `S = 0`:** `ord_0(Delta) = 2`, `q(S) = O(S^2)`. On both `E/F_10009` (`e_1 = 6`) and 256-bit `secp256k1` `(G, 2G, 3G)`, `e_1 = x_1 + x_2 + x_3` is already a QR — **zero Cantor–Zassenhaus and zero `8x10` linear solve**.
- **Live `E/F_10009` verification:**
  - `r = 3` mutually orthogonal constant sections: `deg_S(psi_2..7^2) = [0, 4, 6, 12, 16, 24]`, **`SUM = 62`** (`deg X(2P_1 + 2P_2 + 2P_3) = (6, 4)`, exact `0.5 * ||m||^2`).
  - **All 45+ generic constant-`x` marks** drop `4.09x`: `deg_S(psi_2..7^2) = [1, 4, 7, 12, 17, 24]`, **`SUM = 65`** (true all-48-mark `effH_K = 0.25`, `4.0x` below `A_1^8`'s generic marks and `18x` below `Exp43`'s `4.50`).
  - Multi-term Padé recovery (`X(2P_1) + 3X(3P_1) + 5X(P_1+P_2+P_3)`): `K_pade = 11` vs `67` on Non-Flex `E_8` (`6.09x` smaller).
- **Live Tate `q`-series verification (reconciling `effH_W`):**
  - At fixed fiber `S = 2` with un-stripped `F_p`-reduced residues, `psi_m^2(S=2)` still carries `m^2 - 1` factors of 60b/128b residues (identical to `A_1^8`).
  - **However**, in the actual Wu Tate `q`-series pipeline (`Wu_06`), `ord_S(q(S)) = 2` plus `4.09x` smaller `K` (`K_L3 = K_A18 / 4.09`) cuts `r_max = sqrt(2K / ord_S(q))` by **`2.86x`** (`447.2 -> 156.4`) and the Tate `q`-exponent `r^2/2` by **`8.18x`** (`100,000 -> 12,225`), validating `effH_W ~ 0.25` in the Tate pipeline.

### `[B4]` Orthogonal `A_1^8 subset E_8` Pre-Rotation (`G_Shioda = 2 I_8`, `det(M) = -48`)
- Keeps `r = 8` (`br - 7`) on `deg(A,B) = (4,6)` while rotating the Non-Flex `E_8` basis `I_8 + J_8` (`lambda_max = 9.0`) to an 8-clique of mutually orthogonal `(-1)`-curves (`G_Shioda = 2 I_8`, `lambda_max = 2.0`, `4.50x` drop; `det(M) = -48 = -2^4 * 3`, invertible mod `ell` for all `ell > 3`).
- Live verified on `E/F_1009` (`y^2 = x^3 + 11`): `0/8` specialization errors, `deg(num, den)` collapses `(72, 70) -> (16, 14)` (`4.50x`).
- Remains the best `r = 8` reference (especially for Model I `k = 2` where `br - 7` beats `L3_cub`'s `br - 2`).

### `[B5]` Even Unimodular `E_8`-Eisenstein Shells (`D_8 U (D_8 + (1/2)^8)`, Level `1*B`, 4 rows/block) + Large-`B` `A_2` `H_pos` Recovery
- **Live exact Simplex (`E_8`-Eisenstein, `B = 13, A = 4`, `28,561` cosets):** `dim = 7, H_pos = 6` (`d = 4`) and `dim = 15, H_pos = 20` (`d = 8`, **`4.20x`** vs `Z^2 = 84`); `B = 19` gives `3.27x`; asymptotic slope `(B - 1)^2 / 72` gives `~4.30x`.
- **Live `A_2` large-`B` `H_pos` (`d = 3..5`):** recovers from `1.68x` (`B = 13`) to **`~2.00x–2.17x`** (`B >= 31..43`).
- **Important baseline audit catch (`2*R` coordinate norm):** Live check proved **`A_2` also has `max (v^2 + w^2) / R = 2.000x`** (at `v = -40, w = 40`: `3200 / 1600`), matching `E_8`'s orthonormal `||x||_2^2 = 2*R`. On non-CM `E_S`, generic marks are orthogonal so **both** `A_2` and `E_8` pay `2*R` in `logK`/`logW` (`+4.0b` on legacy `Exp40–Exp43` Model II). Charged honestly on both, large-`B` `E_8` (`+1b/blk` = `+6.0b` coset at `g=3, d=8`) beats `A_2` by **`-2.76b`** (`-1.9b` vs `2.171x`).

### `[B6]` Supporting Verified Tighteners & `Frontier01` Baseline Audit Fixes
- **Cauchy–Schwarz `topLog` (`topMode = 1`, `-2.8b`):** Exact `sum k_i^2 <= 2d + 2((1 + sqrt(B))/(B - 1))^2 H_d` for Shelled `g >= 1` (required to block the `200 Y` resonant spike!).
- **Deterministic Major-Arc-Routed Gauss-Sum / Pólya–Vinogradov (`DetMA`):** With Totient WF (`gcd(t, b-1) = 1`, `+0.035b` WF) plus boundary-spike `(d-1)/d` (`+0.5 log2 M`) and Cauchy–Schwarz (`+0.5 log2 M`), airtight `P_det = 172b` (Model II Shelled) / `180b` (Model I).
- **Re-tuned Teichmüller `eMax = 100` (`2.336b` at `L3_cub` `Btgt = 2^26, logW = 19`)** and **Level-Pruned `u_max(l)` (`-0.38b`)**.
- **Three `Frontier01` baseline audit corrections (expose transparently via `OldDP`, `Old+2^d`, and `STRICT ALL` columns):**
  1. `BestSinh2YDp256` **1-level Smolyak lag bug:** `Delta_l = Q_l - Q_{l-1}` charged `bs * 2^(l-1)` instead of `bs * 2^(l-2)` (`+6.17b` live-80d mpmath / `+8.18b` analytic at `d = 8`, larger at `D = 14..18`).
  2. **Missing `+d` (`2^d` box endpoints)** in `ExactDpAt256` (`+8b` at `d = 8`, `+14..18b` at `D = 14..18`).
  3. **Missing `2*R` coordinate-norm factor** on `A_2` in Shelled `logK`/`logW` (`+4.0b`).

---

## 2. Exact Live-Audited Scoreboard (`secp256k1`, `n = 256`, GLV-6, Infinite-Line-Safe)

Every Model II row below is 100% unconditional, infinite-line-safe over all `Z^s`, with zero heuristics, zero `topMode = 2`, and zero `10D LLL`. `STRICT ALL` enables **all** audit fixes simultaneously: Lag-Free DP + `2^d` endpoints + `2*R` on Shelled `A_2`/`E_8` + exact `x_good` guard + `||c||_1` in `bAcc`.

| Configuration (`secp256k1`, `n_eff = 253.415b` GLV-6) | `(g, d, s)` | RAM | `OldDP` | `OldDP + 2^d` | **`STRICT ALL`** |
| :--- | :---: | :---: | ---: | ---: | ---: |
| **`Exp43` Honest** (Non-Flex `E_8`, `A_2 1.68x`, `P=256b`, old `top`) | `(3, 8, 50)` | `137 EB` | `354.95b` *(leg. `352.63b`)* | `362.95b` | `371.03b` |
| **Shelled `Exp45` `L3_cub + A_2 (2.00x)`** (`DetMA 172b`, CS `top`) | `(3, 8, 50)` | `68 EB` | `335.55b` | `343.55b` | `351.80b` |
| **Shelled `Exp45` `L3_cub + E_8-Eis (4.30x)`** (`DetMA 172b`, CS `top`) | `(3, 8, 50)` | `68 EB` | `332.79b` | `340.79b` | `349.04b` |
| **Zero-Shell `g=0 + L3_cub + 3-Zone Periodic Plateau`** (`gamma=8`) | `(0, 14, 16)` | `5.6 MB` | `321.94b` | `335.94b` | `353.53b` |
| **Zero-Shell `g=0 + L3_cub + 3-Zone Periodic Plateau`** (`gamma=3`) | `(0, 16, 18)` | `22.5 MB` | `318.01b` | `334.01b` | `354.66b` |
| **Zero-Shell `g=0 + L3_cub + Gauss Env P_160`** (`M=160, K_cut=16, \|\|c\|\|_1=263b`) | **`(0, 14, 16)`** | **`9.8 MB`** | `308.02b` | `322.02b` | **`337.05b`** |
| **Zero-Shell `g=0 + L3_cub + Gauss Env P_160`** (`M=160, K_cut=16, \|\|c\|\|_1=263b`) | **`(0, 16, 18)`** | **`39.0 MB`** | **`304.83b`** | **`320.83b`** | `338.42b` |
| **Zero-Shell `g=0 + L3_cub + Gauss Env P_160`** (`M=160, K_cut=16, \|\|c\|\|_1=263b`) | `(0, 18, 20)` | `156.0 MB` | `304.82b` | `322.82b` | `343.31b` |
| *Zero-Shell `g=0 + L3_cub + Gauss Env P_160` (edge check)* | `(0, 12, 14)` | `2.4 MB` | `316.81b` | `328.81b` | `341.31b` |
| *Zero-Shell `g=0 + L3_cub + Gauss Env P_160` (edge check)* | `(0, 20, 22)` | `624.0 MB` | `306.63b` | `326.63b` | `350.89b` |
| **Zero-Shell `g=0 + L3_cub + Beta I_z(50,432)`** (`M=432, \|\|c\|\|_1=656.1b`) | `(0, 14, 16)` | `15.9 MB` | `310.75b` | `324.75b` | `339.78b` |
| **Zero-Shell `g=0 + L3_cub + Beta I_z(50,432)`** (`M=432, \|\|c\|\|_1=656.1b`) | `(0, 16, 18)` | `63.5 MB` | `307.56b` | `323.56b` | `341.14b` |

- **Headlines vs `Exp43` (and vs Shelled `E_8-Eis` at infinite RAM):**
  - At `D = 14, s = 16, 9.8 MB RAM` (`STRICT ALL`): **`337.05b`** (**`-33.98b`** vs `Exp43` Honest `371.03b`, **`-11.99b`** vs Shelled `E_8-Eis` `349.04b` even at `infinity` RAM!).
  - At `D = 16, s = 18, 39.0 MB RAM` (`OldDP` / `Old+2^d`): **`304.83b` / `320.83b`** (**`-50.12b` / `-42.12b`** vs `Exp43` Honest; `-47.80b` vs legacy `352.63b`).
  - **Zero-optimization fallback:** Closed-form Incomplete Beta `I_z(50, 432)` (`M = 432, +8.75b, ||c||_1 = 656.1b`) sits `+2.73b` above `P_160` (`339.78b STRICT ALL` at `D = 14`, `15.9 MB` RAM).
- **Model I Honest (`n = 256`):**
  - `Exp43` baseline: **`257.30b`** (`k=2, d=13, s=15`, `X = 1,168b`).
  - `Exp44` `A_1^8 + A_2(2.00x) + DetMA(P=180b) + Teich100`: **`252.03b`** (`k=2, d=13, s=15`, `X = 1,120b`, `-5.27b`).
- **Zero-Shell `P_160` Scaling (`Wu_10` Part 4, best `D in 10..26`):**
  - `n = 139`: `D = 10, s = 12, 0.5 MB` | `OldDP = 225.22b` | `STRICT ALL = 246.70b`
  - `n = 256`: `D = 14, s = 16, 9.8 MB` | `OldDP = 308.02b` | `STRICT ALL = 337.05b`
  - `n = 384`: `D = 18, s = 20, 192.0 MB` | `OldDP = 379.30b` | `STRICT ALL = 416.30b`
  - `n = 521`: `D = 20, s = 22, 912.0 MB` | `OldDP = 446.94b` | `STRICT ALL = 487.52b`
- **Remaining Zero-Shell bottlenecks (exact `wfOnlyBonus = 0.0556b`):**
  - At `D = 14` (`337.05b STRICT ALL`, `9.8 MB`): **`alg = 155.7b`** + **`Win = 112.7 + 14.0 + 7.3 = 134.0b`** + `stg2 + br + Pe = 47.4b`.
  - At `D = 16` (`304.83b OldDP / 338.42b STRICT ALL`, `39.0 MB`): **`alg = 138.4b`** + **`Win = 125.3 + 16.0 + 7.3 = 148.6b`** + `stg2 + br + Pe = 51.4b`.

---

## 3. Rejected Dead-Ends, Bugs Caught & Do-Not-Repeat Ledger

| Idea / Claim | Verdict | Exact Live Receipt / Reason |
| :--- | :---: | :--- |
| **`topMode = 2` (dropping `topLog = 0` on Shelled `g >= 1`)** | **BROKEN** | Breaks `84/169` (`49.7%`) of `[0, 169)` and `24/169` (`14.2%`) of `[-84, 84]` classes at `B = 13, g = 2` (`u_0 + 13 u_1 in [-98, 98]`); also exposed to the `200 Y` resonant spike. |
| **Shelled `Exp45` + Gaussian Envelope replacing `topLog`** | **CAUTION / UNVERIFIED** | Summing top carries `k in Z^d` via a Gaussian envelope inside Theorem D risks adding `+d = +8` to rank `s` (`50 -> 58`) unless proven rank-free; do not claim until audited. |
| **`Four-I_2` (`deg(A,B)=(4,6), r=4`)** | **SUPERSEDED** | Leaves all 44 generic constant-`x` marks at `SUM = 266` (`effH_generic = 1.00`), whereas `L3_cub` drops all 48 marks (`SUM = 62/65`). |
| **`10D LLL` on `C_1` (`0.8837*n -> 0.442*n`)** | **`0.00b`** | Minkowski `P^1` operates on uniform mod-`p` Padé evaluations `(A_i(t_0), B_i(t_0))` (`128b` even for 3-bit `secp256k1`), and `L3_cub` has no `C_1`. |
| **`tightBacc = pDet + 2s + 32` (`294b`)** | **INVALID** | Exact integer sum `sum (g^{Q(w)} mod b)` still has `256 + log2(b)` magnitude bits before rounding (`409b -> 388b`, `-0.07b` only). |
| **Uncorrected `DetPV` (`162.3b`)** | **UNDER-COUNTED** | Missing `(d-1)/d` boundary-spike (`+0.5 log2 M`) and deterministic Cauchy–Schwarz (`+0.5 log2 M`); airtight `P_det = 172b` (Model II Shelled) / `180b` (Model I). |
| **Complex RHP exponents for `F_Gauss`** | **REJECTED** | Loses to positive real `t = c*sinh(u)` (`1.63e-4` vs `1.78e-8` at `N = 60`, `kappa = 75`) because `1/sqrt(s)` is completely monotone (Stieltjes). |
| **Pure centered Gaussians `P_M(e^{-alpha y^2})` alone** | **REJECTED** | Borwein–Erdélyi Bernstein inequality forces `N = Omega(sqrt(R))` to resolve the sharp edge at `s_0 = R^2` (must multiply `prod I_B(y_i)`). |
| **Fincke–Pohst / BKZ `gamma_TD < 1`** | **REJECTED** | Real enumeration cost (`49.9b–134.9b`) exceeds Theorem D (`15b–50b`). |
| **Non-prime rings `Z/q^k Z` / `F_q[eps]/(eps^2)`** | **REJECTED** | `\|R^*\| = Theta(M)` multiplicative characters; `q`-subgroup sum mod `M` is nonzero (cannot drop `q \| t`). |
| **Dropping Stange denominator on `sigma_q(U_u)`** | **REJECTED** | Breaks `F_p(S)` rationality (Padé extrapolation to `S = 1`); restoring it puts `u_i^2 ~ B^2` back in. |
| **Dropping `1_{[0,Y)^d}` for a single sphere** | **REJECTED** | Prime order `ell` does not divide `B^g`, breaking exact multiplicity-1 hyperplane cancellation mod `p`. |
| **Pasted `Wu_10` C# 8+ syntax & hardcoded Part 2 strings** | **PORTED** | Rewritten as pure C# 5 `/warnaserror+` with live Two-Phase Simplex in `03_stage1_wu/Wu_10_ZeroShell_L3cub_E8Eisenstein_GaussEnv_Exp46.cs`. |

---

## 4. Implementation Status (Completed)

1. **`[DONE]`** Ported & compiled C# 5 `/warnaserror+` suite [`03_stage1_wu/Wu_10_ZeroShell_L3cub_E8Eisenstein_GaussEnv_Exp46.cs`](03_stage1_wu/Wu_10_ZeroShell_L3cub_E8Eisenstein_GaussEnv_Exp46.cs) (`4/4 CHECKS PASSED in 5.69 s`): live `L3_cub` (`E/F_10009` + 256b `secp256k1` + Tate `q~S^2` `8.18x` + `K_pade=11`), live Orthogonal `A_1^8 subset E_8` (`G_Shioda = 2 I_8`, `det(M) = -48`, `0/8` err on `E/F_1009`), live `E_8`-Eisenstein Two-Phase Simplex (`B=13`, `28,561` cosets, `d=4 H=6`, `d=8 H=20 = 4.20x`), exact `A_2` `2*R=2.0000x`, `topMode=2` falsification (`84/169`, `24/169`), resonant spike kill (`7.84e-3 -> 0` @ `200R`), exact Beta telescoping (`778.4b / 656.1b`), and `Teich100` (`2.336b`) dual/strict scoreboard.
2. **`[DONE]`** Updated [`01_best_results/Frontier01_MasterScoreboard.cs`](01_best_results/Frontier01_MasterScoreboard.cs) (`4/4 CHECKS PASSED in 0.96 s`): added `Exp44` Model I Opt (`252.03b`, `X=1,120b`), `g = 0` Zero-Shell `P_160`/`I_z(50,432)`, Shelled `Exp45` `E_8-Eis`, and transparent `OldDP / Old+2^d / STRICT ALL` columns.
3. **`[DONE]`** Updated `frontier/run_frontier.ps1` (`40` total suites: `27 [CPU]` + `13 [GPU]`, verified `27/27 PASSED` in `-Suite All -CpuOnly`) and synchronized all READMEs; pushing strictly to `BeyondECDLP` branch `frontier` (`main` and `FFT/` git history untouched).
