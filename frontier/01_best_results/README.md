# `01_best_results` — Master Audited Scoreboard

| File | Mode | What It Verifies |
| :--- | :---: | :--- |
| [`Frontier01_MasterScoreboard.cs`](Frontier01_MasterScoreboard.cs) | `[CPU]` | Recomputes from first principles (zero magic constants): Track A waterfall (`Exp25` `319.08b` → `Exp40` `283.82b` → `Exp41` `280.20b` → `Exp42` `269.44b` → `Exp43` `257.30b` → **`Exp44` Opt `252.03b`**, `2.8 MB`, `X=1,120b`), Model II Exact-DP (`376.1b → 365.6b → 352.6b`, `c(2^900)=2.554`) + **`Exp46` Infinite-Line-Safe `OldDP / Old+2^d / STRICT ALL` audit** (`Exp43 Honest`: `354.95b / 362.95b / 371.03b`, `Exp45 E_8-Eis`: `332.79b / 340.79b / 349.04b`, **`Exp46` Zero-Shell `P_160`**: `D=14` **`308.02b / 322.02b / 337.05b`** `9.8 MB`, `D=16` **`304.83b / 320.83b / 338.42b`** `39.0 MB`, `Beta I_z(50,432)` `D=14`: `310.75b / 324.75b / 339.78b` `15.9 MB`), counterfactual `α=2.0` Floors A/B (`151.76b` / `176.93b`), Burkett `b^4/b^3/b^2` (`216.01b / 194.17b / 172.23b`), Mixed-Coset Semaev `f_6` (`155.39b` ops / `169.98b` bit-ops), Kiltz `E^4+A_2` (`274.2b → 189.6b`), fenced `Exp24` `A3/A4` reference, and `n = 140..4096` scaling table. |

Run standalone:
```powershell
.\frontier\run_frontier.ps1 -Suite Results
```
