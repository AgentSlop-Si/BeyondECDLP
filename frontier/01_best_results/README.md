# `01_best_results` — Master Audited Scoreboard

| File | Mode | What It Verifies |
| :--- | :---: | :--- |
| [`Frontier01_MasterScoreboard.cs`](Frontier01_MasterScoreboard.cs) | `[CPU]` | Recomputes from first principles (zero magic constants): Track A waterfall (`Exp25` `319.08b` → `Exp40` `283.82b` → `Exp41` `280.20b` → `Exp42` `269.44b` → **`Exp43` Opt `257.30b` `H_pos` / `256.78b` `H_min` / Cons `270.36b`**, `2.8 MB` RAM, `X=1,168b / 1,392b`), Model II Exact-DP (`376.1b → 365.6b → 352.6b H_pos / 348.6b H_min`, `c(2^900)=2.554`), counterfactual `α=2.0` Floors A/B (`151.76b` / `176.93b`), Burkett `b^4/b^3/b^2` (`216.01b / 194.17b / 172.23b`), Mixed-Coset Semaev `f_6` (`155.39b` ops / `169.98b` bit-ops), Kiltz `E^4+A_2` (`274.2b → 189.6b`), fenced `Exp24` `A3/A4` reference, and `n = 140..4096` scaling table. |

Run standalone:
```powershell
.\frontier\run_frontier.ps1 -Suite Results
```
