# `01_best_results` — Master Audited Scoreboard

| File | Mode | What It Verifies |
| :--- | :---: | :--- |
| [`Frontier01_MasterScoreboard.cs`](Frontier01_MasterScoreboard.cs) | `[CPU]` | Recomputes from first principles (zero magic constants): Track A waterfall (`Exp25` `319.08b` → `Exp40` `283.82b` → `Exp41` `280.20b` → **`Exp42` Opt `269.44b` / Cons `282.55b`**, `X=1,264b / 1,504b`), Model II Exact-DP (`376.1b → 365.6b`, `c(2^900)=2.554`), counterfactual `α=2.0` Floors A/B (`159.67b` / `180.41b`), Burkett `b^4/b^3/b^2` (`216.01b / 194.17b / 172.23b`), Mixed-Coset Semaev `f_6` (`155.39b` ops / `169.98b` bit-ops), Kiltz `E^4+A_2` (`274.2b → 189.6b`), fenced `Exp24` `A3/A4` reference, and `n = 140..4096` scaling table. |

Run standalone:
```powershell
.\frontier\run_frontier.ps1 -Suite Results
```
