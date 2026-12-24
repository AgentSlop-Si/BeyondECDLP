# `05_stage1_kiltz` — Stage-1 Kiltz (`2612.03048v1` `E^4 + A_2`)

| File | Mode | Key Verified Result |
| :--- | :---: | :--- |
| [`Kiltz_01_UpgradedE4_A2ColumnMap_And_Audit.cs`](Kiltz_01_UpgradedE4_A2ColumnMap_And_Audit.cs) | `[CPU]` | `4/4` checks (`0.04 s`): live `A_2` `B=13, d=3` (`H_min=11` vs `676`, `61.5x`, `D_w=1` on `2197/2197` triples) + high-`d` `B=13, d=9` (`H_min=35`, `dens=0.0230`) → **`289.9x/col (-8.18b/col)`**; concrete `E^4` audit across `n = 140..2048` (`n=256`: `274.2b → 189.6b`, `-84.6b`; `n=140`: `153.1b → 140.3b`, `-12.8b`); Khandaker unmodified `6,997.2b` (`δ=6144`, `δ^5=2^62.9`) + **live `Exp23 E.3` Witt-index `E^2` root count (`2` roots for `ell ∈ {13, 37, 61, 1009}`)** + **live `Exp19 C.3` GLV rank-`k` (`k=1..6`) `c=2.000` invariance**; post-`Exp24` `1s+2/(s+2)` sensitivity (`180.8b`, still `+39.2b` above GLV-`ρ`). |

*Epistemic note:* Explicitly fenced as **Kiltz-moduli / `A1, A3`-conditional** (not zero-black-box; Kiltz's unmodified `2612.03048v1` general fourfold summation failed finite SageMath verification).
