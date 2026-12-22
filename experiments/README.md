# Experiments

Each project directory contains self-contained verification programs and complete measured results logs.

| Project | Subject | Records |
| :--- | :--- | :--- |
| [`beyond-ecdlp`](beyond-ecdlp/) | 25 C# suites (`Exp1`–`Exp25`) verifying GLV/Kummer/Coble chains, FWHT/RNS-CRT transforms, Theorem D & cyclotomic $`\Phi_{210..7420738134810}`$, `50/50` live CPU key recoveries (`Exp22`–`Exp25`, + GPU PTX `10/10`), blind Wu Rank-4 CM $`E_S`$ Stage-1 + Theorem D Stage-2 fusion (`Exp25`), Bulgaru/Khandaker/Cypher Stack audits, $`\mathrm{Sp}_{2s}(\mathbb{Z})`$ Siegel reduction (`GS12..30` + $`\lambda_1^2`$), Peak-$`B_{J^*}`$ RAM & $`512\text{ MB}`$ cap, 23 $`c=2`$ barriers, Kiltz $`E^4 + A_2`$, v1.4.1–v1.4.3 hidden-work reductions, and finite-$`(n,d)`$ cost models | [Overview](beyond-ecdlp/README.md) · [Detailed RESULTS log](beyond-ecdlp/RESULTS.md) · [v1.5.0 Stage-1+Stage-2 suite (`Exp25`)](beyond-ecdlp/Exp25_Stage1EndToEndFused.cs) · [v1.4–v1.4.3 suite (`Exp24`)](beyond-ecdlp/Exp24_V14UnconditionalUpgradesAndBarriers.cs) · [v1.3 suite (`Exp23`)](beyond-ecdlp/Exp23_V13InnerUpgradesAndBarriers.cs) |

[All results](../CONTENTS.md)
