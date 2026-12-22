# Lean 4 Formalizations

Each project directory holds an isolated Lake package, pinned Lean toolchain, pinned Mathlib revision, and axiom audit script.

| Project | Scope | Proofs & Audit |
| :--- | :--- | :--- |
| [`beyond-ecdlp`](beyond-ecdlp/) | 225 theorems across 20 modules (`GlvNetFwht`): Eisenstein GLV, FWHT/NTT Gaussian collapse, Theorem C+ & Theorem D ($`2^s`$ conv/grad, peak-$`B_{J^*}`$ RAM), cyclotomic $`\Phi_{210..7420738134810}`$, $`O(2^s)`$ / $`O(s^2)`$ space, v1.3–v1.4.3 upgrades & 23 universal $`c=2`$ prime-curve barriers, Track B finite-$`(n,d)`$ budgets, and v1.5.0 Wu Rank-4 $`E_S`$ Stage-1 & Bulgaru audit / Track A dominance theorems | [Package guide](beyond-ecdlp/README.md) · [Root module](beyond-ecdlp/GlvNetFwht.lean) · [Axiom audit](beyond-ecdlp/audit_glvnet_axioms.lean) |

[All results](../CONTENTS.md)
