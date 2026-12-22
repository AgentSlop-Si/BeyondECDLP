# Lean 4 Formalizations

Each project directory holds an isolated Lake package, pinned Lean toolchain, pinned Mathlib revision, and axiom audit script.

| Project | Scope | Proofs & Audit |
| :--- | :--- | :--- |
| [`beyond-ecdlp`](beyond-ecdlp/) | 215 theorems across 19 modules (`GlvNetFwht`): Eisenstein GLV, FWHT/NTT Gaussian collapse, Theorem C+ & Theorem D ($`2^s`$ conv/grad, peak-$`B_{J^*}`$ RAM), cyclotomic $`\Phi_{210..6469693230}`$, $`O(2^s)`$ / $`O(s^2)`$ space, v1.3–v1.4.2 upgrades & 23 universal $`c=2`$ prime-curve barriers, and finite-$`(n,d)`$ budgets | [Package guide](beyond-ecdlp/README.md) · [Root module](beyond-ecdlp/GlvNetFwht.lean) · [Axiom audit](beyond-ecdlp/audit_glvnet_axioms.lean) |

[All results](../CONTENTS.md)
