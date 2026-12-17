# Lean 4 Formalizations

Each project directory holds an isolated Lake package, pinned Lean toolchain, pinned Mathlib revision, and axiom audit script.

| Project | Scope | Proofs & Audit |
| :--- | :--- | :--- |
| [`beyond-ecdlp`](beyond-ecdlp/) | 181 theorems across 17 modules (`GlvNetFwht`): Eisenstein GLV, FWHT/NTT Gaussian collapse, Theorem C+ & Theorem D ($`2^s`$ conv/grad), cyclotomic $`\Phi_R`$, $`O(2^s)`$ streaming space, universal $`c=2`$ prime-curve barriers, and finite-$`(n,d)`$ budgets | [Package guide](beyond-ecdlp/README.md) · [Root module](beyond-ecdlp/GlvNetFwht.lean) · [Axiom audit](beyond-ecdlp/audit_glvnet_axioms.lean) |

[All results](../CONTENTS.md)
