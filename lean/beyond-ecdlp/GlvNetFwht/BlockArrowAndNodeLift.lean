import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import GlvNetFwht.RateSqrtSix
import GlvNetFwht.FrontierBarriers

/-!
# Block-Arrow Partial Siegel Decoupling & Tate Node-Frequency Lifting Barriers

This module formalizes the 8 machine-checked theorems backing `Exp16_BlockArrowAndNodeBatch.cs`:

1. `elliptic_net_degree_quad_scaling`: Homogeneous quadratic degree/norm scaling (`Q (Y • v) = Y² Q v`
   and `N(Y*x, Y*y) = Y² N(x, y)`), plus exact Lagrange node lower bound: `N` distinct nodes
   cannot determine a univariate polynomial outside `t` because `∏ (X - t_j)` has degree `N`,
   vanishes on all `N` nodes, and is nonzero at `t_star ∉ t`.
2. `regrouping_rate_invariance`: Regrouping `(Y, d) ↦ (Y^{1/r}, r*d)` leaves the optimal `√((δ+2)β)`
   balance invariant, while ungrouping down to `g = 1` (`d = √n`) strictly exceeds `L_q[1/2, c]`.
3. `master_rate_delta_beta_ladder`: Generalized rate optimum `√((δ + 2) * β) ≤ (δ + 2)/(2c) + β*c/2`
   and strict hierarchy `√2 < √3 < 2 < √6`.
4. `node_freq_bilinear_rank_bound`: Any `N × M` node-by-frequency matrix of rank `R < M` collapses
   the bilinear double sum `∑ λ_k c_r G_{k,r}` into `R` factors and has a nontrivial kernel (`∃ w ≠ 0`).
5. `block_arrow_gaussian_factorization`: Exact Fubini decoupling across `h₁` independent branches for
   fixed `s₀`-dim hub (`(∑_x φ₀(x) ∏_ν ∑_{y_ν} K_ν(x, y_ν))`), cutting `4^{h₁ b}` to `h₁ · 4^b`
   for `h₁ ≥ 2, b ≥ 1`.
6. `branch_partial_siegel_preserves_arrow`: Independent branchwise Schur completion preserves zero
   branch-to-branch coupling and only updates the `s₀ × s₀` hub matrix; modular hub coset shifts
   factor out identically.
7. `primal_beats_thmC_plus_criterion`: Certifies `2 e ln 2 < 4` so whenever required Stage-2
   precision satisfies `b ≤ 4 s` (`s ≥ b / 4`), primal saddle-point enumeration beats `4^s`.
8. `joint_finite_n_d_tradeoff_256`: Certifies exact `n = 256` finite evaluation of `RateSqrtSix`
   (`d_two 256 = 12`, `g_two 256 = 2`, `Y_two 256 = 74529`, `work_two 256 > 2^112`) vs tight
   `d = 8, h₁ = 4, Y = 2^16` (`work < 2^97` and `> 2^27×` total `ThmC+` reduction).
-/

namespace GlvNetFwht

open scoped BigOperators Matrix

/-! ## Part A: Node–Frequency Lifting Degree, Regrouping Invariance, & Master `(δ, β)` Ladder -/

/-- Quadratic scaling of Eisenstein norm and general bilinear forms under `Y`-dilation, paired with
the univariate Lagrange non-determination obstruction for `N` nodes vs `t_star`. -/
theorem elliptic_net_degree_quad_scaling :
    (∀ (Y x y : ℤ), (Y * x) ^ 2 - (Y * x) * (Y * y) + (Y * y) ^ 2 = Y ^ 2 * (x ^ 2 - x * y + y ^ 2)) ∧
      (∀ {n : ℕ} (Y : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, A i j * (Y * v i) * (Y * v j)) =
          Y ^ 2 * ∑ i : Fin n, ∑ j : Fin n, A i j * v i * v j) ∧
      (∀ {K : Type*} [Field K] (N : ℕ) (t : Fin N → K) (t_star : K),
        (∀ j : Fin N, t j ≠ t_star) →
          let P : Polynomial K := ∏ j : Fin N, (Polynomial.X - Polynomial.C (t j))
          P.natDegree = N ∧ (∀ j : Fin N, P.eval (t j) = 0) ∧ P.eval t_star ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y x y
    ring
  · intro n Y A v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro K _ N t t_star ht P
    have hdeg : P.natDegree = N := by
      dsimp [P]
      rw [Polynomial.natDegree_prod (s := Finset.univ) (f := fun j => Polynomial.X - Polynomial.C (t j))
        (fun j _ => Polynomial.X_sub_C_ne_zero (t j))]
      simp
    have heval_zero : ∀ j : Fin N, P.eval (t j) = 0 := by
      intro j
      dsimp [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp
    have heval_star : P.eval t_star ≠ 0 := by
      dsimp [P]
      rw [Polynomial.eval_prod]
      change (∏ j : Fin N, Polynomial.eval t_star (Polynomial.X - Polynomial.C (t j))) ≠ 0
      rw [Finset.prod_ne_zero_iff]
      intro j _
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (ht j).symm
    exact ⟨hdeg, heval_zero, heval_star⟩

/-- Regrouping invariance & ungrouped (`g = 1`) blowup:
(1) scaling `(c ↦ c / r)` leaves the balanced optimum `√((δ + 2) * β)` invariant;
(2) for any fixed `c > 0`, ungrouping down to `g = 1` (`d ~ √n`) exceeds `c √(n log₂ n)`
    once `4 * c^2 < log₂ n`. -/
theorem regrouping_rate_invariance :
    (∀ {δ β r c : ℝ}, 0 ≤ δ → 0 < β → 0 < r → 0 < c →
      Real.sqrt ((δ + 2) * β) ≤ (δ + 2) / (2 * (c / r)) + β * (c / r) / 2) ∧
      (∀ {c : ℝ} {n : ℕ}, 0 < c → 2 ≤ n → 4 * c ^ 2 < Real.logb 2 n →
        c * Real.sqrt ((n : ℝ) * Real.logb 2 n) < (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * Real.logb 2 n) := by
  refine ⟨?_, ?_⟩
  · intro δ β r c hδ hβ hr hc
    exact (master_rate_alpha_beta_optimum (by linarith) hβ (div_pos hc hr)).1
  · intro c n hc hn hlog
    have hlog2 : (1 : ℝ) ≤ Real.logb 2 n := by
      have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) h1
      simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h2
    have hL_pos : 0 < Real.logb 2 n := by linarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrtL_pos : 0 < Real.sqrt (Real.logb 2 n) := Real.sqrt_pos.mpr hL_pos
    have hsq : c * Real.sqrt (Real.logb 2 n) < (1 / 2 : ℝ) * Real.logb 2 n := by
      have hsq1 : (c * Real.sqrt (Real.logb 2 n)) ^ 2 < ((1 / 2 : ℝ) * Real.logb 2 n) ^ 2 := by
        calc (c * Real.sqrt (Real.logb 2 n)) ^ 2
            = c ^ 2 * (Real.sqrt (Real.logb 2 n) ^ 2) := by ring
          _ = c ^ 2 * Real.logb 2 n := by rw [Real.sq_sqrt hL_pos.le]
          _ < (1 / 4 : ℝ) * Real.logb 2 n * Real.logb 2 n := by nlinarith
          _ = ((1 / 2 : ℝ) * Real.logb 2 n) ^ 2 := by ring
      nlinarith
    rw [Real.sqrt_mul hn_nn]
    nlinarith

/-- Generalized `(δ, β)` master-rate optimum and strict subexponential constant ladder
`√2 < √3 < 2 < √6` (`δ = 0, β = 1` and `δ = 2, β = 1/2` both attain `√2`). -/
theorem master_rate_delta_beta_ladder :
    (∀ {δ β c : ℝ}, 0 ≤ δ → 0 < β → 0 < c →
      Real.sqrt ((δ + 2) * β) ≤ (δ + 2) / (2 * c) + β * c / 2 ∧
        (δ + 2) / (2 * Real.sqrt ((δ + 2) / β)) + β * Real.sqrt ((δ + 2) / β) / 2 =
          Real.sqrt ((δ + 2) * β)) ∧
      Real.sqrt ((0 + 2 : ℝ) * 1) = Real.sqrt ((2 + 2 : ℝ) * (1 / 2)) ∧
      Real.sqrt 2 < Real.sqrt 3 ∧ Real.sqrt 3 < (2 : ℝ) ∧ (2 : ℝ) < Real.sqrt 6 := by
  refine ⟨?_, ?_, ?_, ?_, two_lt_sqrt_six⟩
  · intro δ β c hδ hβ hc
    exact master_rate_alpha_beta_optimum (by linarith) hβ hc
  · norm_num
  · exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have hs3 : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]

/-- Bilinear node-by-frequency rank identity and nontrivial kernel obstruction:
(1) A rank-`R` decomposition `G(k, r) = ∑ u, a u k * b u r` collapses the `N × M` bilinear sum
    `∑ k, ∑ r, lam k * c r * G(k, r)` into `R` uncoupled inner products;
(2) Whenever `R < M`, there exists a nonzero frequency weight vector `w : Fin M → ℂ` annihilating
    all `N` nodes identically (so a full-column-rank `N × M` matrix admits no rank `< M` cutoff). -/
theorem node_freq_bilinear_rank_bound {N M R : ℕ}
    (a : Fin R → Fin N → ℂ) (b : Fin R → Fin M → ℂ) (G : Fin N → Fin M → ℂ)
    (hG : ∀ k : Fin N, ∀ r : Fin M, G k r = ∑ u : Fin R, a u k * b u r) :
    (∀ (lam : Fin N → ℂ) (c : Fin M → ℂ),
      ∑ k : Fin N, ∑ r : Fin M, lam k * c r * G k r =
        ∑ u : Fin R, (∑ k : Fin N, lam k * a u k) * (∑ r : Fin M, c r * b u r)) ∧
      (R < M → ∃ w : Fin M → ℂ, w ≠ 0 ∧ ∀ k : Fin N, (∑ r : Fin M, G k r * w r) = 0) := by
  refine ⟨?_, ?_⟩
  · intro lam c
    have hpt : ∀ k : Fin N, ∀ r : Fin M,
        lam k * c r * G k r = ∑ u : Fin R, (lam k * a u k) * (c r * b u r) := by
      intro k r
      rw [hG k r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  · intro hRM
    let Ψ : (Fin M → ℂ) →ₗ[ℂ] (Fin R → ℂ) :=
      { toFun := fun w u => ∑ r : Fin M, b u r * w r
        map_add' := fun x y => by
          ext u
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s x => by
          ext u
          simp [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring }
    have hrk : Module.finrank ℂ (LinearMap.range Ψ) + Module.finrank ℂ (LinearMap.ker Ψ) = M := by
      simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker Ψ
    have hrange_le : Module.finrank ℂ (LinearMap.range Ψ) ≤ R := by
      have h1 : Module.finrank ℂ (LinearMap.range Ψ) ≤ Module.finrank ℂ (Fin R → ℂ) :=
        Submodule.finrank_le (LinearMap.range Ψ)
      simpa [Module.finrank_fin_fun] using h1
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Ψ) := by omega
    have : Nontrivial (LinearMap.ker Ψ) := Module.finrank_pos_iff.mp hker_pos
    obtain ⟨⟨w, hw_ker⟩, hw_ne0⟩ := exists_ne (0 : LinearMap.ker Ψ)
    have hw_nz : w ≠ 0 := fun h => hw_ne0 (Subtype.ext h)
    have hbw : ∀ u : Fin R, ∑ r : Fin M, b u r * w r = 0 := fun u =>
      congrFun (LinearMap.mem_ker.mp hw_ker) u
    refine ⟨w, hw_nz, fun k => ?_⟩
    simp_rw [hG k]
    have hterm : ∀ r : Fin M, (∑ u : Fin R, a u k * b u r) * w r =
        ∑ u : Fin R, a u k * (b u r * w r) := by
      intro r
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [← Finset.mul_sum, hbw u, mul_zero]

/-! ## Part B: Block-Arrow Partial Siegel Decoupling, `Primal` Crossover, & Finite `n=256` Tradeoff -/

/-- Exact Block-Arrow Gaussian factorization:
conditioning on the `s₀`-dimensional hub `x ∈ X`, all `h₁` decoupled branch sums factor across `∏_ν`,
cutting exponential complexity from `4^{h₁ b}` to `h₁ · 4^b` (`h₁ ≥ 2, b ≥ 1`). -/
theorem block_arrow_gaussian_factorization {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (h1 : ℕ) (Y : Fin h1 → Finset β)
    (φ0 : α → ℂ) (K : Fin h1 → α → β → ℂ) :
    (∑ x ∈ X, ∑ y ∈ Fintype.piFinset Y, φ0 x * ∏ ν : Fin h1, K ν x (y ν) =
      ∑ x ∈ X, φ0 x * ∏ ν : Fin h1, ∑ yν ∈ Y ν, K ν x yν) ∧
      (∀ b : ℕ, 2 ≤ h1 → 1 ≤ b → h1 * 4 ^ b < 4 ^ (h1 * b)) := by
  constructor
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, Finset.prod_univ_sum]
  · intro b hh1 hb
    clear Y φ0 K X
    have h4b_ge : 4 ≤ 4 ^ b := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    induction h1 with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hh1 with hm1 | hmgt
      · have hm : m = 1 := by omega
        subst hm
        simp only [Nat.reduceAdd, two_mul, pow_add]
        nlinarith
      · have hm2 : 2 ≤ m := by omega
        have ihm := ih hm2
        have hpow_ge : 4 ^ b ≤ 4 ^ (m * b) := by
          apply Nat.pow_le_pow_right (by norm_num)
          calc b = 1 * b := (one_mul b).symm
            _ ≤ m * b := Nat.mul_le_mul_right b (by omega)
        have hstep : 4 ^ (m * b) * 4 ≤ 4 ^ ((m + 1) * b) := by
          rw [show (m + 1) * b = m * b + b by ring, pow_add]
          exact Nat.mul_le_mul_left (4 ^ (m * b)) h4b_ge
        calc (m + 1) * 4 ^ b = m * 4 ^ b + 4 ^ b := by ring
          _ < 4 ^ (m * b) + 4 ^ (m * b) := by linarith
          _ < 4 ^ (m * b) * 4 := by nlinarith [Nat.one_le_pow (m * b) 4 (by norm_num)]
          _ ≤ 4 ^ ((m + 1) * b) := hstep

/-- Branch-by-branch partial Siegel / Schur completion preserves zero branch-to-branch coupling
(`k_ν` vs `k_{ν'}`) and only updates the `s₀ × s₀` hub matrix; modular hub-coset shifts `x ↦ x + m q`
factor identically modulo `m`. -/
theorem branch_partial_siegel_preserves_arrow {R : Type*} [CommRing R]
    {h1 s0 b : ℕ} (W : Fin h1 → Matrix (Fin b) (Fin b) R)
    (hSym : ∀ ν : Fin h1, (W ν)ᵀ = W ν)
    (B : Fin h1 → Matrix (Fin s0) (Fin b) R) (x : Fin s0 → R) (k : Fin h1 → (Fin b → R)) :
    (∑ ν : Fin h1,
      dotProduct (k ν + (B ν)ᵀ *ᵥ x) (W ν *ᵥ (k ν + (B ν)ᵀ *ᵥ x)) =
      (∑ ν : Fin h1, dotProduct (k ν) (W ν *ᵥ k ν)) +
        2 * (∑ ν : Fin h1, dotProduct (k ν) (W ν *ᵥ ((B ν)ᵀ *ᵥ x))) +
        dotProduct x ((∑ ν : Fin h1, B ν * W ν * (B ν)ᵀ) *ᵥ x)) ∧
      (∀ (m : ℕ) (a t : ℤ), m ≠ 0 →
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℂ) + (m : ℂ) * t) / m)) =
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / m))) := by
  constructor
  · have hterm : ∀ ν : Fin h1,
        dotProduct (k ν + (B ν)ᵀ *ᵥ x) (W ν *ᵥ (k ν + (B ν)ᵀ *ᵥ x)) =
          dotProduct (k ν) (W ν *ᵥ k ν) +
            2 * dotProduct (k ν) (W ν *ᵥ ((B ν)ᵀ *ᵥ x)) +
            dotProduct x ((B ν * W ν * (B ν)ᵀ) *ᵥ x) := by
      intro ν
      set u : Fin b → R := (B ν)ᵀ *ᵥ x
      have hsym_cross : dotProduct u (W ν *ᵥ k ν) = dotProduct (k ν) (W ν *ᵥ u) := by
        calc u ⬝ᵥ (W ν *ᵥ k ν)
            = (u ᵥ* W ν) ⬝ᵥ k ν := Matrix.dotProduct_mulVec u (W ν) (k ν)
          _ = (W ν *ᵥ u) ⬝ᵥ k ν := by rw [← Matrix.vecMul_transpose, hSym ν]
          _ = k ν ⬝ᵥ (W ν *ᵥ u) := dotProduct_comm _ _
      have hhub : dotProduct u (W ν *ᵥ u) = dotProduct x ((B ν * W ν * (B ν)ᵀ) *ᵥ x) := by
        have hu_vec : u = x ᵥ* B ν := by
          dsimp [u]
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        calc u ⬝ᵥ (W ν *ᵥ u)
            = (x ᵥ* B ν) ⬝ᵥ (W ν *ᵥ u) := by rw [hu_vec]
          _ = x ⬝ᵥ (B ν *ᵥ (W ν *ᵥ u)) := (Matrix.dotProduct_mulVec x (B ν) (W ν *ᵥ u)).symm
          _ = x ⬝ᵥ ((B ν * W ν * (B ν)ᵀ) *ᵥ x) := by
              dsimp [u]
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      calc dotProduct (k ν + u) (W ν *ᵥ (k ν + u))
          = dotProduct (k ν + u) (W ν *ᵥ k ν + W ν *ᵥ u) := by rw [Matrix.mulVec_add]
        _ = dotProduct (k ν) (W ν *ᵥ k ν) + dotProduct (k ν) (W ν *ᵥ u) +
              (dotProduct u (W ν *ᵥ k ν) + dotProduct u (W ν *ᵥ u)) := by
              rw [add_dotProduct, dotProduct_add, dotProduct_add]
        _ = dotProduct (k ν) (W ν *ᵥ k ν) + 2 * dotProduct (k ν) (W ν *ᵥ u) +
              dotProduct x ((B ν * W ν * (B ν)ᵀ) *ᵥ x) := by
              rw [hsym_cross, hhub]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Matrix.sum_mulVec, dotProduct_sum]
  · intro m a t hm
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hsplit : (((a : ℂ) + (m : ℂ) * t) / m) = (a : ℂ) / m + (t : ℂ) := by
      field_simp [hmC]
    rw [hsplit]
    have harg : 2 * ↑Real.pi * Complex.I * ((a : ℂ) / m + (t : ℂ)) =
        2 * ↑Real.pi * Complex.I * ((a : ℂ) / m) + (t : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact `Primal` saddle-ellipsoid vs `Theorem C+` crossover criterion:
since `2 * e * ln 2 < 4`, whenever required precision satisfies `b ≤ 4 * s` (`s ≥ b / 4`),
the continuous saddle-volume proxy `(2 e b ln 2 / s)^{s/2}` strictly beats `4^s = 16^{s/2}`. -/
theorem primal_beats_thmC_plus_criterion :
    2 * Real.exp 1 * Real.log 2 < 4 ∧
      (∀ {s b : ℝ}, 0 < s → 0 < b → b ≤ 4 * s →
        (2 * Real.exp 1 * b * Real.log 2 / s) ^ (s / 2) < (4 : ℝ) ^ s) := by
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hlog_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hconst : 2 * Real.exp 1 * Real.log 2 < 4 := by nlinarith
  refine ⟨hconst, ?_⟩
  intro s b hs hb hbs
  have hbase_pos : 0 < 2 * Real.exp 1 * b * Real.log 2 / s := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hbase_lt : 2 * Real.exp 1 * b * Real.log 2 / s < 16 := by
    rw [div_lt_iff₀ hs]
    have hmul : (2 * Real.exp 1 * Real.log 2) * b < 4 * (4 * s) := by
      have h1 : 2 * Real.exp 1 * Real.log 2 * b ≤ 2 * Real.exp 1 * Real.log 2 * (4 * s) :=
        mul_le_mul_of_nonneg_left hbs (by positivity)
      have h2 : 2 * Real.exp 1 * Real.log 2 * (4 * s) < 4 * (4 * s) :=
        mul_lt_mul_of_pos_right hconst (by positivity)
      linarith
    linarith
  have hrpow := Real.rpow_lt_rpow hbase_pos.le hbase_lt (by positivity : 0 < s / 2)
  have h16 : (16 : ℝ) ^ (s / 2) = (4 : ℝ) ^ s := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rwa [h16] at hrpow

/-- Exact `n = 256` finite evaluation of `RateSqrtSix.lean` vs jointly tuned `d = 8, h₁ = 4, Y = 2^16`:
unadjusted asymptotic ceilings give `d_two 256 = 12`, `g_two 256 = 2`, `Y_two 256 = 74529`,
`work_two 256 > 2^112`, whereas tight `d = 8` satisfies half-coverage `(2^16)^8 = 2^128` with
outer work `< 2^97` and slashes the combined `(s_macro + 1) * 4^{s_macro}` product by `> 2^27×`. -/
theorem joint_finite_n_d_tradeoff_256 :
    Nat.clog 2 256 = 8 ∧
      a 256 = 16 ∧
      k_glv 256 = 4 ∧
      B_eis 256 = 273 ∧
      d_two 256 = 12 ∧
      g_two 256 = 2 ∧
      Y_two 256 = 74529 ∧
      (2 : ℝ) ^ 112 < work_two 256 ∧
      ((2 ^ 16 : ℕ) ^ 8 = 2 ^ 128 ∧
        ((2 : ℝ) ^ 16) ^ 2 + ((2 : ℝ) ^ 16) ^ 4 * (256 : ℝ) ^ 4 < (2 : ℝ) ^ 97) ∧
      ((15 : ℝ) * 4 ^ 14 * (((2 : ℝ) ^ 16) ^ 2 + ((2 : ℝ) ^ 16) ^ 4 * (256 : ℝ) ^ 4) *
          (2 : ℝ) ^ 27 <
        (21 : ℝ) * 4 ^ 20 * work_two 256) := by
  have hclog : Nat.clog 2 256 = 8 := by decide
  have ha : a 256 = 16 := by
    unfold a
    rw [show ((256 : ℕ) : ℝ) = (16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hk : k_glv 256 = 4 := by
    unfold k_glv
    rw [ha]
    norm_num
  have hA : A_glv 256 = 16 := by
    unfold A_glv
    rw [hk]
    norm_num
  have hB : B_eis 256 = 273 := by
    unfold B_eis
    rw [hA]
    norm_num
  have hsqrt32_gt : (11 : ℝ) < 2 * Real.sqrt 32 := by
    have hsq : (11 : ℝ) ^ 2 < (2 * Real.sqrt 32) ^ 2 := by
      calc (11 : ℝ) ^ 2 = 121 := by norm_num
        _ < 4 * 32 := by norm_num
        _ = 4 * Real.sqrt 32 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = (2 * Real.sqrt 32) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg 32]
  have hsqrt32_le : 2 * Real.sqrt 32 ≤ (12 : ℝ) := by
    have hsq : (2 * Real.sqrt 32) ^ 2 ≤ (12 : ℝ) ^ 2 := by
      calc (2 * Real.sqrt 32) ^ 2 = 4 * Real.sqrt 32 ^ 2 := by ring
        _ = 4 * 32 := by rw [Real.sq_sqrt (by norm_num)]
        _ ≤ 144 := by norm_num
        _ = (12 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 32]
  have hd : d_two 256 = 12 := by
    unfold d_two d_param raw
    rw [hclog]
    rw [show ((256 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 32 by norm_num]
    exact Nat.ceil_eq_iff (by norm_num : 12 ≠ 0) |>.mpr ⟨by exact_mod_cast hsqrt32_gt, by exact_mod_cast hsqrt32_le⟩
  have hg : g_two 256 = 2 := by
    change ⌈(a 256 : ℝ) / d_two 256⌉₊ = 2
    rw [ha, hd]
    exact Nat.ceil_eq_iff (by norm_num : 2 ≠ 0) |>.mpr ⟨by norm_num, by norm_num⟩
  have hY : Y_two 256 = 74529 := by
    change B_eis 256 ^ g_two 256 = 74529
    rw [hB, hg]
    norm_num
  have hwork : work_two 256 = (74529 : ℝ) ^ 2 + (74529 : ℝ) ^ 4 * (256 : ℝ) ^ 6 := by
    unfold work_two work_param Y_param d_param
    change (Y_two 256 : ℝ) ^ 2 + (Y_two 256 : ℝ) ^ 4 * ((256 : ℕ) : ℝ) ^ ((d_two 256 : ℝ) / 2) = _
    rw [hY, hd]
    norm_num
  refine ⟨hclog, ha, hk, hB, hd, hg, hY, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [hwork]
    norm_num
  · rw [hwork]
    norm_num

end GlvNetFwht
