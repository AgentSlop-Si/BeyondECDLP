import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import GlvNetFwht.RadialPlateauAndBkz

/-!
# Siegel-Domain Klein Sampling, Schur-Split Hybrid, & Universal 1-Parameter `c = 2` Barriers

This module formalizes the 9 machine-checked theorems backing `Exp14_SiegelKleinAndAnisotropic.cs`:

1. `klein_unbiased_and_rel_variance`: Exact unbiasedness and relative variance decomposition
   `Var(X) / ‖T‖² = κ_Klein * ρ_red² - 1` for sequential discrete-Gaussian Klein importance
   sampling on any Siegel-reduced lattice support.
2. `klein_weight_ratio_bound`: Exact importance-weight overhead bounds
   `1 ≤ κ_Klein ≤ Wmax / Wmin` whenever `Wmin ≤ W z ≤ Wmax`.
3. `mc_precision_bits_wall`: Honest precision boundary showing `b`-bit Monte Carlo accuracy
   requires `M ≥ 2^(2b) * (κ * ρ² - 1)` samples (separating moderate-precision speedups from
   exponential-precision `lifting.tex` rounding).
4. `schur_split_phase_identity`: Exact block-Schur quadratic/linear phase splitting identity for
   `z = (zA, zB)` with cross-block `X_AB`.
5. `schur_split_dominates_both`: Optimal Schur-Split Hybrid (`Outer-Ellipsoid(s₁) × Inner-ThmC+(s₂)`)
   deterministically dominates `min(ThmC+(J=0), Primal)` and strictly beats `(s+1) * 4^s`
   whenever `N_out(k) * (s - k + 1) < (s + 1) * 4^k`.
6. `hankel_step_exp_sum_lb`: Unconditional complex-damped non-uniform exponential-sum sparsity
   lower bound via the anti-triangular step Hankel annihilating polynomial: if
   `2 * (L + 1) * eps < 1`, no `M ≤ L`-term sum `∑ c_j z_j^n` (arbitrary `c_j, z_j ∈ ℂ`)
   can approximate `1_{[0, L]}` on `[0, 2L]` within `eps`.
7. `anisotropic_quadratic_lb`: Isotropic global optimality among all positive diagonal quadratic
   forms `∑ w_j k_j²` (both fixed-radius gap ratio `≥ w_max / w_min ≥ 1` and fixed-volume
   optimality `w_min * K_geom² ≤ R`).
8. `linear_proj_ball_annulus_barrier`: For any `h₁ ≥ 2` and integer projection `α : Fin h₁ → ℤ`,
   either `‖v‖² ≥ (K_out - K_in)²` on an orthogonal pair vector `v ⊥ α` (forcing `Ω(Y²)` range),
   or there exists an integer Zone-2 vector `t • v` colliding identically with the Zone-1 origin.
9. `linear_phase_parseval_sparsity_lb`: Multi-coordinate Parseval sparsity lower bound for any
   `M`-term linear-phase indicator on a finite abelian grid `G`.
-/

namespace GlvNetFwht

open scoped BigOperators

/-! ## 1. Exact Unbiased Siegel-Domain Klein Importance Sampling -/

/-- Exact unbiasedness and relative variance factorization for Klein importance sampling:
if `w z = q z * W z`, `∑ q z = 1`, and `‖φ z‖ = 1` on `S`, then `E_q[W φ] = T`,
`E_q[‖W φ - T‖²] = E_q[W²] - ‖T‖²`, and `Var / ‖T‖² = κ_Klein * ρ_red² - 1`. -/
theorem klein_unbiased_and_rel_variance {α : Type*} (S : Finset α)
    (q w W : α → ℝ) (φ : α → ℂ)
    (hw : ∀ z ∈ S, w z = q z * W z)
    (hq1 : ∑ z ∈ S, q z = 1)
    (hφ : ∀ z ∈ S, ‖φ z‖ = 1) :
    let T : ℂ := ∑ z ∈ S, (w z : ℂ) * φ z
    let Z_plus : ℝ := ∑ z ∈ S, w z
    (∑ z ∈ S, (q z : ℂ) * ((W z : ℂ) * φ z) = T) ∧
      (∑ z ∈ S, q z * ‖(W z : ℂ) * φ z - T‖ ^ 2 = (∑ z ∈ S, q z * (W z) ^ 2) - ‖T‖ ^ 2) ∧
      (0 < ‖T‖ → 0 < Z_plus →
        (∑ z ∈ S, q z * ‖(W z : ℂ) * φ z - T‖ ^ 2) / ‖T‖ ^ 2 =
          ((∑ z ∈ S, q z * (W z) ^ 2) / Z_plus ^ 2) * (Z_plus / ‖T‖) ^ 2 - 1) := by
  intro T Z_plus
  have hunb : ∑ z ∈ S, (q z : ℂ) * ((W z : ℂ) * φ z) = T := by
    dsimp [T]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hw z hz]
    push_cast
    ring
  have hre : ∑ z ∈ S, q z * ((W z : ℂ) * φ z).re = T.re := by
    have h1 := congrArg Complex.re hunb
    rw [Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [Complex.mul_re]
  have him : ∑ z ∈ S, q z * ((W z : ℂ) * φ z).im = T.im := by
    have h1 := congrArg Complex.im hunb
    rw [Complex.im_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [Complex.mul_im]
  have hvar :
      ∑ z ∈ S, q z * ‖(W z : ℂ) * φ z - T‖ ^ 2 = (∑ z ∈ S, q z * (W z) ^ 2) - ‖T‖ ^ 2 := by
    have hterm : ∀ z ∈ S,
        q z * ‖(W z : ℂ) * φ z - T‖ ^ 2 =
          q z * (W z) ^ 2 + q z * ‖T‖ ^ 2 -
            2 * T.re * (q z * ((W z : ℂ) * φ z).re) -
            2 * T.im * (q z * ((W z : ℂ) * φ z).im) := by
      intro z hz
      set x : ℂ := (W z : ℂ) * φ z
      have hns : ‖x - T‖ ^ 2 = (x.re - T.re) * (x.re - T.re) + (x.im - T.im) * (x.im - T.im) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
      have hxsq : x.re * x.re + x.im * x.im = (W z) ^ 2 := by
        have h1 : x.re * x.re + x.im * x.im = Complex.normSq x := by
          rw [← Complex.normSq_apply]
        have h2 : Complex.normSq (W z : ℂ) = (W z) ^ 2 := by
          rw [Complex.normSq_apply]
          simp [sq]
        have h3 : Complex.normSq (φ z) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hφ z hz, one_pow]
        rw [h1]
        dsimp [x]
        rw [Complex.normSq_mul, h2, h3, mul_one]
      have hTsq : T.re * T.re + T.im * T.im = ‖T‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hexp : ‖x - T‖ ^ 2 = (W z) ^ 2 + ‖T‖ ^ 2 - 2 * T.re * x.re - 2 * T.im * x.im := by
        linarith [hns, hxsq, hTsq]
      rw [hexp]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hq1, hre, him]
    have hTsq : T.re * T.re + T.im * T.im = ‖T‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  refine ⟨hunb, hvar, fun hTpos hZpos => ?_⟩
  rw [hvar]
  field_simp [hTpos.ne', hZpos.ne']

/-- Exact importance-weight ratio bounds for Klein sampling:
if `0 < Wmin ≤ W z ≤ Wmax` on `S` and `q` is a probability distribution on `S`, then
`Wmin ≤ Z_plus` and `1 ≤ κ_Klein ≤ Wmax / Wmin`. -/
theorem klein_weight_ratio_bound {α : Type*} (S : Finset α)
    (q W : α → ℝ) {Wmin Wmax : ℝ}
    (hWmin : 0 < Wmin) (hWle : Wmin ≤ Wmax)
    (hq0 : ∀ z ∈ S, 0 ≤ q z)
    (hq1 : ∑ z ∈ S, q z = 1)
    (hW : ∀ z ∈ S, Wmin ≤ W z ∧ W z ≤ Wmax) :
    let Z_plus : ℝ := ∑ z ∈ S, q z * W z
    Wmin ≤ Z_plus ∧
      1 ≤ (∑ z ∈ S, q z * (W z) ^ 2) / Z_plus ^ 2 ∧
      (∑ z ∈ S, q z * (W z) ^ 2) / Z_plus ^ 2 ≤ Wmax / Wmin := by
  intro Z_plus
  have hZ_ge : Wmin ≤ Z_plus := by
    calc Wmin = (∑ z ∈ S, q z) * Wmin := by rw [hq1, one_mul]
      _ = ∑ z ∈ S, q z * Wmin := by rw [Finset.sum_mul]
      _ ≤ ∑ z ∈ S, q z * W z :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hW z hz).1 (hq0 z hz)
  have hZ_pos : 0 < Z_plus := lt_of_lt_of_le hWmin hZ_ge
  have hcs : Z_plus ^ 2 ≤ ∑ z ∈ S, q z * (W z) ^ 2 := by
    have hnn : 0 ≤ ∑ z ∈ S, q z * (W z - Z_plus) ^ 2 :=
      Finset.sum_nonneg fun z hz => mul_nonneg (hq0 z hz) (sq_nonneg _)
    have hexp : ∑ z ∈ S, q z * (W z - Z_plus) ^ 2 =
        (∑ z ∈ S, q z * (W z) ^ 2) - 2 * Z_plus * Z_plus + Z_plus ^ 2 := by
      have h1 : ∀ z ∈ S,
          q z * (W z - Z_plus) ^ 2 =
            q z * (W z) ^ 2 - 2 * Z_plus * (q z * W z) + q z * Z_plus ^ 2 := by
        intro z _
        ring
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hq1, one_mul]
    linarith
  have hge1 : 1 ≤ (∑ z ∈ S, q z * (W z) ^ 2) / Z_plus ^ 2 :=
    (one_le_div (sq_pos_of_pos hZ_pos)).mpr hcs
  have hnum_le : ∑ z ∈ S, q z * (W z) ^ 2 ≤ Wmax * Z_plus := by
    calc ∑ z ∈ S, q z * (W z) ^ 2
        ≤ ∑ z ∈ S, q z * (Wmax * W z) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hWz0 : 0 ≤ W z := le_trans hWmin.le (hW z hz).1
          have hsq : (W z) ^ 2 ≤ Wmax * W z := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hW z hz).2 hWz0
          exact mul_le_mul_of_nonneg_left hsq (hq0 z hz)
      _ = Wmax * Z_plus := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
  have hle : (∑ z ∈ S, q z * (W z) ^ 2) / Z_plus ^ 2 ≤ Wmax / Wmin := by
    have hWmax0 : 0 ≤ Wmax := le_trans hWmin.le hWle
    calc (∑ z ∈ S, q z * (W z) ^ 2) / Z_plus ^ 2
        ≤ (Wmax * Z_plus) / Z_plus ^ 2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ = Wmax / Z_plus := by field_simp [hZ_pos.ne']
      _ ≤ Wmax / Wmin := div_le_div_of_nonneg_left hWmax0 hWmin hZ_ge
  exact ⟨hZ_ge, hge1, hle⟩

/-- Honest precision boundary for Monte Carlo sampling: achieving `b`-bit relative accuracy
(`ε = 2^(-b)`) forces `M ≥ 2^(2b) * (κ * ρ² - 1)`. -/
theorem mc_precision_bits_wall (M b : ℕ) {κ ρ : ℝ}
    (hM : 0 < M) (_hkr : 1 < κ * ρ ^ 2)
    (hvar : (κ * ρ ^ 2 - 1) / (M : ℝ) ≤ (1 / (2 : ℝ) ^ b) ^ 2) :
    (2 : ℝ) ^ (2 * b) * (κ * ρ ^ 2 - 1) ≤ (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * b) := by positivity
  have hpow : (1 / (2 : ℝ) ^ b) ^ 2 = 1 / (2 : ℝ) ^ (2 * b) := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm]
  rw [hpow, div_le_div_iff₀ hMpos h2pos] at hvar
  linarith

/-! ## 2. Exact Deterministic Schur-Split Hybrid (`Outer-Ellipsoid × Inner-ThmC+`) -/

/-- Exact block-Schur quadratic and linear phase decomposition for `z = (zA, zB)`:
fixing outer coordinates `zB` preserves the inner quadratic form `X_AA` and shifts only the
inner linear term `L_A ↦ L_A + X_AB * zB`. -/
theorem schur_split_phase_identity {s1 s2 : ℕ}
    (zA : Fin s2 → ℝ) (zB : Fin s1 → ℝ)
    (X_AA : Fin s2 → Fin s2 → ℝ) (X_AB : Fin s2 → Fin s1 → ℝ) (X_BB : Fin s1 → Fin s1 → ℝ)
    (L_A : Fin s2 → ℝ) (L_B : Fin s1 → ℝ) :
    (∑ i : Fin s2, ∑ j : Fin s2, zA i * X_AA i j * zA j) +
        2 * (∑ i : Fin s2, ∑ k : Fin s1, zA i * X_AB i k * zB k) +
        (∑ k : Fin s1, ∑ l : Fin s1, zB k * X_BB k l * zB l) +
        2 * (∑ i : Fin s2, L_A i * zA i) +
        2 * (∑ k : Fin s1, L_B k * zB k) =
      ((∑ k : Fin s1, ∑ l : Fin s1, zB k * X_BB k l * zB l) +
          2 * (∑ k : Fin s1, L_B k * zB k)) +
        ((∑ i : Fin s2, ∑ j : Fin s2, zA i * X_AA i j * zA j) +
          2 * (∑ i : Fin s2, (L_A i + ∑ k : Fin s1, X_AB i k * zB k) * zA i)) := by
  have hlin :
      ∑ i : Fin s2, (L_A i + ∑ k : Fin s1, X_AB i k * zB k) * zA i =
        (∑ i : Fin s2, L_A i * zA i) +
          ∑ i : Fin s2, ∑ k : Fin s1, zA i * X_AB i k * zB k := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hlin]
  ring

/-- Optimal deterministic Schur-Split Hybrid (`Outer-Ellipsoid(s₁) × Inner-ThmC+(s - s₁)`)
always dominates `min(ThmC+(J=0), Primal)` and strictly beats `(s + 1) * 4^s` whenever
`N_out(k) * (s - k + 1) < (s + 1) * 4^k`. -/
theorem schur_split_dominates_both (s : ℕ) (N_out : Fin (s + 1) → ℝ)
    (hN0 : N_out ⟨0, by omega⟩ = 1) :
    let splitCost : Fin (s + 1) → ℝ :=
      fun k => N_out k * (((s - k.1 + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (s - k.1))
    (∃ k_opt : Fin (s + 1),
        (∀ k : Fin (s + 1), splitCost k_opt ≤ splitCost k) ∧
        splitCost k_opt ≤ ((s + 1 : ℕ) : ℝ) * (4 : ℝ) ^ s ∧
        splitCost k_opt ≤ N_out ⟨s, by omega⟩) ∧
      (∀ k : Fin (s + 1),
        N_out k * ((s - k.1 + 1 : ℕ) : ℝ) < ((s + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k.1 →
        splitCost k < ((s + 1 : ℕ) : ℝ) * (4 : ℝ) ^ s) := by
  intro splitCost
  constructor
  · obtain ⟨k_opt, _, hk_min⟩ :=
      Finset.exists_min_image Finset.univ splitCost Finset.univ_nonempty
    refine ⟨k_opt, fun k => hk_min k (Finset.mem_univ k), ?_, ?_⟩
    · have h0 := hk_min ⟨0, by omega⟩ (Finset.mem_univ _)
      have hN0' : N_out 0 = 1 := hN0
      have hsc0 : splitCost ⟨0, by omega⟩ = ((s + 1 : ℕ) : ℝ) * (4 : ℝ) ^ s := by
        dsimp [splitCost]
        rw [hN0', one_mul]
      rwa [hsc0] at h0
    · have hs := hk_min ⟨s, by omega⟩ (Finset.mem_univ _)
      have hscs : splitCost ⟨s, by omega⟩ = N_out ⟨s, by omega⟩ := by
        dsimp [splitCost]
        simp
      rwa [hscs] at hs
  · intro k hlt
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (s - k.1) := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt h4pos
    have hpow : (4 : ℝ) ^ k.1 * (4 : ℝ) ^ (s - k.1) = (4 : ℝ) ^ s := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k.1 ≤ s)]
    dsimp [splitCost]
    calc N_out k * (((s - k.1 + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (s - k.1))
        = (N_out k * ((s - k.1 + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ (s - k.1) := by ring
      _ < (((s + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k.1) * (4 : ℝ) ^ (s - k.1) := hmul
      _ = ((s + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ k.1 * (4 : ℝ) ^ (s - k.1)) := by ring
      _ = ((s + 1 : ℕ) : ℝ) * (4 : ℝ) ^ s := by rw [hpow]

/-! ## 3. Universal 1-Parameter `c = 2` Barriers: Hankel, Anisotropic, Linear, & Parseval -/

private lemma prod_X_sub_C_monic_deg {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j))).Monic ∧
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j))).natDegree = s.card := by
  induction s using Finset.induction with
  | empty =>
    simp [Polynomial.monic_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hlin : (Polynomial.X - Polynomial.C (z a)).Monic := Polynomial.monic_X_sub_C (z a)
    refine ⟨hlin.mul ih.1, ?_⟩
    rw [Polynomial.natDegree_mul hlin.ne_zero ih.1.ne_zero, Polynomial.natDegree_X_sub_C, ih.2]
    omega

/-- Unconditional anti-triangular Hankel sparsity lower bound:
for ANY `M ≤ L` complex coefficients `c_j` and arbitrary complex bases `z_j ∈ ℂ` (allowing
arbitrary non-uniform frequencies, complex damping, and unbounded `‖c‖₁`), if
`2 * (L + 1) * eps < 1`, then `T(n) = ∑_{j=1}^M c_j z_j^n` CANNOT approximate `1_{[0, L]}`
within `eps` on `[0, 2L]`. -/
theorem hankel_step_exp_sum_lb {M L : ℕ} {eps : ℝ}
    (hML : M ≤ L) (_heps : 0 ≤ eps) (hsmall : 2 * ((L : ℝ) + 1) * eps < 1)
    (c z : Fin M → ℂ) (T : ℕ → ℂ)
    (hT : ∀ n : ℕ, T n = ∑ j : Fin M, c j * (z j) ^ n) :
    ¬ ((∀ n : ℕ, n ≤ L → ‖T n - 1‖ ≤ eps) ∧
       (∀ n : ℕ, L < n → n ≤ 2 * L → ‖T n‖ ≤ eps)) := by
  rintro ⟨h1, h0⟩
  let P : Polynomial ℂ := ∏ j : Fin M, (Polynomial.X - Polynomial.C (z j))
  have hP := prod_X_sub_C_monic_deg (Finset.univ : Finset (Fin M)) z
  have hP_monic : P.Monic := hP.1
  have hP_deg : P.natDegree = M := hP.2.trans (Fintype.card_fin M)
  let v : Fin (L + 1) → ℂ := fun b => P.coeff b.1
  have hvM : v ⟨M, by omega⟩ = 1 := by
    dsimp [v]
    rw [← hP_deg]
    exact hP_monic.coeff_natDegree
  have hPeval_zero : ∀ j : Fin M, P.eval (z j) = 0 := by
    intro j
    dsimp [P]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp
  have hPeval_sum : ∀ j : Fin M, ∑ b : Fin (L + 1), v b * (z j) ^ b.1 = 0 := by
    intro j
    have hlt : P.natDegree < L + 1 := by omega
    have hsum : P.eval (z j) = ∑ i ∈ Finset.range (L + 1), P.coeff i * (z j) ^ i :=
      Polynomial.eval_eq_sum_range' hlt (z j)
    rw [← Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (z j) ^ i) (L + 1)] at hsum
    exact hsum.symm.trans (hPeval_zero j)
  have hTv : ∀ a : Fin (L + 1), ∑ b : Fin (L + 1), T (a.1 + b.1) * v b = 0 := by
    intro a
    simp_rw [hT, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfac :
        ∑ b : Fin (L + 1), c j * (z j) ^ (a.1 + b.1) * v b =
          (c j * (z j) ^ a.1) * ∑ b : Fin (L + 1), v b * (z j) ^ b.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add]
      ring
    rw [hfac, hPeval_sum j, mul_zero]
  let f : ℕ → ℂ := fun n => if n ≤ L then 1 else 0
  let s : Fin (L + 1) → ℂ := fun a => ∑ b : Fin (L + 1), f (a.1 + b.1) * v b
  have hsL : s ⟨L, by omega⟩ = v ⟨0, by omega⟩ := by
    dsimp [s, f]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ 0 := fun h0' => hb (Fin.ext h0')
      have hnot : ¬ L + b.1 ≤ L := by omega
      simp only [hnot, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hs_diff (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ L) :
      s ⟨L - k, by omega⟩ - s ⟨L - k + 1, by omega⟩ = v ⟨k, by omega⟩ := by
    dsimp [s, f]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · have hle1 : L - k + k ≤ L := by omega
      have hnot2 : ¬ L - k + 1 + k ≤ L := by omega
      simp only [hle1, hnot2, ↓reduceIte, one_mul, zero_mul, sub_zero]
    · intro b _ hb
      have hne : b.1 ≠ k := fun h => hb (Fin.ext h)
      by_cases hlt : b.1 < k
      · have hle1 : L - k + b.1 ≤ L := by omega
        have hle2 : L - k + 1 + b.1 ≤ L := by omega
        simp only [hle1, hle2, ↓reduceIte, one_mul, sub_self]
      · have hnot1 : ¬ L - k + b.1 ≤ L := by omega
        have hnot2 : ¬ L - k + 1 + b.1 ≤ L := by omega
        simp only [hnot1, hnot2, ↓reduceIte, zero_mul, sub_self]
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨b_max, _, hb_max⟩ :=
    Finset.exists_max_image Finset.univ (fun b : Fin (L + 1) => ‖v b‖) Finset.univ_nonempty
  obtain ⟨a_max, _, ha_max⟩ :=
    Finset.exists_max_image Finset.univ (fun a : Fin (L + 1) => ‖s a‖) Finset.univ_nonempty
  have hv_pos : (1 : ℝ) ≤ ‖v b_max‖ := by
    have hle := hb_max ⟨M, by omega⟩ (Finset.mem_univ _)
    simpa [hvM] using hle
  have hv_le_2s : ‖v b_max‖ ≤ 2 * ‖s a_max‖ := by
    by_cases hb0 : b_max.1 = 0
    · have hbeq : b_max = ⟨0, by omega⟩ := Fin.ext hb0
      rw [hbeq, ← hsL]
      have h1 := ha_max ⟨L, by omega⟩ (Finset.mem_univ _)
      linarith [norm_nonneg (s a_max)]
    · have hk1 : 1 ≤ b_max.1 := by omega
      have hkL : b_max.1 ≤ L := by omega
      have hsub := hs_diff b_max.1 hk1 hkL
      have hv_eq : v b_max = s ⟨L - b_max.1, by omega⟩ - s ⟨L - b_max.1 + 1, by omega⟩ := by
        calc v b_max = v ⟨b_max.1, by omega⟩ := rfl
          _ = s ⟨L - b_max.1, by omega⟩ - s ⟨L - b_max.1 + 1, by omega⟩ := hsub.symm
      have htri : ‖v b_max‖ ≤ ‖s ⟨L - b_max.1, by omega⟩‖ + ‖s ⟨L - b_max.1 + 1, by omega⟩‖ := by
        rw [hv_eq]
        exact norm_sub_le _ _
      have ha1 := ha_max ⟨L - b_max.1, by omega⟩ (Finset.mem_univ _)
      have ha2 := ha_max ⟨L - b_max.1 + 1, by omega⟩ (Finset.mem_univ _)
      linarith
  have hs_ub : ‖s a_max‖ ≤ ((L : ℝ) + 1) * eps * ‖v b_max‖ := by
    have hdiff_eq : s a_max = ∑ b : Fin (L + 1), (f (a_max.1 + b.1) - T (a_max.1 + b.1)) * v b := by
      dsimp [s]
      have hsub :
          ∑ b : Fin (L + 1), (f (a_max.1 + b.1) - T (a_max.1 + b.1)) * v b =
            (∑ b : Fin (L + 1), f (a_max.1 + b.1) * v b) -
              ∑ b : Fin (L + 1), T (a_max.1 + b.1) * v b := by
        simp_rw [sub_mul]
        exact Finset.sum_sub_distrib _ _
      rw [hsub, hTv a_max, sub_zero]
    rw [hdiff_eq]
    calc ‖∑ b : Fin (L + 1), (f (a_max.1 + b.1) - T (a_max.1 + b.1)) * v b‖
        ≤ ∑ b : Fin (L + 1), ‖(f (a_max.1 + b.1) - T (a_max.1 + b.1)) * v b‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Fin (L + 1), eps * ‖v b_max‖ := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          have herr : ‖f (a_max.1 + b.1) - T (a_max.1 + b.1)‖ ≤ eps := by
            dsimp [f]
            by_cases hle : a_max.1 + b.1 ≤ L
            · simp only [hle, ↓reduceIte]
              rw [norm_sub_rev]
              exact h1 (a_max.1 + b.1) hle
            · simp only [hle, ↓reduceIte, zero_sub, norm_neg]
              exact h0 (a_max.1 + b.1) (by omega) (by omega)
          exact mul_le_mul herr (hb_max b (Finset.mem_univ b)) (norm_nonneg _) _heps
      _ = ((L : ℝ) + 1) * eps * ‖v b_max‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast
          ring
  nlinarith

private lemma prod_ge_const_pow {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ j : Fin n, c ≤ a j) : c ^ n ≤ ∏ j : Fin n, a j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Fin.prod_univ_succ]
    refine mul_le_mul (ha 0) (ih (fun j => a j.succ) (fun j => ha j.succ))
      (pow_nonneg hc m) (le_trans hc (ha 0))

/-- Isotropic global optimality among all positive diagonal quadratic forms `∑ w_j k_j²`:
(a) at fixed radius `K`, `w_max * K²` and `w_max * K² + w_min` are both attained, forcing
range-to-gap ratio `≥ (w_max / w_min) * K² ≥ K²`;
(b) at fixed volume `(K_geom²)^h₁ * ∏ w_j ≤ R^h₁`, `w_min * K_geom² ≤ R` holds universally. -/
theorem anisotropic_quadratic_lb {h1 : ℕ} (hh1 : 2 ≤ h1) (w : Fin h1 → ℕ)
    (hw : ∀ j : Fin h1, 0 < w j) (j_min j_max : Fin h1) (hne : j_min ≠ j_max)
    (hmin : ∀ j : Fin h1, w j_min ≤ w j) (_hmax : ∀ j : Fin h1, w j ≤ w j_max) (K : ℕ) :
    (∃ k0 k1 : Fin h1 → ℤ,
        (∑ j : Fin h1, (w j : ℤ) * (k0 j) ^ 2 = (w j_max : ℤ) * (K : ℤ) ^ 2) ∧
        (∑ j : Fin h1, (w j : ℤ) * (k1 j) ^ 2 = (w j_max : ℤ) * (K : ℤ) ^ 2 + (w j_min : ℤ))) ∧
      ((K : ℝ) ^ 2 ≤ ((w j_max : ℝ) * (K : ℝ) ^ 2) / (w j_min : ℝ)) ∧
      (∀ R K_geom : ℝ, 0 ≤ R → 0 ≤ K_geom →
        (K_geom ^ 2) ^ h1 * (∏ j : Fin h1, (w j : ℝ)) ≤ R ^ h1 →
        (w j_min : ℝ) * K_geom ^ 2 ≤ R) := by
  refine ⟨?_, ?_, ?_⟩
  · let k0 : Fin h1 → ℤ := fun j => if j = j_max then (K : ℤ) else 0
    let k1 : Fin h1 → ℤ := fun j => if j = j_max then (K : ℤ) else if j = j_min then 1 else 0
    refine ⟨k0, k1, ?_, ?_⟩
    · dsimp [k0]
      rw [Finset.sum_eq_single j_max]
      · simp
      · intro j _ hj
        simp only [hj, ↓reduceIte]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    · dsimp [k1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_max)]
      simp only [↓reduceIte]
      have hmem : j_min ∈ Finset.univ.erase j_max :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j_min⟩
      rw [Finset.sum_eq_single j_min]
      · simp only [hne, ↓reduceIte, one_pow, mul_one]
      · intro j hj hjm
        have hjmax : j ≠ j_max := (Finset.mem_erase.mp hj).1
        simp only [hjmax, hjm, ↓reduceIte]
        ring
      · intro h
        exact absurd hmem h
  · have hwmin_pos : (0 : ℝ) < (w j_min : ℝ) := by exact_mod_cast hw j_min
    have hle : (w j_min : ℝ) ≤ (w j_max : ℝ) := by exact_mod_cast hmin j_max
    rw [le_div_iff₀ hwmin_pos]
    calc (K : ℝ) ^ 2 * (w j_min : ℝ)
        = (w j_min : ℝ) * (K : ℝ) ^ 2 := by ring
      _ ≤ (w j_max : ℝ) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · intro R K_geom hR _hK hvol
    have hprod_ge : ((w j_min : ℝ)) ^ h1 ≤ ∏ j : Fin h1, (w j : ℝ) :=
      prod_ge_const_pow (fun j => (w j : ℝ)) (w j_min : ℝ) (by positivity)
        (fun j => by exact_mod_cast hmin j)
    have hpow_le : ((w j_min : ℝ) * K_geom ^ 2) ^ h1 ≤ R ^ h1 := by
      calc ((w j_min : ℝ) * K_geom ^ 2) ^ h1
          = (K_geom ^ 2) ^ h1 * ((w j_min : ℝ)) ^ h1 := by rw [mul_pow, mul_comm]
        _ ≤ (K_geom ^ 2) ^ h1 * (∏ j : Fin h1, (w j : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ ≤ R ^ h1 := hvol
    exact le_of_pow_le_pow_left₀ (by omega : h1 ≠ 0) hR hpow_le

/-- Exact `h₁ ≥ 2` linear-projection ball-annulus barrier:
for any integer projection `α : Fin h₁ → ℤ` and distinct indices `i0 ≠ i1`, either the
orthogonal integer vector `v ⊥ α` has `‖v‖² ≥ (K_out - K_in)²` (forcing `Ω(Y²)` range),
or an explicit integer multiple `t • v` lies strictly inside the Zone-2 annulus while
colliding identically (`α · (t • v) = 0`) with the Zone-1 origin. -/
theorem linear_proj_ball_annulus_barrier {h1 : ℕ} (_hh1 : 2 ≤ h1) (α : Fin h1 → ℤ)
    (i0 i1 : Fin h1) (hne : i0 ≠ i1) {K_in K_out : ℝ}
    (hKin : 0 < K_in) (hKlt : K_in < K_out) :
    let v : Fin h1 → ℤ :=
      if α i0 = 0 then (fun j => if j = i0 then 1 else 0)
      else (fun j => if j = i0 then -α i1 else if j = i1 then α i0 else 0)
    (K_out - K_in) ^ 2 ≤ ∑ j : Fin h1, ((v j : ℝ) ^ 2) ∨
      ∃ t : ℕ,
        (∑ j : Fin h1, α j * ((t : ℤ) * v j) = 0) ∧
        K_in ^ 2 < ∑ j : Fin h1, (((((t : ℤ) * v j : ℤ) : ℝ)) ^ 2) ∧
        ∑ j : Fin h1, (((((t : ℤ) * v j : ℤ) : ℝ)) ^ 2) < K_out ^ 2 := by
  intro v
  have hdot_and_pos :
      (∑ j : Fin h1, α j * v j = 0) ∧ (0 < ∑ j : Fin h1, ((v j : ℝ) ^ 2)) := by
    by_cases h0 : α i0 = 0
    · dsimp [v]
      simp only [h0, ↓reduceIte]
      constructor
      · rw [Finset.sum_eq_single i0]
        · simp [h0]
        · intro j _ hj
          simp only [hj, ↓reduceIte, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single i0]
        · norm_num
        · intro j _ hj
          simp only [hj, ↓reduceIte, Int.cast_zero, sq, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
    · dsimp [v]
      simp only [h0, ↓reduceIte]
      have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
      constructor
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i1]
        · simp only [hne.symm, ↓reduceIte]
          ring
        · intro j hj hj1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
          simp only [hj0, hj1, ↓reduceIte, mul_zero]
        · intro h
          exact absurd hmem h
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i1]
        · simp only [hne.symm, ↓reduceIte]
          have hpos : (0 : ℝ) < (α i0 : ℝ) ^ 2 := by
            have hneR : (α i0 : ℝ) ≠ 0 := by exact_mod_cast h0
            exact sq_pos_of_ne_zero hneR
          have hnn : (0 : ℝ) ≤ ((-α i1 : ℤ) : ℝ) ^ 2 := sq_nonneg _
          linarith
        · intro j hj hj1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
          simp only [hj0, hj1, ↓reduceIte, Int.cast_zero, sq, mul_zero]
        · intro h
          exact absurd hmem h
  by_cases hle : (K_out - K_in) ^ 2 ≤ ∑ j : Fin h1, ((v j : ℝ) ^ 2)
  · exact Or.inl hle
  · right
    have hlt_sq : ∑ j : Fin h1, ((v j : ℝ) ^ 2) < (K_out - K_in) ^ 2 := lt_of_not_ge hle
    set Vsq : ℝ := ∑ j : Fin h1, ((v j : ℝ) ^ 2)
    set V : ℝ := Real.sqrt Vsq
    have hVpos : 0 < V := Real.sqrt_pos.mpr hdot_and_pos.2
    have hVsq : V ^ 2 = Vsq := Real.sq_sqrt hdot_and_pos.2.le
    have hWpos : 0 < K_out - K_in := sub_pos.mpr hKlt
    have hVltW : V < K_out - K_in := by
      nlinarith
    let t : ℕ := ⌊K_in / V⌋₊ + 1
    refine ⟨t, ?_, ?_, ?_⟩
    · have hfac : ∑ j : Fin h1, α j * ((t : ℤ) * v j) = (t : ℤ) * ∑ j : Fin h1, α j * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hdot_and_pos.1, mul_zero]
    · have hsum_eq : ∑ j : Fin h1, (((((t : ℤ) * v j : ℤ) : ℝ)) ^ 2) = ((t : ℝ) * V) ^ 2 := by
        have h1 : ∀ j : Fin h1, (((((t : ℤ) * v j : ℤ) : ℝ)) ^ 2) = (t : ℝ) ^ 2 * ((v j : ℝ) ^ 2) := by
          intro j
          push_cast
          ring
        simp_rw [h1, ← Finset.mul_sum]
        calc (t : ℝ) ^ 2 * Vsq = (t : ℝ) ^ 2 * V ^ 2 := by rw [hVsq]
          _ = ((t : ℝ) * V) ^ 2 := by ring
      rw [hsum_eq]
      have ht_gt : K_in / V < (t : ℝ) := by
        dsimp [t]
        push_cast
        exact Nat.lt_floor_add_one (K_in / V)
      have hprod_gt : K_in < (t : ℝ) * V := (div_lt_iff₀ hVpos).mp ht_gt
      nlinarith
    · have hsum_eq : ∑ j : Fin h1, (((((t : ℤ) * v j : ℤ) : ℝ)) ^ 2) = ((t : ℝ) * V) ^ 2 := by
        have h1 : ∀ j : Fin h1, (((((t : ℤ) * v j : ℤ) : ℝ)) ^ 2) = (t : ℝ) ^ 2 * ((v j : ℝ) ^ 2) := by
          intro j
          push_cast
          ring
        simp_rw [h1, ← Finset.mul_sum]
        calc (t : ℝ) ^ 2 * Vsq = (t : ℝ) ^ 2 * V ^ 2 := by rw [hVsq]
          _ = ((t : ℝ) * V) ^ 2 := by ring
      rw [hsum_eq]
      have hdiv_nn : 0 ≤ K_in / V := div_nonneg hKin.le hVpos.le
      have ht_le : (t : ℝ) ≤ K_in / V + 1 := by
        dsimp [t]
        push_cast
        linarith [Nat.floor_le hdiv_nn]
      have hprod_le : (t : ℝ) * V ≤ K_in + V := by
        calc (t : ℝ) * V ≤ (K_in / V + 1) * V := mul_le_mul_of_nonneg_right ht_le hVpos.le
          _ = K_in + V := by field_simp [hVpos.ne']
      have hprod_lt : (t : ℝ) * V < K_out := by linarith
      have hprod_nn : 0 ≤ (t : ℝ) * V := by positivity
      nlinarith

/-- Multi-coordinate Parseval sparsity lower bound for any `M`-term linear-phase filter `F`
on a finite grid `G` isolating `S1 ⊆ G` within `eps ∈ [0, 1)`. -/
theorem linear_phase_parseval_sparsity_lb {β : Type*} [DecidableEq β]
    (G S1 : Finset β) (hS1 : S1 ⊆ G) (M : ℕ) {eps : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (c : Fin M → ℂ) (F : β → ℂ) (k0 : β) (hk0 : k0 ∈ S1)
    (hFk0 : F k0 = ∑ r : Fin M, c r)
    (hPars : ∑ k ∈ G, ‖F k‖ ^ 2 = (G.card : ℝ) * ∑ r : Fin M, ‖c r‖ ^ 2)
    (h1 : ∀ k ∈ S1, ‖F k - 1‖ ≤ eps)
    (h0 : ∀ k ∈ G \ S1, ‖F k‖ ≤ eps) :
    (1 - eps) ^ 2 * (G.card : ℝ) ≤
      (M : ℝ) * ((S1.card : ℝ) * (1 + eps) ^ 2 + ((G \ S1).card : ℝ) * eps ^ 2) := by
  have hlow : 1 - eps ≤ ∑ r : Fin M, ‖c r‖ := by
    have htri : 1 ≤ ‖F k0 - 1‖ + ‖F k0‖ := by
      have hdecomp : (1 : ℂ) = (1 - F k0) + F k0 := by ring
      have h := norm_add_le (1 - F k0) (F k0)
      rw [← hdecomp, norm_one, norm_sub_rev] at h
      exact h
    have hFge : 1 - eps ≤ ‖F k0‖ := by linarith [h1 k0 hk0]
    have hsum := norm_sum_le (Finset.univ : Finset (Fin M)) c
    rw [← hFk0] at hsum
    exact hFge.trans hsum
  have hcs : (∑ r : Fin M, ‖c r‖) ^ 2 ≤ (M : ℝ) * ∑ r : Fin M, ‖c r‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (‖c i‖ - ‖c j‖) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i : Fin M, ∑ j : Fin M, (‖c i‖ - ‖c j‖) ^ 2 =
        2 * (M : ℝ) * (∑ r : Fin M, ‖c r‖ ^ 2) - 2 * (∑ r : Fin M, ‖c r‖) ^ 2 := by
      have h1 : ∀ i j : Fin M,
          (‖c i‖ - ‖c j‖) ^ 2 = ‖c i‖ ^ 2 - 2 * ‖c i‖ * ‖c j‖ + ‖c j‖ ^ 2 := fun i j => by ring
      have hsumj : ∀ i : Fin M,
          ∑ j : Fin M, (‖c i‖ ^ 2 - 2 * ‖c i‖ * ‖c j‖ + ‖c j‖ ^ 2) =
            (M : ℝ) * ‖c i‖ ^ 2 - (2 * ‖c i‖) * (∑ j : Fin M, ‖c j‖) + ∑ j : Fin M, ‖c j‖ ^ 2 := by
        intro i
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
      have h2sum :
          ∑ i : Fin M, (2 * ‖c i‖) * (∑ j : Fin M, ‖c j‖) = 2 * (∑ r : Fin M, ‖c r‖) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      simp_rw [h1, hsumj, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, h2sum]
      ring
    linarith
  have hsq_low : (1 - eps) ^ 2 ≤ (M : ℝ) * ∑ r : Fin M, ‖c r‖ ^ 2 := by
    have h1me : 0 ≤ 1 - eps := by linarith
    calc (1 - eps) ^ 2 ≤ (∑ r : Fin M, ‖c r‖) ^ 2 := sq_le_sq' (by linarith) hlow
      _ ≤ (M : ℝ) * ∑ r : Fin M, ‖c r‖ ^ 2 := hcs
  have hG_ub : ∑ k ∈ G, ‖F k‖ ^ 2 ≤
      (S1.card : ℝ) * (1 + eps) ^ 2 + ((G \ S1).card : ℝ) * eps ^ 2 := by
    rw [← Finset.sum_sdiff hS1, add_comm]
    refine add_le_add ?_ ?_
    · calc ∑ k ∈ S1, ‖F k‖ ^ 2
          ≤ ∑ _k ∈ S1, (1 + eps) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hle : ‖F k‖ ≤ 1 + eps := by
              have hdecomp : F k = (F k - 1) + 1 := by ring
              have h := norm_add_le (F k - 1) (1 : ℂ)
              rw [← hdecomp, norm_one] at h
              linarith [h1 k hk]
            exact sq_le_sq' (by linarith [norm_nonneg (F k)]) hle
        _ = (S1.card : ℝ) * (1 + eps) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ k ∈ G \ S1, ‖F k‖ ^ 2
          ≤ ∑ _k ∈ G \ S1, eps ^ 2 := by
            refine Finset.sum_le_sum fun k hk =>
              sq_le_sq' (by linarith [norm_nonneg (F k)]) (h0 k hk)
        _ = ((G \ S1).card : ℝ) * eps ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  calc (1 - eps) ^ 2 * (G.card : ℝ)
      ≤ ((M : ℝ) * ∑ r : Fin M, ‖c r‖ ^ 2) * (G.card : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_low (Nat.cast_nonneg _)
    _ = (M : ℝ) * ((G.card : ℝ) * ∑ r : Fin M, ‖c r‖ ^ 2) := by ring
    _ = (M : ℝ) * ∑ k ∈ G, ‖F k‖ ^ 2 := by rw [hPars]
    _ ≤ (M : ℝ) * ((S1.card : ℝ) * (1 + eps) ^ 2 + ((G \ S1).card : ℝ) * eps ^ 2) :=
        mul_le_mul_of_nonneg_left hG_ub (Nat.cast_nonneg _)

end GlvNetFwht
