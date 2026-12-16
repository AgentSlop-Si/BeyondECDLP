import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Track 1 (Asymptotic Rate): GLV Half-Length Eisenstein `√6` and Conditional Tight-Shell `c = 2`

This module formalizes the asymptotic subexponential `L_q[1/2, c]` rate analysis for the
GLV-accelerated Eisenstein elliptic-net / FWHT algorithm:

1. **Eisenstein modulus & grouped parameter bounds:**
   - `B_eis n = A_glv n ^ 2 + A_glv n + 1` is always odd (`B_eis_odd`), with
     `n / (2 * a n) ≤ log₂ (B_eis n) ≤ n / (2 * a n) + 4` (`small_bounds_eis`).
   - Parameterized grouping `d_param c n = ⌈c * raw n⌉₊`, `g_param c n = ⌈a n / d_param c n⌉₊`,
     and `Y_param c n = B_eis n ^ g_param c n`, giving `half_coverage_Y`, `grouped_bounds_glv`,
     and `grouped_limit_glv : log₂ (Y_glv n) / scale n → 1 / (2 * √6)`.
2. **Stage balance and `L_q[1/2, √6]` clock:**
   - Profile optimality `glv_profile_optimum`, exact optimum `glv_profile_equality`, and
     unaccelerated Stage-1 absorption `10 / (2 * √6) ≤ √6` (`glv_unacc_stage1_le`).
   - Both accelerated `work_glv` (`Y^2 + Y^6 n^(d/2)`) and unaccelerated `work_glv_unacc`
     (`Y^10 + Y^6 n^(d/2)`) satisfy `log₂ (work n) / scale n → √6`.
   - Abstract `ScheduleGLV` and padded `clock_glv` yield `exact_clock_sqrt_six`:
     `log (clock_glv time q) / lScale q → √6`.
3. **Conditional tight-shell `c = 2` regime & comparative constants:**
   - `work_tight_shell_limit` (`log₂ (work_two n) / scale n → 2`) and `exact_clock_two`.
   - Strict improvements `2 < √6 < √12` and `√6 / √12 = 1 / √2`.
-/

namespace GlvNetFwht

open Filter Topology

noncomputable section

/-! ## 1. Core Parameter Definitions -/

/-- Bit-scale `√(n log₂ n)` for `n`-bit inputs. -/
def scale (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * Real.logb 2 n)

/-- Natural-log `L_q[1/2, ·]` scale `√(ln q · ln ln q)`. -/
def lScale (q : ℕ) : ℝ :=
  Real.sqrt (Real.log q * Real.log (Real.log q))

/-- Bit-size surrogate `bits q = 3 + ⌈log₂ q⌉`. -/
def bits (q : ℕ) : ℕ :=
  3 + Nat.clog 2 q

/-- Raw step parameter `√(n / ⌈log₂ n⌉)`. -/
def raw (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / Nat.clog 2 n)

/-- Balanced split parameter `a n = ⌈√n⌉`. -/
def a (n : ℕ) : ℕ :=
  ⌈Real.sqrt (n : ℝ)⌉₊

/-- Eisenstein base exponent `k_glv n = ⌈n / (4 a n)⌉`. -/
def k_glv (n : ℕ) : ℕ :=
  ⌈(n : ℝ) / (4 * a n)⌉₊

/-- Power-of-two parameter `A_glv n = 2^(k_glv n)`. -/
def A_glv (n : ℕ) : ℕ :=
  2 ^ k_glv n

/-- Eisenstein shell norm `B_eis n = A_glv n ^ 2 + A_glv n + 1`. -/
def B_eis (n : ℕ) : ℕ :=
  A_glv n ^ 2 + A_glv n + 1

/-- Parameterized window count `d_param c n = ⌈c * raw n⌉`. -/
def d_param (c : ℝ) (n : ℕ) : ℕ :=
  ⌈c * raw n⌉₊

/-- Parameterized group exponent `g_param c n = ⌈a n / d_param c n⌉`. -/
def g_param (c : ℝ) (n : ℕ) : ℕ :=
  ⌈(a n : ℝ) / d_param c n⌉₊

/-- Parameterized quotient base `Y_param c n = B_eis n ^ g_param c n`. -/
def Y_param (c : ℝ) (n : ℕ) : ℕ :=
  B_eis n ^ g_param c n

/-- GLV `c = √6` window count. -/
def d_glv (n : ℕ) : ℕ :=
  d_param (Real.sqrt 6) n

/-- GLV `c = √6` group exponent. -/
def g_glv (n : ℕ) : ℕ :=
  g_param (Real.sqrt 6) n

/-- GLV `c = √6` quotient base. -/
def Y_glv (n : ℕ) : ℕ :=
  Y_param (Real.sqrt 6) n

/-- Conditional tight-shell `c = 2` window count. -/
def d_two (n : ℕ) : ℕ :=
  d_param 2 n

/-- Conditional tight-shell `c = 2` group exponent. -/
def g_two (n : ℕ) : ℕ :=
  g_param 2 n

/-- Conditional tight-shell `c = 2` quotient base. -/
def Y_two (n : ℕ) : ℕ :=
  Y_param 2 n

/-- Parameterized two-stage work proxy `Y^e1 + Y^e2 * n^(d/2)`. -/
def work_param (c : ℝ) (e1 e2 : ℕ) (n : ℕ) : ℝ :=
  (Y_param c n : ℝ) ^ e1 + (Y_param c n : ℝ) ^ e2 * (n : ℝ) ^ ((d_param c n : ℝ) / 2)

/-- GLV Stage-1-accelerated work proxy `Y^2 + Y^6 * n^(d_glv / 2)`. -/
def work_glv (n : ℕ) : ℝ :=
  work_param (Real.sqrt 6) 2 6 n

/-- GLV unaccelerated Stage-1 work proxy `Y^10 + Y^6 * n^(d_glv / 2)`. -/
def work_glv_unacc (n : ℕ) : ℝ :=
  work_param (Real.sqrt 6) 10 6 n

/-- Conditional tight-shell work proxy `Y_two^2 + Y_two^4 * n^(d_two / 2)`. -/
def work_two (n : ℕ) : ℝ :=
  work_param 2 2 4 n

/-! ## 2. Exact Finite-`n` Eisenstein & Grouping Bounds -/

/-- `B_eis n = A^2 + A + 1` is always odd. -/
theorem B_eis_odd (n : ℕ) : Odd (B_eis n) := by
  unfold B_eis
  rcases Nat.even_or_odd (A_glv n) with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨2 * k ^ 2 + k, ?_⟩
    rw [hk]
    ring
  · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩
    rw [hk]
    ring

private lemma a_pos {n : ℕ} (hn : 1 < n) : 0 < a n := by
  unfold a
  exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))

private lemma clog_two_pos {n : ℕ} (hn : 1 < n) : 0 < Nat.clog 2 n :=
  Nat.clog_pos (by norm_num) hn

private lemma raw_pos {n : ℕ} (hn : 1 < n) : 0 < raw n := by
  unfold raw
  have hclog : 0 < (Nat.clog 2 n : ℝ) := by exact_mod_cast clog_two_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Real.sqrt_pos.mpr (div_pos hn_pos hclog)

private lemma d_param_pos {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 < n) : 0 < d_param c n := by
  unfold d_param
  exact Nat.ceil_pos.mpr (mul_pos hc (raw_pos hn))

private lemma B_eis_ge_three (n : ℕ) : 3 ≤ B_eis n := by
  unfold B_eis A_glv
  have h1 : 1 ≤ 2 ^ k_glv n := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

private lemma two_pow_k_le_B_eis_lt (n : ℕ) :
    (2 : ℝ) ^ (2 * k_glv n) ≤ (B_eis n : ℝ) ∧
      (B_eis n : ℝ) ≤ (2 : ℝ) ^ (2 * k_glv n + 2) := by
  have hA_ge1 : (1 : ℝ) ≤ (A_glv n : ℝ) := by
    unfold A_glv
    exact_mod_cast Nat.one_le_pow (k_glv n) 2 (by norm_num)
  have hpow : (A_glv n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * k_glv n) := by
    unfold A_glv
    push_cast
    rw [← pow_mul, mul_comm]
  have hB : (B_eis n : ℝ) = (A_glv n : ℝ) ^ 2 + (A_glv n : ℝ) + 1 := by
    unfold B_eis
    push_cast
    ring
  constructor
  · rw [← hpow, hB]
    linarith
  · have h4 : (2 : ℝ) ^ (2 * k_glv n + 2) = 4 * (A_glv n : ℝ) ^ 2 := by
      rw [pow_add, ← hpow]
      norm_num
      ring
    rw [h4, hB]
    nlinarith

/-- Small modulus bit-length bounds: `n / (2 a n) ≤ log₂ (B_eis n) ≤ n / (2 a n) + 4`. -/
theorem small_bounds_eis {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / (2 * a n) ≤ Real.logb 2 (B_eis n) ∧
      Real.logb 2 (B_eis n) ≤ (n : ℝ) / (2 * a n) + 4 := by
  have ha_pos : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hdiv_nn : 0 ≤ (n : ℝ) / (4 * a n) := by positivity
  have hk_ge : (n : ℝ) / (4 * a n) ≤ k_glv n := Nat.le_ceil _
  have hk_lt : (k_glv n : ℝ) < (n : ℝ) / (4 * a n) + 1 := Nat.ceil_lt_add_one hdiv_nn
  obtain ⟨hlo, hhi⟩ := two_pow_k_le_B_eis_lt n
  have hB_pos : (0 : ℝ) < B_eis n := by exact_mod_cast (by have := B_eis_ge_three n; omega : 0 < B_eis n)
  have h2pow_pos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * k_glv n) := by positivity
  have hlog_lo : (2 * k_glv n : ℝ) ≤ Real.logb 2 (B_eis n) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2pow_pos1 hlo
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    simpa using h
  have hlog_hi : Real.logb 2 (B_eis n) ≤ (2 * k_glv n + 2 : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hB_pos hhi
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    push_cast at h
    linarith
  constructor
  · have h1 : (n : ℝ) / (2 * a n) ≤ 2 * (k_glv n : ℝ) := by
      calc (n : ℝ) / (2 * a n) = 2 * ((n : ℝ) / (4 * a n)) := by ring
        _ ≤ 2 * (k_glv n : ℝ) := by linarith
    exact h1.trans hlog_lo
  · have h2 : 2 * (k_glv n : ℝ) + 2 ≤ (n : ℝ) / (2 * a n) + 4 := by
      calc 2 * (k_glv n : ℝ) + 2 ≤ 2 * ((n : ℝ) / (4 * a n) + 1) + 2 := by linarith
        _ = (n : ℝ) / (2 * a n) + 4 := by ring
    exact hlog_hi.trans h2

private lemma logb_Y_param_eq (c : ℝ) (n : ℕ) :
    Real.logb 2 (Y_param c n : ℝ) = (g_param c n : ℝ) * Real.logb 2 (B_eis n) := by
  unfold Y_param
  push_cast
  rw [Real.logb_pow]

/-- Half-length GLV coverage: `n / 2 ≤ log₂ (Y_glv n ^ d_glv n)` for all `n > 1`. -/
theorem half_coverage_Y {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / 2 ≤ Real.logb 2 ((Y_glv n : ℝ) ^ (d_glv n)) := by
  have ha_pos : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hd_pos : (0 : ℝ) < d_glv n := by exact_mod_cast d_param_pos (Real.sqrt_pos.mpr (by norm_num)) hn
  have hg_ge : (a n : ℝ) / d_glv n ≤ g_glv n := Nat.le_ceil _
  have hgd_ge : (a n : ℝ) ≤ (g_glv n : ℝ) * (d_glv n : ℝ) := (div_le_iff₀ hd_pos).mp hg_ge
  have hB_lo := (small_bounds_eis hn).1
  have hB_nn : 0 ≤ Real.logb 2 (B_eis n) := le_trans (by positivity) hB_lo
  rw [Real.logb_pow]
  change (n : ℝ) / 2 ≤ (d_glv n : ℝ) * Real.logb 2 (Y_param (Real.sqrt 6) n : ℝ)
  rw [logb_Y_param_eq]
  have hmul : (a n : ℝ) * ((n : ℝ) / (2 * a n)) ≤ ((d_glv n : ℝ) * g_glv n) * Real.logb 2 (B_eis n) := by
    apply mul_le_mul _ hB_lo (by positivity) (by positivity)
    linarith [hgd_ge]
  have hleft : (a n : ℝ) * ((n : ℝ) / (2 * a n)) = (n : ℝ) / 2 := by
    field_simp [ha_pos.ne']
  rw [hleft] at hmul
  unfold g_glv at hmul
  linarith [hmul]

/-- Parameterized grouped quotient-base bounds for any `c > 0` and `n > 1`. -/
theorem grouped_bounds_param {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / (2 * d_param c n) ≤ Real.logb 2 (Y_param c n) ∧
      Real.logb 2 (Y_param c n) ≤ (n : ℝ) / (2 * d_param c n) + 5 * Real.sqrt (n : ℝ) + 8 := by
  have ha_pos : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hd_pos : (0 : ℝ) < d_param c n := by exact_mod_cast d_param_pos hc hn
  have hd_ge1 : (1 : ℝ) ≤ d_param c n := by exact_mod_cast d_param_pos hc hn
  have hg_ge : (a n : ℝ) / d_param c n ≤ g_param c n := Nat.le_ceil _
  have hg_lt : (g_param c n : ℝ) < (a n : ℝ) / d_param c n + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hB_lo, hB_hi⟩ := small_bounds_eis hn
  have hB_nn : 0 ≤ Real.logb 2 (B_eis n) := le_trans (by positivity) hB_lo
  rw [logb_Y_param_eq]
  constructor
  · have hmul : ((a n : ℝ) / d_param c n) * ((n : ℝ) / (2 * a n)) ≤
        (g_param c n : ℝ) * Real.logb 2 (B_eis n) :=
      mul_le_mul hg_ge hB_lo (by positivity) (by positivity)
    have hsimp : ((a n : ℝ) / d_param c n) * ((n : ℝ) / (2 * a n)) = (n : ℝ) / (2 * d_param c n) := by
      field_simp [ha_pos.ne', hd_pos.ne']
    rwa [hsimp] at hmul
  · have hmul : (g_param c n : ℝ) * Real.logb 2 (B_eis n) ≤
        ((a n : ℝ) / d_param c n + 1) * ((n : ℝ) / (2 * a n) + 4) :=
      mul_le_mul hg_lt.le hB_hi hB_nn (by positivity)
    have ha_lt : (a n : ℝ) < Real.sqrt (n : ℝ) + 1 := by
      unfold a
      exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have ha_ge : Real.sqrt (n : ℝ) ≤ (a n : ℝ) := by
      unfold a
      exact Nat.le_ceil _
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hterm1 : 4 * ((a n : ℝ) / d_param c n) ≤ 4 * Real.sqrt (n : ℝ) + 4 := by
      have hdiv : (a n : ℝ) / d_param c n ≤ (a n : ℝ) := div_le_self (by positivity) hd_ge1
      linarith
    have hterm2 : (n : ℝ) / (2 * a n) ≤ Real.sqrt (n : ℝ) / 2 := by
      have hdiv_sq : (n : ℝ) / (2 * Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) / 2 := by
        field_simp [hsqrt_pos.ne']
        linarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n)]
      calc (n : ℝ) / (2 * a n)
          ≤ (n : ℝ) / (2 * Real.sqrt (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = Real.sqrt (n : ℝ) / 2 := hdiv_sq
    have hexpand : ((a n : ℝ) / d_param c n + 1) * ((n : ℝ) / (2 * a n) + 4) =
        (n : ℝ) / (2 * d_param c n) + 4 * ((a n : ℝ) / d_param c n) + (n : ℝ) / (2 * a n) + 4 := by
      field_simp [ha_pos.ne', hd_pos.ne']
      ring
    rw [hexpand] at hmul
    linarith [hmul, hterm1, hterm2, Real.sqrt_nonneg (n : ℝ)]

/-- Grouped GLV quotient-base bounds for `c = √6`. -/
theorem grouped_bounds_glv {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / (2 * d_glv n) ≤ Real.logb 2 (Y_glv n) ∧
      Real.logb 2 (Y_glv n) ≤ (n : ℝ) / (2 * d_glv n) + 5 * Real.sqrt (n : ℝ) + 8 :=
  grouped_bounds_param (Real.sqrt_pos.mpr (by norm_num)) hn

/-! ## 3. Asymptotic Limits (`Nat.clog`, `scale`, `Y_param`, `work_param`) -/

private lemma tendsto_sqrt_atTop' : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
  calc b ≤ max 0 b := le_max_right _ _
    _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

private lemma max_div_of_nonneg' {a b d : ℝ} (hd : 0 ≤ d) : max a b / d = max (a / d) (b / d) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (div_le_div_of_nonneg_right hab hd)]
  · rw [max_eq_left hba, max_eq_left (div_le_div_of_nonneg_right hba hd)]

private lemma one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 n := by
  have h : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

private lemma logb_two_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.logb 2 n :=
  lt_of_lt_of_le zero_lt_one (one_le_logb_two hn)

private lemma clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  exact Nat.lt_two_pow_self.le

private lemma sq_lt_two_pow_of_ge_six {k : ℕ} (hk : 6 ≤ k) : (k + 1) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 * k + 3 < (k + 1) ^ 2 := by nlinarith
    calc (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
      _ < (k + 1) ^ 2 + (k + 1) ^ 2 := by omega
      _ = 2 * (k + 1) ^ 2 := by ring
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma clog_two_sq_lt_self {n : ℕ} (hn : 65 ≤ n) : (Nat.clog 2 n) ^ 2 < n := by
  set m := Nat.clog 2 n
  have hm_ge7 : 7 ≤ m := by
    by_contra hlt
    have hm_le6 : m ≤ 6 := by omega
    have hn_le : n ≤ 2 ^ 6 := (Nat.clog_le_iff_le_pow (by norm_num)).mp hm_le6
    omega
  have hpow_lt : 2 ^ (m - 1) < n := by
    by_contra hle
    have h1 : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hle)
    omega
  have hsq : ((m - 1) + 1) ^ 2 < 2 ^ (m - 1) := sq_lt_two_pow_of_ge_six (by omega)
  have hm_eq : (m - 1) + 1 = m := by omega
  rw [hm_eq] at hsq
  exact hsq.trans hpow_lt

private lemma tendsto_clog_two_atTop :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_ge b
  refine ⟨2 ^ k + 1, fun n hn => ?_⟩
  have hlt : 2 ^ k < n := by omega
  have hclog : k < Nat.clog 2 n := by
    by_contra hle
    have h1 : n ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by norm_num)).mp (not_lt.mp hle)
    omega
  have hk_le : (k : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast hclog.le
  exact hk.trans hk_le

private lemma clog_two_bounds_logb {n : ℕ} (hn : 1 < n) :
    Real.logb 2 n ≤ (Nat.clog 2 n : ℝ) ∧ (Nat.clog 2 n : ℝ) < Real.logb 2 n + 1 := by
  set m := Nat.clog 2 n
  have hm_pos : 0 < m := clog_two_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_le : n ≤ 2 ^ m := (Nat.clog_le_iff_le_pow (by norm_num)).mp le_rfl
  have hpow_lt : 2 ^ (m - 1) < n := by
    by_contra hle
    have h1 : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hle)
    omega
  have h1 : Real.logb 2 n ≤ (m : ℝ) := by
    have hpow_le : (n : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hn_le
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hpow_le
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have h2 : (m - 1 : ℝ) < Real.logb 2 n := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
    have hpow_lt' : (2 : ℝ) ^ (m - 1) < (n : ℝ) := by exact_mod_cast hpow_lt
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpow_pos hpow_lt'
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    push_cast [hm_pos] at h
    exact h
  exact ⟨h1, by linarith⟩

private lemma tendsto_logb_two_atTop :
    Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_clog_two_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [eventually_ge_atTop 2] with n hn
  linarith [(clog_two_bounds_logb hn).2]

private lemma tendsto_raw_atTop : Tendsto raw atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hclog := tendsto_atTop_atTop.mp tendsto_clog_two_atTop (max 0 b ^ 2)
  obtain ⟨N, hN⟩ := hclog
  refine ⟨max N 65, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn65 : 65 ≤ n := (le_max_right _ _).trans hn
  have hm_sq : (Nat.clog 2 n) ^ 2 < n := clog_two_sq_lt_self hn65
  have hm_pos : 0 < (Nat.clog 2 n : ℝ) := by exact_mod_cast clog_two_pos (by omega : 1 < n)
  have hm_lt_div : (Nat.clog 2 n : ℝ) < (n : ℝ) / Nat.clog 2 n := by
    rw [lt_div_iff₀ hm_pos, ← sq]
    exact_mod_cast hm_sq
  have hb_le : max 0 b ^ 2 ≤ Nat.clog 2 n := hN n hnN
  have hsq_le : max 0 b ^ 2 ≤ (n : ℝ) / Nat.clog 2 n := hb_le.trans hm_lt_div.le
  calc b ≤ max 0 b := le_max_right _ _
    _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
    _ ≤ Real.sqrt ((n : ℝ) / Nat.clog 2 n) := Real.sqrt_le_sqrt hsq_le

private lemma tendsto_clog_div_logb :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ) / Real.logb 2 n) atTop (nhds 1) := by
  have hzero : Tendsto (fun n : ℕ => 1 + 1 / Real.logb 2 n) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_logb_two_atTop)
  rw [add_zero] at hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (one_le_div (logb_two_pos hn)).mpr (clog_two_bounds_logb hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.logb 2 n := logb_two_pos hn
    have h := div_le_div_of_nonneg_right (clog_two_bounds_logb hn).2.le hlog_pos.le
    rwa [add_div, div_self hlog_pos.ne'] at h

private lemma tendsto_d_param_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (d_param c n : ℝ) / (c * raw n)) atTop (nhds 1) := by
  have hcr : Tendsto (fun n : ℕ => c * raw n) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hc tendsto_raw_atTop
  have hhi : Tendsto (fun n : ℕ => 1 + 1 / (c * raw n)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hcr)
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : 0 < c * raw n := mul_pos hc (raw_pos hn)
    exact (one_le_div hpos).mpr (Nat.le_ceil _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : 0 < c * raw n := mul_pos hc (raw_pos hn)
    have hlt := Nat.ceil_lt_add_one hpos.le
    change (d_param c n : ℝ) < c * raw n + 1 at hlt
    have h := div_le_div_of_nonneg_right hlt.le hpos.le
    rwa [add_div, div_self hpos.ne'] at h

private lemma scale_pos {n : ℕ} (hn : 1 < n) : 0 < scale n := by
  unfold scale
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Real.sqrt_pos.mpr (mul_pos hn_pos (logb_two_pos hn))

private lemma tendsto_scale_atTop : Tendsto scale atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_logb_two_atTop
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 n := one_le_logb_two hn
  have hsq : (Real.logb 2 n) ^ 2 ≤ (n : ℝ) * Real.logb 2 n := by
    have hlog_le_n : Real.logb 2 n ≤ n := (clog_two_bounds_logb hn).1.trans (by
      exact_mod_cast clog_two_le_self n)
    nlinarith
  calc Real.logb 2 n = Real.sqrt ((Real.logb 2 n) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ scale n := Real.sqrt_le_sqrt hsq

private lemma tendsto_main_term_param {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n : ℝ) / (2 * d_param c n)) / scale n) atTop (nhds (1 / (2 * c))) := by
  have hratio : Tendsto (fun n : ℕ => (c * raw n) / (d_param c n : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_d_param_ratio hc).inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr (fun n => by simp [inv_div])
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((Nat.clog 2 n : ℝ) / Real.logb 2 n)) atTop (nhds (Real.sqrt 1)) :=
    tendsto_clog_div_logb.sqrt
  rw [Real.sqrt_one] at hsqrt
  have hlim : Tendsto (fun n : ℕ => ((c * raw n) / (d_param c n : ℝ)) *
      ((1 / (2 * c)) * Real.sqrt ((Nat.clog 2 n : ℝ) / Real.logb 2 n))) atTop
      (nhds (1 * ((1 / (2 * c)) * 1))) :=
    hratio.mul (tendsto_const_nhds.mul hsqrt)
  rw [one_mul, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < Nat.clog 2 n := by exact_mod_cast clog_two_pos hn
  have hL_pos : 0 < Real.logb 2 n := logb_two_pos hn
  have hd_pos : (0 : ℝ) < d_param c n := by exact_mod_cast d_param_pos hc hn
  have hraw_pos : 0 < raw n := raw_pos hn
  have hscale_pos : 0 < scale n := scale_pos hn
  have hprod_sqrt : raw n * scale n = (n : ℝ) * Real.sqrt (Real.logb 2 n / Nat.clog 2 n) := by
    unfold raw scale
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le, Real.sqrt_div hL_pos.le]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
    calc (Real.sqrt (n : ℝ) / Real.sqrt (Nat.clog 2 n)) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (Real.logb 2 n) / Real.sqrt (Nat.clog 2 n)) := by ring
      _ = (n : ℝ) * (Real.sqrt (Real.logb 2 n) / Real.sqrt (Nat.clog 2 n)) := by rw [hsq]
  have hinv_sqrt : Real.sqrt ((Nat.clog 2 n : ℝ) / Real.logb 2 n) =
      (Real.sqrt (Real.logb 2 n / Nat.clog 2 n))⁻¹ := by
    rw [Real.sqrt_div hm_pos.le, Real.sqrt_div hL_pos.le, inv_div]
  have hsqrt_ne : Real.sqrt (Real.logb 2 n / Nat.clog 2 n) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hL_pos hm_pos)).ne'
  calc ((c * raw n) / (d_param c n : ℝ)) * ((1 / (2 * c)) * Real.sqrt ((Nat.clog 2 n : ℝ) / Real.logb 2 n))
      = (raw n / (2 * (d_param c n : ℝ))) * (Real.sqrt (Real.logb 2 n / Nat.clog 2 n))⁻¹ := by
          rw [hinv_sqrt]
          field_simp [hc.ne', hd_pos.ne']
    _ = ((n : ℝ) / (2 * d_param c n)) / scale n := by
          have h1 : (n : ℝ) = (raw n * scale n) / Real.sqrt (Real.logb 2 n / Nat.clog 2 n) := by
            rw [hprod_sqrt]
            field_simp [hsqrt_ne]
          conv_rhs => rw [h1]
          field_simp [hd_pos.ne', hscale_pos.ne', hsqrt_ne]

/-- Parameterized grouped limit: `log₂ (Y_param c n) / scale n → 1 / (2 * c)`. -/
theorem grouped_limit_param {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.logb 2 (Y_param c n) / scale n) atTop (nhds (1 / (2 * c))) := by
  have hmain := tendsto_main_term_param hc
  have herr_hi : Tendsto (fun n : ℕ => 13 / Real.sqrt (Real.logb 2 n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop'.comp tendsto_logb_two_atTop)
  have hhi : Tendsto (fun n : ℕ => ((n : ℝ) / (2 * d_param c n)) / scale n + 13 / Real.sqrt (Real.logb 2 n))
      atTop (nhds (1 / (2 * c) + 0)) := hmain.add herr_hi
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (grouped_bounds_param hc hn).1 (scale_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale_pos : 0 < scale n := scale_pos hn
    have hle := div_le_div_of_nonneg_right (grouped_bounds_param hc hn).2 hscale_pos.le
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_ge1
    have hlog_pos : 0 < Real.logb 2 n := logb_two_pos hn
    have hscale_eq : scale n = Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n) := by
      unfold scale
      exact Real.sqrt_mul (by positivity) _
    have herr_le : (5 * Real.sqrt (n : ℝ) + 8) / scale n ≤ 13 / Real.sqrt (Real.logb 2 n) := by
      rw [hscale_eq]
      have hnum : 5 * Real.sqrt (n : ℝ) + 8 ≤ 13 * Real.sqrt (n : ℝ) := by linarith
      calc (5 * Real.sqrt (n : ℝ) + 8) / (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n))
          ≤ (13 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 13 / Real.sqrt (Real.logb 2 n) := by
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hsn]
    calc Real.logb 2 (Y_param c n) / scale n
        ≤ ((n : ℝ) / (2 * d_param c n) + 5 * Real.sqrt (n : ℝ) + 8) / scale n := hle
      _ = ((n : ℝ) / (2 * d_param c n)) / scale n + (5 * Real.sqrt (n : ℝ) + 8) / scale n := by ring
      _ ≤ ((n : ℝ) / (2 * d_param c n)) / scale n + 13 / Real.sqrt (Real.logb 2 n) := by linarith

/-- Grouped GLV limit: `log₂ (Y_glv n) / scale n → 1 / (2 * √6)`. -/
theorem grouped_limit_glv :
    Tendsto (fun n : ℕ => Real.logb 2 (Y_glv n) / scale n) atTop (nhds (1 / (2 * Real.sqrt 6))) :=
  grouped_limit_param (Real.sqrt_pos.mpr (by norm_num))

/-! ## 4. Profile Optimality & Combined Work Limits -/

/-- Exact GLV profile optimality: `√6 ≤ 6 / (2 α) + α / 2` for all `α > 0`. -/
theorem glv_profile_optimum : ∀ α : ℝ, 0 < α → Real.sqrt 6 ≤ (6 : ℝ) / (2 * α) + α / 2 := by
  intro α hα
  have hsq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [← sub_nonneg]
  have hid : (6 : ℝ) / (2 * α) + α / 2 - Real.sqrt 6 = (α - Real.sqrt 6) ^ 2 / (2 * α) := by
    field_simp [hα.ne']
    linarith [hsq]
  rw [hid]
  exact div_nonneg (sq_nonneg _) (by linarith)

/-- Exact equality at the optimal GLV balance point `α = √6`. -/
theorem glv_profile_equality : (6 : ℝ) / (2 * Real.sqrt 6) + Real.sqrt 6 / 2 = Real.sqrt 6 := by
  have hs_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs_pos.ne']
  linarith [hsq]

/-- Even unaccelerated Stage 1 (`Y^10`) stays below `√6` in the balanced exponent: `10 / (2 * √6) ≤ √6`. -/
theorem glv_unacc_stage1_le : (10 : ℝ) / (2 * Real.sqrt 6) ≤ Real.sqrt 6 := by
  have hs_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  linarith [hsq]

private lemma tendsto_n_pow_d_param {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) ^ ((d_param c n : ℝ) / 2)) / scale n)
      atTop (nhds (c / 2)) := by
  have hratio := tendsto_d_param_ratio hc
  have hinv_clog : Tendsto (fun n : ℕ => Real.logb 2 n / Nat.clog 2 n) atTop (nhds 1) := by
    have h := tendsto_clog_div_logb.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr (fun n => by simp [inv_div])
  have hsqrt := hinv_clog.sqrt
  rw [Real.sqrt_one] at hsqrt
  have hlim : Tendsto (fun n : ℕ => ((d_param c n : ℝ) / (c * raw n)) *
      ((c / 2) * Real.sqrt (Real.logb 2 n / Nat.clog 2 n))) atTop (nhds (1 * ((c / 2) * 1))) :=
    hratio.mul (tendsto_const_nhds.mul hsqrt)
  rw [one_mul, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < Nat.clog 2 n := by exact_mod_cast clog_two_pos hn
  have hL_pos : 0 < Real.logb 2 n := logb_two_pos hn
  have hraw_ne : raw n ≠ 0 := (raw_pos hn).ne'
  have hscale_pos : 0 < scale n := scale_pos hn
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
  have hprod : (raw n * Real.logb 2 n) / scale n = Real.sqrt (Real.logb 2 n / Nat.clog 2 n) := by
    unfold raw scale
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le, Real.sqrt_div hL_pos.le]
    have hL_sq : Real.sqrt (Real.logb 2 n) * Real.sqrt (Real.logb 2 n) = Real.logb 2 n :=
      Real.mul_self_sqrt hL_pos.le
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsm_ne : Real.sqrt (Nat.clog 2 n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsL_ne : Real.sqrt (Real.logb 2 n) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    calc ((Real.sqrt (n : ℝ) / Real.sqrt (Nat.clog 2 n)) * Real.logb 2 n) /
          (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n))
        = ((Real.sqrt (n : ℝ) / Real.sqrt (Nat.clog 2 n)) *
            (Real.sqrt (Real.logb 2 n) * Real.sqrt (Real.logb 2 n))) /
            (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n)) := by rw [hL_sq]
      _ = Real.sqrt (Real.logb 2 n) / Real.sqrt (Nat.clog 2 n) := by
            field_simp [hsn_ne, hsm_ne, hsL_ne]
  rw [← hprod]
  field_simp [hc.ne', hscale_pos.ne', hraw_ne]

private lemma tendsto_work_param {c : ℝ} (hc : 0 < c) (e1 e2 : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 (work_param c e1 e2 n) / scale n) atTop
      (nhds (max ((e1 : ℝ) / (2 * c)) ((e2 : ℝ) / (2 * c) + c / 2))) := by
  let t1 : ℕ → ℝ := fun n => (Y_param c n : ℝ) ^ e1
  let t2 : ℕ → ℝ := fun n => (Y_param c n : ℝ) ^ e2 * (n : ℝ) ^ ((d_param c n : ℝ) / 2)
  have ht1_lim : Tendsto (fun n => Real.logb 2 (t1 n) / scale n) atTop (nhds ((e1 : ℝ) / (2 * c))) := by
    have h := (tendsto_const_nhds (x := (e1 : ℝ))).mul (grouped_limit_param hc)
    have heq : (e1 : ℝ) * (1 / (2 * c)) = (e1 : ℝ) / (2 * c) := by ring
    rw [heq] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    dsimp [t1]
    rw [Real.logb_pow]
    ring
  have ht2_lim : Tendsto (fun n => Real.logb 2 (t2 n) / scale n) atTop
      (nhds ((e2 : ℝ) / (2 * c) + c / 2)) := by
    have hY := (tendsto_const_nhds (x := (e2 : ℝ))).mul (grouped_limit_param hc)
    have hsum := hY.add (tendsto_n_pow_d_param hc)
    have heq : (e2 : ℝ) * (1 / (2 * c)) + c / 2 = (e2 : ℝ) / (2 * c) + c / 2 := by ring
    rw [heq] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp [t2]
    have hY_pos : (0 : ℝ) < Y_param c n := by
      unfold Y_param
      have hB : 0 < B_eis n := by have := B_eis_ge_three n; omega
      exact_mod_cast Nat.pow_pos hB
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Real.logb_mul (pow_pos hY_pos _).ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.logb_pow]
    ring
  have hmax_lim := ht1_lim.max ht2_lim
  have hhi : Tendsto (fun n => max (Real.logb 2 (t1 n) / scale n) (Real.logb 2 (t2 n) / scale n) +
      1 / scale n) atTop (nhds (max ((e1 : ℝ) / (2 * c)) ((e2 : ℝ) / (2 * c) + c / 2) + 0)) :=
    hmax_lim.add (tendsto_const_nhds.div_atTop tendsto_scale_atTop)
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax_lim hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale_pos : 0 < scale n := scale_pos hn
    have hY_pos : (0 : ℝ) < Y_param c n := by
      unfold Y_param
      have hB : 0 < B_eis n := by have := B_eis_ge_three n; omega
      exact_mod_cast Nat.pow_pos hB
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ht1_pos : 0 < t1 n := pow_pos hY_pos _
    have ht2_pos : 0 < t2 n := mul_pos (pow_pos hY_pos _) (Real.rpow_pos_of_pos hn_pos _)
    have hw_eq : work_param c e1 e2 n = t1 n + t2 n := rfl
    rw [hw_eq]
    have hmax_le : max (t1 n) (t2 n) ≤ t1 n + t2 n :=
      max_le (le_add_of_nonneg_right ht2_pos.le) (le_add_of_nonneg_left ht1_pos.le)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (lt_max_of_lt_left ht1_pos) hmax_le
    rw [max_le_iff]
    constructor
    · exact div_le_div_of_nonneg_right
        ((Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht1_pos (le_add_of_nonneg_right ht2_pos.le)))
        hscale_pos.le
    · exact div_le_div_of_nonneg_right
        ((Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht2_pos (le_add_of_nonneg_left ht1_pos.le)))
        hscale_pos.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale_pos : 0 < scale n := scale_pos hn
    have hY_pos : (0 : ℝ) < Y_param c n := by
      unfold Y_param
      have hB : 0 < B_eis n := by have := B_eis_ge_three n; omega
      exact_mod_cast Nat.pow_pos hB
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ht1_pos : 0 < t1 n := pow_pos hY_pos _
    have ht2_pos : 0 < t2 n := mul_pos (pow_pos hY_pos _) (Real.rpow_pos_of_pos hn_pos _)
    have hm_pos : 0 < max (t1 n) (t2 n) := lt_max_of_lt_left ht1_pos
    have hw_eq : work_param c e1 e2 n = t1 n + t2 n := rfl
    rw [hw_eq]
    have hsum_le : t1 n + t2 n ≤ 2 * max (t1 n) (t2 n) := by
      linarith [le_max_left (t1 n) (t2 n), le_max_right (t1 n) (t2 n)]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hsum_le
    rw [Real.logb_mul (by norm_num) hm_pos.ne', Real.logb_self_eq_one (by norm_num)] at hlog
    have hlog_max : Real.logb 2 (max (t1 n) (t2 n)) = max (Real.logb 2 (t1 n)) (Real.logb 2 (t2 n)) := by
      rcases le_total (t1 n) (t2 n) with h12 | h21
      · rw [max_eq_right h12, max_eq_right (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht1_pos h12)]
      · rw [max_eq_left h21, max_eq_left (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht2_pos h21)]
    rw [hlog_max] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hscale_pos.le
    calc Real.logb 2 (t1 n + t2 n) / scale n
        ≤ (1 + max (Real.logb 2 (t1 n)) (Real.logb 2 (t2 n))) / scale n := hdiv
      _ = max (Real.logb 2 (t1 n)) (Real.logb 2 (t2 n)) / scale n + 1 / scale n := by ring
      _ = max (Real.logb 2 (t1 n) / scale n) (Real.logb 2 (t2 n) / scale n) + 1 / scale n := by
          congr 1
          rw [max_div_of_nonneg' hscale_pos.le]

/-- GLV accelerated Stage-1 work limit: `log₂ (work_glv n) / scale n → √6`. -/
theorem work_glv_limit :
    Tendsto (fun n : ℕ => Real.logb 2 (work_glv n) / scale n) atTop (nhds (Real.sqrt 6)) := by
  have h := tendsto_work_param (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) 2 6
  have heq : max (((2 : ℕ) : ℝ) / (2 * Real.sqrt 6))
      (((6 : ℕ) : ℝ) / (2 * Real.sqrt 6) + Real.sqrt 6 / 2) = Real.sqrt 6 := by
    push_cast
    rw [glv_profile_equality, max_eq_right]
    have hle : (2 : ℝ) / (2 * Real.sqrt 6) ≤ (10 : ℝ) / (2 * Real.sqrt 6) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact hle.trans glv_unacc_stage1_le
  rwa [heq] at h

/-- GLV unaccelerated Stage-1 work limit: `log₂ (work_glv_unacc n) / scale n → √6`. -/
theorem work_glv_unacc_limit :
    Tendsto (fun n : ℕ => Real.logb 2 (work_glv_unacc n) / scale n) atTop (nhds (Real.sqrt 6)) := by
  have h := tendsto_work_param (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) 10 6
  have heq : max (((10 : ℕ) : ℝ) / (2 * Real.sqrt 6))
      (((6 : ℕ) : ℝ) / (2 * Real.sqrt 6) + Real.sqrt 6 / 2) = Real.sqrt 6 := by
    push_cast
    rw [glv_profile_equality, max_eq_right glv_unacc_stage1_le]
  rwa [heq] at h

/-- Conditional tight-shell `c = 2` work limit: `log₂ (work_two n) / scale n → 2`. -/
theorem work_tight_shell_limit :
    Tendsto (fun n : ℕ => Real.logb 2 (work_two n) / scale n) atTop (nhds 2) := by
  have h := tendsto_work_param (by norm_num : (0 : ℝ) < 2) 2 4
  have heq : max (((2 : ℕ) : ℝ) / (2 * 2)) (((4 : ℕ) : ℝ) / (2 * 2) + 2 / 2) = 2 := by
    norm_num
  rwa [heq] at h

/-! ## 5. Abstract Schedules and Exact `L_q[1/2, c]` Clocks -/

/-- Abstract TM/RAM schedule bounds for GLV Eisenstein `c = √6` (`t` total steps, `G` outer group
points, `S` Stage-1 cost, `N` nodes, `L` per-node Stage-2 work, `A` arithmetic overhead). -/
structure ScheduleGLV where
  n : ℕ
  C : ℝ
  t : ℕ
  G : ℕ
  S : ℕ
  N : ℕ
  L : ℕ
  A : ℕ
  hC : 0 ≤ C
  ht : t ≤ (G + N) * (S + A + 1) + N * L
  hG : (G : ℝ) ≤ (Y_glv n : ℝ) ^ 2 * (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hN : (N : ℝ) ≤ (Y_glv n : ℝ) ^ 2 * (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hS : (S : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hA : (A : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hL : (L : ℝ) ≤ (Y_glv n : ℝ) ^ 4 * (n : ℝ) ^ ((d_glv n : ℝ) / 2) *
    (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))

/-- Upper bound on `ScheduleGLV.t` in terms of `work_glv s.n`. -/
theorem ScheduleGLV.t_le_work (s : ScheduleGLV) :
    (s.t : ℝ) ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * work_glv s.n := by
  have ht_r : (s.t : ℝ) ≤ ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) + (s.N : ℝ) * s.L := by
    exact_mod_cast s.ht
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg s.hC (Real.sqrt_nonneg _))
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by positivity
  have hmul_pow : (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) =
      (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hGN : (s.G : ℝ) + s.N ≤ 2 * (Y_glv s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by
    linarith [s.hG, s.hN]
  have hSA : (s.S : ℝ) + s.A + 1 ≤ 3 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by
    linarith [s.hS, s.hA, hpow_ge1]
  have hstage1 : ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) ≤
      6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_glv s.n : ℝ) ^ 2 := by
    calc ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1)
        ≤ (2 * (Y_glv s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            (3 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) :=
          mul_le_mul hGN hSA (by positivity) (by positivity)
      _ = 6 * ((2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            (Y_glv s.n : ℝ) ^ 2 := by ring
      _ = 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_glv s.n : ℝ) ^ 2 := by rw [hmul_pow]
  have hstage2 : (s.N : ℝ) * s.L ≤
      (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_glv s.n : ℝ) ^ 6 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2)) := by
    have hY_nn : 0 ≤ (Y_glv s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by positivity
    calc (s.N : ℝ) * s.L
        ≤ ((Y_glv s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            ((Y_glv s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2) *
              (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) :=
          mul_le_mul s.hN s.hL (by positivity) hY_nn
      _ = ((2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            ((Y_glv s.n : ℝ) ^ 6 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2)) := by ring
      _ = (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
            ((Y_glv s.n : ℝ) ^ 6 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2)) := by rw [hmul_pow]
  have hstage2_6 : (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
      ((Y_glv s.n : ℝ) ^ 6 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2)) ≤
      6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_glv s.n : ℝ) ^ 6 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2)) := by
    have hnn : 0 ≤ (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_glv s.n : ℝ) ^ 6 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2)) := by positivity
    linarith
  calc (s.t : ℝ) ≤ ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) + (s.N : ℝ) * s.L := ht_r
    _ ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_glv s.n : ℝ) ^ 2 +
          6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
            ((Y_glv s.n : ℝ) ^ 6 * (s.n : ℝ) ^ ((d_glv s.n : ℝ) / 2)) := by linarith [hstage1, hstage2, hstage2_6]
    _ = 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * work_glv s.n := by
          unfold work_glv work_param Y_glv d_glv
          ring

/-- Abstract TM/RAM schedule bounds for the conditional tight-shell `c = 2` regime. -/
structure ScheduleTwo where
  n : ℕ
  C : ℝ
  t : ℕ
  G : ℕ
  S : ℕ
  N : ℕ
  L : ℕ
  A : ℕ
  hC : 0 ≤ C
  ht : t ≤ (G + N) * (S + A + 1) + N * L
  hG : (G : ℝ) ≤ (Y_two n : ℝ) ^ 2 * (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hN : (N : ℝ) ≤ (Y_two n : ℝ) ^ 2 * (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hS : (S : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hA : (A : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hL : (L : ℝ) ≤ (Y_two n : ℝ) ^ 2 * (n : ℝ) ^ ((d_two n : ℝ) / 2) *
    (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))

/-- Upper bound on `ScheduleTwo.t` in terms of `work_two s.n`. -/
theorem ScheduleTwo.t_le_work (s : ScheduleTwo) :
    (s.t : ℝ) ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * work_two s.n := by
  have ht_r : (s.t : ℝ) ≤ ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) + (s.N : ℝ) * s.L := by
    exact_mod_cast s.ht
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg s.hC (Real.sqrt_nonneg _))
  have hmul_pow : (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) =
      (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hGN : (s.G : ℝ) + s.N ≤ 2 * (Y_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by
    linarith [s.hG, s.hN]
  have hSA : (s.S : ℝ) + s.A + 1 ≤ 3 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by
    linarith [s.hS, s.hA, hpow_ge1]
  have hstage1 : ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) ≤
      6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_two s.n : ℝ) ^ 2 := by
    calc ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1)
        ≤ (2 * (Y_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            (3 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) :=
          mul_le_mul hGN hSA (by positivity) (by positivity)
      _ = 6 * ((2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            (Y_two s.n : ℝ) ^ 2 := by ring
      _ = 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_two s.n : ℝ) ^ 2 := by rw [hmul_pow]
  have hstage2 : (s.N : ℝ) * s.L ≤
      (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_two s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2)) := by
    have hY_nn : 0 ≤ (Y_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by positivity
    calc (s.N : ℝ) * s.L
        ≤ ((Y_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            ((Y_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2) *
              (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) :=
          mul_le_mul s.hN s.hL (by positivity) hY_nn
      _ = ((2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            ((Y_two s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2)) := by ring
      _ = (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
            ((Y_two s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2)) := by rw [hmul_pow]
  have hstage2_6 : (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
      ((Y_two s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2)) ≤
      6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_two s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2)) := by
    have hnn : 0 ≤ (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_two s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2)) := by positivity
    linarith
  calc (s.t : ℝ) ≤ ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) + (s.N : ℝ) * s.L := ht_r
    _ ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_two s.n : ℝ) ^ 2 +
          6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
            ((Y_two s.n : ℝ) ^ 4 * (s.n : ℝ) ^ ((d_two s.n : ℝ) / 2)) := by linarith [hstage1, hstage2, hstage2_6]
    _ = 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * work_two s.n := by
          unfold work_two work_param Y_two d_two
          ring

/-- Padded clock for `L_q[1/2, √6]`. -/
def clock_glv (time : ℕ → ℕ) (q : ℕ) : ℕ :=
  max (time q) ⌈Real.exp (Real.sqrt 6 * lScale q)⌉₊

/-- Padded clock for conditional tight-shell `L_q[1/2, 2]`. -/
def clock_two (time : ℕ → ℕ) (q : ℕ) : ℕ :=
  max (time q) ⌈Real.exp (2 * lScale q)⌉₊

private lemma tendsto_bits_atTop_nat : Tendsto bits atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_clog_two_atTop (b : ℝ)
  refine ⟨N, fun q hq => ?_⟩
  unfold bits
  have h2 : b ≤ Nat.clog 2 q := by exact_mod_cast hN q hq
  omega

private lemma tendsto_log_nat_atTop : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun q : ℕ => Real.log (Real.log (q : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_lScale_atTop : Tendsto lScale atTop atTop := by
  unfold lScale
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop'.comp tendsto_log_nat_atTop)
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 0,
    tendsto_log_log_nat_atTop.eventually_ge_atTop 1] with q hq0 hq1
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hq0 hq1)

private lemma tendsto_bits_div_logb :
    Tendsto (fun q : ℕ => (bits q : ℝ) / Real.logb 2 q) atTop (nhds 1) := by
  have hlo : Tendsto (fun q : ℕ => 1 + 2 / Real.logb 2 q) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_logb_two_atTop)
  have hhi : Tendsto (fun q : ℕ => 1 + 4 / Real.logb 2 q) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_logb_two_atTop)
  rw [add_zero] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hlog_pos : 0 < Real.logb 2 q := logb_two_pos hq
    have h1 : Real.logb 2 q + 2 ≤ (bits q : ℝ) := by
      unfold bits
      push_cast
      linarith [(clog_two_bounds_logb hq).1]
    have h2 := div_le_div_of_nonneg_right h1 hlog_pos.le
    rwa [add_div, div_self hlog_pos.ne'] at h2
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hlog_pos : 0 < Real.logb 2 q := logb_two_pos hq
    have h1 : (bits q : ℝ) ≤ Real.logb 2 q + 4 := by
      unfold bits
      push_cast
      linarith [(clog_two_bounds_logb hq).2]
    have h2 := div_le_div_of_nonneg_right h1 hlog_pos.le
    rwa [add_div, div_self hlog_pos.ne'] at h2

private lemma tendsto_log_bits_div_log_log :
    Tendsto (fun q : ℕ => Real.log (bits q : ℝ) / Real.log (Real.log (q : ℝ))) atTop (nhds 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_ratio : Tendsto (fun q : ℕ => (bits q : ℝ) / Real.log (q : ℝ)) atTop (nhds (1 / Real.log 2)) := by
    have h := tendsto_bits_div_logb.div_const (Real.log 2)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q _
    rw [Real.logb]
    field_simp [hlog2_pos.ne']
  have hlog_ratio : Tendsto (fun q : ℕ => Real.log ((bits q : ℝ) / Real.log (q : ℝ))) atTop
      (nhds (Real.log (1 / Real.log 2))) :=
    (Real.continuousAt_log (div_ne_zero one_ne_zero hlog2_pos.ne')).tendsto.comp hq_ratio
  have herr : Tendsto (fun q : ℕ => Real.log ((bits q : ℝ) / Real.log (q : ℝ)) / Real.log (Real.log (q : ℝ)))
      atTop (nhds 0) :=
    hlog_ratio.div_atTop tendsto_log_log_nat_atTop
  have hsum : Tendsto (fun q : ℕ => 1 + Real.log ((bits q : ℝ) / Real.log (q : ℝ)) / Real.log (Real.log (q : ℝ)))
      atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with q hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have h16 : (16 : ℝ) ≤ q := by exact_mod_cast hq
    have hexp : Real.exp 1 < 16 := by
      have he1 : Real.exp 1 ≤ 3 := by
        have hstep : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        rw [Real.exp_neg] at hstep
        have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
          have hpos : (0 : ℝ) < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
          have hmul : (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hstep hpos.le
            rwa [inv_mul_cancel₀ hpos.ne'] at this
          linarith
        have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [hpow]
        calc (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h6 6
          _ ≤ 3 := by norm_num
      linarith
    have hlt := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp h16)
    rwa [Real.log_exp] at hlt
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hllq_pos : 0 < Real.log (Real.log (q : ℝ)) := Real.log_pos hlogq_gt1
  have hbits_pos : 0 < (bits q : ℝ) := by
    unfold bits
    positivity
  have hmul_eq : (bits q : ℝ) = Real.log (q : ℝ) * ((bits q : ℝ) / Real.log (q : ℝ)) := by
    field_simp [hlogq_pos.ne']
  conv_rhs => rw [hmul_eq]
  rw [Real.log_mul hlogq_pos.ne' (div_pos hbits_pos hlogq_pos).ne']
  field_simp [hllq_pos.ne']

private lemma tendsto_log_two_scale_bits_div_lScale :
    Tendsto (fun q : ℕ => Real.log 2 * scale (bits q) / lScale q) atTop (nhds 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq_lim : Tendsto (fun q : ℕ => (Real.log 2 * scale (bits q) / lScale q) ^ 2) atTop (nhds (1 * 1)) := by
    have hprod := tendsto_bits_div_logb.mul tendsto_log_bits_div_log_log
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 16] with q hq
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
      have h16 : (16 : ℝ) ≤ q := by exact_mod_cast hq
      have hexp : Real.exp 1 < 16 := by
        have hstep : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        rw [Real.exp_neg] at hstep
        have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
          have hpos : (0 : ℝ) < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
          have hmul : (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hstep hpos.le
            rwa [inv_mul_cancel₀ hpos.ne'] at this
          linarith
        have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
          rw [← Real.exp_nat_mul]
          norm_num
        linarith [show (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 from
          pow_le_pow_left₀ (Real.exp_pos _).le h6 6, show ((6 / 5 : ℝ) ^ 6) < 16 by norm_num]
      have hlt := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp h16)
      rwa [Real.log_exp] at hlt
    have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
    have hllq_pos : 0 < Real.log (Real.log (q : ℝ)) := Real.log_pos hlogq_gt1
    have hlscale_sq : (lScale q) ^ 2 = Real.log (q : ℝ) * Real.log (Real.log (q : ℝ)) := by
      unfold lScale
      exact Real.sq_sqrt (mul_pos hlogq_pos hllq_pos).le
    have hbits_gt1 : 1 < bits q := by
      unfold bits
      omega
    have hbits_pos : 0 < (bits q : ℝ) := by exact_mod_cast (by omega : 0 < bits q)
    have hlogb_bits_pos : 0 < Real.logb 2 (bits q) := logb_two_pos (by omega : 2 ≤ bits q)
    have hscale_sq : (scale (bits q)) ^ 2 = (bits q : ℝ) * Real.logb 2 (bits q) := by
      unfold scale
      exact Real.sq_sqrt (mul_pos hbits_pos hlogb_bits_pos).le
    rw [div_pow, mul_pow, hscale_sq, hlscale_sq]
    rw [Real.logb, Real.logb]
    field_simp [hlog2_pos.ne', hlogq_pos.ne', hllq_pos.ne']
  rw [mul_one] at hsq_lim
  have hsqrt_lim := hsq_lim.sqrt
  rw [Real.sqrt_one] at hsqrt_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with q hq
  have hbits_pos : 0 < (bits q : ℝ) := by unfold bits; positivity
  have hscale_nn : 0 ≤ scale (bits q) := Real.sqrt_nonneg _
  have hlscale_nn : 0 ≤ lScale q := Real.sqrt_nonneg _
  exact Real.sqrt_sq (div_nonneg (mul_nonneg hlog2_pos.le hscale_nn) hlscale_nn)

private theorem exact_clock_of_work_bound (c : ℝ) (hc : 0 < c)
    (work : ℕ → ℝ)
    (hwork_pos : ∀ᶠ n in atTop, 0 < work n)
    (hwork_lim : Tendsto (fun n : ℕ => Real.logb 2 (work n) / scale n) atTop (nhds c))
    (time : ℕ → ℕ) (C₀ : ℝ)
    (hbound : ∀ᶠ q in atTop, (time q : ℝ) ≤ 6 * (2 : ℝ) ^ (2 * C₀ * Real.sqrt (bits q : ℝ)) * work (bits q)) :
    Tendsto (fun q : ℕ => Real.log (max (time q) ⌈Real.exp (c * lScale q)⌉₊ : ℕ) / lScale q)
      atTop (nhds c) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hwork_bits : Tendsto (fun q : ℕ => Real.logb 2 (work (bits q)) / scale (bits q)) atTop (nhds c) :=
    hwork_lim.comp tendsto_bits_atTop_nat
  have hterm_work : Tendsto (fun q : ℕ => Real.log 2 * Real.logb 2 (work (bits q)) / lScale q) atTop (nhds (c * 1)) := by
    have h := hwork_bits.mul tendsto_log_two_scale_bits_div_lScale
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hbits_gt1 : 1 < bits q := by unfold bits; omega
    have hs_ne : scale (bits q) ≠ 0 := (scale_pos hbits_gt1).ne'
    field_simp [hs_ne]
  rw [mul_one] at hterm_work
  have hsqrt_div_scale : Tendsto (fun q : ℕ => Real.sqrt (bits q : ℝ) / scale (bits q)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_sqrt_atTop'.comp (tendsto_logb_two_atTop.comp tendsto_bits_atTop_nat))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hbits_gt1 : 1 < bits q := by unfold bits; omega
    have hbits_pos : 0 < (bits q : ℝ) := by exact_mod_cast (by omega : 0 < bits q)
    dsimp only [Function.comp_apply]
    unfold scale
    rw [Real.sqrt_mul hbits_pos.le]
    have hsn_ne : Real.sqrt (bits q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hbits_pos).ne'
    field_simp [hsn_ne]
  have hterm_err : Tendsto (fun q : ℕ => (2 * C₀ * Real.sqrt (bits q : ℝ) * Real.log 2) / lScale q)
      atTop (nhds (2 * C₀ * 0 * 1)) := by
    have h := ((tendsto_const_nhds (x := 2 * C₀)).mul hsqrt_div_scale).mul tendsto_log_two_scale_bits_div_lScale
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hbits_gt1 : 1 < bits q := by unfold bits; omega
    have hs_ne : scale (bits q) ≠ 0 := (scale_pos hbits_gt1).ne'
    field_simp [hs_ne]
  rw [mul_zero, zero_mul] at hterm_err
  have hu1 : Tendsto (fun q : ℕ =>
      (Real.log 6 + (2 * C₀ * Real.sqrt (bits q : ℝ)) * Real.log 2 +
        Real.log 2 * Real.logb 2 (work (bits q))) / lScale q) atTop (nhds (0 + 0 + c)) := by
    have h6 : Tendsto (fun q : ℕ => Real.log 6 / lScale q) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_lScale_atTop
    have hsum := (h6.add hterm_err).add hterm_work
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q _
    ring
  rw [zero_add, zero_add] at hu1
  have hu2 : Tendsto (fun q : ℕ => (Real.log 2 + c * lScale q) / lScale q) atTop (nhds (0 + c)) := by
    have h := ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_lScale_atTop).add
      (tendsto_const_nhds (x := c))
    refine h.congr' ?_
    filter_upwards [tendsto_lScale_atTop.eventually_gt_atTop 0] with q hls
    field_simp [hls.ne']
  rw [zero_add] at hu2
  have hhi := hu1.max hu2
  rw [max_self] at hhi
  have hwork_pos_bits : ∀ᶠ q in atTop, 0 < work (bits q) :=
    tendsto_bits_atTop_nat.eventually hwork_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [tendsto_lScale_atTop.eventually_gt_atTop 0] with q hls_pos
    have hexp_pos : 0 < Real.exp (c * lScale q) := Real.exp_pos _
    have hle_ceil : Real.exp (c * lScale q) ≤ (⌈Real.exp (c * lScale q)⌉₊ : ℝ) := Nat.le_ceil _
    have hle_max : (⌈Real.exp (c * lScale q)⌉₊ : ℝ) ≤ (max (time q) ⌈Real.exp (c * lScale q)⌉₊ : ℕ) := by
      exact_mod_cast le_max_right (time q) ⌈Real.exp (c * lScale q)⌉₊
    have hlog := Real.log_le_log hexp_pos (hle_ceil.trans hle_max)
    rw [Real.log_exp] at hlog
    exact (le_div_iff₀ hls_pos).mpr (by linarith)
  · filter_upwards [tendsto_lScale_atTop.eventually_gt_atTop 0, hbound, hwork_pos_bits] with q hls_pos hq_bnd hwk_pos
    have hexp_ge1 : 1 ≤ Real.exp (c * lScale q) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg hc.le hls_pos.le
    have hceil_le : (⌈Real.exp (c * lScale q)⌉₊ : ℝ) ≤ 2 * Real.exp (c * lScale q) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.exp (c * lScale q))
      linarith
    set A1 := 6 * (2 : ℝ) ^ (2 * C₀ * Real.sqrt (bits q : ℝ)) * work (bits q)
    set A2 := 2 * Real.exp (c * lScale q)
    have hA1_pos : 0 < A1 := by positivity
    have hA2_pos : 0 < A2 := by positivity
    have hclk_pos : (0 : ℝ) < (max (time q) ⌈Real.exp (c * lScale q)⌉₊ : ℕ) := by
      have : (1 : ℝ) ≤ ⌈Real.exp (c * lScale q)⌉₊ := by
        exact_mod_cast Nat.one_le_ceil_iff.mpr (by linarith : 0 < Real.exp (c * lScale q))
      have : (1 : ℝ) ≤ (max (time q) ⌈Real.exp (c * lScale q)⌉₊ : ℕ) := by
        have hnat : 1 ≤ max (time q) ⌈Real.exp (c * lScale q)⌉₊ :=
          le_trans (Nat.one_le_ceil_iff.mpr (by linarith)) (le_max_right _ _)
        exact_mod_cast hnat
      linarith
    have hclk_le : ((max (time q) ⌈Real.exp (c * lScale q)⌉₊ : ℕ) : ℝ) ≤ max A1 A2 := by
      push_cast [Nat.cast_max]
      exact max_le_max hq_bnd hceil_le
    have hlog := Real.log_le_log hclk_pos hclk_le
    have hdiv := div_le_div_of_nonneg_right hlog hls_pos.le
    have hlog_A1 : Real.log A1 =
        Real.log 6 + (2 * C₀ * Real.sqrt (bits q : ℝ)) * Real.log 2 +
          Real.log 2 * Real.logb 2 (work (bits q)) := by
      dsimp [A1]
      rw [Real.log_mul (by positivity) hwk_pos.ne', Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne']
      rw [Real.log_rpow (by norm_num), Real.logb]
      field_simp [hlog2_pos.ne']
    have hlog_A2 : Real.log A2 = Real.log 2 + c * lScale q := by
      dsimp [A2]
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hlog_max : Real.log (max A1 A2) = max (Real.log A1) (Real.log A2) := by
      rcases le_total A1 A2 with h12 | h21
      · rw [max_eq_right h12, max_eq_right (Real.log_le_log hA1_pos h12)]
      · rw [max_eq_left h21, max_eq_left (Real.log_le_log hA2_pos h21)]
    rw [hlog_max, max_div_of_nonneg' hls_pos.le, hlog_A1, hlog_A2] at hdiv
    exact hdiv

/-- Exact `L_q[1/2, √6]` clock limit for any algorithm backed by `ScheduleGLV`. -/
theorem exact_clock_sqrt_six (time : ℕ → ℕ) (C : ℝ)
    (hsched : ∀ᶠ q in atTop, ∃ s : ScheduleGLV, s.n = bits q ∧ s.C ≤ C ∧ time q ≤ s.t) :
    Tendsto (fun q : ℕ => Real.log (clock_glv time q) / lScale q) atTop (nhds (Real.sqrt 6)) := by
  have hpos : ∀ᶠ n in atTop, 0 < work_glv n := by
    filter_upwards [eventually_ge_atTop 1] with n _
    unfold work_glv work_param Y_param
    have hB : 0 < B_eis n := by have := B_eis_ge_three n; omega
    have hY_pos : (0 : ℝ) < B_eis n ^ g_param (Real.sqrt 6) n := by exact_mod_cast Nat.pow_pos hB
    positivity
  refine exact_clock_of_work_bound (Real.sqrt 6) (Real.sqrt_pos.mpr (by norm_num))
    work_glv hpos work_glv_limit time C ?_
  filter_upwards [hsched] with q ⟨s, hsn, hsC, hqt⟩
  have ht_le : (time q : ℝ) ≤ s.t := by exact_mod_cast hqt
  have hw := s.t_le_work
  rw [hsn] at hw
  have hpow : (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) ≤
      (2 : ℝ) ^ (2 * C * Real.sqrt (bits q : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Real.sqrt_nonneg (bits q : ℝ)]
  have hw_nn : 0 ≤ work_glv (bits q) := by
    unfold work_glv work_param
    positivity
  calc (time q : ℝ) ≤ s.t := ht_le
    _ ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) * work_glv (bits q) := hw
    _ ≤ 6 * (2 : ℝ) ^ (2 * C * Real.sqrt (bits q : ℝ)) * work_glv (bits q) := by
        gcongr

/-- Exact `L_q[1/2, 2]` clock limit for any algorithm backed by `ScheduleTwo` in the conditional
tight-shell regime. -/
theorem exact_clock_two (time : ℕ → ℕ) (C : ℝ)
    (hsched : ∀ᶠ q in atTop, ∃ s : ScheduleTwo, s.n = bits q ∧ s.C ≤ C ∧ time q ≤ s.t) :
    Tendsto (fun q : ℕ => Real.log (clock_two time q) / lScale q) atTop (nhds 2) := by
  have hpos : ∀ᶠ n in atTop, 0 < work_two n := by
    filter_upwards [eventually_ge_atTop 1] with n _
    unfold work_two work_param Y_param
    have hB : 0 < B_eis n := by have := B_eis_ge_three n; omega
    have hY_pos : (0 : ℝ) < B_eis n ^ g_param 2 n := by exact_mod_cast Nat.pow_pos hB
    positivity
  refine exact_clock_of_work_bound 2 (by norm_num) work_two hpos work_tight_shell_limit time C ?_
  filter_upwards [hsched] with q ⟨s, hsn, hsC, hqt⟩
  have ht_le : (time q : ℝ) ≤ s.t := by exact_mod_cast hqt
  have hw := s.t_le_work
  rw [hsn] at hw
  have hpow : (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) ≤
      (2 : ℝ) ^ (2 * C * Real.sqrt (bits q : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Real.sqrt_nonneg (bits q : ℝ)]
  have hw_nn : 0 ≤ work_two (bits q) := by
    unfold work_two work_param
    positivity
  calc (time q : ℝ) ≤ s.t := ht_le
    _ ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) * work_two (bits q) := hw
    _ ≤ 6 * (2 : ℝ) ^ (2 * C * Real.sqrt (bits q : ℝ)) * work_two (bits q) := by
        gcongr

/-! ## 6. Comparative Rate Constants (`2 < √6 < √12` and `√6 / √12 = 1 / √2`) -/

/-- Conditional tight-shell constant `2` strictly improves `√6`. -/
theorem two_lt_sqrt_six : (2 : ℝ) < Real.sqrt 6 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- GLV Eisenstein constant `√6` strictly improves Gaussian `√12`. -/
theorem sqrt_six_lt_sqrt_twelve : Real.sqrt 6 < Real.sqrt 12 :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Exact `1 / √2` constant improvement ratio from `√12` to `√6`. -/
theorem sqrt_six_div_sqrt_twelve : Real.sqrt 6 / Real.sqrt 12 = 1 / Real.sqrt 2 := by
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h12 : Real.sqrt 12 = Real.sqrt 6 * Real.sqrt 2 := by
    rw [show (12 : ℝ) = 6 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [h12]
  field_simp [hs6]

/-! ## 7. 4D GLS Quarter-Coverage Asymptotic Clock: `L_q[1/2, √3]` -/

/-- 4D GLS balanced sphere dimension at bit-length `n`: `d_gls n = ⌈√3 * raw n⌉₊`. -/
def d_gls (n : ℕ) : ℕ :=
  d_param (Real.sqrt 3) n

/-- 4D GLS quarter-length block depth per Eisenstein-Frobenius coordinate:
`g_gls n = ⌈a n / (2 * d_gls n)⌉₊`. -/
def g_gls (n : ℕ) : ℕ :=
  Nat.ceil ((a n : ℝ) / (2 * d_gls n))

/-- 4D GLS grouped coordinate bound `Y_gls n = B_eis n ^ g_gls n`. -/
def Y_gls (n : ℕ) : ℕ :=
  B_eis n ^ g_gls n

/-- Combined abstract work function for a rank-4 separable / Weil-linearized GLS schedule
at Stage-1 exponent `10` and Stage-2 exponent `6` over quarter-coverage blocks `Y_gls`. -/
def work_gls (n : ℕ) : ℝ :=
  (Y_gls n : ℝ) ^ 10 + (Y_gls n : ℝ) ^ 6 * (n : ℝ) ^ ((d_gls n : ℝ) / 2)

/-- Quarter-length 4D GLS coverage: `n / 4 ≤ log₂ (Y_gls n ^ d_gls n)` for all `n > 1`. -/
theorem quarter_coverage_Y_gls {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / 4 ≤ Real.logb 2 ((Y_gls n : ℝ) ^ (d_gls n)) := by
  have ha_pos : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hd_pos : (0 : ℝ) < d_gls n := by
    exact_mod_cast d_param_pos (Real.sqrt_pos.mpr (by norm_num)) hn
  have hg_ge : (a n : ℝ) / (2 * d_gls n) ≤ g_gls n := Nat.le_ceil _
  have hgd_ge : (a n : ℝ) / 2 ≤ (g_gls n : ℝ) * (d_gls n : ℝ) := by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d_gls n)).mp hg_ge
    linarith [hmul]
  have hB_lo := (small_bounds_eis hn).1
  rw [Real.logb_pow]
  unfold Y_gls
  push_cast
  rw [Real.logb_pow]
  have hmul : ((a n : ℝ) / 2) * ((n : ℝ) / (2 * a n)) ≤
      ((d_gls n : ℝ) * g_gls n) * Real.logb 2 (B_eis n) := by
    apply mul_le_mul _ hB_lo (by positivity) (by positivity)
    linarith [hgd_ge]
  have hleft : ((a n : ℝ) / 2) * ((n : ℝ) / (2 * a n)) = (n : ℝ) / 4 := by
    field_simp [ha_pos.ne']
    norm_num
  rw [hleft] at hmul
  linarith [hmul]

private lemma grouped_bounds_gls {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / (4 * d_gls n) ≤ Real.logb 2 (Y_gls n) ∧
      Real.logb 2 (Y_gls n) ≤ (n : ℝ) / (4 * d_gls n) + 5 * Real.sqrt (n : ℝ) + 8 := by
  have ha_pos : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hd_pos : (0 : ℝ) < d_gls n := by
    exact_mod_cast d_param_pos (Real.sqrt_pos.mpr (by norm_num)) hn
  have hd_ge1 : (1 : ℝ) ≤ d_gls n := by
    exact_mod_cast d_param_pos (Real.sqrt_pos.mpr (by norm_num)) hn
  have hg_ge : (a n : ℝ) / (2 * d_gls n) ≤ g_gls n := Nat.le_ceil _
  have hg_lt : (g_gls n : ℝ) < (a n : ℝ) / (2 * d_gls n) + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hB_lo, hB_hi⟩ := small_bounds_eis hn
  have hB_nn : 0 ≤ Real.logb 2 (B_eis n) := le_trans (by positivity) hB_lo
  unfold Y_gls
  push_cast
  rw [Real.logb_pow]
  constructor
  · have hmul : ((a n : ℝ) / (2 * d_gls n)) * ((n : ℝ) / (2 * a n)) ≤
        (g_gls n : ℝ) * Real.logb 2 (B_eis n) :=
      mul_le_mul hg_ge hB_lo (by positivity) (by positivity)
    have hsimp : ((a n : ℝ) / (2 * d_gls n)) * ((n : ℝ) / (2 * a n)) = (n : ℝ) / (4 * d_gls n) := by
      field_simp [ha_pos.ne', hd_pos.ne']
      ring
    rwa [hsimp] at hmul
  · have hmul : (g_gls n : ℝ) * Real.logb 2 (B_eis n) ≤
        ((a n : ℝ) / (2 * d_gls n) + 1) * ((n : ℝ) / (2 * a n) + 4) :=
      mul_le_mul hg_lt.le hB_hi hB_nn (by positivity)
    have ha_lt : (a n : ℝ) < Real.sqrt (n : ℝ) + 1 := by
      unfold a
      exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have ha_ge : Real.sqrt (n : ℝ) ≤ (a n : ℝ) := by
      unfold a
      exact Nat.le_ceil _
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hterm1 : 4 * ((a n : ℝ) / (2 * d_gls n)) ≤ 2 * Real.sqrt (n : ℝ) + 2 := by
      have hdiv : (a n : ℝ) / d_gls n ≤ (a n : ℝ) := div_le_self (by positivity) hd_ge1
      have : 4 * ((a n : ℝ) / (2 * d_gls n)) = 2 * ((a n : ℝ) / d_gls n) := by ring
      linarith
    have hterm2 : (n : ℝ) / (2 * a n) ≤ Real.sqrt (n : ℝ) / 2 := by
      have hdiv_sq : (n : ℝ) / (2 * Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) / 2 := by
        field_simp [hsqrt_pos.ne']
        linarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n)]
      calc (n : ℝ) / (2 * a n)
          ≤ (n : ℝ) / (2 * Real.sqrt (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = Real.sqrt (n : ℝ) / 2 := hdiv_sq
    have hexpand : ((a n : ℝ) / (2 * d_gls n) + 1) * ((n : ℝ) / (2 * a n) + 4) =
        (n : ℝ) / (4 * d_gls n) + 4 * ((a n : ℝ) / (2 * d_gls n)) + (n : ℝ) / (2 * a n) + 4 := by
      field_simp [ha_pos.ne', hd_pos.ne']
      ring
    rw [hexpand] at hmul
    linarith [hmul, hterm1, hterm2, Real.sqrt_nonneg (n : ℝ)]

private lemma grouped_limit_gls :
    Tendsto (fun n : ℕ => Real.logb 2 (Y_gls n) / scale n) atTop (nhds (1 / (4 * Real.sqrt 3))) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmain0 := tendsto_main_term_param hs3
  have hmain : Tendsto (fun n : ℕ => ((n : ℝ) / (4 * d_gls n)) / scale n)
      atTop (nhds (1 / (4 * Real.sqrt 3))) := by
    have hhalf := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hmain0
    have heq : (1 / 2 : ℝ) * (1 / (2 * Real.sqrt 3)) = 1 / (4 * Real.sqrt 3) := by ring
    rw [heq] at hhalf
    refine hhalf.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    change (1 / 2 : ℝ) * (((n : ℝ) / (2 * d_gls n)) / scale n) = ((n : ℝ) / (4 * d_gls n)) / scale n
    ring
  have herr_hi : Tendsto (fun n : ℕ => 13 / Real.sqrt (Real.logb 2 n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop'.comp tendsto_logb_two_atTop)
  have hhi : Tendsto (fun n : ℕ => ((n : ℝ) / (4 * d_gls n)) / scale n + 13 / Real.sqrt (Real.logb 2 n))
      atTop (nhds (1 / (4 * Real.sqrt 3) + 0)) := hmain.add herr_hi
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (grouped_bounds_gls hn).1 (scale_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale_pos : 0 < scale n := scale_pos hn
    have hle := div_le_div_of_nonneg_right (grouped_bounds_gls hn).2 hscale_pos.le
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_ge1
    have hlog_pos : 0 < Real.logb 2 n := logb_two_pos hn
    have hscale_eq : scale n = Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n) := by
      unfold scale
      exact Real.sqrt_mul (by positivity) _
    have herr_le : (5 * Real.sqrt (n : ℝ) + 8) / scale n ≤ 13 / Real.sqrt (Real.logb 2 n) := by
      rw [hscale_eq]
      have hnum : 5 * Real.sqrt (n : ℝ) + 8 ≤ 13 * Real.sqrt (n : ℝ) := by linarith
      calc (5 * Real.sqrt (n : ℝ) + 8) / (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n))
          ≤ (13 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 n)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 13 / Real.sqrt (Real.logb 2 n) := by
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hsn]
    calc Real.logb 2 (Y_gls n) / scale n
        ≤ ((n : ℝ) / (4 * d_gls n) + 5 * Real.sqrt (n : ℝ) + 8) / scale n := hle
      _ = ((n : ℝ) / (4 * d_gls n)) / scale n + (5 * Real.sqrt (n : ℝ) + 8) / scale n := by ring
      _ ≤ ((n : ℝ) / (4 * d_gls n)) / scale n + 13 / Real.sqrt (Real.logb 2 n) := by linarith

private lemma Y_gls_pos (n : ℕ) : (0 : ℝ) < Y_gls n := by
  unfold Y_gls
  have hB : 0 < B_eis n := by have := B_eis_ge_three n; omega
  exact_mod_cast Nat.pow_pos hB

/-- Combined work limit for 4D GLS: `log₂ (work_gls n) / scale n → √3`. -/
theorem work_gls_limit :
    Tendsto (fun n : ℕ => Real.logb 2 (work_gls n) / scale n) atTop (nhds (Real.sqrt 3)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let t1 : ℕ → ℝ := fun n => (Y_gls n : ℝ) ^ 10
  let t2 : ℕ → ℝ := fun n => (Y_gls n : ℝ) ^ 6 * (n : ℝ) ^ ((d_gls n : ℝ) / 2)
  have ht1_lim : Tendsto (fun n => Real.logb 2 (t1 n) / scale n)
      atTop (nhds (5 / (2 * Real.sqrt 3))) := by
    have h := (tendsto_const_nhds (x := (10 : ℝ))).mul grouped_limit_gls
    have heq : (10 : ℝ) * (1 / (4 * Real.sqrt 3)) = 5 / (2 * Real.sqrt 3) := by ring
    rw [heq] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    dsimp [t1]
    rw [Real.logb_pow]
    ring
  have ht2_val : (6 : ℝ) * (1 / (4 * Real.sqrt 3)) + Real.sqrt 3 / 2 = Real.sqrt 3 := by
    field_simp [hs3.ne']
    linarith [hsq3]
  have ht2_lim : Tendsto (fun n => Real.logb 2 (t2 n) / scale n) atTop (nhds (Real.sqrt 3)) := by
    have hY := (tendsto_const_nhds (x := (6 : ℝ))).mul grouped_limit_gls
    have hn_pow := tendsto_n_pow_d_param hs3
    have hsum := hY.add hn_pow
    rw [ht2_val] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp [t2]
    have hYp : (0 : ℝ) < Y_gls n := Y_gls_pos n
    have hY6p : (0 : ℝ) < (Y_gls n : ℝ) ^ 6 := pow_pos hYp 6
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hndp : (0 : ℝ) < (n : ℝ) ^ ((d_gls n : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.logb_mul hY6p.ne' hndp.ne', Real.logb_pow]
    push_cast
    unfold d_gls
    ring
  have hlt_lim : 5 / (2 * Real.sqrt 3) < Real.sqrt 3 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [hsq3]
  have hev_lt : ∀ᶠ n in atTop, Real.logb 2 (t1 n) / scale n < Real.logb 2 (t2 n) / scale n :=
    ht1_lim.eventually_lt ht2_lim hlt_lim
  have hev_t1_le_t2 : ∀ᶠ n in atTop, t1 n ≤ t2 n := by
    filter_upwards [hev_lt, eventually_ge_atTop 2] with n hlt hn
    have hsc : 0 < scale n := scale_pos hn
    have hlog_lt : Real.logb 2 (t1 n) < Real.logb 2 (t2 n) := by
      have : Real.logb 2 (t1 n) / scale n * scale n < Real.logb 2 (t2 n) / scale n * scale n :=
        mul_lt_mul_of_pos_right hlt hsc
      rwa [div_mul_cancel₀ _ hsc.ne', div_mul_cancel₀ _ hsc.ne'] at this
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ht2p : 0 < t2 n := mul_pos (pow_pos (Y_gls_pos n) 6) (Real.rpow_pos_of_pos hn_pos _)
    by_contra hgt
    push Not at hgt
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht2p hgt.le
    linarith
  have hhi_lim : Tendsto (fun n : ℕ => Real.logb 2 (2 * t2 n) / scale n) atTop (nhds (Real.sqrt 3)) := by
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / scale n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_scale_atTop
    have hadd := ht2_lim.add hzero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ht2p : 0 < t2 n := mul_pos (pow_pos (Y_gls_pos n) 6) (Real.rpow_pos_of_pos hn_pos _)
    rw [Real.logb_mul (by norm_num) ht2p.ne', Real.logb_self_eq_one (by norm_num)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht2_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hsc : 0 < scale n := scale_pos hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ht1nn : 0 ≤ t1 n := pow_nonneg (Y_gls_pos n).le 10
    have ht2p : 0 < t2 n := mul_pos (pow_pos (Y_gls_pos n) 6) (Real.rpow_pos_of_pos hn_pos _)
    have hle : Real.logb 2 (t2 n) ≤ Real.logb 2 (work_gls n) :=
      Real.logb_le_logb_of_le (by norm_num) ht2p (by dsimp [work_gls, t1, t2]; linarith)
    exact div_le_div_of_nonneg_right hle hsc.le
  · filter_upwards [hev_t1_le_t2, eventually_ge_atTop 2] with n hle hn
    have hsc : 0 < scale n := scale_pos hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ht2p : 0 < t2 n := mul_pos (pow_pos (Y_gls_pos n) 6) (Real.rpow_pos_of_pos hn_pos _)
    have hwork_pos : 0 < work_gls n := by dsimp [work_gls]; positivity
    have hlog_le : Real.logb 2 (work_gls n) ≤ Real.logb 2 (2 * t2 n) :=
      Real.logb_le_logb_of_le (by norm_num) hwork_pos (by dsimp [work_gls, t1, t2] at hle ⊢; linarith)
    exact div_le_div_of_nonneg_right hlog_le hsc.le

/-- Abstract 4D GLS clock schedule (assuming rank-4 separable or Weil-linearized
reduction so no degree-`(p-1)` Frobenius blowup occurs). -/
structure ScheduleGLS where
  stage1 : ℕ → ℝ
  stage2 : ℕ → ℝ
  time : ℕ → ℕ
  C : ℝ
  h_stage1 : ∀ᶠ n in atTop, stage1 n ≤ (Y_gls n : ℝ) ^ 10
  h_stage2 : ∀ᶠ n in atTop, stage2 n ≤ (Y_gls n : ℝ) ^ 6 * (n : ℝ) ^ ((d_gls n : ℝ) / 2)
  h_time : ∀ᶠ q in atTop,
    (time q : ℝ) ≤ 6 * (2 : ℝ) ^ (2 * C * Real.sqrt (bits q : ℝ)) * (stage1 (bits q) + stage2 (bits q))

/-- Explicit clock wrapper for the `L_q[1/2, √3]` GLS schedule. -/
def clock_gls (time : ℕ → ℕ) (q : ℕ) : ℕ :=
  max (time q) ⌈Real.exp (Real.sqrt 3 * lScale q)⌉₊

/-- Total schedule bound in terms of `work_gls`. -/
theorem ScheduleGLS.t_le_work (s : ScheduleGLS) :
    ∀ᶠ q in atTop,
      (s.time q : ℝ) ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) * work_gls (bits q) := by
  have h1 := tendsto_bits_atTop_nat.eventually s.h_stage1
  have h2 := tendsto_bits_atTop_nat.eventually s.h_stage2
  filter_upwards [s.h_time, h1, h2] with q hqt hq1 hq2
  have hsum : s.stage1 (bits q) + s.stage2 (bits q) ≤ work_gls (bits q) := add_le_add hq1 hq2
  have hfac_nn : 0 ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) := by positivity
  calc (s.time q : ℝ)
      ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) * (s.stage1 (bits q) + s.stage2 (bits q)) := hqt
    _ ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) * work_gls (bits q) :=
        mul_le_mul_of_nonneg_left hsum hfac_nn

/-- Exact `L_q[1/2, √3]` asymptotic clock limit for any `ScheduleGLS`. -/
theorem exact_clock_sqrt_three (s : ScheduleGLS) :
    Tendsto (fun q : ℕ => Real.log (clock_gls s.time q : ℕ) / lScale q) atTop (nhds (Real.sqrt 3)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hwork_pos : ∀ᶠ n in atTop, 0 < work_gls n := by
    filter_upwards [eventually_ge_atTop 2] with n _
    dsimp [work_gls]
    have := Y_gls_pos n
    positivity
  unfold clock_gls
  exact exact_clock_of_work_bound (Real.sqrt 3) hs3 work_gls hwork_pos work_gls_limit s.time s.C s.t_le_work

/-- Strictly ordered asymptotic regime constants: `√3 < 2 < √6`. -/
theorem sqrt_three_lt_two_lt_sqrt_six :
    Real.sqrt 3 < (2 : ℝ) ∧ (2 : ℝ) < Real.sqrt 6 := by
  refine ⟨?_, two_lt_sqrt_six⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ## 8. Conditional Padded-Plateau `L_q[1/2, √2]` Schedule & Stage-1 NTT Separation -/

/-- Padded-plateau balanced sphere dimension at bit-length `n`: `d_sqrt_two n = ⌈√2 * raw n⌉₊`. -/
def d_sqrt_two (n : ℕ) : ℕ :=
  d_param (Real.sqrt 2) n

/-- Padded-plateau quotient base `Y_sqrt_two n = B_eis n ^ ⌈a n / d_sqrt_two n⌉₊`. -/
def Y_sqrt_two (n : ℕ) : ℕ :=
  Y_param (Real.sqrt 2) n

/-- Stage-1-accelerated padded-plateau work proxy `Y^2 + Y^2 n^(d / 2)` (`c = √2`). -/
def work_sqrt_two (n : ℕ) : ℝ :=
  work_param (Real.sqrt 2) 2 2 n

/-- Unaccelerated Stage-1 padded-plateau work proxy `Y^10 + Y^2 n^(d / 2)` at its optimum `c = √8`. -/
def work_sqrt_two_unacc (n : ℕ) : ℝ :=
  work_param (Real.sqrt 8) 10 2 n

/-- Conditional Stage-1-accelerated padded-plateau work limit: `log₂ (work_sqrt_two n) / scale n → √2`. -/
theorem work_sqrt_two_limit :
    Tendsto (fun n : ℕ => Real.logb 2 (work_sqrt_two n) / scale n) atTop (nhds (Real.sqrt 2)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := tendsto_work_param hs2 2 2
  have heq : max (((2 : ℕ) : ℝ) / (2 * Real.sqrt 2))
      (((2 : ℕ) : ℝ) / (2 * Real.sqrt 2) + Real.sqrt 2 / 2) = Real.sqrt 2 := by
    push_cast
    have hsum : (2 : ℝ) / (2 * Real.sqrt 2) + Real.sqrt 2 / 2 = Real.sqrt 2 := by
      field_simp [hs2.ne']
      linarith [hsq2]
    have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
    rw [hsum, max_eq_right (by linarith)]
  rwa [heq] at h

/-- Without Stage-1 NTT (`Y^10` instead of `Y^2`), even full `Y^2` shell reduction stalls at
`5 / (2 * √2) ≈ 1.768 > √3 > √2`: Stage-1 NTT acceleration is strictly required to reach `√2`. -/
theorem work_sqrt_two_unacc_limit :
    Tendsto (fun n : ℕ => Real.logb 2 (work_sqrt_two_unacc n) / scale n)
      atTop (nhds (5 / (2 * Real.sqrt 2))) := by
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := tendsto_work_param hs8 10 2
  have heq : max (((10 : ℕ) : ℝ) / (2 * Real.sqrt 8))
      (((2 : ℕ) : ℝ) / (2 * Real.sqrt 8) + Real.sqrt 8 / 2) = 5 / (2 * Real.sqrt 2) := by
    push_cast
    rw [h8]
    have ht1 : (10 : ℝ) / (2 * (2 * Real.sqrt 2)) = 5 / (2 * Real.sqrt 2) := by ring
    have ht2 : (2 : ℝ) / (2 * (2 * Real.sqrt 2)) + 2 * Real.sqrt 2 / 2 = 5 / (2 * Real.sqrt 2) := by
      field_simp [hs2.ne']
      linarith [hsq2]
    rw [ht1, ht2, max_self]
  rwa [heq] at h

/-- Abstract padded-plateau schedule (conditional on realizing `I_GD` across `h₁` coordinates
without exceeding `Y^2 n^(d/2)` Stage-2 overhead, paired with `Exp4`/`TrackA` `Y^2` Stage 1). -/
structure ScheduleSqrtTwo where
  n : ℕ
  C : ℝ
  t : ℕ
  G : ℕ
  S : ℕ
  N : ℕ
  L : ℕ
  A : ℕ
  hC : 0 ≤ C
  ht : t ≤ (G + N) * (S + A + 1) + N * L
  hG : (G : ℝ) ≤ (Y_sqrt_two n : ℝ) ^ 2 * (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hN : (N : ℝ) ≤ (Y_sqrt_two n : ℝ) ^ 2 * (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hS : (S : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hA : (A : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))
  hL : (L : ℝ) ≤ (n : ℝ) ^ ((d_sqrt_two n : ℝ) / 2) * (2 : ℝ) ^ (C * Real.sqrt (n : ℝ))

/-- Upper bound on `ScheduleSqrtTwo.t` in terms of `work_sqrt_two s.n`. -/
theorem ScheduleSqrtTwo.t_le_work (s : ScheduleSqrtTwo) :
    (s.t : ℝ) ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * work_sqrt_two s.n := by
  have ht_r : (s.t : ℝ) ≤ ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) + (s.N : ℝ) * s.L := by
    exact_mod_cast s.ht
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg s.hC (Real.sqrt_nonneg _))
  have hmul_pow : (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) =
      (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hGN : (s.G : ℝ) + s.N ≤ 2 * (Y_sqrt_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by
    linarith [s.hG, s.hN]
  have hSA : (s.S : ℝ) + s.A + 1 ≤ 3 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by
    linarith [s.hS, s.hA, hpow_ge1]
  have hstage1 : ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) ≤
      6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_sqrt_two s.n : ℝ) ^ 2 := by
    calc ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1)
        ≤ (2 * (Y_sqrt_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            (3 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) :=
          mul_le_mul hGN hSA (by positivity) (by positivity)
      _ = 6 * ((2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            (Y_sqrt_two s.n : ℝ) ^ 2 := by ring
      _ = 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_sqrt_two s.n : ℝ) ^ 2 := by
          rw [hmul_pow]
  have hstage2 : (s.N : ℝ) * s.L ≤
      (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_sqrt_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2)) := by
    have hY_nn : 0 ≤ (Y_sqrt_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) := by positivity
    calc (s.N : ℝ) * s.L
        ≤ ((Y_sqrt_two s.n : ℝ) ^ 2 * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            ((s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) :=
          mul_le_mul s.hN s.hL (by positivity) hY_nn
      _ = ((2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ)) * (2 : ℝ) ^ (s.C * Real.sqrt (s.n : ℝ))) *
            ((Y_sqrt_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2)) := by ring
      _ = (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
            ((Y_sqrt_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2)) := by rw [hmul_pow]
  have hstage2_6 : (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
      ((Y_sqrt_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2)) ≤
      6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_sqrt_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2)) := by
    have hnn : 0 ≤ (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
        ((Y_sqrt_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2)) := by positivity
    linarith
  calc (s.t : ℝ) ≤ ((s.G : ℝ) + s.N) * ((s.S : ℝ) + s.A + 1) + (s.N : ℝ) * s.L := ht_r
    _ ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * (Y_sqrt_two s.n : ℝ) ^ 2 +
          6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) *
            ((Y_sqrt_two s.n : ℝ) ^ 2 * (s.n : ℝ) ^ ((d_sqrt_two s.n : ℝ) / 2)) := by
          linarith [hstage1, hstage2, hstage2_6]
    _ = 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (s.n : ℝ)) * work_sqrt_two s.n := by
          unfold work_sqrt_two work_param Y_sqrt_two d_sqrt_two
          ring

/-- Padded clock for conditional `L_q[1/2, √2]`. -/
def clock_sqrt_two (time : ℕ → ℕ) (q : ℕ) : ℕ :=
  max (time q) ⌈Real.exp (Real.sqrt 2 * lScale q)⌉₊

/-- Conditional `L_q[1/2, √2]` asymptotic clock bound for any schedule family bounded by `ScheduleSqrtTwo`. -/
theorem exact_clock_sqrt_two (time : ℕ → ℕ) (C₀ : ℝ)
    (hbound : ∀ᶠ q in atTop, ∃ s : ScheduleSqrtTwo,
      s.n = bits q ∧ s.C ≤ C₀ ∧ (time q : ℝ) ≤ s.t) :
    Tendsto (fun q : ℕ => Real.log (clock_sqrt_two time q : ℕ) / lScale q) atTop (nhds (Real.sqrt 2)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hwork_pos : ∀ᶠ n in atTop, 0 < work_sqrt_two n := by
    filter_upwards [eventually_ge_atTop 2] with n _
    dsimp [work_sqrt_two, work_param, Y_sqrt_two, Y_param]
    have hB : 0 < B_eis n := by have := B_eis_ge_three n; omega
    positivity
  have htime_le : ∀ᶠ q in atTop,
      (time q : ℝ) ≤ 6 * (2 : ℝ) ^ (2 * max C₀ 0 * Real.sqrt (bits q : ℝ)) * work_sqrt_two (bits q) := by
    filter_upwards [hbound, tendsto_bits_atTop_nat.eventually (eventually_ge_atTop 2)] with q hq _
    rcases hq with ⟨s, hsn, hsC, hqt⟩
    have hw := s.t_le_work
    rw [hsn] at hw
    have hw_nn : 0 ≤ work_sqrt_two (bits q) := by
      dsimp [work_sqrt_two, work_param, Y_sqrt_two, Y_param]
      positivity
    have hpow_le : (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) ≤
        (2 : ℝ) ^ (2 * max C₀ 0 * Real.sqrt (bits q : ℝ)) := by
      gcongr
      · norm_num
      · exact hsC.trans (le_max_left _ _)
    calc (time q : ℝ) ≤ s.t := hqt
      _ ≤ 6 * (2 : ℝ) ^ (2 * s.C * Real.sqrt (bits q : ℝ)) * work_sqrt_two (bits q) := hw
      _ ≤ 6 * (2 : ℝ) ^ (2 * max C₀ 0 * Real.sqrt (bits q : ℝ)) * work_sqrt_two (bits q) := by
          gcongr
  unfold clock_sqrt_two
  exact exact_clock_of_work_bound (Real.sqrt 2) hs2 work_sqrt_two hwork_pos work_sqrt_two_limit
    time (max C₀ 0) htime_le

/-- Strictly ordered asymptotic rate hierarchy:
`√2 < √3 < 5/(2√2) < 2 < √6 < √12`. -/
theorem rate_hierarchy_strict :
    Real.sqrt 2 < Real.sqrt 3 ∧
      Real.sqrt 3 < 5 / (2 * Real.sqrt 2) ∧
      5 / (2 * Real.sqrt 2) < (2 : ℝ) ∧
      (2 : ℝ) < Real.sqrt 6 ∧
      Real.sqrt 6 < Real.sqrt 12 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨Real.sqrt_lt_sqrt (by norm_num) (by norm_num), ?_, ?_, two_lt_sqrt_six, sqrt_six_lt_sqrt_twelve⟩
  · rw [lt_div_iff₀ (by positivity)]
    have hmul : (Real.sqrt 3 * (2 * Real.sqrt 2)) ^ 2 < 5 ^ 2 := by
      calc (Real.sqrt 3 * (2 * Real.sqrt 2)) ^ 2
          = 4 * (Real.sqrt 3 ^ 2) * (Real.sqrt 2 ^ 2) := by ring
        _ = 4 * 3 * 2 := by rw [Real.sq_sqrt (by norm_num), hsq2]
        _ < 25 := by norm_num
        _ = 5 ^ 2 := by norm_num
    nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hs2]
  · rw [div_lt_iff₀ (by positivity)]
    have hlt : (5 : ℝ) < 4 * Real.sqrt 2 := by
      have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
        calc (5 : ℝ) ^ 2 = 25 := by norm_num
          _ < 16 * 2 := by norm_num
          _ = 16 * Real.sqrt 2 ^ 2 := by rw [hsq2]
          _ = (4 * Real.sqrt 2) ^ 2 := by ring
      nlinarith
    linarith

end

end GlvNetFwht
