import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic
import GlvNetFwht.RadialAndWeil

/-!
# Multi-Coordinate Radial Padded-Plateau, Bernstein Floor, Lagrange Gap, & Hybrid Siegel Cost

This module formalizes the 8 new machine-checked theorems backing `Exp13_RadialPlateauAndBkzSiegel.cs`:

1. `eisenstein_joint_euclidean_bound`: Exact joint Eisenstein norm Cauchy-Schwarz bound across `h₁`
   coordinates (`3 * ∑ j, (x j + A * y j)^2 ≤ 4 * B * ∑ j, (x j^2 - x j * y j + y j^2)`).
2. `multi_coord_radial_zone_separation`: Geometric triangle-inequality separation on `ℝ^{h₁}`
   (`EuclideanSpace ℝ (Fin h1)`) ensuring Zone-1 plateau vectors lie inside `‖z_top‖ ≤ Z_pad`
   and Zone-3 exterior vectors cannot leak back from `‖z_top‖ ≤ Z_pad` with `‖d‖ < R_fib`.
3. `radial_nonneg_period_no_alias`: Nonnegative period separation `¬ (P ∣ (Q - m))` across Zone 2
   (`Q_in < Q < Q_out ≤ P`) and Zone 1 (`0 ≤ m ≤ Q_in`).
4. `radial_three_zone_exact_dft_bound`: Exact uniform 3-zone plateau error bound `≤ eps` for any
   exact discrete radial indicator `I_rad` with `|I_rad Q| ≤ 1` outside Zone 2.
5. `radial_top_ball_constant_amp`: Constant top-ball damping amplification `exp(α q) < 3` on `q ≤ M`
   together with exponential aliasing suppression `exp(-α q) ≤ exp(-45)` beyond `P ≥ 45 * M`.
6. `radial_bernstein_bandwidth_lb`: Trigonometric Bernstein lower bound forcing
   `(1 - 2 * eps) * P ≤ 2 * π * U * ∑ i, ‖c i‖` whenever two adjacent radial integers `Q_in`,
   `Q_in + 1` separate `1` from `0` within `eps`.
7. `lagrange_zero_radial_gap_h4`: By Lagrange's four-square theorem, for `h₁ ≥ 4` EVERY `Q_in`
   has integer lattice points at BOTH `Q_in` and `Q_in + 1` (zero radial gap), locking radial
   quadratic-norm plateau filters at the sharp `c = 2.000` asymptotic floor.
8. `hybrid_siegel_cuts_ladder_cost`: Hybrid `SiegelReduce` + 1-step Theorem C+ beats `J ≥ 2`
   doubling-ladder iterations (`< J * (s + 1) * 4^s`), beats `8^s` for `s ≥ 2`, and strictly
   boosts `det Y' = det Y / |det Ω₁₁|² > det Y` whenever `0 < |det Ω₁₁| < 1`.
-/

namespace GlvNetFwht

open scoped BigOperators

/-! ## 1. Multi-Coordinate Radial Zone Geometry & Damping -/

/-- Exact joint Cauchy-Schwarz bound across `h₁` Eisenstein coordinates:
`3 * ∑ j, (x j + A * y j)² ≤ 4 * (A² + A + 1) * ∑ j, (x j² - x j * y j + y j²)`. -/
theorem eisenstein_joint_euclidean_bound {h1 : ℕ} (A : ℤ) (x y : Fin h1 → ℤ) :
    3 * ∑ j : Fin h1, (x j + A * y j) ^ 2 ≤
      4 * (A ^ 2 + A + 1) * ∑ j : Fin h1, (x j ^ 2 - x j * y j + y j ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : 0 ≤ ((2 * A + 1) * x j - (A + 2) * y j) ^ 2 := sq_nonneg _
  linarith

/-- Euclidean `L₂` 3-zone separation on `EuclideanSpace ℝ (Fin h1)`:
for `k = d + Y • z_top` with `K_in + R_fib ≤ Z_pad * Y` and `Z_pad * Y + R_fib ≤ K_out`,
every Zone-1 point (`‖k‖ ≤ K_in, ‖d‖ ≤ R_fib`) satisfies `‖z_top‖ ≤ Z_pad`, and every Zone-3
point (`K_out ≤ ‖k‖`) with `‖z_top‖ ≤ Z_pad` must push `R_fib ≤ ‖d‖`. -/
theorem multi_coord_radial_zone_separation {h1 : ℕ}
    (k d z_top : EuclideanSpace ℝ (Fin h1)) {Y K_in R_fib Z_pad K_out : ℝ}
    (hY : 0 < Y) (_hKin : 0 ≤ K_in) (_hR : 0 ≤ R_fib)
    (hk : k = d + Y • z_top)
    (hB1 : K_in + R_fib ≤ Z_pad * Y)
    (hB2 : Z_pad * Y + R_fib ≤ K_out) :
    (‖k‖ ≤ K_in ∧ ‖d‖ ≤ R_fib → ‖z_top‖ ≤ Z_pad) ∧
      (K_out ≤ ‖k‖ ∧ ‖z_top‖ ≤ Z_pad → R_fib ≤ ‖d‖) := by
  have hsmul : ‖Y • z_top‖ = Y * ‖z_top‖ := by
    rw [norm_smul, Real.norm_of_nonneg hY.le]
  constructor
  · rintro ⟨hk_le, hd_le⟩
    have hsub : Y • z_top = k - d := by
      rw [hk]
      abel
    have hnorm : Y * ‖z_top‖ ≤ K_in + R_fib := by
      calc Y * ‖z_top‖ = ‖Y • z_top‖ := hsmul.symm
        _ = ‖k - d‖ := by rw [hsub]
        _ ≤ ‖k‖ + ‖d‖ := norm_sub_le k d
        _ ≤ K_in + R_fib := add_le_add hk_le hd_le
    have hprod : Y * ‖z_top‖ ≤ Y * Z_pad := by linarith
    exact le_of_mul_le_mul_left hprod hY
  · rintro ⟨hk_ge, hz_le⟩
    have htri : ‖k‖ ≤ ‖d‖ + Y * ‖z_top‖ := by
      rw [hk, ← hsmul]
      exact norm_add_le d (Y • z_top)
    have hmul : Y * ‖z_top‖ ≤ Z_pad * Y := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hz_le hY.le
    linarith

/-- No Zone-2 squared radius `Q_in < Q < Q_out` can alias modulo `P ≥ Q_out` with any
Zone-1 squared radius `0 ≤ m ≤ Q_in`. -/
theorem radial_nonneg_period_no_alias {Q_in Q_out P Q m : ℤ}
    (_hQin : 0 ≤ Q_in) (hQ1 : Q_in < Q) (hQ2 : Q < Q_out) (hP : Q_out ≤ P)
    (hm0 : 0 ≤ m) (hm1 : m ≤ Q_in) :
    ¬ (P ∣ (Q - m)) := by
  intro hdvd
  have hpos : 0 < Q - m := by omega
  have hle : P ≤ Q - m := Int.le_of_dvd hpos hdvd
  omega

/-- Exact 3-zone discrete radial DFT plateau error bound: since an unweighted DFT step filter
`I_rad` vanishes identically on Zone 2 and stays bounded by `1` on Zone 3, the product
approximates `1_{Q ≤ Q_in}` within `eps` across all `Q : ℕ`. -/
theorem radial_three_zone_exact_dft_bound {Q_in Q_out : ℕ} {eps : ℝ}
    (heps : 0 ≤ eps) (_hQ : Q_in < Q_out) (w_raw I_rad : ℕ → ℝ)
    (hi1 : ∀ Q : ℕ, Q ≤ Q_in → I_rad Q = 1)
    (hi2 : ∀ Q : ℕ, Q_in < Q → Q < Q_out → I_rad Q = 0)
    (hi3 : ∀ Q : ℕ, Q_out ≤ Q → |I_rad Q| ≤ 1)
    (hw1 : ∀ Q : ℕ, Q ≤ Q_in → |w_raw Q - 1| ≤ eps)
    (hw3 : ∀ Q : ℕ, Q_out ≤ Q → |w_raw Q| ≤ eps) :
    ∀ Q : ℕ, |w_raw Q * I_rad Q - if Q ≤ Q_in then (1 : ℝ) else 0| ≤ eps := by
  intro Q
  by_cases h1 : Q ≤ Q_in
  · simp only [h1, ↓reduceIte, hi1 Q h1, mul_one]
    exact hw1 Q h1
  · simp only [h1, ↓reduceIte, sub_zero]
    have hgt : Q_in < Q := Nat.lt_of_not_ge h1
    by_cases h2 : Q < Q_out
    · simp only [hi2 Q hgt h2, mul_zero, abs_zero]
      exact heps
    · have h3 : Q_out ≤ Q := Nat.le_of_not_lt h2
      rw [abs_mul]
      calc |w_raw Q| * |I_rad Q|
          ≤ eps * 1 := mul_le_mul (hw3 Q h3) (hi3 Q h3) (abs_nonneg _) heps
        _ = eps := mul_one eps

/-- Constant top-ball damping factor `exp(α q) < 3` on `0 ≤ q ≤ M` together with exponential
aliasing suppression `exp(-α q) ≤ exp(-45)` on `q ≥ P ≥ 45 M` (`α = 1 / M`). -/
theorem radial_top_ball_constant_amp {M P α : ℝ}
    (hM : 0 < M) (hα : α = 1 / M) (hP : 45 * M ≤ P) :
    (∀ q : ℝ, 0 ≤ q → q ≤ M → Real.exp (α * q) < 3) ∧
      (∀ q : ℝ, P ≤ q → Real.exp (-α * q) ≤ Real.exp (-45)) := by
  subst hα
  constructor
  · intro q _hq0 hqM
    have hle1 : (1 / M) * q ≤ 1 := by
      calc (1 / M) * q ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hqM (by positivity)
        _ = 1 := one_div_mul_cancel hM.ne'
    have hexp1 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.exp_le_exp.mpr hle1).trans_lt hexp1
  · intro q hqP
    have h45M : 45 * M ≤ q := hP.trans hqP
    have h45 : 45 ≤ (1 / M) * q := by
      calc (45 : ℝ) ≤ q / M := (le_div_iff₀ hM).mpr h45M
        _ = (1 / M) * q := by ring
    exact Real.exp_le_exp.mpr (by linarith)

/-! ## 2. Sharp Radial Floor: Bernstein Bandwidth Bound & Lagrange 4-Square Zero-Gap -/

private lemma norm_exp_real_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hnormSq : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) ≤ |θ| ^ 2 := by
    rw [Complex.normSq_apply]
    have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hsin := Real.sin_sq_add_cos_sq (θ / 2)
      have hEq : 2 * (θ / 2) = θ := by ring
      rw [hEq] at h2
      linarith
    have hid : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        (2 * |Real.sin (θ / 2)|) ^ 2 := by
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      calc (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ
          = Real.cos θ ^ 2 + Real.sin θ ^ 2 - 2 * Real.cos θ + 1 := by ring
        _ = 1 - 2 * Real.cos θ + 1 := by linarith [hsc]
        _ = 2 * (1 - Real.cos θ) := by ring
        _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcos_half]; ring
        _ = 4 * |Real.sin (θ / 2)| ^ 2 := by rw [sq_abs]
        _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by ring
    rw [hid]
    have hsin_le : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
      have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have h2 : |θ / 2| = |θ| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2))]) hsin_le
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using hnormSq
  exact le_of_sq_le_sq hnorm_sq (abs_nonneg θ)

/-- Discrete Bernstein spectral bandwidth lower bound:
any trigonometric polynomial `T(Q) = ∑ i, c_i exp(2π i · freq_i · Q / P)` with `|freq_i| ≤ U`
separating adjacent points `Q_in` and `Q_in + 1` within `eps` must satisfy
`(1 - 2 * eps) * P ≤ 2 * π * U * ∑ i, ‖c_i‖`. -/
theorem radial_bernstein_bandwidth_lb {m : ℕ} {P eps : ℝ} (U : ℕ) (Q_in : ℤ)
    (hP : 0 < P) (_heps : 0 ≤ eps)
    (c : Fin m → ℂ) (freq : Fin m → ℤ)
    (hU : ∀ i : Fin m, |(freq i : ℝ)| ≤ (U : ℝ))
    (T : ℤ → ℂ)
    (hT : ∀ Q : ℤ, T Q = ∑ i : Fin m,
      c i * Complex.exp (((2 * Real.pi * (freq i : ℝ) * (Q : ℝ) / P : ℝ) : ℂ) * Complex.I))
    (h0 : ‖T Q_in - 1‖ ≤ eps)
    (h1 : ‖T (Q_in + 1)‖ ≤ eps) :
    (1 - 2 * eps) * P ≤ 2 * Real.pi * (U : ℝ) * ∑ i : Fin m, ‖c i‖ := by
  have hdiff_lb : 1 - 2 * eps ≤ ‖T (Q_in + 1) - T Q_in‖ := by
    have hdecomp : (1 : ℂ) = (1 - T Q_in) + (T Q_in - T (Q_in + 1)) + T (Q_in + 1) := by ring
    have htri1 : ‖(1 : ℂ)‖ ≤ ‖(1 - T Q_in) + (T Q_in - T (Q_in + 1))‖ + ‖T (Q_in + 1)‖ := by
      conv_lhs => rw [hdecomp]
      exact norm_add_le _ _
    have htri2 : ‖(1 - T Q_in) + (T Q_in - T (Q_in + 1))‖ ≤
        ‖1 - T Q_in‖ + ‖T Q_in - T (Q_in + 1)‖ := norm_add_le _ _
    have h1n : ‖(1 : ℂ)‖ = 1 := norm_one
    have hrev1 : ‖1 - T Q_in‖ = ‖T Q_in - 1‖ := norm_sub_rev 1 (T Q_in)
    have hrev2 : ‖T Q_in - T (Q_in + 1)‖ = ‖T (Q_in + 1) - T Q_in‖ := norm_sub_rev _ _
    linarith
  have hdiff_eq : T (Q_in + 1) - T Q_in = ∑ i : Fin m,
      (c i * Complex.exp (((2 * Real.pi * (freq i : ℝ) * (Q_in : ℝ) / P : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (((2 * Real.pi * (freq i : ℝ) / P : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [hT (Q_in + 1), hT Q_in, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp_sum :
        Complex.exp (((2 * Real.pi * (freq i : ℝ) * ((Q_in + 1 : ℤ) : ℝ) / P : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (freq i : ℝ) * (Q_in : ℝ) / P : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (freq i : ℝ) / P : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_sum]
    ring
  have hdiff_ub : ‖T (Q_in + 1) - T Q_in‖ ≤
      (2 * Real.pi * (U : ℝ) / P) * ∑ i : Fin m, ‖c i‖ := by
    rw [hdiff_eq]
    calc ‖∑ i : Fin m,
            (c i * Complex.exp (((2 * Real.pi * (freq i : ℝ) * (Q_in : ℝ) / P : ℝ) : ℂ) * Complex.I)) *
              (Complex.exp (((2 * Real.pi * (freq i : ℝ) / P : ℝ) : ℂ) * Complex.I) - 1)‖
        ≤ ∑ i : Fin m,
            ‖(c i * Complex.exp (((2 * Real.pi * (freq i : ℝ) * (Q_in : ℝ) / P : ℝ) : ℂ) * Complex.I)) *
              (Complex.exp (((2 * Real.pi * (freq i : ℝ) / P : ℝ) : ℂ) * Complex.I) - 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (2 * Real.pi * (U : ℝ) / P) * ‖c i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hstep := norm_exp_real_mul_I_sub_one_le (2 * Real.pi * (freq i : ℝ) / P)
          have hdelta_le : |2 * Real.pi * (freq i : ℝ) / P| ≤ 2 * Real.pi * (U : ℝ) / P := by
            have hpi : 0 ≤ 2 * Real.pi := by positivity
            calc |2 * Real.pi * (freq i : ℝ) / P|
                = (2 * Real.pi) * |(freq i : ℝ)| / P := by
                    rw [abs_div, abs_mul, abs_of_nonneg hpi, abs_of_pos hP]
              _ ≤ (2 * Real.pi) * (U : ℝ) / P := by
                    gcongr
                    exact hU i
              _ = 2 * Real.pi * (U : ℝ) / P := by ring
          have hle := hstep.trans hdelta_le
          calc ‖c i‖ * ‖Complex.exp (((2 * Real.pi * (freq i : ℝ) / P : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ ‖c i‖ * (2 * Real.pi * (U : ℝ) / P) :=
                mul_le_mul_of_nonneg_left hle (norm_nonneg _)
            _ = (2 * Real.pi * (U : ℝ) / P) * ‖c i‖ := by ring
      _ = (2 * Real.pi * (U : ℝ) / P) * ∑ i : Fin m, ‖c i‖ := by
          rw [Finset.mul_sum]
  have hcomb : 1 - 2 * eps ≤ (2 * Real.pi * (U : ℝ) / P) * ∑ i : Fin m, ‖c i‖ :=
    hdiff_lb.trans hdiff_ub
  have hmul : (1 - 2 * eps) * P ≤ ((2 * Real.pi * (U : ℝ) / P) * ∑ i : Fin m, ‖c i‖) * P :=
    mul_le_mul_of_nonneg_right hcomb hP.le
  calc (1 - 2 * eps) * P
      ≤ ((2 * Real.pi * (U : ℝ) / P) * ∑ i : Fin m, ‖c i‖) * P := hmul
    _ = 2 * Real.pi * (U : ℝ) * ∑ i : Fin m, ‖c i‖ := by
        field_simp [hP.ne']

private lemma exists_four_square_padding_eq {h1 n : ℕ} (hh1 : 4 ≤ h1) :
    ∃ k : Fin h1 → ℤ, ∑ j : Fin h1, (k j) ^ 2 = (n : ℤ) := by
  rcases Nat.sum_four_squares n with ⟨a, b, c, d, habcd⟩
  let f : ℕ → ℤ := fun i =>
    (if i = 0 then (a : ℤ) else if i = 1 then (b : ℤ) else
      if i = 2 then (c : ℤ) else if i = 3 then (d : ℤ) else 0) ^ 2
  let k : Fin h1 → ℤ := fun j =>
    if j.1 = 0 then (a : ℤ) else if j.1 = 1 then (b : ℤ) else
      if j.1 = 2 then (c : ℤ) else if j.1 = 3 then (d : ℤ) else 0
  refine ⟨k, ?_⟩
  have hsum_range : ∑ j : Fin h1, (k j) ^ 2 = ∑ i ∈ Finset.range h1, f i :=
    Fin.sum_univ_eq_sum_range f h1
  rw [hsum_range, ← Nat.add_sub_of_le hh1, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (h1 - 4), f (4 + x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : 4 + x ≠ 0 := by omega
    have h1n : 4 + x ≠ 1 := by omega
    have h2 : 4 + x ≠ 2 := by omega
    have h3 : 4 + x ≠ 3 := by omega
    dsimp [f]
    simp only [h0, h1n, h2, h3, ↓reduceIte]
    norm_num
  rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  dsimp [f]
  have hz : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2) = (n : ℤ) := by
    exact_mod_cast habcd
  linarith

/-- Lagrange 4-square zero-gap theorem: for every `h₁ ≥ 4` and every target radius squared `Q_in`,
both `Q_in` and `Q_in + 1` are attained as `∑ j, k_j²` by integer lattice points in `ℤ^{h₁}`,
preventing any spectral-gap bypass of the Bernstein lower bound (sharp radial floor at `c = 2`). -/
theorem lagrange_zero_radial_gap_h4 (Q_in h1 : ℕ) (hh1 : 4 ≤ h1) :
    (∃ k0 : Fin h1 → ℤ, ∑ j : Fin h1, (k0 j) ^ 2 = (Q_in : ℤ)) ∧
      (∃ k1 : Fin h1 → ℤ, ∑ j : Fin h1, (k1 j) ^ 2 = (Q_in : ℤ) + 1) := by
  refine ⟨exists_four_square_padding_eq hh1, ?_⟩
  rcases exists_four_square_padding_eq (n := Q_in + 1) hh1 with ⟨k1, hk1⟩
  exact ⟨k1, by simpa [Nat.cast_add, Nat.cast_one] using hk1⟩

/-! ## 3. Hybrid Siegel Reduction + 1-Step Theorem C+ Algebra & Speedup -/

/-- Hybrid `SiegelReduce` + 1-step Theorem C+ eliminates `J ≥ 2` doubling-ladder stages
(`(s + 1) * 4^s < J * ((s + 1) * 4^s)`), strictly beats `8^s` for all `s ≥ 2`, and boosts
`det Y' = det Y / |det Ω₁₁|² > det Y` on every `J_k` inversion step (`0 < |det Ω₁₁| < 1`). -/
theorem hybrid_siegel_cuts_ladder_cost (s J : ℕ) (hs1 : 1 ≤ s) (hJ : 2 ≤ J)
    {detY absDet : ℝ} (hdet : 0 < detY) (habs0 : 0 < absDet) (habs1 : absDet < 1) :
    (s + 1) * 4 ^ s < J * ((s + 1) * 4 ^ s) ∧
      (2 ≤ s → (s + 1) * 4 ^ s < 8 ^ s) ∧
      detY < detY / absDet ^ 2 := by
  have hpos : 0 < (s + 1) * 4 ^ s := by positivity
  refine ⟨?_, fun hs2 => (theorem_C_plus_beats_thmB_iff s).mpr hs2, ?_⟩
  · nlinarith
  · rw [lt_div_iff₀ (sq_pos_of_pos habs0)]
    have hsq : absDet ^ 2 < 1 := by nlinarith
    nlinarith

end GlvNetFwht
