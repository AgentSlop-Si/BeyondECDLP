import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Sp_{2s}(ℤ) Siegel Reduction, 3-Zone Padded Plateau, & Eisenstein Voronoi Radix

This module formalizes the mathematical theorems backing `Exp12_SiegelAndPlateau.cs`:

1. **Part A — Unconditional `Sp_{2s}(ℤ)` Siegel Fundamental-Domain Geometry:**
   - `siegel_fundamental_min_im`: `|x| ≤ 1/2`, `0 < y`, `1 ≤ x^2 + y^2 → √3 / 2 ≤ y`.
   - `siegel_det_im_inversion_boost`: `(-ω⁻¹).im = ω.im / (ω.re^2 + ω.im^2)` and strict boost
     `ω.im < (-ω⁻¹).im` whenever `ω.re^2 + ω.im^2 < 1` and `0 < ω.im`.
   - `siegel_even_shift_phase_identity`: For every symmetric integer matrix `S` (`S i j = S j i`),
     `(∑ i, ∑ j, z i * S i j * z j) - ∑ i, S i i * z i` is always `Even`, certifying exact
     theta-series invariance under `Ω ↦ Ω + S`, `ζ ↦ ζ - ½ diag(S)`.
   - `siegel_principal_det_re_pos`: `0 < ω.im → 0 < (-I * ω).re` (branch-cut-free `Log (-I * ω)`).
   - `siegel_gauss_decay_bounds`: `√3 / 2 ≤ y → exp (-π y) < 1 / 14 ∧ 2 * exp (-2π y) < 1 / 100`.

2. **Part B — 3-Zone Padded-Plateau Integrality Cure:**
   - `padded_plateau_three_zone_bound`: Uniform `2 ε + ε²` error bound across Zones 1, 2, 3.
   - `padded_plateau_period_no_alias`: For `P = K_in + K_out + 1`, no Zone-2 index `K_in < |k| < K_out`
     can alias mod `P` with any Zone-1 plateau index `|m| ≤ K_in`.

3. **Part C — Complex Eisenstein Voronoi Radix Division:**
   - `eisenstein_voronoi_remainder_norm`: Every nonzero `π ∈ ℤ[ω]` admits Voronoi remainder `r`
     satisfying `3 * eisNorm r ≤ eisNorm π`.
-/

namespace GlvNetFwht

open scoped BigOperators

/-! ## 1. Unconditional Siegel Fundamental-Domain Geometry & Move Invariance -/

/-- Siegel reduced height lower bound: `|x| ≤ 1/2`, `0 < y`, `1 ≤ x^2 + y^2 → √3 / 2 ≤ y`. -/
theorem siegel_fundamental_min_im {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : 0 < y) (hnorm : 1 ≤ x ^ 2 + y ^ 2) :
    Real.sqrt 3 / 2 ≤ y := by
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have h1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h2 : |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg x]) hx
    linarith
  have hy2 : (Real.sqrt 3 / 2) ^ 2 ≤ y ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, hsq3]; norm_num
      _ ≤ y ^ 2 := by linarith
  have hsqrt_le : Real.sqrt ((Real.sqrt 3 / 2) ^ 2) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hy2
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hy.le] at hsqrt_le

/-- Exact imaginary part under symplectic inversion `ω ↦ -ω⁻¹` and strict determinant-height
boost when `|ω|² < 1`. -/
theorem siegel_det_im_inversion_boost (ω : ℂ) (hy : 0 < ω.im) :
    (-ω⁻¹).im = ω.im / (ω.re ^ 2 + ω.im ^ 2) ∧
      (ω.re ^ 2 + ω.im ^ 2 < 1 → ω.im < (-ω⁻¹).im) := by
  have hden_pos : 0 < ω.re ^ 2 + ω.im ^ 2 := by positivity
  have him : (-ω⁻¹).im = ω.im / (ω.re ^ 2 + ω.im ^ 2) := by
    rw [Complex.neg_im, Complex.inv_im, Complex.normSq_apply]
    ring
  refine ⟨him, fun hlt => ?_⟩
  rw [him, lt_div_iff₀ hden_pos]
  nlinarith

/-- Symmetric integer-shift theta-phase invariance identity:
for every symmetric integer matrix `S` (`S i j = S j i`),
`(∑ i, ∑ j, z i * S i j * z j) - ∑ i, S i i * z i` is always `Even`. -/
theorem siegel_even_shift_phase_identity {s : ℕ} (S : Fin s → Fin s → ℤ)
    (hS : ∀ i j, S i j = S j i) (z : Fin s → ℤ) :
    Even ((∑ i : Fin s, ∑ j : Fin s, z i * S i j * z j) - ∑ i : Fin s, S i i * z i) := by
  let g : Fin s → Fin s → ℤ := fun i j => if i < j then z i * S i j * z j else 0
  have hsplit : ∀ i j : Fin s,
      z i * S i j * z j = (if i = j then S i i * (z i * z i) else 0) + g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hne : i ≠ j := hij.ne
      have hnot : ¬ (j < i) := hij.asymm
      simp only [g, hne, ↓reduceIte, hij, hnot, zero_add, add_zero]
    · simp only [g, ↓reduceIte, lt_irrefl, add_zero]
      ring
    · have hne : i ≠ j := hij.ne'
      have hnot : ¬ (i < j) := hij.asymm
      simp only [g, hne, ↓reduceIte, hnot, hij, zero_add]
      rw [hS j i]
      ring
  have hsum_diag : (∑ i : Fin s, ∑ j : Fin s, if i = j then S i i * (z i * z i) else 0) =
      ∑ i : Fin s, S i i * (z i * z i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_sym : (∑ i : Fin s, ∑ j : Fin s, g j i) = ∑ i : Fin s, ∑ j : Fin s, g i j :=
    Finset.sum_comm
  have hQ : (∑ i : Fin s, ∑ j : Fin s, z i * S i j * z j) =
      (∑ i : Fin s, S i i * (z i * z i)) + 2 * (∑ i : Fin s, ∑ j : Fin s, g i j) := by
    calc (∑ i : Fin s, ∑ j : Fin s, z i * S i j * z j)
        = ∑ i : Fin s, ∑ j : Fin s,
            ((if i = j then S i i * (z i * z i) else 0) + g i j + g j i) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = (∑ i : Fin s, ∑ j : Fin s, if i = j then S i i * (z i * z i) else 0) +
            (∑ i : Fin s, ∑ j : Fin s, g i j) +
            (∑ i : Fin s, ∑ j : Fin s, g j i) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ i : Fin s, S i i * (z i * z i)) + 2 * (∑ i : Fin s, ∑ j : Fin s, g i j) := by
            rw [hsum_diag, hsum_sym]
            ring
  have hdiff : (∑ i : Fin s, ∑ j : Fin s, z i * S i j * z j) - ∑ i : Fin s, S i i * z i =
      (∑ i : Fin s, S i i * (z i * z i - z i)) + 2 * (∑ i : Fin s, ∑ j : Fin s, g i j) := by
    rw [hQ, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  refine Even.add ?_ (even_two_mul _)
  apply Finset.even_sum
  intro i _
  have hze : Even (z i * z i - z i) := by
    rcases Int.even_or_odd (z i) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨2 * k ^ 2 - k, ?_⟩; rw [hk]; ring
    · refine ⟨2 * k ^ 2 + k, ?_⟩; rw [hk]; ring
  exact hze.mul_left _

/-- Positivity of `(-i ω).re = ω.im` on the upper half-plane, guaranteeing principal `Complex.Log`
in `J_1`/`J_k` inversions avoids the negative real branch cut. -/
theorem siegel_principal_det_re_pos (ω : ℂ) (hy : 0 < ω.im) :
    0 < (-Complex.I * ω).re := by
  simpa [Complex.mul_re] using hy

/-- Quantitative exponential decay inside the Siegel fundamental domain:
for `y ≥ √3 / 2`, `exp(-π y) < 1 / 14` and `2 * exp(-2π y) < 1 / 100`. -/
theorem siegel_gauss_decay_bounds {y : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) :
    Real.exp (-Real.pi * y) < 1 / 14 ∧ 2 * Real.exp (-2 * Real.pi * y) < 1 / 100 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsqrt3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpy : (2.7192 : ℝ) ≤ Real.pi * y := by
    have hmul : (3.14 : ℝ) * (1.732 / 2) ≤ Real.pi * y :=
      mul_le_mul hpi.le (by linarith) (by positivity) (by positivity)
    linarith
  have ht_pos : (0 : ℝ) ≤ Real.pi * y / 8 := by positivity
  have ht_ge : (0.3399 : ℝ) ≤ Real.pi * y / 8 := by linarith
  have hexp_step : (1 : ℝ) + (Real.pi * y / 8) + (Real.pi * y / 8) ^ 2 / 2 ≤
      Real.exp (Real.pi * y / 8) := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    linarith
  have hbase_le : (13976 / 10000 : ℝ) ≤ Real.exp (Real.pi * y / 8) := by
    have hmono : (13976 / 10000 : ℝ) ≤ 1 + (Real.pi * y / 8) + (Real.pi * y / 8) ^ 2 / 2 := by
      have hsq : (0.3399 : ℝ) ^ 2 ≤ (Real.pi * y / 8) ^ 2 :=
        sq_le_sq' (by linarith) ht_ge
      linarith
    exact hmono.trans hexp_step
  have hexp_py : (142 / 10 : ℝ) < Real.exp (Real.pi * y) := by
    have hpow : ((13976 / 10000 : ℝ) ^ 8) ≤ (Real.exp (Real.pi * y / 8)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hbase_le 8
    have hexp_eq : (Real.exp (Real.pi * y / 8)) ^ 8 = Real.exp (Real.pi * y) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hnum : (142 / 10 : ℝ) < (13976 / 10000 : ℝ) ^ 8 := by norm_num
    linarith [hpow, hexp_eq]
  have hpos_exp : 0 < Real.exp (Real.pi * y) := Real.exp_pos _
  have hneg1 : Real.exp (-Real.pi * y) < 10 / 142 := by
    rw [show -Real.pi * y = -(Real.pi * y) by ring, Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ hpos_exp).mpr (by linarith)
  constructor
  · linarith
  · have he2 : Real.exp (-2 * Real.pi * y) = (Real.exp (-Real.pi * y)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hsq : (Real.exp (-Real.pi * y)) ^ 2 ≤ (10 / 142 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (-Real.pi * y)]) hneg1.le
    rw [he2]
    linarith [show (2 : ℝ) * (10 / 142 : ℝ) ^ 2 < 1 / 100 by norm_num]

/-! ## 2. 3-Zone Padded-Plateau Integrality Cure -/

/-- Exact 3-zone plateau approximation theorem:
across Zone 1 (`|k| ≤ K_in`), Zone 2 (`K_in < |k| < K_out`), and Zone 3 (`K_out ≤ |k|`),
the product `w_raw k * I_GD k` approximates the sharp indicator `1_{|k| ≤ K_in}` within `2ε + ε²`. -/
theorem padded_plateau_three_zone_bound {K_in K_out : ℤ} {eps : ℝ}
    (heps : 0 ≤ eps) (w_raw I_GD : ℤ → ℝ)
    (hz1 : ∀ k : ℤ, |k| ≤ K_in → |w_raw k - 1| ≤ eps ∧ |I_GD k - 1| ≤ eps)
    (hz2 : ∀ k : ℤ, K_in < |k| → |k| < K_out → |w_raw k| ≤ 1 + eps ∧ |I_GD k| ≤ eps)
    (hz3 : ∀ k : ℤ, K_out ≤ |k| → |w_raw k| ≤ eps ∧ |I_GD k| ≤ 1 + eps) :
    ∀ k : ℤ,
      |w_raw k * I_GD k - if |k| ≤ K_in then (1 : ℝ) else 0| ≤ 2 * eps + eps ^ 2 := by
  intro k
  by_cases h1 : |k| ≤ K_in
  · simp only [h1, ↓reduceIte]
    rcases hz1 k h1 with ⟨hw, hi⟩
    have hid : w_raw k * I_GD k - 1 = (w_raw k - 1) * (I_GD k - 1) + (w_raw k - 1) + (I_GD k - 1) := by
      ring
    rw [hid]
    have hprod : |(w_raw k - 1) * (I_GD k - 1)| ≤ eps ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hw hi (abs_nonneg _) heps
    calc |(w_raw k - 1) * (I_GD k - 1) + (w_raw k - 1) + (I_GD k - 1)|
        ≤ |(w_raw k - 1) * (I_GD k - 1) + (w_raw k - 1)| + |I_GD k - 1| := abs_add_le _ _
      _ ≤ (|(w_raw k - 1) * (I_GD k - 1)| + |w_raw k - 1|) + |I_GD k - 1| := by
            linarith [abs_add_le ((w_raw k - 1) * (I_GD k - 1)) (w_raw k - 1)]
      _ ≤ 2 * eps + eps ^ 2 := by linarith
  · simp only [h1, ↓reduceIte, sub_zero, abs_mul]
    have hgt : K_in < |k| := lt_of_not_ge h1
    by_cases h2 : |k| < K_out
    · rcases hz2 k hgt h2 with ⟨hw, hi⟩
      calc |w_raw k| * |I_GD k|
          ≤ (1 + eps) * eps := mul_le_mul hw hi (abs_nonneg _) (by linarith)
        _ = eps + eps ^ 2 := by ring
        _ ≤ 2 * eps + eps ^ 2 := by linarith
    · rcases hz3 k (le_of_not_gt h2) with ⟨hw, hi⟩
      calc |w_raw k| * |I_GD k|
          ≤ eps * (1 + eps) := mul_le_mul hw hi (abs_nonneg _) heps
        _ = eps + eps ^ 2 := by ring
        _ ≤ 2 * eps + eps ^ 2 := by linarith

/-- Alias-separation guarantee: with box period `P = K_in + K_out + 1`, no Zone-2 transition
coordinate `K_in < |k| < K_out` is congruent mod `P` to any plateau coordinate `|m| ≤ K_in`. -/
theorem padded_plateau_period_no_alias {K_in K_out k m : ℤ}
    (_hKin : 0 ≤ K_in) (_hK : K_in < K_out)
    (hk1 : K_in < |k|) (hk2 : |k| < K_out) (hm : |m| ≤ K_in) :
    ¬ ((K_in + K_out + 1 : ℤ) ∣ (k - m)) := by
  intro hdvd
  have hne : k - m ≠ 0 := by
    intro hzero
    have hkm : k = m := sub_eq_zero.mp hzero
    subst hkm
    omega
  have hP_le : K_in + K_out + 1 ≤ |k - m| := by
    rcases hdvd with ⟨t, ht⟩
    have htnz : t ≠ 0 := by
      intro htz
      rw [htz, mul_zero] at ht
      exact hne ht
    have htabs : 1 ≤ |t| := Int.one_le_abs htnz
    have hPpos : 0 ≤ K_in + K_out + 1 := by omega
    rw [ht, abs_mul, abs_of_nonneg hPpos]
    exact le_mul_of_one_le_right hPpos htabs
  have htri : |k - m| ≤ |k| + |m| := by
    calc |k - m| = |k + (-m)| := by ring_nf
      _ ≤ |k| + |-m| := abs_add_le _ _
      _ = |k| + |m| := by rw [abs_neg]
  omega

/-! ## 3. Complex Eisenstein Voronoi Radix Division -/

/-- Eisenstein norm `N(a + b ω) = a² - a b + b²` in `ℤ[ω]/(ω² + ω + 1)`. -/
def eisNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- Multiplication `(a + b ω)(c + d ω) = (ac - bd) + (ad + bc - bd)ω` in `ℤ[ω]/(ω² + ω + 1)`. -/
def eisMul (a b c d : ℤ) : ℤ × ℤ :=
  (a * c - b * d, a * d + b * c - b * d)

private lemma eisNorm_mul_rat (x y c d : ℚ) :
    ((x * c - y * d) ^ 2 - (x * c - y * d) * (x * d + y * c - y * d) + (x * d + y * c - y * d) ^ 2) =
      (x ^ 2 - x * y + y ^ 2) * (c ^ 2 - c * d + d ^ 2) := by
  ring

private lemma hex_voronoi_upper_triangle {x y : ℚ} (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hyx : y ≤ x)
    (hx1 : x < 1) :
    3 * (x ^ 2 - x * y + y ^ 2) ≤ 1 ∨
      3 * ((x - 1) ^ 2 - (x - 1) * y + y ^ 2) ≤ 1 ∨
      3 * ((x - 1) ^ 2 - (x - 1) * (y - 1) + (y - 1) ^ 2) ≤ 1 := by
  let l0 : ℚ := 1 - x
  let l1 : ℚ := x - y
  let l2 : ℚ := y
  have hl0 : 0 ≤ l0 := by linarith
  have hl1 : 0 ≤ l1 := by linarith
  have hl2 : 0 ≤ l2 := hy0
  have hsum : l0 + l1 + l2 = 1 := by ring
  have hconv :
      l0 * (x ^ 2 - x * y + y ^ 2) +
        l1 * ((x - 1) ^ 2 - (x - 1) * y + y ^ 2) +
        l2 * ((x - 1) ^ 2 - (x - 1) * (y - 1) + (y - 1) ^ 2) =
      l0 * l1 + l1 * l2 + l2 * l0 := by
    dsimp [l0, l1, l2]
    ring
  have htri : 3 * (l0 * l1 + l1 * l2 + l2 * l0) ≤ 1 := by
    have hsq : 0 ≤ (l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l2 - l0) ^ 2 := by positivity
    have hid : 2 * (1 - 3 * (l0 * l1 + l1 * l2 + l2 * l0)) =
        (l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l2 - l0) ^ 2 := by
      dsimp [l0, l1, l2]
      ring
    linarith
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hA, hB, hC⟩
  have hm0 : l0 * 1 ≤ l0 * (3 * (x ^ 2 - x * y + y ^ 2)) := by
    nlinarith
  have hm1 : l1 * 1 ≤ l1 * (3 * ((x - 1) ^ 2 - (x - 1) * y + y ^ 2)) := by
    nlinarith
  have hm2 : l2 * 1 ≤ l2 * (3 * ((x - 1) ^ 2 - (x - 1) * (y - 1) + (y - 1) ^ 2)) := by
    nlinarith
  -- At least one weight l_i is strictly positive since l0 + l1 + l2 = 1:
  have hstrict : 1 <
      l0 * (3 * (x ^ 2 - x * y + y ^ 2)) +
        l1 * (3 * ((x - 1) ^ 2 - (x - 1) * y + y ^ 2)) +
        l2 * (3 * ((x - 1) ^ 2 - (x - 1) * (y - 1) + (y - 1) ^ 2)) := by
    by_cases hl0p : 0 < l0
    · have := mul_lt_mul_of_pos_left hA hl0p; linarith
    · have hl0z : l0 = 0 := le_antisymm (not_lt.mp hl0p) hl0
      by_cases hl1p : 0 < l1
      · have := mul_lt_mul_of_pos_left hB hl1p; linarith
      · have hl1z : l1 = 0 := le_antisymm (not_lt.mp hl1p) hl1
        have hl2p : 0 < l2 := by linarith
        have := mul_lt_mul_of_pos_left hC hl2p; linarith
  linarith

private lemma hex_voronoi_lower_triangle {x y : ℚ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    3 * (x ^ 2 - x * y + y ^ 2) ≤ 1 ∨
      3 * (x ^ 2 - x * (y - 1) + (y - 1) ^ 2) ≤ 1 ∨
      3 * ((x - 1) ^ 2 - (x - 1) * (y - 1) + (y - 1) ^ 2) ≤ 1 := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  have h1 : (y - 1) ^ 2 - (y - 1) * x + x ^ 2 = x ^ 2 - x * (y - 1) + (y - 1) ^ 2 := by ring
  have h2 : (y - 1) ^ 2 - (y - 1) * (x - 1) + (x - 1) ^ 2 =
      (x - 1) ^ 2 - (x - 1) * (y - 1) + (y - 1) ^ 2 := by ring
  have h3 : y ^ 2 - y * x + x ^ 2 = x ^ 2 - x * y + y ^ 2 := by ring
  have hswap := hex_voronoi_upper_triangle hy0 hx0 hxy hy1
  rcases hswap with h | h | h
  · left; linarith [h3]
  · right; left; linarith [h1]
  · right; right; linarith [h2]

/-- Hexagonal Voronoi remainder theorem in `ℤ[ω]/(ω² + ω + 1)`:
for every `z = a + b ω` and nonzero `π = c + d ω`, there exists `q = q₁ + q₂ ω` such that the
remainder `r = z - q π` satisfies `3 * N(r) ≤ N(π)`. -/
theorem eisenstein_voronoi_remainder_norm (a b c d : ℤ) (hN : 0 < eisNorm c d) :
    ∃ q₁ q₂ : ℤ,
      let r1 := a - (eisMul q₁ q₂ c d).1
      let r2 := b - (eisMul q₁ q₂ c d).2
      3 * eisNorm r1 r2 ≤ eisNorm c d := by
  have hN_q : (0 : ℚ) < (eisNorm c d : ℚ) := by exact_mod_cast hN
  let Nq : ℚ := (eisNorm c d : ℚ)
  let u : ℚ := ((a * c - a * d + b * d : ℤ) : ℚ) / Nq
  let v : ℚ := ((b * c - a * d : ℤ) : ℚ) / Nq
  have huN : u * Nq = ((a * c - a * d + b * d : ℤ) : ℚ) := div_mul_cancel₀ _ hN_q.ne'
  have hvN : v * Nq = ((b * c - a * d : ℤ) : ℚ) := div_mul_cancel₀ _ hN_q.ne'
  have ha_id : (a : ℚ) = u * (c : ℚ) - v * (d : ℚ) := by
    apply mul_right_cancel₀ hN_q.ne'
    calc (a : ℚ) * Nq = (a : ℚ) * ((c : ℚ) ^ 2 - (c : ℚ) * (d : ℚ) + (d : ℚ) ^ 2) := by
          unfold Nq eisNorm; push_cast; ring
      _ = (u * Nq) * (c : ℚ) - (v * Nq) * (d : ℚ) := by
          rw [huN, hvN]; push_cast; ring
      _ = (u * (c : ℚ) - v * (d : ℚ)) * Nq := by ring
  have hb_id : (b : ℚ) = u * (d : ℚ) + v * (c : ℚ) - v * (d : ℚ) := by
    apply mul_right_cancel₀ hN_q.ne'
    calc (b : ℚ) * Nq = (b : ℚ) * ((c : ℚ) ^ 2 - (c : ℚ) * (d : ℚ) + (d : ℚ) ^ 2) := by
          unfold Nq eisNorm; push_cast; ring
      _ = (u * Nq) * (d : ℚ) + (v * Nq) * (c : ℚ) - (v * Nq) * (d : ℚ) := by
          rw [huN, hvN]; push_cast; ring
      _ = (u * (d : ℚ) + v * (c : ℚ) - v * (d : ℚ)) * Nq := by ring
  let q0 : ℤ := ⌊u⌋
  let r0 : ℤ := ⌊v⌋
  let x : ℚ := u - q0
  let y : ℚ := v - r0
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le u)
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le v)
  have hx1 : x < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)
  have hy1 : y < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one v)
  have hchoice : ∀ q₁ q₂ : ℤ,
      3 * ((u - q₁) ^ 2 - (u - q₁) * (v - q₂) + (v - q₂) ^ 2) ≤ 1 →
      3 * eisNorm (a - (eisMul q₁ q₂ c d).1) (b - (eisMul q₁ q₂ c d).2) ≤ eisNorm c d := by
    intro q₁ q₂ hle
    have hr_q : ((a - (eisMul q₁ q₂ c d).1 : ℤ) : ℚ) =
        (u - q₁) * (c : ℚ) - (v - q₂) * (d : ℚ) := by
      simp only [eisMul]
      push_cast
      rw [ha_id]
      ring
    have hi_q : ((b - (eisMul q₁ q₂ c d).2 : ℤ) : ℚ) =
        (u - q₁) * (d : ℚ) + (v - q₂) * (c : ℚ) - (v - q₂) * (d : ℚ) := by
      simp only [eisMul]
      push_cast
      rw [hb_id]
      ring
    have hnorm_q : (3 : ℚ) * ((eisNorm (a - (eisMul q₁ q₂ c d).1) (b - (eisMul q₁ q₂ c d).2) : ℤ) : ℚ) ≤
        (eisNorm c d : ℚ) := by
      have hmul : (3 : ℚ) * (((u - q₁) ^ 2 - (u - q₁) * (v - q₂) + (v - q₂) ^ 2) * Nq) ≤ Nq := by
        nlinarith
      calc (3 : ℚ) * ((eisNorm (a - (eisMul q₁ q₂ c d).1) (b - (eisMul q₁ q₂ c d).2) : ℤ) : ℚ)
          = 3 * ((((a - (eisMul q₁ q₂ c d).1 : ℤ) : ℚ)) ^ 2 -
              ((a - (eisMul q₁ q₂ c d).1 : ℤ) : ℚ) * ((b - (eisMul q₁ q₂ c d).2 : ℤ) : ℚ) +
              (((b - (eisMul q₁ q₂ c d).2 : ℤ) : ℚ)) ^ 2) := by
                dsimp [eisNorm]; push_cast; ring
        _ = 3 * (((u - q₁) ^ 2 - (u - q₁) * (v - q₂) + (v - q₂) ^ 2) * Nq) := by
              rw [hr_q, hi_q, eisNorm_mul_rat]
              dsimp [Nq, eisNorm]
              push_cast
              ring
        _ ≤ (eisNorm c d : ℚ) := hmul
    exact_mod_cast hnorm_q
  rcases le_total y x with hyx | hxy
  · rcases hex_voronoi_upper_triangle hx0 hy0 hyx hx1 with h0 | h1 | h2
    · exact ⟨q0, r0, hchoice q0 r0 h0⟩
    · refine ⟨q0 + 1, r0, hchoice (q0 + 1) r0 ?_⟩
      convert h1 using 2; dsimp [x, y]; push_cast; ring
    · refine ⟨q0 + 1, r0 + 1, hchoice (q0 + 1) (r0 + 1) ?_⟩
      convert h2 using 2; dsimp [x, y]; push_cast; ring
  · rcases hex_voronoi_lower_triangle hx0 hxy hy1 with h0 | h1 | h2
    · exact ⟨q0, r0, hchoice q0 r0 h0⟩
    · refine ⟨q0, r0 + 1, hchoice q0 (r0 + 1) ?_⟩
      convert h1 using 2; dsimp [x, y]; push_cast; ring
    · refine ⟨q0 + 1, r0 + 1, hchoice (q0 + 1) (r0 + 1) ?_⟩
      convert h2 using 2; dsimp [x, y]; push_cast; ring

end GlvNetFwht
