import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Theorem C: Hypercube-Edge Quadratic Polarization on Theorem A

This module formalizes the exact identities underlying `Exp10_PolarizationAndGls.cs` Part A:

1. `half_axis_scaling_identity`:
   Evaluating a Gaussian quadratic form over `M_d Z^s` (`d i ∈ {1, 2}`) rescales the quadratic
   matrix by `d i * B i k * d k`, while setting `d j = 1` cleanly realizes the parity union
   `(2Z) ∪ (2Z + 1) = Z` across axis `j`.
2. `quarter_square_phase_parity`:
   `exp (I * π * x^2 / 2) = 1` if `Even x` and `I` if `¬ Even x`, so adding `1 / (4τ)` to
   the diagonal phase entry `C_{j,j}` computes the imaginary polarization `A_{ε₀} + i A_{ε₁}`
   using a single purely real Theorem-A call on the exact same half-translate lattice.
3. `complex_polarization_edge`:
   Exact hypercube-edge recovery `u * conj v` from the three real norm-squares
   `‖u‖²`, `‖v‖²`, `‖u + v‖²`, `‖u + i v‖²`, cutting Theorem-B's `8^s` child-column
   evaluation barrier down to `(2s + 1) * 4^s` for all moduli `m`.
4. `polarization_beats_thmB_iff` and `polarization_vs_witt_iff`:
   Exact integer thresholds showing `(2s + 1) * 4^s < 8^s ↔ 3 ≤ s` and comparing base `4`
   against Witt-coset `(2m)^(s/2)`.
-/

namespace GlvNetFwht

open scoped BigOperators

/-- Axis-scaled Gaussian quadratic form identity together with the parity-union sum
identity `(2ℤ) ∪ (2ℤ + 1) = ℤ` on `Finset.Ico (-2 * M) (2 * M)`. -/
theorem half_axis_scaling_identity {s : ℕ} (B : Fin s → Fin s → ℝ)
    (d x : Fin s → ℝ) (M : ℤ) (f : ℤ → ℂ) :
    (∑ i : Fin s, ∑ k : Fin s, (d i * x i) * B i k * (d k * x k) =
      ∑ i : Fin s, ∑ k : Fin s, x i * (d i * B i k * d k) * x k) ∧
    (∑ m ∈ Finset.Ico (-2 * M) (2 * M), f m =
      (∑ n ∈ Finset.Ico (-M) M, f (2 * n)) +
      (∑ n ∈ Finset.Ico (-M) M, f (2 * n + 1))) := by
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · by_cases hM : M ≤ 0
    · have h1 : Finset.Ico (-(2 * M)) (2 * M) = ∅ := Finset.Ico_eq_empty (by omega)
      have h2 : Finset.Ico (-M) M = ∅ := Finset.Ico_eq_empty (by omega)
      simp only [neg_mul] at *
      rw [h1, h2]
      simp
    · have hset : Finset.Ico (-2 * M) (2 * M) =
          (Finset.Ico (-M) M).image (fun n : ℤ => 2 * n) ∪
            (Finset.Ico (-M) M).image (fun n : ℤ => 2 * n + 1) := by
        ext m
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
        constructor
        · intro hm
          rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
          · left
            refine ⟨k, ⟨by omega, by omega⟩, by omega⟩
          · right
            refine ⟨k, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
      have hdisj : Disjoint
          ((Finset.Ico (-M) M).image (fun n : ℤ => 2 * n))
          ((Finset.Ico (-M) M).image (fun n : ℤ => 2 * n + 1)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_image] at hm1 hm2
        rcases hm1 with ⟨a, _, rfl⟩
        rcases hm2 with ⟨b, _, hb⟩
        omega
      rw [hset, Finset.sum_union hdisj]
      rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
      rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]

/-- Exact quarter-square phase parity:
`exp ((x^2 * π / 2) * I)` equals `1` for even `x : ℤ` and `I` for odd `x : ℤ`. -/
theorem quarter_square_phase_parity (x : ℤ) :
    Complex.exp ((((x : ℂ) ^ 2 * (Real.pi : ℂ)) / 2) * Complex.I) =
      if Even x then (1 : ℂ) else Complex.I := by
  by_cases hx : Even x
  · simp only [hx, ↓reduceIte]
    rcases hx with ⟨k, rfl⟩
    have hexp : ((((k + k : ℤ) : ℂ) ^ 2 * (Real.pi : ℂ)) / 2) * Complex.I =
        ((k * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  · simp only [hx, ↓reduceIte]
    have ho : Odd x := Int.not_even_iff_odd.mp hx
    rcases ho with ⟨k, rfl⟩
    have hexp : ((((2 * k + 1 : ℤ) : ℂ) ^ 2 * (Real.pi : ℂ)) / 2) * Complex.I =
        ((k * k + k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul]
    rw [Complex.exp_mul_I]
    norm_cast
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Complex polarization edge formula: recovers `u * conj v` from the real norm-squares
`‖u‖²`, `‖v‖²`, `‖u + v‖²`, and `‖u + i v‖²`. -/
theorem complex_polarization_edge (u v : ℂ) :
    u * starRingEnd ℂ v =
      ((((‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2) / 2 : ℝ) : ℂ) +
        ((((‖u + Complex.I * v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2) / 2 : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  apply Complex.ext
  · simp [Complex.normSq_apply]
    ring
  · simp [Complex.normSq_apply]
    ring

private lemma two_mul_add_one_lt_two_pow : ∀ s : ℕ, 3 ≤ s → 2 * s + 1 < 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ k ≥ 8 := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    rw [pow_succ]
    omega

/-- Theorem C beats Theorem B's `8^s` child-column work if and only if `s ≥ 3`:
`(2 * s + 1) * 4 ^ s < 8 ^ s ↔ 3 ≤ s`. -/
theorem polarization_beats_thmB_iff (s : ℕ) :
    (2 * s + 1) * 4 ^ s < 8 ^ s ↔ 3 ≤ s := by
  constructor
  · intro hlt
    by_contra hlt3
    have hs : s ≤ 2 := by omega
    interval_cases s <;> norm_num at hlt
  · intro hs
    have h1 : 2 * s + 1 < 2 ^ s := two_mul_add_one_lt_two_pow s hs
    have h4pos : 0 < 4 ^ s := Nat.pow_pos (by norm_num)
    calc (2 * s + 1) * 4 ^ s
        < 2 ^ s * 4 ^ s := Nat.mul_lt_mul_of_pos_right h1 h4pos
      _ = (2 * 4) ^ s := (Nat.mul_pow 2 4 s).symm
      _ = 8 ^ s := by norm_num

/-- Comparison of Theorem C (base `4`) against Witt-coset `(2m)^(s/2)`:
1. The exponential base `4` beats `√(2m)` iff `16 < 2 * m ↔ 9 ≤ m`.
2. Beyond Theorem B's Witt cutoff (`m ≥ 32`) and for every `s ≥ 3`, Theorem C
   strictly improves the squared Witt work: `((2 * s + 1) * 4 ^ s) ^ 2 < (2 * m) ^ s`. -/
theorem polarization_vs_witt_iff (s m : ℕ) (hs : 3 ≤ s) :
    (16 < 2 * m ↔ 9 ≤ m) ∧
      (32 ≤ m → ((2 * s + 1) * 4 ^ s) ^ 2 < (2 * m) ^ s) := by
  refine ⟨by omega, fun hm => ?_⟩
  have hthmB : (2 * s + 1) * 4 ^ s < 8 ^ s := (polarization_beats_thmB_iff s).mpr hs
  have hsq : ((2 * s + 1) * 4 ^ s) ^ 2 < (8 ^ s) ^ 2 :=
    Nat.pow_lt_pow_left hthmB (by norm_num)
  have h8eq : (8 ^ s) ^ 2 = (64 : ℕ) ^ s := by
    calc (8 ^ s) ^ 2 = (8 ^ 2) ^ s := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 64 ^ s := by norm_num
  have h64le : 64 ^ s ≤ (2 * m) ^ s := Nat.pow_le_pow_left (by omega) s
  omega

end GlvNetFwht
