import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import GlvNetFwht.HypercubePolarization

/-!
# 1D Radial Damped-Fourier Isolation, 4D GLS Weil Obstruction, & Theorem C+

This module formalizes the mathematical foundations backing `Exp11_RadialWeilAndAmortizedC.cs`:

1. **1D Radial Damped-Fourier Sphere & Ball Isolation (`windows.tex` corner collapse):**
   - `radial_damped_sphere_exact`: `radialDampedSphere P M α Q = if Q = M then 1 else 0` for
     `M < P` and `Q < P`, collapsing `(log₂ L)^d` box corners to `P` radial terms.
   - `radial_damped_ball_exact`: `radialDampedBall P M α Q = if Q ≤ M then 1 else 0`.
   - `radial_sphere_tail_bound`: Exponential aliasing tail bound `exp (-α * (Q - M))` for `M ≤ Q`.
   - `radial_beats_dyadic_box_concrete`: `(24 * 256) < 8^14` and `24 * d * 256 < 8^d` for all `d ≥ 6`.

2. **Unconditional Degree-`(p - 1)` Weil-Restriction Obstruction (4D GLS Frobenius):**
   - `weil_frob_ratio_degree_lb`: Any bivariate polynomial `P : MvPolynomial (Fin 2) K` matching
     `f x` on `t * x` for `t ∈ (ZMod p)ˣ` and taking distinct values `1, -1` at `![1, 0], ![0, 1]`
     must have `totalDegree P ≥ p - 1`.
   - `weil_norm_clearing_kills_support`: Clearing `W_u` or `N(W_u)` annihilates `Ω_GLS` at every
     true relation `R_v = O`.

3. **Theorem C+ Pure-Cross `γ_j = 1` Half-Table Polarization (`(s + 1) * 4^s`):**
   - `half_table_cross_parity_split`: Exact `Re`/`Im` cross-term separation via `Even (x₁ + x₂) ↔ ...`.
   - `theorem_C_plus_beats_thmB_iff`: `(s + 1) * 4 ^ s < 8 ^ s ↔ 2 ≤ s` (beats `8^s` starting at `s = 2`).
-/

namespace GlvNetFwht

open scoped BigOperators

/-! ## 1. 1D Radial Damped-Fourier Sphere & Ball Isolation -/

/-- Closed-form 1D damped-Fourier radial sphere filter over `P` harmonics centered at `M`. -/
noncomputable def radialDampedSphere (P M : ℕ) (α : ℝ) (Q : ℕ) : ℂ :=
  ∑ k ∈ Finset.range P,
    ((1 / (P : ℂ)) *
      Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (M : ℂ))) *
      Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ))

/-- Closed-form 1D damped-Fourier radial ball filter for `‖v‖₂² ≤ M`. -/
noncomputable def radialDampedBall (P M : ℕ) (α : ℝ) (Q : ℕ) : ℂ :=
  ∑ k ∈ Finset.range P,
    ((1 / (P : ℂ)) * ∑ m ∈ Finset.range (M + 1),
      Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (m : ℂ))) *
      Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ))

private lemma sphere_summand_eq (P M : ℕ) (α : ℝ) (Q k : ℕ) :
    ((1 / (P : ℂ)) *
      Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (M : ℂ))) *
      Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ)) =
    ((1 / (P : ℂ)) * Complex.exp ((α : ℂ) * ((M : ℂ) - (Q : ℂ)))) *
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))) ^ k := by
  have hexp :
      ((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (M : ℂ) +
        ((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ) =
      (α : ℂ) * ((M : ℂ) - (Q : ℂ)) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ)) := by
    ring
  rw [mul_assoc, ← Complex.exp_add, hexp, Complex.exp_add, ← Complex.exp_nat_mul]
  ring

/-- Exact discrete radial sphere isolation on `0 ≤ M < P`, `0 ≤ Q < P`. -/
theorem radial_damped_sphere_exact {P M Q : ℕ} (hP : 0 < P) (hMP : M < P) (hQP : Q < P) (α : ℝ) :
    radialDampedSphere P M α Q = if Q = M then 1 else 0 := by
  unfold radialDampedSphere
  have hsum :
      (∑ k ∈ Finset.range P,
        ((1 / (P : ℂ)) *
          Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (M : ℂ))) *
          Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ))) =
      ((1 / (P : ℂ)) * Complex.exp ((α : ℂ) * ((M : ℂ) - (Q : ℂ)))) *
        ∑ k ∈ Finset.range P,
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => sphere_summand_eq P M α Q k
  rw [hsum]
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  by_cases hQM : Q = M
  · simp only [hQM, ↓reduceIte, sub_self, mul_zero, Complex.exp_zero, mul_one]
    have hζ1 : ζ = 1 := by simp [ζ, hQM]
    rw [hζ1]
    simp [hP0]
  · simp only [hQM, ↓reduceIte]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hceq : (((Q : ℤ) - (M : ℤ) : ℤ) : ℂ) / (P : ℂ) = (n : ℂ) := by
        have h' : (2 * (Real.pi : ℂ) * Complex.I) * ((((Q : ℤ) - (M : ℤ) : ℤ) : ℂ) / (P : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((((Q : ℤ) - (M : ℤ) : ℤ) : ℂ) / (P : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ) := by
                  push_cast
                  ring
            _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
        exact mul_left_cancel₀ h2piI h'
      have hceq2 : (((Q : ℤ) - (M : ℤ) : ℤ) : ℂ) = ((n * (P : ℤ) : ℤ) : ℂ) := by
        calc (((Q : ℤ) - (M : ℤ) : ℤ) : ℂ)
            = (n : ℂ) * (P : ℂ) := (div_eq_iff hP0).mp hceq
          _ = ((n * (P : ℤ) : ℤ) : ℂ) := by push_cast; ring
      have hieq : (Q : ℤ) - (M : ℤ) = n * (P : ℤ) := Int.cast_injective hceq2
      have hposP : (0 : ℤ) < (P : ℤ) := by omega
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · have : n * (P : ℤ) ≤ -(P : ℤ) := by nlinarith
        omega
      · simp at hieq
        omega
      · have : (P : ℤ) ≤ n * (P : ℤ) := by nlinarith
        omega
    have hζP : ζ ^ P = 1 := by
      have hexpP : (P : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ)) =
          (((Q : ℤ) - (M : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hP0]
      change (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))) ^ P = 1
      rw [← Complex.exp_nat_mul, hexpP, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hgeom : (∑ k ∈ Finset.range P, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζP, sub_self]
    have hsum0 : ∑ k ∈ Finset.range P, ζ ^ k = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [hsum0, mul_zero]

/-- Exact discrete radial ball isolation on `0 ≤ M < P`, `0 ≤ Q < P`. -/
theorem radial_damped_ball_exact {P M Q : ℕ} (hP : 0 < P) (hMP : M < P) (hQP : Q < P) (α : ℝ) :
    radialDampedBall P M α Q = if Q ≤ M then 1 else 0 := by
  unfold radialDampedBall
  have hswap :
      (∑ k ∈ Finset.range P,
        ((1 / (P : ℂ)) * ∑ m ∈ Finset.range (M + 1),
          Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (m : ℂ))) *
          Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ))) =
      ∑ m ∈ Finset.range (M + 1), radialDampedSphere P m α Q := by
    have h1 : ∀ k ∈ Finset.range P,
        ((1 / (P : ℂ)) * ∑ m ∈ Finset.range (M + 1),
          Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (m : ℂ))) *
          Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ)) =
        ∑ m ∈ Finset.range (M + 1),
          ((1 / (P : ℂ)) *
            Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (m : ℂ))) *
            Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ)) := by
      intro k _
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp only [radialDampedSphere]
  rw [hswap]
  have hterms : ∀ m ∈ Finset.range (M + 1), radialDampedSphere P m α Q = if Q = m then 1 else 0 := by
    intro m hm
    have hm' : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact radial_damped_sphere_exact hP (lt_of_le_of_lt hm' hMP) hQP α
  rw [Finset.sum_congr rfl hterms, Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- Exponential damping bound on the radial sphere filter for all aliasing shifts `Q ≥ M`. -/
theorem radial_sphere_tail_bound {P M Q : ℕ} (hP : 0 < P) (α : ℝ) :
    ‖radialDampedSphere P M α Q‖ ≤ Real.exp (-α * ((Q : ℝ) - (M : ℝ))) := by
  unfold radialDampedSphere
  have hsum :
      (∑ k ∈ Finset.range P,
        ((1 / (P : ℂ)) *
          Complex.exp (((α : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (M : ℂ))) *
          Complex.exp (((-(α : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)) * (Q : ℂ))) =
      ((1 / (P : ℂ)) * Complex.exp ((α : ℂ) * ((M : ℂ) - (Q : ℂ)))) *
        ∑ k ∈ Finset.range P,
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => sphere_summand_eq P M α Q k
  rw [hsum, norm_mul, norm_mul]
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hnormP : ‖(1 / (P : ℂ))‖ = 1 / (P : ℝ) := by
    simp
  have hexp_norm : ‖Complex.exp ((α : ℂ) * ((M : ℂ) - (Q : ℂ)))‖ = Real.exp (-α * ((Q : ℝ) - (M : ℝ))) := by
    rw [Complex.norm_exp]
    congr 1
    have hre : ((α : ℂ) * ((M : ℂ) - (Q : ℂ))).re = α * ((M : ℝ) - (Q : ℝ)) := by
      simp [Complex.mul_re]
    rw [hre]
    ring
  have hunit_sum : ‖∑ k ∈ Finset.range P,
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))) ^ k‖ ≤ (P : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range P,
        ‖(Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))) ^ k‖ = 1 := by
      intro k _
      rw [norm_pow, Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ)).re = 0 := by
        have hmul : 2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ) =
            ((2 * Real.pi * ((Q : ℝ) - (M : ℝ)) / (P : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hmul]
        simp
      rw [hre, Real.exp_zero, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hnormP, hexp_norm]
  calc ((1 / (P : ℝ)) * Real.exp (-α * ((Q : ℝ) - (M : ℝ)))) *
        ‖∑ k ∈ Finset.range P, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Q : ℂ) - (M : ℂ)) / (P : ℂ))) ^ k‖
      ≤ ((1 / (P : ℝ)) * Real.exp (-α * ((Q : ℝ) - (M : ℝ)))) * (P : ℝ) :=
        mul_le_mul_of_nonneg_left hunit_sum (by positivity)
    _ = Real.exp (-α * ((Q : ℝ) - (M : ℝ))) := by field_simp [hP0.ne']

/-- Concrete high-dimensional separation: `24 * 256 < 8^14` and `24 * d * 256 < 8^d` for all `d ≥ 6`. -/
theorem radial_beats_dyadic_box_concrete :
    (24 * 256 : ℕ) < 8 ^ 14 ∧ ∀ d : ℕ, 6 ≤ d → 24 * d * 256 < 8 ^ d := by
  refine ⟨by norm_num, fun d hd => ?_⟩
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h8k : 8 ^ 6 ≤ 8 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h8k_ge : 262144 ≤ 8 ^ k := by norm_num at h8k; exact h8k
    have h1 : 24 * (k + 1) * 256 = 24 * k * 256 + 6144 := by ring
    rw [pow_succ, h1]
    linarith

/-! ## 2. Unconditional Degree-`(p - 1)` Weil-Restriction Obstruction (4D GLS) -/

private lemma natDegree_aeval_linear_le {K : Type*} [Field K]
    (v : Fin 2 → K) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let φ : Fin 2 → Polynomial K := fun i => Polynomial.C (v i) * Polynomial.X
  change (MvPolynomial.aeval φ P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod : (d.prod fun i e => (φ i) ^ e).natDegree ≤ d.sum fun _ e => e := by
    change (∏ i ∈ d.support, (φ i) ^ d i).natDegree ≤ ∑ i ∈ d.support, d i
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hlin : (φ i).natDegree ≤ 1 := by
      dsimp [φ]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      simp
    calc d i * (φ i).natDegree ≤ d i * 1 := Nat.mul_le_mul_left _ hlin
      _ = d i := mul_one _
  exact hprod.trans (MvPolynomial.le_totalDegree hd)

private lemma eval_aeval_linear_eq {K : Type*} [Field K]
    (v : Fin 2 → K) (t : K) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i : Fin 2 => t * v i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add, MvPolynomial.eval_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X, ih]
    ring

/-- Unconditional Weil-restriction degree lower bound:
any bivariate polynomial `P` over a field `K` algebra over `ZMod p` (`p > 2` prime)
whose evaluation on `t * x` (`t ∈ (ZMod p)ˣ`, `x ≠ 0`) equals a homogeneous `f x`
with `f ![1, 0] = 1` and `f ![0, 1] = -1` must satisfy `totalDegree P ≥ p - 1`. -/
theorem weil_frob_ratio_degree_lb {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (P : MvPolynomial (Fin 2) K) (f : (Fin 2 → ZMod p) → K)
    (hf1 : f ![1, 0] = 1) (hf2 : f ![0, 1] = -1)
    (heval : ∀ t : ZMod p, t ≠ 0 → ∀ x : Fin 2 → ZMod p, x ≠ 0 →
      MvPolynomial.eval (fun i => algebraMap (ZMod p) K (t * x i)) P = f x) :
    p - 1 ≤ P.totalDegree := by
  classical
  by_contra hlt
  have hdeg_lt : P.totalDegree < p - 1 := by omega
  have hconst_eval : ∀ x : Fin 2 → ZMod p, x ≠ 0 → MvPolynomial.eval 0 P = f x := by
    intro x hx
    let v : Fin 2 → K := fun i => algebraMap (ZMod p) K (x i)
    let q₀ : Polynomial K := MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (v i) * Polynomial.X) P
    let q : Polynomial K := q₀ - Polynomial.C (f x)
    have hq_deg : q.natDegree < p - 1 := by
      have hq₀ : q₀.natDegree ≤ P.totalDegree := natDegree_aeval_linear_le v P
      have hsub : q.natDegree ≤ q₀.natDegree := by
        dsimp [q]
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      omega
    have hq0 : q = 0 := by
      by_contra hnz
      let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
      let R : Finset K := S.image (algebraMap (ZMod p) K)
      have hinj : Function.Injective (algebraMap (ZMod p) K) := RingHom.injective _
      have hR_card : R.card = p - 1 := by
        dsimp [R, S]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, ZMod.card p]
      have hsub_roots : R ⊆ q.roots.toFinset := by
        intro r hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz, Polynomial.IsRoot]
        dsimp [R, S] at hr
        rcases Finset.mem_image.mp hr with ⟨t, htS, rfl⟩
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp htS).1
        dsimp [q, q₀, v]
        rw [Polynomial.eval_sub, Polynomial.eval_C, eval_aeval_linear_eq]
        have harg : (fun i => algebraMap (ZMod p) K t * algebraMap (ZMod p) K (x i)) =
            (fun i => algebraMap (ZMod p) K (t * x i)) := by
          ext i
          rw [map_mul]
        rw [harg, heval t ht0 x hx, sub_self]
      have hcard_le : p - 1 ≤ q.natDegree := by
        calc p - 1 = R.card := hR_card.symm
          _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub_roots
          _ ≤ q.roots.card := Multiset.toFinset_card_le _
          _ ≤ q.natDegree := Polynomial.card_roots' q
      omega
    have hzero : q.eval 0 = 0 := by rw [hq0, Polynomial.eval_zero]
    dsimp [q, q₀] at hzero
    rw [Polynomial.eval_sub, Polynomial.eval_C, eval_aeval_linear_eq] at hzero
    have h0arg : (fun i : Fin 2 => (0 : K) * v i) = 0 := by ext i; simp
    rw [h0arg, sub_eq_zero] at hzero
    exact hzero
  have hx1 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
    have hk : (1 : K) = 0 := by
      have h' := congrArg (algebraMap (ZMod p) K) h0
      simp only [map_one, map_zero] at h'
      exact h'
    exact one_ne_zero hk
  have hx2 : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
    have hk : (1 : K) = 0 := by
      have h' := congrArg (algebraMap (ZMod p) K) h1
      simp only [map_one, map_zero] at h'
      exact h'
    exact one_ne_zero hk
  have hc1 := hconst_eval ![1, 0] hx1
  have hc2 := hconst_eval ![0, 1] hx2
  rw [hf1] at hc1
  rw [hf2] at hc2
  have h1neg1 : (1 : K) = -1 := hc1.symm.trans hc2
  have h2zero : (2 : K) = 0 := by linear_combination h1neg1
  have h2map : algebraMap (ZMod p) K (2 : ZMod p) = 0 := by
    simpa [map_ofNat] using h2zero
  have h2zmod : (2 : ZMod p) = 0 := (RingHom.injective (algebraMap (ZMod p) K)) (by simpa using h2map)
  have hval := congrArg ZMod.val h2zmod
  change ZMod.val ((2 : ℕ) : ZMod p) = ZMod.val 0 at hval
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp, ZMod.val_zero] at hval
  omega

/-- Clearing `W_u` or its Weil norm `N(W_u) = W_u * conj(W_u)` annihilates `Ω_GLS` at every true relation `W_u = 0`. -/
theorem weil_norm_clearing_kills_support {R : Type*} [CommRing R]
    (w wbar seg12 seg34 : R) (h : w = 0 ∨ wbar = 0) :
    (w * wbar) * seg12 + (w * wbar) * seg34 = 0 := by
  rcases h with rfl | rfl <;> ring

/-! ## 3. Theorem C+ Pure-Cross `γ_j = 1` Half-Table Polarization -/

/-- Exact parity-split polarization identity: separates the same-parity diagonal (`‖u₀‖² + ‖u₁‖²`)
from the opposite-parity cross term (`2 * Re/Im (u₀ * conj u₁)`), paired with `Even (x₁ + x₂) ↔ (Even x₁ ↔ Even x₂)`. -/
theorem half_table_cross_parity_split (u0 u1 : ℂ) (x1 x2 : ℤ) :
    (‖u0 + u1‖ ^ 2 = (‖u0‖ ^ 2 + ‖u1‖ ^ 2) + 2 * (u0 * starRingEnd ℂ u1).re) ∧
    (‖u0 + Complex.I * u1‖ ^ 2 = (‖u0‖ ^ 2 + ‖u1‖ ^ 2) + 2 * (u0 * starRingEnd ℂ u1).im) ∧
    (Even (x1 + x2) ↔ (Even x1 ↔ Even x2)) := by
  refine ⟨?_, ?_, Int.even_add⟩
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring

private lemma nat_succ_lt_two_pow : ∀ s : ℕ, 2 ≤ s → s + 1 < 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    rw [pow_succ]
    omega

/-- Theorem C+ (`(s + 1) * 4^s`) strictly beats Theorem B (`8^s`) if and only if `s ≥ 2`. -/
theorem theorem_C_plus_beats_thmB_iff (s : ℕ) :
    (s + 1) * 4 ^ s < 8 ^ s ↔ 2 ≤ s := by
  constructor
  · intro hlt
    by_contra hlt2
    have hs : s ≤ 1 := by omega
    interval_cases s <;> norm_num at hlt
  · intro hs
    have h1 : s + 1 < 2 ^ s := nat_succ_lt_two_pow s hs
    have h4pos : 0 < 4 ^ s := Nat.pow_pos (by norm_num)
    calc (s + 1) * 4 ^ s
        < 2 ^ s * 4 ^ s := Nat.mul_lt_mul_of_pos_right h1 h4pos
      _ = (2 * 4) ^ s := (Nat.mul_pow 2 4 s).symm
      _ = 8 ^ s := by norm_num

end GlvNetFwht
