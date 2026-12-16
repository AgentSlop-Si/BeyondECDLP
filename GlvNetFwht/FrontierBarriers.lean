import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import GlvNetFwht.RateSqrtSix

/-!
# Frontier Attacks 2A, 2B, & 2C: Sign-Problem Wall, MPS Flat Spectrum, & Shell Invariance

This module formalizes the mathematical barriers and invariance laws backing
`Exp9_Frontier2ABC.cs`:

1. **Attack 2A — Exact Importance-Sampling Variance & Sign-Problem Sample Lower Bound:**
   - `mc_sign_problem_sample_lb`: Monte Carlo relative variance `(Z^2 - S^2) / (M * S^2) ≤ ε^2`
     holds iff `M ≥ ((Z / S)^2 - 1) / ε^2`.
   - `mc_wide_gauss_exponential_lb`: Whenever `Z / S ≥ m^r` (`s = 2r` in the wide regime),
     reaching relative precision `ε` requires `M ≥ (m^(2r) - 1) / ε^2` samples.
2. **Attack 2B — Mod-`m` Phase Tensor Flat Entanglement Spectrum (Volume Law):**
   - `mps_phase_gram_flat_spectrum`: Orthogonal character sum over `Fin r → ZMod m` gives
     `m^r` at `v = 0` and `0` otherwise.
   - `mps_unfolding_gram_diag`: Exact Gram matrix `(M M*)_{x, x'} = m^r` if `Hᵀ *ᵥ (x - x') = 0`
     else `0`, proving a flat singular-value spectrum of rank `|im Hᵀ|` and zero decay.
3. **Attack 2C — Shell Factorization Invariance & Master `c* = √(αβ)` Rate Law:**
   - `shell_factorization_invariance`: Every discrete radix-split configuration satisfying
     `Z * ∏ B_i = Y^2` preserves `Z^2 * ∏ B_i^2 = Y^4` identically.
   - `master_rate_alpha_beta_optimum`: `√(α β) ≤ α / (2c) + β c / 2` with equality at `√(α/β)`.
   - `zero_shell_interval_rate_gt_sqrt_six`: Zero-shell `ε`-extrapolation gives `√(2·4) > √6`,
     whereas smooth-shell `c = 2` beats `√6` (`2 < √6`) conditional on Stage-2 integrality.
-/

namespace GlvNetFwht

open scoped BigOperators Matrix

/-! ## 1. Attack 2A: Importance-Sampling Sign-Problem Lower Bounds -/

/-- Exact Monte Carlo importance-sampling sample threshold from complex phase variance:
`(Z^2 - S^2) / (M * S^2) ≤ ε^2 ↔ ((Z / S)^2 - 1) / ε^2 ≤ M`. -/
theorem mc_sign_problem_sample_lb {Z S eps M : ℝ}
    (hS : 0 < S) (_hZ : S ≤ Z) (heps : 0 < eps) (hM : 0 < M) :
    (Z ^ 2 - S ^ 2) / (M * S ^ 2) ≤ eps ^ 2 ↔ ((Z / S) ^ 2 - 1) / eps ^ 2 ≤ M := by
  have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS
  have he2 : 0 < eps ^ 2 := sq_pos_of_pos heps
  have hMS2 : 0 < M * S ^ 2 := mul_pos hM hS2
  have hdiff : ((Z / S) ^ 2 - 1) * S ^ 2 = Z ^ 2 - S ^ 2 := by
    field_simp [hS.ne']
  constructor
  · intro h
    have h1 : Z ^ 2 - S ^ 2 ≤ eps ^ 2 * (M * S ^ 2) := (div_le_iff₀ hMS2).mp h
    have h2 : (Z / S) ^ 2 - 1 ≤ eps ^ 2 * M := by
      have h1' : ((Z / S) ^ 2 - 1) * S ^ 2 ≤ (eps ^ 2 * M) * S ^ 2 := by
        linarith [h1, hdiff]
      exact le_of_mul_le_mul_right h1' hS2
    exact (div_le_iff₀ he2).mpr (by linarith)
  · intro h
    have h1 : (Z / S) ^ 2 - 1 ≤ M * eps ^ 2 := (div_le_iff₀ he2).mp h
    have h2 : ((Z / S) ^ 2 - 1) * S ^ 2 ≤ (M * eps ^ 2) * S ^ 2 :=
      mul_le_mul_of_nonneg_right h1 hS2.le
    refine (div_le_iff₀ hMS2).mpr ?_
    linarith [h2, hdiff]

/-- Wide-Gaussian exponential sample lower bound: for `s = 2r`, if `Z / S ≥ m^r`,
achieving relative precision `ε` requires `M ≥ (m^(2r) - 1) / ε^2` samples. -/
theorem mc_wide_gauss_exponential_lb {Z S eps M : ℝ} (m r : ℕ)
    (hS : 0 < S) (heps : 0 < eps) (hM : 0 < M) (hm : 1 ≤ m)
    (hratio : (m : ℝ) ^ r ≤ Z / S)
    (hmc : (Z ^ 2 - S ^ 2) / (M * S ^ 2) ≤ eps ^ 2) :
    ((m : ℝ) ^ (2 * r) - 1) / eps ^ 2 ≤ M := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmr_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ r := one_le_pow₀ hm_ge1
  have hZ_ge_S : S ≤ Z := by
    have h1 : (1 : ℝ) ≤ Z / S := hmr_ge1.trans hratio
    exact (one_le_div hS).mp h1
  have hlb := (mc_sign_problem_sample_lb hS hZ_ge_S heps hM).mp hmc
  have hsq : (m : ℝ) ^ (2 * r) = ((m : ℝ) ^ r) ^ 2 := by
    rw [mul_comm, pow_mul]
  have hpow_le : ((m : ℝ) ^ r) ^ 2 ≤ (Z / S) ^ 2 :=
    sq_le_sq' (by linarith) hratio
  have he2 : 0 < eps ^ 2 := sq_pos_of_pos heps
  have hnum : ((m : ℝ) ^ (2 * r) - 1) / eps ^ 2 ≤ ((Z / S) ^ 2 - 1) / eps ^ 2 := by
    apply div_le_div_of_nonneg_right _ he2.le
    linarith [hsq, hpow_le]
  exact hnum.trans hlb

/-! ## 2. Attack 2B: Mod-`m` Phase Tensor Flat Entanglement Spectrum -/

/-- Additive character `a ↦ exp(2πi * a / m)` on `ℤ` modulo `m`. -/
noncomputable def charZMod (m : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (m : ℝ)))

private lemma charZMod_add (m : ℕ) (a b : ℤ) :
    charZMod m (a + b) = charZMod m a * charZMod m b := by
  unfold charZMod
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma charZMod_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ℕ) (f : ι → ℤ) :
    charZMod m (∑ i ∈ s, f i) = ∏ i ∈ s, charZMod m (f i) := by
  induction s using Finset.induction with
  | empty =>
    simp [charZMod]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, charZMod_add, ih]

private lemma star_charZMod (m : ℕ) (a : ℤ) :
    star (charZMod m a) = charZMod m (-a) := by
  unfold charZMod
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma charZMod_congr_mod {m : ℕ} (hm : 0 < m) {a b : ℤ}
    (h : a ≡ b [ZMOD (m : ℤ)]) :
    charZMod m a = charZMod m b := by
  rw [Int.modEq_iff_dvd] at h
  rcases h with ⟨k, hk⟩
  have ha : a = b + (m : ℤ) * (-k) := by linarith
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold charZMod
  rw [ha]
  have hsplit : (2 : ℂ) * Real.pi * Complex.I * ((((b + (m : ℤ) * (-k) : ℤ) : ℝ) / (m : ℝ)) : ℂ) =
      2 * Real.pi * Complex.I * (((b : ℝ) / (m : ℝ)) : ℂ) +
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hm0]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_charZMod_one {m : ℕ} [NeZero m] (a : ZMod m) :
    ∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ)) =
      if a = 0 then (m : ℂ) else 0 := by
  have hm : 0 < m := NeZero.pos m
  split_ifs with ha
  · subst ha
    simp [charZMod]
  · set ω : ℂ := charZMod m (a.val : ℤ)
    have hω_ne_one : ω ≠ 1 := by
      intro hω
      dsimp [ω, charZMod] at hω
      rw [Complex.exp_eq_one_iff] at hω
      rcases hω with ⟨k, hk⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : ((a.val : ℂ) / (m : ℂ)) = (k : ℂ) :=
        mul_left_cancel₀ h2pi_ne (by linear_combination hk)
      have hrat' : ((((a.val : ℤ) : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
        push_cast
        exact hrat
      have hreal : ((a.val : ℤ) : ℝ) / (m : ℝ) = (k : ℝ) :=
        Complex.ofReal_inj.mp hrat'
      have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm
      have hint_eq : (a.val : ℤ) = k * (m : ℤ) := by
        have hr : ((a.val : ℤ) : ℝ) = (k : ℝ) * (m : ℝ) := (div_eq_iff hm_pos_r.ne').mp hreal
        exact_mod_cast hr
      have hval_lt : a.val < m := ZMod.val_lt a
      have hval_pos : 0 < a.val := ZMod.val_pos.mpr ha
      have hpos : (0 : ℤ) < k * (m : ℤ) := by omega
      have hlt_m : k * (m : ℤ) < (m : ℤ) := by omega
      rcases le_or_gt k 0 with hk0 | hk1
      · have hle0 : k * (m : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (by omega)
        omega
      · have hge_m : (m : ℤ) ≤ k * (m : ℤ) := le_mul_of_one_le_left (by omega) hk1
        omega
    have hshift : ∀ y : ZMod m,
        charZMod m ((a.val : ℤ) * ((y + 1).val : ℤ)) =
          charZMod m ((a.val : ℤ) * (y.val : ℤ)) * ω := by
      intro y
      have hmod : (a.val : ℤ) * ((y + 1).val : ℤ) ≡ (a.val : ℤ) * (y.val : ℤ) + (a.val : ℤ) [ZMOD m] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring
      rw [charZMod_congr_mod hm hmod, charZMod_add]
    let e : ZMod m ≃ ZMod m := Equiv.addRight (1 : ZMod m)
    have hinv : (∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ))) * ω =
        ∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ)) := by
      calc (∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ))) * ω
          = ∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ)) * ω := Finset.sum_mul ..
        _ = ∑ y : ZMod m, charZMod m ((a.val : ℤ) * ((e y).val : ℤ)) := by
            refine Finset.sum_congr rfl fun y _ => (hshift y).symm
        _ = ∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ)) :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hzero : (ω - 1) * ∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ)) = 0 := by
      calc (ω - 1) * ∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ))
          = (∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ))) * ω -
              ∑ y : ZMod m, charZMod m ((a.val : ℤ) * (y.val : ℤ)) := by ring
        _ = 0 := sub_eq_zero.mpr hinv
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω_ne_one)

/-- Orthogonal character sum over `(ZMod m)^r`: equals `m^r` when `v = 0` and `0` otherwise. -/
theorem mps_phase_gram_flat_spectrum {m r : ℕ} [NeZero m] (v : Fin r → ZMod m) :
    ∑ y : Fin r → ZMod m, charZMod m (∑ i : Fin r, ((v i).val : ℤ) * ((y i).val : ℤ)) =
      if v = 0 then ((m : ℂ) ^ r) else 0 := by
  have hterm_eq : ∀ y : Fin r → ZMod m,
      charZMod m (∑ i : Fin r, ((v i).val : ℤ) * ((y i).val : ℤ)) =
        ∏ i : Fin r, charZMod m (((v i).val : ℤ) * ((y i).val : ℤ)) :=
    fun y => charZMod_sum Finset.univ m _
  simp_rw [hterm_eq]
  rw [← Fintype.prod_sum (fun i (y : ZMod m) => charZMod m (((v i).val : ℤ) * (y.val : ℤ)))]
  simp_rw [sum_charZMod_one]
  split_ifs with hv
  · subst hv
    simp
  · have hex : ∃ i0 : Fin r, v i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    rcases hex with ⟨i0, hi0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    simp [hi0]

/-- Exact bipartition Gram matrix `(M M*)_{x, x'}` for `M_{x, y} = exp(2πi xᵀ H y / m)`:
equals `m^r` whenever `Hᵀ *ᵥ (x - x') = 0` over `ZMod m`, and `0` otherwise,
establishing a completely flat singular-value spectrum with zero decay. -/
theorem mps_unfolding_gram_diag {m r : ℕ} [NeZero m]
    (H : Matrix (Fin r) (Fin r) (ZMod m)) (x x' : Fin r → ZMod m) :
    ∑ y : Fin r → ZMod m,
        charZMod m (∑ i : Fin r, ∑ j : Fin r, ((x i).val : ℤ) * ((H i j).val : ℤ) * ((y j).val : ℤ)) *
          star (charZMod m (∑ i : Fin r, ∑ j : Fin r,
            ((x' i).val : ℤ) * ((H i j).val : ℤ) * ((y j).val : ℤ))) =
      if Hᵀ *ᵥ (x - x') = 0 then ((m : ℂ) ^ r) else 0 := by
  have hm : 0 < m := NeZero.pos m
  have hterm : ∀ y : Fin r → ZMod m,
      charZMod m (∑ i : Fin r, ∑ j : Fin r, ((x i).val : ℤ) * ((H i j).val : ℤ) * ((y j).val : ℤ)) *
        star (charZMod m (∑ i : Fin r, ∑ j : Fin r,
          ((x' i).val : ℤ) * ((H i j).val : ℤ) * ((y j).val : ℤ))) =
      charZMod m (∑ j : Fin r, (((Hᵀ *ᵥ (x - x')) j).val : ℤ) * ((y j).val : ℤ)) := by
    intro y
    rw [star_charZMod, ← charZMod_add]
    refine charZMod_congr_mod hm ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Pi.sub_apply]
    calc ∑ i : Fin r, ∑ j : Fin r, x i * H i j * y j +
            - ∑ i : Fin r, ∑ j : Fin r, x' i * H i j * y j
        = (∑ j : Fin r, ∑ i : Fin r, x i * H i j * y j) -
            (∑ j : Fin r, ∑ i : Fin r, x' i * H i j * y j) := by
            rw [Finset.sum_comm (f := fun i j => x i * H i j * y j),
              Finset.sum_comm (f := fun i j => x' i * H i j * y j), sub_eq_add_neg]
      _ = ∑ j : Fin r, ∑ i : Fin r, (H i j * (x i - x' i)) * y j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin r, (∑ i : Fin r, H i j * (x i - x' i)) * y j := by
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  calc ∑ y : Fin r → ZMod m,
          charZMod m (∑ i : Fin r, ∑ j : Fin r, ((x i).val : ℤ) * ((H i j).val : ℤ) * ((y j).val : ℤ)) *
            star (charZMod m (∑ i : Fin r, ∑ j : Fin r,
              ((x' i).val : ℤ) * ((H i j).val : ℤ) * ((y j).val : ℤ)))
      = ∑ y : Fin r → ZMod m,
          charZMod m (∑ j : Fin r, (((Hᵀ *ᵥ (x - x')) j).val : ℤ) * ((y j).val : ℤ)) :=
          Finset.sum_congr rfl fun y _ => hterm y
    _ = if Hᵀ *ᵥ (x - x') = 0 then ((m : ℂ) ^ r) else 0 :=
          mps_phase_gram_flat_spectrum (Hᵀ *ᵥ (x - x'))

/-! ## 3. Attack 2C: Shell Factorization Invariance & Master Rate Optimum -/

/-- Shell-level factorization invariance: any discrete radix split `Z * ∏ B_i = Y^2`
preserves the quadratic shell product `Z^2 * ∏ B_i^2 = Y^4` identically. -/
theorem shell_factorization_invariance (Bs : List ℕ) (Z Y : ℕ)
    (hprod : Z * Bs.prod = Y ^ 2) :
    Z ^ 2 * (Bs.map (fun b => b ^ 2)).prod = Y ^ 4 := by
  have hmap : ∀ L : List ℕ, (L.map (fun b => b ^ 2)).prod = L.prod ^ 2 := fun L => by
    induction L with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      ring
  rw [hmap Bs]
  calc Z ^ 2 * Bs.prod ^ 2
      = (Z * Bs.prod) ^ 2 := by ring
    _ = (Y ^ 2) ^ 2 := by rw [hprod]
    _ = Y ^ 4 := by ring

/-- Master rate tradeoff: `√(α β) ≤ α / (2 c) + β c / 2` for all `α, β, c > 0`,
with equality achieved at `c = √(α / β)`. -/
theorem master_rate_alpha_beta_optimum {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) :
    Real.sqrt (α * β) ≤ α / (2 * c) + β * c / 2 ∧
      α / (2 * Real.sqrt (α / β)) + β * Real.sqrt (α / β) / 2 = Real.sqrt (α * β) := by
  constructor
  · have hrhs : 0 ≤ α / (2 * c) + β * c / 2 := by positivity
    rw [← Real.sqrt_sq hrhs]
    apply Real.sqrt_le_sqrt
    have hsq_diff : (α / (2 * c) + β * c / 2) ^ 2 - α * β = (α / (2 * c) - β * c / 2) ^ 2 := by
      field_simp [hc.ne']
      ring
    linarith [sq_nonneg (α / (2 * c) - β * c / 2)]
  · set r : ℝ := Real.sqrt (α / β)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hα hβ)
    have hr_sq : r ^ 2 = α / β := Real.sq_sqrt (div_pos hα hβ).le
    have hsum_nn : 0 ≤ α / (2 * r) + β * r / 2 := by positivity
    have hsq_eq : (α / (2 * r) + β * r / 2) ^ 2 = α * β := by
      have h1 : α = β * r ^ 2 := by
        have := hr_sq
        field_simp [hβ.ne'] at this ⊢
        linarith
      rw [h1]
      field_simp [hβ.ne', hr_pos.ne']
      ring
    calc α / (2 * r) + β * r / 2
        = Real.sqrt ((α / (2 * r) + β * r / 2) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ = Real.sqrt (α * β) := by rw [hsq_eq]

/-- Eliminating shell weights via affine `ε`-extrapolation yields `c* = √(2 · 4) = √8 > √6`,
whereas the smooth-shell target `c* = √(4 · 1) = 2 < √6` remains conditional on boundary integrality. -/
theorem zero_shell_interval_rate_gt_sqrt_six :
    Real.sqrt 6 < Real.sqrt (2 * 4) ∧ Real.sqrt (4 * 1) = 2 ∧ Real.sqrt (4 * 1) < Real.sqrt 6 := by
  have h4 : Real.sqrt (4 * 1) = 2 := by
    rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨Real.sqrt_lt_sqrt (by norm_num) (by norm_num), h4, h4.symm ▸ two_lt_sqrt_six⟩

end GlvNetFwht
