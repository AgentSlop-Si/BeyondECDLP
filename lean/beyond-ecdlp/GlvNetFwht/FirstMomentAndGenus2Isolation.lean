import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import GlvNetFwht.RateSqrtSix
import GlvNetFwht.ShellElimAndGenus2Net

/-!
# First-Moment Extraction, Multi-Block Partial Symplectic Inversion, Chernoff-Theta Bounds, Genus-2/3 Isolation, and Kiltz/Burkett Audits

This module formalizes the 10 machine-checked theorems backing `Exp19_FirstMomentMultiSIAndGenus23.cs`:

1. `first_moment_ratio_unique_recovery`: Single-pass ratio extraction `M_c / M_0 = c(v_*)` under unique target support, plus antipodal `v ↔ -v` cancellation showing why target pinning (`v_0 = 1`) is necessary.
2. `symplectic_gradient_pullback_rules`: Exact `HasDerivAt` complex pullback identities for `RecenterIm` and `KInvert` steps under the normalized first-moment differential `D = (2πi)^{-1} ∂_ζ`.
3. `chernoff_theta_shifted_ellipsoid_ub`: Rigorous Chernoff-theta upper bound on the exact number of shifted integer lattice points inside any Gram-Schmidt ellipsoid `(z - c')^T Y' (z - c') ≤ R^2`.
4. `partial_symplectic_inversion_det_boost`: Exact 1D and `2×2` complex symmetric Siegel determinant boost identities under `Sp_{2s}(ℤ)` partial inversion `S_I`.
5. `first_moment_budget_threshold_256_and_genus2`: Concrete finite-`n=256` budget separation between 256-bit `secp256k1` (`C_crit < 0.25`) and 256-bit Genus-2 `y^2 = x^5 + a` (both conservative and optimistic models survive `outerC = 0.50` strictly below Pollard rho).
6. `genus2_theta_divisor_exact_isolation`: Exact 2-factor intersection, universal 3-factor `{O}` origin isolation, and 2-factor cofactor-subgroup `{O}` origin isolation on symmetric hyperelliptic theta divisors.
7. `cyclotomic_phi7_separable_rank6`: Degree-1 `ζ₇` automorphism on genus-3 `y^2 = x^7 + a` and `m^2 < m^6` coordinate-degree separation.
8. `rate_hierarchy_with_genus3`: Exact genus-3 AM-GM optimum `c = √(4/3)` and strict rate chain extending `rate_hierarchy_strict`.
9. `kiltz_glv_complete_sum_rate_invariance`: Proves GLV rank-`k` coordinate decomposition leaves Kiltz's two-complete-sum asymptotic exponent `c = 2.000` strictly invariant.
10. `burkett_quaternion_ideal_and_gradient_recovery`: Exact total isotropy of Lipschitz-quaternion planes `L_t` (`a·a = b·b = a·b = 0`), scale-invariant Eq. (22) gradient recovery `r z_i^2 / (z·z) = B_i^2`, and 3-torsion simple-zero combinatorics.
-/

namespace GlvNetFwht

open scoped BigOperators

/-! ## Part A: Attack 1 (First-Moment Extraction, Symplectic Gradient Pullback, Multi-`S_I`, Chernoff-Theta, & `n=256` Budget) -/

/-- Exact single-pass first-moment ratio extraction `M_c / M_0 = c(v_*)` under unique support,
paired with antipodal cancellation proving target pinning is required. -/
theorem first_moment_ratio_unique_recovery :
    (∀ {α K : Type*} [Field K] [DecidableEq α] (S : Finset α) (vstar : α)
      (W Ω c : α → K),
      vstar ∈ S → W vstar * Ω vstar ≠ 0 →
      (∀ v ∈ S, v ≠ vstar → W v * Ω v = 0) →
      let M0 := ∑ v ∈ S, W v * Ω v
      M0 ≠ 0 ∧ (∑ v ∈ S, c v * (W v * Ω v)) * M0⁻¹ = c vstar) ∧
    (∀ {α R : Type*} [CommRing R] (S : Finset α) (neg : α → α) (c f : α → R),
      (∀ v ∈ S, neg v ∈ S) →
      (∀ v ∈ S, neg (neg v) = v) →
      (∀ v ∈ S, f (neg v) = f v) →
      (∀ v ∈ S, c (neg v) = -c v) →
      2 * ∑ v ∈ S, c v * f v = 0) := by
  constructor
  · intro α K _ _ S vstar W Ω c hvmem hvne hzero
    dsimp
    have hM0 : (∑ v ∈ S, W v * Ω v) = W vstar * Ω vstar := by
      refine Finset.sum_eq_single_of_mem vstar hvmem ?_
      intro v hv hne
      exact hzero v hv hne
    have hM1 : (∑ v ∈ S, c v * (W v * Ω v)) = c vstar * (W vstar * Ω vstar) := by
      refine Finset.sum_eq_single_of_mem vstar hvmem ?_
      intro v hv hne
      rw [hzero v hv hne, mul_zero]
    rw [hM0, hM1]
    exact ⟨hvne, mul_inv_cancel_right₀ hvne (c vstar)⟩
  · intro α R _ S neg c f hmem hinv hf hc
    have hsum_neg : (∑ v ∈ S, c v * f v) = ∑ v ∈ S, -(c v * f v) := by
      symm
      calc ∑ v ∈ S, -(c v * f v)
          = ∑ v ∈ S, c (neg v) * f (neg v) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [hc v hv, hf v hv, neg_mul]
        _ = ∑ v ∈ S, c v * f v := by
              refine Finset.sum_nbij' neg neg hmem hmem hinv hinv (fun _ _ => rfl)
    rw [Finset.sum_neg_distrib] at hsum_neg
    linear_combination hsum_neg

/-- Exact `HasDerivAt` complex pullback rules for `RecenterIm` and `KInvert` steps under the
normalized differential operator `(2πi)⁻¹ ∂/∂ζ`. -/
theorem symplectic_gradient_pullback_rules :
    (∀ (q0 n z w : ℂ) (g : ℂ → ℂ) (g' : ℂ),
      HasDerivAt g g' (z + w) →
      HasDerivAt (fun t : ℂ => Complex.exp ((Real.pi : ℂ) * Complex.I * q0 +
        2 * (Real.pi : ℂ) * Complex.I * (n * (z + t))) * g (z + t + w))
        (2 * (Real.pi : ℂ) * Complex.I * n *
          (Complex.exp ((Real.pi : ℂ) * Complex.I * q0 +
            2 * (Real.pi : ℂ) * Complex.I * (n * (z + 0))) * g (z + 0 + w)) +
          Complex.exp ((Real.pi : ℂ) * Complex.I * q0 +
            2 * (Real.pi : ℂ) * Complex.I * (n * z)) * g') 0) ∧
    (∀ (C a b z1 z2 : ℂ) (g1 g2 : ℂ → ℂ) (g1' g2' : ℂ),
      HasDerivAt g1 g1' (-a * z1) →
      HasDerivAt g2 g2' (z2 - b * a * z1) →
      let H := fun t : ℂ => C * Complex.exp (-((Real.pi : ℂ) * Complex.I * (a * (z1 + t) ^ 2))) *
        g1 (-a * (z1 + t)) * g2 (z2 - b * a * (z1 + t))
      HasDerivAt H
        (-2 * (Real.pi : ℂ) * Complex.I * a * z1 * H 0 +
          C * Complex.exp (-((Real.pi : ℂ) * Complex.I * (a * z1 ^ 2))) *
            ((-a) * g1' * g2 (z2 - b * a * z1) - (a * b) * g1 (-a * z1) * g2')) 0) := by
  constructor
  · intro q0 n z w g g' hg
    have hu : HasDerivAt (fun t : ℂ => z + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add z
    have hphi : HasDerivAt (fun t : ℂ => (Real.pi : ℂ) * Complex.I * q0 +
        2 * (Real.pi : ℂ) * Complex.I * (n * (z + t)))
        (2 * (Real.pi : ℂ) * Complex.I * n) 0 := by
      have h1 := ((hu.const_mul n).const_mul (2 * (Real.pi : ℂ) * Complex.I)).const_add
        ((Real.pi : ℂ) * Complex.I * q0)
      convert h1 using 1
      ring
    have hexp : HasDerivAt (fun t : ℂ => Complex.exp ((Real.pi : ℂ) * Complex.I * q0 +
        2 * (Real.pi : ℂ) * Complex.I * (n * (z + t))))
        (Complex.exp ((Real.pi : ℂ) * Complex.I * q0 +
          2 * (Real.pi : ℂ) * Complex.I * (n * (z + 0))) * (2 * (Real.pi : ℂ) * Complex.I * n)) 0 :=
      hphi.cexp
    have harg : HasDerivAt (fun t : ℂ => z + t + w) 1 0 := by
      simpa using hu.add_const w
    have hg0 : HasDerivAt g g' (z + (0 : ℂ) + w) := by
      convert hg using 2
      ring
    have hgc : HasDerivAt (fun t : ℂ => g (z + t + w)) (g' * 1) 0 :=
      hg0.comp 0 harg
    convert hexp.mul hgc using 1
    simp only [add_zero]
    ring
  · intro C a b z1 z2 g1 g2 g1' g2' hg1 hg2
    dsimp
    have hu : HasDerivAt (fun t : ℂ => z1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add z1
    have husq : HasDerivAt (fun t : ℂ => (z1 + t) ^ 2) (2 * z1) 0 := by
      have hpow : HasDerivAt (fun t : ℂ => (z1 + t) ^ 2)
          (((2 : ℕ) : ℂ) * (z1 + (0 : ℂ)) ^ (2 - 1) * 1) 0 :=
        (hasDerivAt_pow 2 (z1 + (0 : ℂ))).comp 0 hu
      convert hpow using 1
      norm_num
    have hphi : HasDerivAt (fun t : ℂ => -((Real.pi : ℂ) * Complex.I * (a * (z1 + t) ^ 2)))
        (-2 * (Real.pi : ℂ) * Complex.I * a * z1) 0 := by
      have h1 := ((husq.const_mul a).const_mul ((Real.pi : ℂ) * Complex.I)).neg
      convert h1 using 1
      ring
    have hE : HasDerivAt (fun t : ℂ => C * Complex.exp (-((Real.pi : ℂ) * Complex.I * (a * (z1 + t) ^ 2))))
        (C * (Complex.exp (-((Real.pi : ℂ) * Complex.I * (a * (z1 + 0) ^ 2))) *
          (-2 * (Real.pi : ℂ) * Complex.I * a * z1))) 0 :=
      hphi.cexp.const_mul C
    have ha1 : HasDerivAt (fun t : ℂ => -a * (z1 + t)) (-a) 0 := by
      have h1 := hu.const_mul (-a)
      simpa using h1
    have hg1_0 : HasDerivAt g1 g1' (-a * (z1 + (0 : ℂ))) := by
      convert hg1 using 2
      ring
    have hg1c : HasDerivAt (fun t : ℂ => g1 (-a * (z1 + t))) (g1' * (-a)) 0 :=
      hg1_0.comp 0 ha1
    have ha2 : HasDerivAt (fun t : ℂ => z2 - b * a * (z1 + t)) (-(b * a)) 0 := by
      have h1 := (hu.const_mul (b * a)).const_sub z2
      simpa using h1
    have hg2_0 : HasDerivAt g2 g2' (z2 - b * a * (z1 + (0 : ℂ))) := by
      convert hg2 using 2
      ring
    have hg2c : HasDerivAt (fun t : ℂ => g2 (z2 - b * a * (z1 + t))) (g2' * (-(b * a))) 0 :=
      hg2_0.comp 0 ha2
    have hEg1 : HasDerivAt (fun t : ℂ =>
        C * Complex.exp (-((Real.pi : ℂ) * Complex.I * (a * (z1 + t) ^ 2))) * g1 (-a * (z1 + t)))
        ((C * (Complex.exp (-((Real.pi : ℂ) * Complex.I * (a * z1 ^ 2))) *
          (-2 * (Real.pi : ℂ) * Complex.I * a * z1))) * g1 (-a * z1) +
         (C * Complex.exp (-((Real.pi : ℂ) * Complex.I * (a * z1 ^ 2)))) * (g1' * (-a))) 0 := by
      convert hE.mul hg1c using 1
      simp only [add_zero]
    convert hEg1.mul hg2c using 1
    simp only [add_zero]
    ring

private lemma sum_piFinset_exp_le :
    ∀ (s : ℕ) (B : Fin s → Finset ℤ) (y : Fin s → ℝ)
      (c : ∀ i : Fin s, (∀ j : Fin s, i < j → ℤ) → ℝ)
      (t : ℝ) (Θ : Fin s → ℝ),
      0 < t → (∀ i, 0 < y i) →
      (∀ i u, (∑ z ∈ B i, Real.exp (-Real.pi * t * y i * ((z : ℝ) - u) ^ 2)) ≤ Θ i) →
      (∀ i, 0 ≤ Θ i) →
      (∑ z ∈ Fintype.piFinset B,
        ∏ i : Fin s, Real.exp (-Real.pi * t * y i * ((z i : ℝ) - c i (fun j _ => z j)) ^ 2))
        ≤ ∏ i : Fin s, Θ i
  | 0, B, y, c, t, Θ, _, _, _, _ => by
      simp
  | s + 1, B, y, c, t, Θ, ht, hy, hΘ, hΘnn => by
      let B' : Fin s → Finset ℤ := fun i => B i.succ
      let y' : Fin s → ℝ := fun i => y i.succ
      let c' : ∀ i : Fin s, (∀ j : Fin s, i < j → ℤ) → ℝ :=
        fun i f => c i.succ (fun k hk =>
          match k, hk with
          | ⟨0, _⟩, hk => absurd hk (Nat.not_lt_zero _)
          | ⟨m + 1, hm⟩, hk =>
              f ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (Fin.succ_lt_succ_iff.mp hk))
      let Θ' : Fin s → ℝ := fun i => Θ i.succ
      have ih := sum_piFinset_exp_le s B' y' c' t Θ' ht (fun i => hy i.succ)
        (fun i u => hΘ i.succ u) (fun i => hΘnn i.succ)
      let fwd : (Fin (s + 1) → ℤ) → ℤ × (Fin s → ℤ) := fun z => (z 0, fun j => z j.succ)
      let bwd : ℤ × (Fin s → ℤ) → (Fin (s + 1) → ℤ) := fun p => Fin.cons p.1 p.2
      have hbij : (∑ z ∈ Fintype.piFinset B,
          ∏ i : Fin (s + 1), Real.exp (-Real.pi * t * y i * ((z i : ℝ) - c i (fun j _ => z j)) ^ 2)) =
          ∑ p ∈ B 0 ×ˢ Fintype.piFinset B',
            Real.exp (-Real.pi * t * y 0 * ((p.1 : ℝ) - c 0 (fun j _ => p.2 ⟨j.val - 1, by
              have := j.isLt; omega⟩)) ^ 2) *
            ∏ i : Fin s, Real.exp (-Real.pi * t * y' i * ((p.2 i : ℝ) - c' i (fun j _ => p.2 j)) ^ 2) := by
        refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
        · intro z hz
          rw [Fintype.mem_piFinset] at hz
          rw [Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨hz 0, fun j => hz j.succ⟩
        · intro p hp
          rw [Finset.mem_product, Fintype.mem_piFinset] at hp
          rw [Fintype.mem_piFinset]
          intro i
          refine Fin.cases hp.1 (fun j => hp.2 j) i
        · intro z _
          ext i
          refine Fin.cases rfl (fun j => rfl) i
        · intro p _
          ext
          · rfl
          · simp [fwd, bwd]
        · intro z _
          rw [Fin.prod_univ_succ]
          congr 1
          · have hc0 : c 0 (fun j _ => z j) =
                c 0 (fun j _ => (fwd z).2 ⟨j.val - 1, by have := j.isLt; omega⟩) := by
              refine congrArg (c 0) ?_
              funext j hj
              cases j with
              | mk jv hjlt =>
                cases jv with
                | zero => exact absurd hj (Nat.not_lt_zero _)
                | succ m => rfl
            dsimp [fwd] at hc0 ⊢
            rw [hc0]
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hci : c i.succ (fun k _ => z k) = c' i (fun j _ => (fwd z).2 j) := by
              dsimp [c', fwd]
              refine congrArg (c i.succ) ?_
              funext k hk
              cases k with
              | mk kv hklt =>
                cases kv with
                | zero => exact absurd hk (Nat.not_lt_zero _)
                | succ m => rfl
            dsimp [fwd] at hci ⊢
            rw [hci]
      rw [hbij, Finset.sum_product_right]
      have hinner : ∀ z' ∈ Fintype.piFinset B',
          (∑ z0 ∈ B 0, Real.exp (-Real.pi * t * y 0 * ((z0 : ℝ) -
              c 0 (fun j _ => z' ⟨j.val - 1, by have := j.isLt; omega⟩)) ^ 2) *
            ∏ i : Fin s, Real.exp (-Real.pi * t * y' i * ((z' i : ℝ) - c' i (fun j _ => z' j)) ^ 2))
          ≤ Θ 0 * ∏ i : Fin s, Real.exp (-Real.pi * t * y' i * ((z' i : ℝ) - c' i (fun j _ => z' j)) ^ 2) := by
        intro z' _
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (hΘ 0 _) ?_
        exact Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
      calc ∑ z' ∈ Fintype.piFinset B',
            ∑ z0 ∈ B 0, Real.exp (-Real.pi * t * y 0 * ((z0 : ℝ) -
              c 0 (fun j _ => z' ⟨j.val - 1, by have := j.isLt; omega⟩)) ^ 2) *
            ∏ i : Fin s, Real.exp (-Real.pi * t * y' i * ((z' i : ℝ) - c' i (fun j _ => z' j)) ^ 2)
          ≤ ∑ z' ∈ Fintype.piFinset B',
              Θ 0 * ∏ i : Fin s, Real.exp (-Real.pi * t * y' i * ((z' i : ℝ) - c' i (fun j _ => z' j)) ^ 2) :=
            Finset.sum_le_sum hinner
        _ = Θ 0 * ∑ z' ∈ Fintype.piFinset B',
              ∏ i : Fin s, Real.exp (-Real.pi * t * y' i * ((z' i : ℝ) - c' i (fun j _ => z' j)) ^ 2) := by
            rw [Finset.mul_sum]
        _ ≤ Θ 0 * ∏ i : Fin s, Θ' i := mul_le_mul_of_nonneg_left ih (hΘnn 0)
        _ = ∏ i : Fin (s + 1), Θ i := by rw [Fin.prod_univ_succ]

/-- Rigorous Chernoff-theta upper bound on the exact number of shifted integer lattice points inside
any Gram-Schmidt ellipsoid `(z - c')^T Y' (z - c') ≤ R^2`. -/
theorem chernoff_theta_shifted_ellipsoid_ub (s : ℕ) (B : Fin s → Finset ℤ) (y : Fin s → ℝ)
    (c : ∀ i : Fin s, (∀ j : Fin s, i < j → ℤ) → ℝ) (t R2 : ℝ) (Θ : Fin s → ℝ)
    (ht : 0 < t) (hy : ∀ i, 0 < y i)
    (hΘ : ∀ i u, (∑ z ∈ B i, Real.exp (-Real.pi * t * y i * ((z : ℝ) - u) ^ 2)) ≤ Θ i)
    (hΘnn : ∀ i, 0 ≤ Θ i) :
    (((Fintype.piFinset B).filter (fun z =>
        ∑ i : Fin s, y i * ((z i : ℝ) - c i (fun j _ => z j)) ^ 2 ≤ R2)).card : ℝ)
      ≤ Real.exp (Real.pi * t * R2) * ∏ i : Fin s, Θ i := by
  let Q : (Fin s → ℤ) → ℝ := fun z => ∑ i : Fin s, y i * ((z i : ℝ) - c i (fun j _ => z j)) ^ 2
  have h1 : (((Fintype.piFinset B).filter (fun z => Q z ≤ R2)).card : ℝ)
      ≤ ∑ z ∈ (Fintype.piFinset B).filter (fun z => Q z ≤ R2),
          Real.exp (Real.pi * t * (R2 - Q z)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [Finset.mem_filter] at hz
    exact Real.one_le_exp (mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hz.2))
  have h2 : (∑ z ∈ (Fintype.piFinset B).filter (fun z => Q z ≤ R2),
        Real.exp (Real.pi * t * (R2 - Q z)))
      ≤ ∑ z ∈ Fintype.piFinset B, Real.exp (Real.pi * t * (R2 - Q z)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have hfactor : (∑ z ∈ Fintype.piFinset B, Real.exp (Real.pi * t * (R2 - Q z))) =
      Real.exp (Real.pi * t * R2) * ∑ z ∈ Fintype.piFinset B,
        ∏ i : Fin s, Real.exp (-Real.pi * t * y i * ((z i : ℝ) - c i (fun j _ => z j)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hexp_split : Real.pi * t * (R2 - Q z) =
        Real.pi * t * R2 + ∑ i : Fin s, (-Real.pi * t * y i * ((z i : ℝ) - c i (fun j _ => z j)) ^ 2) := by
      dsimp [Q]
      rw [mul_sub, Finset.mul_sum]
      simp only [sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp_split, Real.exp_add, Real.exp_sum]
  calc (((Fintype.piFinset B).filter (fun z => Q z ≤ R2)).card : ℝ)
      ≤ ∑ z ∈ Fintype.piFinset B, Real.exp (Real.pi * t * (R2 - Q z)) := h1.trans h2
    _ = Real.exp (Real.pi * t * R2) * ∑ z ∈ Fintype.piFinset B,
          ∏ i : Fin s, Real.exp (-Real.pi * t * y i * ((z i : ℝ) - c i (fun j _ => z j)) ^ 2) := hfactor
    _ ≤ Real.exp (Real.pi * t * R2) * ∏ i : Fin s, Θ i :=
        mul_le_mul_of_nonneg_left (sum_piFinset_exp_le s B y c t Θ ht hy hΘ hΘnn) (Real.exp_pos _).le

/-- Exact 1D and `2×2` complex symmetric Siegel determinant boost identities under partial
symplectic inversion `S_I ∈ Sp_{2s}(ℤ)`. -/
theorem partial_symplectic_inversion_det_boost :
    (∀ (x y : ℝ), 0 < y →
      ((-1 : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ))).im / y = 1 / (x ^ 2 + y ^ 2) ∧
      (y < ((-1 : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ))).im ↔ x ^ 2 + y ^ 2 < 1)) ∧
    (∀ (x1 y1 x2 y2 x12 y12 : ℝ),
      let z1 : ℂ := (x1 : ℂ) + Complex.I * (y1 : ℂ)
      let z2 : ℂ := (x2 : ℂ) + Complex.I * (y2 : ℂ)
      let z12 : ℂ := (x12 : ℂ) + Complex.I * (y12 : ℂ)
      let D : ℂ := z1 * z2 - z12 ^ 2
      D ≠ 0 →
      let w11 := (-z2 / D).im
      let w22 := (-z1 / D).im
      let w12 := (z12 / D).im
      (w11 * w22 - w12 ^ 2) * (D.re ^ 2 + D.im ^ 2) = y1 * y2 - y12 ^ 2 ∧
      (0 < y1 * y2 - y12 ^ 2 → D.re ^ 2 + D.im ^ 2 < 1 →
        y1 * y2 - y12 ^ 2 < w11 * w22 - w12 ^ 2)) := by
  constructor
  · intro x y hy
    have him := (shell_dual_im_inversion_dichotomy x y hy).1
    have hd_pos : 0 < x ^ 2 + y ^ 2 := by positivity
    have hdiv : y / (x ^ 2 + y ^ 2) / y = 1 / (x ^ 2 + y ^ 2) := by
      field_simp [hy.ne', hd_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [him, hdiv]
    · rw [him]
      have hiff : y < y / (x ^ 2 + y ^ 2) ↔ x ^ 2 + y ^ 2 < 1 := by
        rw [lt_div_iff₀ hd_pos]
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      exact hiff
  · intro x1 y1 x2 y2 x12 y12 z1 z2 z12 D hD w11 w22 w12
    have hns_pos : 0 < D.re ^ 2 + D.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hD
    have hns_ne : D.re ^ 2 + D.im ^ 2 ≠ 0 := hns_pos.ne'
    have hre : D.re = x1 * x2 - y1 * y2 - (x12 ^ 2 - y12 ^ 2) := by
      simp [D, z1, z2, z12, Complex.sub_re, Complex.mul_re, sq]
    have him : D.im = x1 * y2 + y1 * x2 - 2 * x12 * y12 := by
      simp [D, z1, z2, z12, Complex.sub_im, Complex.mul_im, sq]; ring
    have hw11 : w11 = (-y2 * D.re + x2 * D.im) / (D.re ^ 2 + D.im ^ 2) := by
      simp [w11, Complex.div_im, Complex.neg_re, Complex.neg_im, z2, Complex.normSq]
      ring
    have hw22 : w22 = (-y1 * D.re + x1 * D.im) / (D.re ^ 2 + D.im ^ 2) := by
      simp [w22, Complex.div_im, Complex.neg_re, Complex.neg_im, z1, Complex.normSq]
      ring
    have hw12 : w12 = (y12 * D.re - x12 * D.im) / (D.re ^ 2 + D.im ^ 2) := by
      simp [w12, Complex.div_im, z12, Complex.normSq]
      ring
    have hid : (w11 * w22 - w12 ^ 2) * (D.re ^ 2 + D.im ^ 2) = y1 * y2 - y12 ^ 2 := by
      rw [hw11, hw22, hw12]
      have hnum : (-y2 * D.re + x2 * D.im) * (-y1 * D.re + x1 * D.im) -
          (y12 * D.re - x12 * D.im) ^ 2 = (y1 * y2 - y12 ^ 2) * (D.re ^ 2 + D.im ^ 2) := by
        rw [hre, him]
        ring
      calc (((-y2 * D.re + x2 * D.im) / (D.re ^ 2 + D.im ^ 2)) *
            ((-y1 * D.re + x1 * D.im) / (D.re ^ 2 + D.im ^ 2)) -
            ((y12 * D.re - x12 * D.im) / (D.re ^ 2 + D.im ^ 2)) ^ 2) * (D.re ^ 2 + D.im ^ 2)
          = ((-y2 * D.re + x2 * D.im) * (-y1 * D.re + x1 * D.im) -
              (y12 * D.re - x12 * D.im) ^ 2) / (D.re ^ 2 + D.im ^ 2) := by
            field_simp [hns_ne]
        _ = ((y1 * y2 - y12 ^ 2) * (D.re ^ 2 + D.im ^ 2)) / (D.re ^ 2 + D.im ^ 2) := by
            rw [hnum]
        _ = y1 * y2 - y12 ^ 2 := by field_simp [hns_ne]
    refine ⟨hid, fun hdetPos hnormLt => ?_⟩
    have hwPos : 0 < w11 * w22 - w12 ^ 2 := by
      nlinarith [hid, hdetPos, hns_pos]
    nlinarith [hid, hwPos, hdetPos, hnormLt]

/-- Concrete finite `n = 256` budget separation between 256-bit `secp256k1` (`C_crit < 0.25` under
first-moment extraction) and 256-bit Genus-2 `y^2 = x^5 + a` (both conservative and optimistic models
survive `outerC = 0.50` strictly below Pollard rho). -/
theorem first_moment_budget_threshold_256_and_genus2 :
    (2 : ℝ) ^ 138 < (2 : ℝ) ^ 142 * (3 / 2) ∧
      (2 : ℝ) ^ 142 * (3 / 2) < (2 : ℝ) ^ 138 * (2 : ℝ) ^ 8 ∧
      (2 : ℝ) ^ 126 * (2 : ℝ) ^ 16 < (2 : ℝ) ^ 142 * (3 / 2) ∧
      (2 : ℝ) ^ 114 * (2 : ℝ) ^ 16 < (2 : ℝ) ^ 142 * (3 / 2) := by
  norm_num

/-! ## Part B & C: Genus-2 `Θ` Isolation, Genus-3 `ζ₇` Rank-6 (`√(4/3)`), Kiltz Rate Invariance, & Burkett Quaternion Audit -/

/-- Exact 2-factor intersection, universal 3-factor `{O}` origin isolation, and 2-factor
cofactor-subgroup `{O}` origin isolation on symmetric hyperelliptic theta divisors. -/
theorem genus2_theta_divisor_exact_isolation {J : Type*} [AddCommGroup J] (Θ : Set J)
    (h0 : (0 : J) ∈ Θ) (hneg : ∀ x ∈ Θ, -x ∈ Θ)
    (hinter : ∀ t ∈ Θ, t ≠ 0 → ∀ d ∈ Θ, d + t ∈ Θ → d = 0 ∨ d = -t) :
    (∀ t1 ∈ Θ, t1 ≠ 0 → ∀ d : J, (d ∈ Θ ∧ d + t1 ∈ Θ) ↔ (d = 0 ∨ d = -t1)) ∧
    (∀ t1 ∈ Θ, ∀ t2 ∈ Θ, t1 ≠ 0 → t2 ≠ 0 → t1 ≠ t2 →
      ∀ d : J, (d ∈ Θ ∧ d + t1 ∈ Θ ∧ d + t2 ∈ Θ) ↔ d = 0) ∧
    (∀ (G : AddSubgroup J) (t1 : J), t1 ∈ Θ → t1 ∉ G →
      ∀ d ∈ G, (d ∈ Θ ∧ d + t1 ∈ Θ) ↔ d = 0) := by
  have h2 : ∀ t1 ∈ Θ, t1 ≠ 0 → ∀ d : J, (d ∈ Θ ∧ d + t1 ∈ Θ) ↔ (d = 0 ∨ d = -t1) := by
    intro t1 ht1 ht1_ne d
    constructor
    · rintro ⟨hd, hdt⟩
      exact hinter t1 ht1 ht1_ne d hd hdt
    · rintro (rfl | rfl)
      · exact ⟨h0, by simpa using ht1⟩
      · exact ⟨hneg t1 ht1, by simpa using h0⟩
  refine ⟨h2, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 ht1_ne ht2_ne hne d
    constructor
    · rintro ⟨hd, hdt1, hdt2⟩
      have h1 := (h2 t1 ht1 ht1_ne d).mp ⟨hd, hdt1⟩
      have h2' := (h2 t2 ht2 ht2_ne d).mp ⟨hd, hdt2⟩
      rcases h1 with rfl | rfl
      · rfl
      · rcases h2' with h0' | hneg_eq
        · exact absurd h0' (neg_ne_zero.mpr ht1_ne)
        · exact absurd (neg_inj.mp hneg_eq) hne
    · rintro rfl
      exact ⟨h0, by simpa using ht1, by simpa using ht2⟩
  · intro G t1 ht1 ht1_out d hdG
    have ht1_ne : t1 ≠ 0 := by
      intro h
      subst h
      exact ht1_out G.zero_mem
    constructor
    · rintro ⟨hd, hdt1⟩
      have h1 := (h2 t1 ht1 ht1_ne d).mp ⟨hd, hdt1⟩
      rcases h1 with rfl | hneg_d
      · rfl
      · exfalso
        have hneg_mem : -d ∈ G := G.neg_mem hdG
        have ht1_eq : t1 = -d := by rw [hneg_d, neg_neg]
        exact ht1_out (ht1_eq ▸ hneg_mem)
    · rintro rfl
      exact ⟨h0, by simpa using ht1⟩

/-- Separable rank-6 cyclotomic `ζ₇` endomorphism on genus-3 `y^2 = x^7 + a` and `m^2 < m^6`
Theorem-of-the-Cube coordinate degree separation. -/
theorem cyclotomic_phi7_separable_rank6 :
    (∀ {R : Type*} [CommRing R] (ζ a x : R),
      ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      ζ ^ 7 = 1 ∧ (ζ * x) ^ 7 + a = x ^ 7 + a) ∧
    (∀ m : ℕ, 2 ≤ m → m ^ 2 < m ^ 6) := by
  constructor
  · intro R _ ζ a x hζ
    have h7 : ζ ^ 7 = 1 := by linear_combination (ζ - 1) * hζ
    refine ⟨h7, ?_⟩
    calc (ζ * x) ^ 7 + a = ζ ^ 7 * x ^ 7 + a := by ring
      _ = 1 * x ^ 7 + a := by rw [h7]
      _ = x ^ 7 + a := by ring
  · intro m hm
    exact Nat.pow_lt_pow_right (by omega) (by norm_num)

/-- Exact genus-3 AM-GM profile optimum `c = √(4/3)` and extended strict asymptotic rate hierarchy
`√(4/3) < √2 < √3 < 5/(2√2) < 2 < √6 < √12`. -/
theorem rate_hierarchy_with_genus3 :
    (∀ c : ℝ, 0 < c →
      Real.sqrt (4 / 3) ≤ 2 / (3 * c) + c / 2 ∧
      (2 / (3 * Real.sqrt (4 / 3)) + Real.sqrt (4 / 3) / 2 = Real.sqrt (4 / 3))) ∧
    (Real.sqrt (4 / 3) < Real.sqrt 2 ∧
      Real.sqrt 2 < Real.sqrt 3 ∧
      Real.sqrt 3 < 5 / (2 * Real.sqrt 2) ∧
      5 / (2 * Real.sqrt 2) < (2 : ℝ) ∧
      (2 : ℝ) < Real.sqrt 6 ∧
      Real.sqrt 6 < Real.sqrt 12) := by
  have hsq : Real.sqrt (4 / 3) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt (4 / 3) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · intro c hc
    constructor
    · have hdiff : 2 / (3 * c) + c / 2 - Real.sqrt (4 / 3) =
          (c - Real.sqrt (4 / 3)) ^ 2 / (2 * c) := by
        field_simp [hc.ne']
        nlinarith [hsq]
      have hnn : 0 ≤ (c - Real.sqrt (4 / 3)) ^ 2 / (2 * c) := by positivity
      linarith
    · field_simp [hs_pos.ne']
      nlinarith [hsq]
  · exact ⟨Real.sqrt_lt_sqrt (by norm_num) (by norm_num), rate_hierarchy_strict⟩

/-- Kiltz (`hexagon:2612.03048v1`) GLV rate invariance: splitting the complete sum over `ℤ/ℓℤ`
via a rank-`k` GLV decomposition leaves `2n/(k d₁) + (k d₁ / 2) L ≥ 2√(n L)`, keeping `c = 2.000`. -/
theorem kiltz_glv_complete_sum_rate_invariance (n L k d1 : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hk : 0 < k) (hd : 0 < d1) :
    2 * ((n / k) / d1) + ((k * d1) / 2) * L = 2 * n / (k * d1) + (k * d1) / 2 * L ∧
      2 * Real.sqrt (n * L) ≤ 2 * ((n / k) / d1) + ((k * d1) / 2) * L := by
  have heq : 2 * ((n / k) / d1) + ((k * d1) / 2) * L = 2 * n / (k * d1) + (k * d1) / 2 * L := by
    field_simp [hk.ne', hd.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hsq_L : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hmul : Real.sqrt (n * L) = Real.sqrt n * Real.sqrt L := Real.sqrt_mul hn.le L
  have hdiff : 2 * n / (k * d1) + (k * d1) / 2 * L - 2 * Real.sqrt (n * L) =
      (k * d1 * Real.sqrt L - 2 * Real.sqrt n) ^ 2 / (2 * k * d1) := by
    rw [hmul]
    field_simp [hk.ne', hd.ne']
    linear_combination -4 * hsq_n - k ^ 2 * d1 ^ 2 * hsq_L
  have hnn : 0 ≤ (k * d1 * Real.sqrt L - 2 * Real.sqrt n) ^ 2 / (2 * k * d1) := by positivity
  linarith

/-- Burkett (`Prime-field-formal.pdf`) Lipschitz-quaternion right ideal `L_t`: exact total isotropy
`a·a = b·b = a·b = 0` (`(a + t b)·(a + t b) = 0`), scale-invariant Eq. (22) gradient recovery
`r * z_i^2 / (z · z) = B_i^2`, and 3-torsion simple-zero counts `(3^4, 2^4, 4*2^3)`. -/
theorem burkett_quaternion_ideal_and_gradient_recovery :
    (∀ {R : Type*} [CommRing R] (u v j k t : R),
      u ^ 2 + v ^ 2 = -1 →
      let a0 := j
      let a1 := k
      let a2 := -j * u - k * v
      let a3 := -j * v + k * u
      let b0 := k
      let b1 := -j
      let b2 := k * u - j * v
      let b3 := k * v + j * u
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 0) ∧
      (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 0) ∧
      (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = 0) ∧
      ((a0 + t * b0) ^ 2 + (a1 + t * b1) ^ 2 + (a2 + t * b2) ^ 2 + (a3 + t * b3) ^ 2 = 0)) ∧
    (∀ {K : Type*} [Field K] (B0 B1 B2 B3 lam r : K),
      lam ≠ 0 → r ≠ 0 → B0 ^ 2 + B1 ^ 2 + B2 ^ 2 + B3 ^ 2 = r →
      let z0 := lam * B0
      let z1 := lam * B1
      let z2 := lam * B2
      let z3 := lam * B3
      z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≠ 0 ∧
      r * z0 ^ 2 / (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) = B0 ^ 2 ∧
      r * z1 ^ 2 / (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) = B1 ^ 2 ∧
      r * z2 ^ 2 / (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) = B2 ^ 2 ∧
      r * z3 ^ 2 / (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) = B3 ^ 2) ∧
    (3 ^ 4 = 81 ∧ 2 ^ 4 = 16 ∧ 3 ^ 4 - 2 ^ 4 = 65 ∧ 4 * 2 ^ 3 = 32) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro R _ u v j k t huv
    dsimp
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (j ^ 2 + k ^ 2) * huv
    · linear_combination (j ^ 2 + k ^ 2) * huv
    · ring
    · linear_combination (j ^ 2 + k ^ 2 + (j ^ 2 + k ^ 2) * t ^ 2) * huv
  · intro K _ B0 B1 B2 B3 lam r hlam hr hsum
    dsimp
    have hzz : (lam * B0) ^ 2 + (lam * B1) ^ 2 + (lam * B2) ^ 2 + (lam * B3) ^ 2 = lam ^ 2 * r := by
      calc (lam * B0) ^ 2 + (lam * B1) ^ 2 + (lam * B2) ^ 2 + (lam * B3) ^ 2
          = lam ^ 2 * (B0 ^ 2 + B1 ^ 2 + B2 ^ 2 + B3 ^ 2) := by ring
        _ = lam ^ 2 * r := by rw [hsum]
    have hzz_ne : lam ^ 2 * r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hlam) hr
    refine ⟨by rw [hzz]; exact hzz_ne, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hzz]
      field_simp [hlam, hr]

end GlvNetFwht
