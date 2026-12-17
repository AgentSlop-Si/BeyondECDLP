import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import GlvNetFwht.AlgebraicFusions

/-!
# Track 3A (Hybrid Witt-Dual-FWHT Ladder): Exact Collapse & Duality Identities

This module formalizes the exact algebraic, congruence, and scaling identities backing the
Hybrid Witt-Coset + Gauss-Dual + RNS-CRT FWHT Doubling Ladder (`Exp7_HybridWittLadder.cs`):

1. **Integer even-diagonal preservation & Witt coset elimination:**
   - `quadForm_even_diag_even`: Symmetric even-diagonal integer quadratic forms are always even (`2 ∣ vᵀ H v`).
   - `congruence_preserves_even_diag`: Congruence `Uᵀ H U` preserves symmetry and even diagonal entries.
   - `witt_coset_quadratic_eliminated`: Writing `y = c_y + m v` makes `(H₂₂ y, y) ≡ (H₂₂ c_y, c_y) (mod 2m)`,
     collapsing the remaining `(s - r)`-dimensional quadratic phase identically on every coset.
   - `witt_dual_shift_invariance`: Shifting `k` by `H₁₂ v` cancels the `v`-dependence of `(1/m) H₁₂ y`.
   - `witt_cross_phase_affine_in_v`: The Schur cross phase `(η - k)ᵀ (a₁ - M (c_y + m v - a₂))` is purely affine in `v`.
2. **Smooth 2-adic outer peeling & Gauss-sum duality:**
   - `outer_split_two_adic_cancel`: `t` outer parity splits (`4^t`) cancel `(2 * 2^(2t))` quadratic denominators.
   - `gauss_duality_self_dual_min`: `min (1 / √D) (m^s √D) ≤ m^(s/2)` with self-dual peak at `D = m^(-s)`.
   - `witt_beats_exp2_iff`: `(2 m)^r < (2^3)^(2 r) ↔ m ≤ 31` for `r ≥ 1`.
3. **Complex Rank-`r` XOR-Convolution:**
   - `complex_doubling_xor_conv`: Exact `ℂ`-valued FWHT XOR-convolution factorization for linear-phase doubling.
-/

namespace GlvNetFwht

open scoped BigOperators Matrix

/-! ## 1. Even-Diagonal Congruence & Witt Coset Elimination -/

/-- Integer quadratic form `vᵀ H v = ∑ i, ∑ j, v i * H i j * v j`. -/
def quadFormInt {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ) (v : Fin s → ℤ) : ℤ :=
  ∑ i : Fin s, ∑ j : Fin s, v i * H i j * v j

/-- A symmetric integer matrix with even diagonal always produces even quadratic form values `2 ∣ vᵀ H v`. -/
theorem quadForm_even_diag_even {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ)
    (hSym : H.IsSymm) (hEven : ∀ i : Fin s, (2 : ℤ) ∣ H i i) (v : Fin s → ℤ) :
    (2 : ℤ) ∣ quadFormInt H v := by
  let f : Fin s → Fin s → ℤ := fun i j => v i * H i j * v j
  have hfsym : ∀ i j : Fin s, f j i = f i j := by
    intro i j
    have hji : H j i = H i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSym i) j
    dsimp [f]
    rw [hji]
    ring
  have hpoint : ∀ i j : Fin s,
      f i j = (if i = j then f i j else 0) +
              (if i < j then f i j else 0) +
              (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, not_lt_of_gt hij]
    · simp
    · simp [hji, hji.ne', not_lt_of_gt hji]
  have hsum : quadFormInt H v =
      (∑ i : Fin s, f i i) + 2 * (∑ i : Fin s, ∑ j : Fin s, if i < j then f i j else 0) := by
    unfold quadFormInt
    change ∑ i : Fin s, ∑ j : Fin s, f i j = _
    have hsep : ∑ i : Fin s, ∑ j : Fin s, f i j =
        (∑ i : Fin s, ∑ j : Fin s, if i = j then f i j else 0) +
        (∑ i : Fin s, ∑ j : Fin s, if i < j then f i j else 0) +
        (∑ i : Fin s, ∑ j : Fin s, if j < i then f i j else 0) := by
      have h1 : ∀ i : Fin s, ∑ j : Fin s, f i j =
          (∑ j : Fin s, if i = j then f i j else 0) +
          (∑ j : Fin s, if i < j then f i j else 0) +
          (∑ j : Fin s, if j < i then f i j else 0) := fun i => by
        calc ∑ j : Fin s, f i j
            = ∑ j : Fin s, ((if i = j then f i j else 0) +
                (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
                Finset.sum_congr rfl fun j _ => hpoint i j
          _ = ∑ j : Fin s, ((if i = j then f i j else 0) + (if i < j then f i j else 0)) +
                ∑ j : Fin s, (if j < i then f i j else 0) := Finset.sum_add_distrib
          _ = (∑ j : Fin s, if i = j then f i j else 0) +
                (∑ j : Fin s, if i < j then f i j else 0) +
                (∑ j : Fin s, if j < i then f i j else 0) := by
                rw [Finset.sum_add_distrib]
      calc ∑ i : Fin s, ∑ j : Fin s, f i j
          = ∑ i : Fin s, ((∑ j : Fin s, if i = j then f i j else 0) +
              (∑ j : Fin s, if i < j then f i j else 0) +
              (∑ j : Fin s, if j < i then f i j else 0)) :=
              Finset.sum_congr rfl fun i _ => h1 i
        _ = (∑ i : Fin s, ∑ j : Fin s, if i = j then f i j else 0) +
              (∑ i : Fin s, ∑ j : Fin s, if i < j then f i j else 0) +
              (∑ i : Fin s, ∑ j : Fin s, if j < i then f i j else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin s, ∑ j : Fin s, (if i = j then f i j else 0) = ∑ i : Fin s, f i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hswap : ∑ i : Fin s, ∑ j : Fin s, (if j < i then f i j else 0) =
        ∑ i : Fin s, ∑ j : Fin s, (if i < j then f i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hfsym]
    rw [hsep, hdiag, hswap]
    ring
  rw [hsum]
  refine dvd_add ?_ (dvd_mul_right 2 _)
  refine Finset.dvd_sum fun i _ => ?_
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hEven i) _) _

/-- Congruence `Uᵀ * H * U` preserves symmetry and even diagonal entries. -/
theorem congruence_preserves_even_diag {s k : ℕ} (H : Matrix (Fin s) (Fin s) ℤ)
    (hSym : H.IsSymm) (hEven : ∀ i : Fin s, (2 : ℤ) ∣ H i i)
    (U : Matrix (Fin s) (Fin k) ℤ) :
    (Uᵀ * H * U).IsSymm ∧ ∀ a : Fin k, (2 : ℤ) ∣ (Uᵀ * H * U) a a := by
  constructor
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSym.eq,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  · intro a
    have hdiag : (Uᵀ * H * U) a a = quadFormInt H (fun i => U i a) := by
      unfold quadFormInt
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hdiag]
    exact quadForm_even_diag_even H hSym hEven (fun i => U i a)

/-- Witt coset elimination: splitting `y = c_y + m v` removes all `v`-quadratic dependence mod `2m`. -/
theorem witt_coset_quadratic_eliminated {r : ℕ} (H22 : Matrix (Fin r) (Fin r) ℤ)
    (hSym : H22.IsSymm) (hEven : ∀ i : Fin r, (2 : ℤ) ∣ H22 i i)
    (m : ℤ) (cy v : Fin r → ℤ) :
    (2 * m) ∣ (quadFormInt H22 (fun i => cy i + m * v i) - quadFormInt H22 cy) := by
  rcases quadForm_even_diag_even H22 hSym hEven v with ⟨q, hq⟩
  let S : ℤ := ∑ i : Fin r, ∑ j : Fin r, v i * H22 i j * cy j
  have hcross : ∑ i : Fin r, ∑ j : Fin r, cy i * H22 i j * v j = S := by
    dsimp [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : H22 i j = H22 j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSym j) i
    rw [hij]
    ring
  have hdiff : quadFormInt H22 (fun i => cy i + m * v i) - quadFormInt H22 cy =
      (2 * m) * (S + m * q) := by
    have hexp : quadFormInt H22 (fun i => cy i + m * v i) =
        quadFormInt H22 cy +
          m * (∑ i : Fin r, ∑ j : Fin r, v i * H22 i j * cy j) +
          m * (∑ i : Fin r, ∑ j : Fin r, cy i * H22 i j * v j) +
          m * m * quadFormInt H22 v := by
      unfold quadFormInt
      have hterm : ∀ i j : Fin r,
          (cy i + m * v i) * H22 i j * (cy j + m * v j) =
            cy i * H22 i j * cy j +
            m * (v i * H22 i j * cy j) +
            m * (cy i * H22 i j * v j) +
            m * m * (v i * H22 i j * v j) := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hcross, hq]
    dsimp [S]
    ring
  rw [hdiff]
  exact dvd_mul_right (2 * m) (S + m * q)

/-- Shifting the dual index `k` by `H₁₂ *ᵥ v` eliminates `v` from the Witt dual offset. -/
theorem witt_dual_shift_invariance {r sRest : ℕ} (m : ℝ) (hm : m ≠ 0)
    (H12 : Matrix (Fin r) (Fin sRest) ℝ) (k L1 : Fin r → ℝ) (cy v : Fin sRest → ℝ) :
    (fun i => (k i + (H12 *ᵥ v) i) - (1 / m) * (H12 *ᵥ (cy + m • v)) i - L1 i) =
      (fun i => k i - (1 / m) * (H12 *ᵥ cy) i - L1 i) := by
  ext i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hm]
  ring

/-- The Schur cross-coupling inner product `(η - k)ᵀ (a₁ - M (c_y + m v - a₂))` is purely affine in `v`. -/
theorem witt_cross_phase_affine_in_v {r sRest : ℕ} (m : ℝ)
    (M : Matrix (Fin r) (Fin sRest) ℝ) (ek a1 : Fin r → ℝ) (cy a2 v : Fin sRest → ℝ) :
    dotProduct ek (a1 - M *ᵥ (cy + m • v - a2)) =
      dotProduct ek (a1 - M *ᵥ (cy - a2)) - dotProduct ((m • Mᵀ) *ᵥ ek) v := by
  have hvec : cy + m • v - a2 = (cy - a2) + m • v := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hsub : a1 - (M *ᵥ (cy - a2) + m • (M *ᵥ v)) = (a1 - M *ᵥ (cy - a2)) - m • (M *ᵥ v) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hsub, dotProduct_sub, dotProduct_smul, Matrix.dotProduct_mulVec]
  have hvm : ek ᵥ* M = Mᵀ *ᵥ ek := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
  rw [hvm, Matrix.smul_mulVec, smul_dotProduct]

/-! ## 2. Smooth 2-Adic Outer Peeling, Gauss-Duality Self-Dual Peak, & `m ≤ 31` Threshold -/

/-- `t` outer parity splits (`4^t`) cancel `(2 * 2^(2t))` denominators on even-diagonal symmetric forms. -/
theorem outer_split_two_adic_cancel {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ)
    (hSym : H.IsSymm) (hEven : ∀ i : Fin s, (2 : ℤ) ∣ H i i)
    (t : ℕ) (z : Fin s → ℤ) :
    (2 * (2 : ℤ) ^ (2 * t)) ∣ ((4 : ℤ) ^ t * quadFormInt H z) := by
  rcases quadForm_even_diag_even H hSym hEven z with ⟨q, hq⟩
  have h4 : (4 : ℤ) ^ t = (2 : ℤ) ^ (2 * t) := by
    rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
  rw [hq, h4]
  refine ⟨q, ?_⟩
  ring

/-- Gauss-sum Poisson duality balances primal `D^(-1/2)` vs dual `m^s D^(1/2)` below `m^(s/2)`,
attaining equality at the self-dual determinant `D = m^(-s)`. -/
theorem gauss_duality_self_dual_min (m D : ℝ) (hm : 0 < m) (hD : 0 < D) (s : ℕ) :
    min ((Real.sqrt D)⁻¹) (m ^ s * Real.sqrt D) ≤ Real.sqrt (m ^ s) ∧
      min ((Real.sqrt ((m ^ s)⁻¹))⁻¹) (m ^ s * Real.sqrt ((m ^ s)⁻¹)) = Real.sqrt (m ^ s) := by
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hm_pow_pos : 0 < m ^ s := pow_pos hm s
  have hsqrtM_pos : 0 < Real.sqrt (m ^ s) := Real.sqrt_pos.mpr hm_pow_pos
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    have hx_nonneg : 0 ≤ (Real.sqrt D)⁻¹ := inv_nonneg.mpr hsqrtD_pos.le
    have hy_nonneg : 0 ≤ m ^ s * Real.sqrt D := mul_nonneg hm_pow_pos.le hsqrtD_pos.le
    have hmin_nonneg : 0 ≤ min ((Real.sqrt D)⁻¹) (m ^ s * Real.sqrt D) :=
      le_min hx_nonneg hy_nonneg
    calc (min ((Real.sqrt D)⁻¹) (m ^ s * Real.sqrt D)) ^ 2
        = min ((Real.sqrt D)⁻¹) (m ^ s * Real.sqrt D) *
            min ((Real.sqrt D)⁻¹) (m ^ s * Real.sqrt D) := sq _
      _ ≤ (Real.sqrt D)⁻¹ * (m ^ s * Real.sqrt D) :=
          mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin_nonneg hx_nonneg
      _ = m ^ s := by
          field_simp [hsqrtD_pos.ne']
  · have hinv : Real.sqrt ((m ^ s)⁻¹) = (Real.sqrt (m ^ s))⁻¹ := Real.sqrt_inv (m ^ s)
    rw [hinv, inv_inv]
    have hmul : m ^ s * (Real.sqrt (m ^ s))⁻¹ = Real.sqrt (m ^ s) := by
      have hsq : Real.sqrt (m ^ s) * Real.sqrt (m ^ s) = m ^ s := Real.mul_self_sqrt hm_pow_pos.le
      calc m ^ s * (Real.sqrt (m ^ s))⁻¹
          = (Real.sqrt (m ^ s) * Real.sqrt (m ^ s)) * (Real.sqrt (m ^ s))⁻¹ := by rw [hsq]
        _ = Real.sqrt (m ^ s) := by field_simp [hsqrtM_pos.ne']
    rw [hmul, min_self]

/-- Exact modulus crossover between Witt-Coset FWHT `(2m)^(s/2)` and `Exp2` Theorem B `2^(3s)`:
for even dimension `s = 2r` (`r ≥ 1`), `(2m)^r < 2^(6r) ↔ m ≤ 31`. -/
theorem witt_beats_exp2_iff (m r : ℕ) (hr : 1 ≤ r) :
    (2 * m) ^ r < (2 ^ 3) ^ (2 * r) ↔ m ≤ 31 := by
  have hr0 : r ≠ 0 := by omega
  have h64 : (2 ^ 3) ^ (2 * r) = 64 ^ r := by
    rw [← pow_mul, show 3 * (2 * r) = 6 * r by ring, pow_mul]
    norm_num
  rw [h64, Nat.pow_lt_pow_iff_left hr0]
  omega

/-! ## 3. Complex Rank-`r` FWHT XOR-Convolution Identity -/

/-- Unnormalized Walsh–Hadamard transform on complex arrays `(Fin s → ZMod 2) → ℂ`. -/
noncomputable def whtComplex {s : ℕ} (f : (Fin s → ZMod 2) → ℂ) (ξ : Fin s → ZMod 2) : ℂ :=
  ∑ x : Fin s → ZMod 2, ((-1 : ℂ) ^ (dotZMod2 x ξ)) * f x

private lemma neg_one_pow_c_dot_add_left {s : ℕ} (x y z : Fin s → ZMod 2) :
    (-1 : ℂ) ^ (dotZMod2 (x + y) z) = (-1 : ℂ) ^ (dotZMod2 x z) * (-1 : ℂ) ^ (dotZMod2 y z) := by
  have hcast : ∀ n : ℕ, ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
    intro n; push_cast; rfl
  rw [hcast, hcast, hcast]
  have hsum : dotZMod2 (x + y) z % 2 = (dotZMod2 x z + dotZMod2 y z) % 2 := by
    have hc : ((dotZMod2 (x + y) z : ℕ) : ZMod 2) =
        ((dotZMod2 x z + dotZMod2 y z : ℕ) : ZMod 2) := by
      unfold dotZMod2
      push_cast
      simp only [ZMod.natCast_zmod_val, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp hc
  have hpow : ∀ n : ℕ, (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; simp
  rw [← Complex.ofReal_mul, hpow (dotZMod2 (x + y) z), hsum, ← hpow, pow_add]

private lemma neg_one_pow_c_dot_add_right {s : ℕ} (x y z : Fin s → ZMod 2) :
    (-1 : ℂ) ^ (dotZMod2 x (y + z)) = (-1 : ℂ) ^ (dotZMod2 x y) * (-1 : ℂ) ^ (dotZMod2 x z) := by
  have hc : ∀ u v : Fin s → ZMod 2, dotZMod2 u v = dotZMod2 v u := fun u v => by
    unfold dotZMod2; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hc x (y + z), hc x y, hc x z]
  exact neg_one_pow_c_dot_add_left y z x

private lemma whtComplex_orthogonality {s : ℕ} (a : Fin s → ZMod 2) :
    ∑ ξ : Fin s → ZMod 2, (-1 : ℂ) ^ (dotZMod2 a ξ) =
      if a = 0 then ((2 : ℝ) ^ s : ℂ) else 0 := by
  have h := congrArg (Complex.ofReal) (wht_orthogonality a)
  push_cast at h
  split_ifs at h ⊢ with ha
  · simpa [ha] using h
  · simpa [ha] using h

/-- Complex XOR-convolution theorem backing the rank-`r` FWHT linear-phase doubling ladder. -/
theorem complex_doubling_xor_conv {r : ℕ} (τ μ_H μ_0 : ℝ)
    (d_out d_H d_0 : (Fin r → ZMod 2) → ℝ)
    (Z_H Z_0 : (Fin r → ZMod 2) → ℂ) (a : Fin r → ZMod 2) :
    let fH : (Fin r → ZMod 2) → ℂ := fun u =>
      ((Real.exp (-2 * Real.pi * τ * (d_H u - μ_H)) : ℝ) : ℂ) * Z_H u
    let f0 : (Fin r → ZMod 2) → ℂ := fun b =>
      ((Real.exp (-2 * Real.pi * τ * (d_0 b - μ_0)) : ℝ) : ℂ) * Z_0 b
    ∑ b : Fin r → ZMod 2,
        ((Real.exp (-2 * Real.pi * τ * (d_H (a + b) + d_0 b - d_out a)) : ℝ) : ℂ) *
          Z_H (a + b) * Z_0 b =
      ((Real.exp (2 * Real.pi * τ * (d_out a - μ_H - μ_0)) / (2 : ℝ) ^ r : ℝ) : ℂ) *
        ∑ ξ : Fin r → ZMod 2,
          ((-1 : ℂ) ^ (dotZMod2 a ξ)) * (whtComplex fH ξ * whtComplex f0 ξ) := by
  intro fH f0
  have hconv : ∑ b : Fin r → ZMod 2, fH (a + b) * f0 b =
      (((2 : ℝ) ^ r : ℝ)⁻¹ : ℂ) *
        ∑ ξ : Fin r → ZMod 2, (-1 : ℂ) ^ (dotZMod2 a ξ) * (whtComplex fH ξ * whtComplex f0 ξ) := by
    have h1 : ∑ ξ : Fin r → ZMod 2, (-1 : ℂ) ^ (dotZMod2 a ξ) * (whtComplex fH ξ * whtComplex f0 ξ) =
        ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, fH x * f0 b *
          ∑ ξ : Fin r → ZMod 2, (-1 : ℂ) ^ (dotZMod2 (a + x + b) ξ) := by
      calc ∑ ξ : Fin r → ZMod 2, (-1 : ℂ) ^ (dotZMod2 a ξ) * (whtComplex fH ξ * whtComplex f0 ξ)
          = ∑ ξ : Fin r → ZMod 2, ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2,
              (fH x * f0 b) * ((-1 : ℂ) ^ (dotZMod2 a ξ) * (-1 : ℂ) ^ (dotZMod2 x ξ) *
                (-1 : ℂ) ^ (dotZMod2 b ξ)) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              unfold whtComplex
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              ring
        _ = ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, ∑ ξ : Fin r → ZMod 2,
              fH x * f0 b * (-1 : ℂ) ^ (dotZMod2 (a + x + b) ξ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [neg_one_pow_c_dot_add_left, neg_one_pow_c_dot_add_left]
        _ = ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, fH x * f0 b *
              ∑ ξ : Fin r → ZMod 2, (-1 : ℂ) ^ (dotZMod2 (a + x + b) ξ) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.mul_sum]
    have h2 : ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, fH x * f0 b *
        ∑ ξ : Fin r → ZMod 2, (-1 : ℂ) ^ (dotZMod2 (a + x + b) ξ) =
        ((2 : ℝ) ^ r : ℂ) * ∑ b : Fin r → ZMod 2, fH (a + b) * f0 b := by
      simp_rw [whtComplex_orthogonality]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have huniq : ∀ x : Fin r → ZMod 2, a + x + b = 0 ↔ x = a + b := by
        intro x
        have hchar : ∀ y : Fin r → ZMod 2, y + y = 0 := fun y => by
          ext i; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero (y i)
        constructor
        · intro h
          calc x = x + (a + b) + (a + b) := by rw [add_assoc, hchar, add_zero]
            _ = (a + x + b) + (a + b) := by congr 1; abel
            _ = a + b := by rw [h, zero_add]
        · intro h
          subst h
          calc a + (a + b) + b = (a + a) + (b + b) := by abel
            _ = 0 := by rw [hchar a, hchar b, add_zero]
      rw [Finset.sum_eq_single (a + b)]
      · simp only [(huniq (a + b)).mpr rfl, ↓reduceIte]
        ring
      · intro x _ hx
        have hne : a + x + b ≠ 0 := mt (huniq x).mp hx
        simp only [hne, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    have h2c : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    push_cast
    field_simp [h2c]
  have hlhs : ∑ b : Fin r → ZMod 2,
      ((Real.exp (-2 * Real.pi * τ * (d_H (a + b) + d_0 b - d_out a)) : ℝ) : ℂ) *
        Z_H (a + b) * Z_0 b =
      ((Real.exp (2 * Real.pi * τ * (d_out a - μ_H - μ_0)) : ℝ) : ℂ) *
        ∑ b : Fin r → ZMod 2, fH (a + b) * f0 b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hw := congrArg Complex.ofReal (doubling_weight_factor τ (d_out a) (d_H (a + b)) (d_0 b) μ_H μ_0)
    simp only [Complex.ofReal_mul] at hw
    dsimp [fH, f0]
    rw [hw]
    ring
  rw [hlhs, hconv]
  push_cast
  rw [div_eq_mul_inv]
  ring

/-! ## 4. Attack 2: Smooth-Modulus Coset Conservation & Theorem B Frequency Barrier -/

/-- Exact coset-count conservation law: peeling a square factor `q^2` from `m = q^2 * m'` via
`q^(2*r)` outer branches followed by Witt-Coset mod `m'` uses the exact same exponential work
`(2 * (q^2 * m'))^r` as simultaneous CRT Witt-Coset mod `m`. -/
theorem outer_q_peel_coset_conservation (q m' r : ℕ) :
    q ^ (2 * r) * (2 * m') ^ r = (2 * (q ^ 2 * m')) ^ r := by
  calc q ^ (2 * r) * (2 * m') ^ r
      = (q ^ 2) ^ r * (2 * m') ^ r := by rw [pow_mul]
    _ = (q ^ 2 * (2 * m')) ^ r := by rw [← mul_pow]
    _ = (2 * (q ^ 2 * m')) ^ r := by ring_nf

/-- Finite DFT expansion of a coprime factor `m₁ ≥ 2` (`m₁^(2*r)` branches) followed by
Witt-Coset mod `m₂` is strictly worse (by a factor `m₁^r`) than simultaneous CRT Witt-Coset
mod `m₁ * m₂`. -/
theorem dft_factor_strictly_worse_than_crt_witt (m₁ m₂ r : ℕ)
    (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂) (hr : 1 ≤ r) :
    (2 * (m₁ * m₂)) ^ r < m₁ ^ (2 * r) * (2 * m₂) ^ r := by
  have hrhs : m₁ ^ (2 * r) * (2 * m₂) ^ r = (2 * (m₁ * m₁ * m₂)) ^ r := by
    calc m₁ ^ (2 * r) * (2 * m₂) ^ r
        = (m₁ ^ 2) ^ r * (2 * m₂) ^ r := by rw [pow_mul]
      _ = (m₁ ^ 2 * (2 * m₂)) ^ r := by rw [← mul_pow]
      _ = (2 * (m₁ * m₁ * m₂)) ^ r := by ring_nf
  rw [hrhs]
  have hbase : 2 * (m₁ * m₂) < 2 * (m₁ * m₁ * m₂) := by
    have h1 : m₁ * m₂ < m₁ * m₁ * m₂ := by
      have hm1m2_pos : 0 < m₁ * m₂ := Nat.mul_pos (by omega) (by omega)
      nlinarith
    omega
  exact Nat.pow_lt_pow_left hbase (by omega)

/-- Theorem B column frequency barrier: for any fixed column `η* : Fin s → ZMod 2`,
the shift map `ε ↦ ε - η*` is bijective on `Fin s → ZMod 2`, so the image has cardinality
`2^s` (whereas Theorem A's diagonal `ε - ε = 0` has cardinality `1`). -/
theorem theorem_B_distinct_frequencies {s : ℕ} (ηstar : Fin s → ZMod 2) :
    (Finset.univ.image (fun ε : Fin s → ZMod 2 => ε - ηstar)).card = 2 ^ s := by
  have hinj : Function.Injective (fun ε : Fin s → ZMod 2 => ε - ηstar) := by
    intro a b hab
    exact sub_left_injective hab
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

end GlvNetFwht
