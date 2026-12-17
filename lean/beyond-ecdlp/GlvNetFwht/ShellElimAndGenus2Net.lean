import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import GlvNetFwht.RateSqrtSix
import GlvNetFwht.GenuineHubAndRank4

/-!
# Shell-Elimination Dichotomy, Macro Shrink, & Live Genus-2 4-Chain Kummer/Jacobian Indicator

This module formalizes the 8 machine-checked theorems backing `Exp18_ShellElimAndGenus2Net.cs`:

1. `disconnected_1d_block_factorization`: Disconnected 1D blocks (`l_nu`) factor cleanly out of
   coupled exponential sums, reducing the dense `ThmC+` multiplier `4^h1 * (s0 + 2*h1 + 1) * 4^(s0+2*h1)
   < (s0 + 3*h1 + 1) * 4^(s0 + 3*h1)`.
2. `shell_dual_im_inversion_dichotomy`: Dual imaginary part `Im(-1 / (x + I*y)) = y / (x^2 + y^2)`
   explodes to `1/y` at `x = 0` (continuous Schur collapse) while dropping below `y / c0^2` whenever
   `c0 ≤ |x|` (nonzero radial frequency blocks continuous Schur shell elimination).
3. `fixed_macro_branch_shell_factorization`: Conditioning on fixed macro variables factors rank-1
   coupled shell sums as `∏ ν ∏ lvl ∑ z_{ν,lvl}` identically across all radial frequencies.
4. `macro_shrink_and_outer_constant_threshold_256`: Exact finite `n = 256` inequalities separating
   `sMacro = 14` (`> 2^128`), `sMacro = 10` at `C = 0` (`< 2^128`), and `sMacro = 10` under the
   256-step binary search / outer-constant multiplier (`> 2^128`).
5. `genus2_kummer_k4_cancellation_and_phi5_weights`: Cancellation-free genus-2 Kummer `K_4`
   identity on `y^2 = x^5 + a` and exact `ζ₅`-homogeneity weights of `(K_2, K_3, K_4, ℘₁₁₁, N_t2)`.
6. `genus2_pure_eigenspace_jacobian_decoupling`: Pure eigenspace decoupling of the Grant
   uniformizer Jacobian on `y^2 = x^5 + a` with determinant `-4 * (v0^2 - v1*v0*u1 + v1^2*u0)`.
7. `genus2_cleared_chain_telescoping_vanish`: Exact algebraic cancellation of cleared-denominator
   periodic Kummer chain sums around closed annihilator loops (`K1(last) = K1(0)`, `N(last) = N(0)`).
8. `genus2_baker_symplectic_loop_obstruction`: Symplectic area non-vanishing on Baker's `σ`-loop
   formula vs exact first-order `4`-chain tangent-jet limit `2 * Y12 * ∑ a_k * ζ^{k*m}`.
-/

namespace GlvNetFwht

open scoped BigOperators Matrix

/-! ## Part A: Disconnected `l_nu`, Shell-Elimination Dichotomy, & Macro Shrink (`Exp18` Part A) -/

/-- Disconnected 1D blocks factor identically out of multivariate exponential sums, cutting the
dense `ThmC+` complexity multiplier strictly when `1 ≤ h1`. -/
theorem disconnected_1d_block_factorization :
    (∀ {α β : Type*} (Y : Finset α) (h1 : ℕ) (L : Fin h1 → Finset β)
      (Qmac : α → ℂ) (q : Fin h1 → β → ℂ),
      (∑ y ∈ Y, ∑ l ∈ Fintype.piFinset L,
          Complex.exp (Qmac y + ∑ ν : Fin h1, q ν (l ν))) =
        (∑ y ∈ Y, Complex.exp (Qmac y)) *
          ∏ ν : Fin h1, ∑ lν ∈ L ν, Complex.exp (q ν lν)) ∧
      (∀ s0 h1 : ℕ, 1 ≤ h1 →
        4 ^ h1 * ((s0 + 2 * h1 + 1) * 4 ^ (s0 + 2 * h1)) <
          (s0 + 3 * h1 + 1) * 4 ^ (s0 + 3 * h1)) := by
  constructor
  · intro α β Y h1 L Qmac q
    have hpt : ∀ y ∈ Y,
        (∑ l ∈ Fintype.piFinset L, Complex.exp (Qmac y + ∑ ν : Fin h1, q ν (l ν))) =
          Complex.exp (Qmac y) * ∏ ν : Fin h1, ∑ lν ∈ L ν, Complex.exp (q ν lν) := by
      intro y _
      have h1pt : ∀ l ∈ Fintype.piFinset L,
          Complex.exp (Qmac y + ∑ ν : Fin h1, q ν (l ν)) =
            Complex.exp (Qmac y) * ∏ ν : Fin h1, Complex.exp (q ν (l ν)) := by
        intro l _
        rw [Complex.exp_add, Complex.exp_sum]
      rw [Finset.sum_congr rfl h1pt, ← Finset.mul_sum, Finset.prod_univ_sum]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
  · intro s0 h1 hh1
    have hpow : 4 ^ h1 * ((s0 + 2 * h1 + 1) * 4 ^ (s0 + 2 * h1)) =
        (s0 + 2 * h1 + 1) * 4 ^ (s0 + 3 * h1) := by
      calc 4 ^ h1 * ((s0 + 2 * h1 + 1) * 4 ^ (s0 + 2 * h1))
          = (s0 + 2 * h1 + 1) * (4 ^ h1 * 4 ^ (s0 + 2 * h1)) := by ring
        _ = (s0 + 2 * h1 + 1) * 4 ^ (h1 + (s0 + 2 * h1)) := by rw [← pow_add]
        _ = (s0 + 2 * h1 + 1) * 4 ^ (s0 + 3 * h1) := by ring_nf
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- Dual imaginary inversion dichotomy: at `x = 0`, `Im(-1/(x + I*y)) = 1/y`, whereas whenever
`0 < c0 ≤ |x|` (nonzero radial phase) the inverted imaginary width stays bounded below `y / c0^2`. -/
theorem shell_dual_im_inversion_dichotomy (x y : ℝ) (hy : 0 < y) :
    ((-1 : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ))).im = y / (x ^ 2 + y ^ 2) ∧
      y / ((0 : ℝ) ^ 2 + y ^ 2) = 1 / y ∧
      (∀ c0 : ℝ, 0 < c0 → c0 ≤ |x| → y / (x ^ 2 + y ^ 2) < y / c0 ^ 2) := by
  have hd_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hd_ne : x ^ 2 + y ^ 2 ≠ 0 := hd_pos.ne'
  have hz_ne : (x : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, Complex.zero_im] at him
    linarith
  have hdC_ne : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
  have hdiv : (-1 : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((-(x / (x ^ 2 + y ^ 2)) : ℝ) : ℂ) + Complex.I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    apply (div_eq_iff hz_ne).mpr
    rw [eq_comm]
    calc (((-(x / (x ^ 2 + y ^ 2)) : ℝ) : ℂ) + Complex.I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) *
          ((x : ℂ) + Complex.I * (y : ℂ))
        = ((-(x * x) / (x ^ 2 + y ^ 2) + Complex.I ^ 2 * (y * y) / (x ^ 2 + y ^ 2)) : ℂ) +
            Complex.I * (((y * x - x * y) / (x ^ 2 + y ^ 2)) : ℂ) := by
            push_cast
            ring
      _ = ((-(x * x) / (x ^ 2 + y ^ 2) + (-1) * (y * y) / (x ^ 2 + y ^ 2)) : ℂ) + 0 := by
            rw [Complex.I_sq]; ring_nf
      _ = -1 := by
            have hsc : (-(x * x) / (x ^ 2 + y ^ 2) + (-1) * (y * y) / (x ^ 2 + y ^ 2)) = (-1 : ℝ) := by
              field_simp [hd_ne]
              ring
            have hscC := congrArg (Complex.ofReal : ℝ → ℂ) hsc
            push_cast at hscC ⊢
            simpa using hscC
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiv, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  · field_simp [hy.ne']
    ring
  · intro c0 hc0 hcx
    have hc_sq : c0 ^ 2 ≤ x ^ 2 := by
      calc c0 ^ 2 ≤ |x| ^ 2 := by nlinarith
        _ = x ^ 2 := sq_abs x
    have hlt : c0 ^ 2 < x ^ 2 + y ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left hy (by positivity) hlt

/-- Exact fixed-macro branch-local shell factorization: for any fixed macro vector, rank-1 coupled
`h1 * g` shell variables factor as `∏ ν ∏ lvl ∑ z_{ν,lvl}` across all radial frequencies. -/
theorem fixed_macro_branch_shell_factorization {β : Type*}
    (h1 g : ℕ) (Z : Fin h1 → Fin g → Finset β)
    (α : Fin h1 → ℂ) (φ w : Fin h1 → Fin g → β → ℂ) :
    (∑ z ∈ Fintype.piFinset (fun p : Fin h1 × Fin g => Z p.1 p.2),
        Complex.exp (∑ p : Fin h1 × Fin g, (φ p.1 p.2 (z p) + α p.1 * w p.1 p.2 (z p)))) =
      ∏ ν : Fin h1, ∏ lvl : Fin g,
        ∑ zνl ∈ Z ν lvl, Complex.exp (φ ν lvl zνl + α ν * w ν lvl zνl) := by
  have hpt : ∀ z ∈ Fintype.piFinset (fun p : Fin h1 × Fin g => Z p.1 p.2),
      Complex.exp (∑ p : Fin h1 × Fin g, (φ p.1 p.2 (z p) + α p.1 * w p.1 p.2 (z p))) =
        ∏ p : Fin h1 × Fin g, Complex.exp (φ p.1 p.2 (z p) + α p.1 * w p.1 p.2 (z p)) := by
    intro z _
    rw [Complex.exp_sum]
  calc (∑ z ∈ Fintype.piFinset (fun p : Fin h1 × Fin g => Z p.1 p.2),
        Complex.exp (∑ p : Fin h1 × Fin g, (φ p.1 p.2 (z p) + α p.1 * w p.1 p.2 (z p))))
      = ∑ z ∈ Fintype.piFinset (fun p : Fin h1 × Fin g => Z p.1 p.2),
          ∏ p : Fin h1 × Fin g, Complex.exp (φ p.1 p.2 (z p) + α p.1 * w p.1 p.2 (z p)) :=
        Finset.sum_congr rfl hpt
    _ = ∏ p : Fin h1 × Fin g, ∑ zνl ∈ Z p.1 p.2,
          Complex.exp (φ p.1 p.2 zνl + α p.1 * w p.1 p.2 zνl) :=
        (Finset.prod_univ_sum (fun p : Fin h1 × Fin g => Z p.1 p.2)
          (fun p zνl => Complex.exp (φ p.1 p.2 zνl + α p.1 * w p.1 p.2 zνl))).symm
    _ = ∏ ν : Fin h1, ∏ lvl : Fin g,
          ∑ zνl ∈ Z ν lvl, Complex.exp (φ ν lvl zνl + α ν * w ν lvl zνl) :=
        Fintype.prod_prod_type _

/-- Exact finite `n = 256` (`d = 8, h1 = 4`) macro-shrink and outer-constant threshold:
`sMacro = 10` beats Pollard rho at `C = 0` (`< 2^128`) yet still crosses back above Pollard rho
under the 256-step binary-search / outer-constant multiplier, while strictly saving `> 4^4` vs `sMacro = 14`. -/
theorem macro_shrink_and_outer_constant_threshold_256 :
    (2 : ℝ) ^ 128 * (12 * 256 * 8) <
        (15 : ℝ) * 4 ^ 14 * (16 * ((2 : ℝ) ^ 16) ^ 4 * (256 : ℝ) ^ 4) * (329 * 8) ∧
      (11 : ℝ) * 4 ^ 10 * (16 * ((2 : ℝ) ^ 16) ^ 4 * (256 : ℝ) ^ 4) * (330 * 9) <
        (2 : ℝ) ^ 128 * (12 * 256 * 8) ∧
      (2 : ℝ) ^ 128 * (12 * 256 * 8) <
        (11 : ℝ) * 4 ^ 10 * (16 * ((2 : ℝ) ^ 16) ^ 4 * (256 : ℝ) ^ 4) * (329 * 8) * 256 ∧
      256 * ((11 : ℝ) * 4 ^ 10) < (15 : ℝ) * 4 ^ 14 := by
  norm_num

/-! ## Part B: Genus-2 Kummer `K_4` / `ζ₅` Homogeneity, Grant Jacobian, & 4-Chain Telescoping (`Exp18` Part B) -/

/-- Cancellation-free genus-2 Kummer `K_4` coordinate identity on `y^2 = x^5 + a` and exact
`ζ₅`-homogeneity weights of `(K_2, K_3, K_4, ℘₁₁₁, N_t2)` under `(u₁, u₀, v₁, v₀) ↦ (ζ u₁, ζ² u₀, ζ⁴ v₁, v₀)`. -/
theorem genus2_kummer_k4_cancellation_and_phi5_weights :
    (∀ {R : Type*} [CommRing R] (a x1 x2 y1 y2 v1 : R),
      y1 ^ 2 = x1 ^ 5 + a → y2 ^ 2 = x2 ^ 5 + a → y1 - y2 = v1 * (x1 - x2) →
      2 * a + x1 ^ 2 * x2 ^ 2 * (x1 + x2) - 2 * y1 * y2 =
        (x1 - x2) ^ 2 * (v1 ^ 2 + (-(x1 + x2)) * ((-(x1 + x2)) ^ 2 - x1 * x2))) ∧
    (∀ {R : Type*} [CommRing R] (ζ u1 u0 v1 v0 : R),
      ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      -(ζ * u1) = ζ * (-u1) ∧
      (ζ ^ 2 * u0) = ζ ^ 2 * u0 ∧
      ((ζ ^ 4 * v1) ^ 2 + (ζ * u1) * ((ζ * u1) ^ 2 - ζ ^ 2 * u0) =
        ζ ^ 3 * (v1 ^ 2 + u1 * (u1 ^ 2 - u0))) ∧
      (-2 * (ζ ^ 4 * v1) ^ 3 - 2 * (ζ * u1) ^ 3 * (ζ ^ 4 * v1) +
          6 * (ζ * u1) * (ζ ^ 2 * u0) * (ζ ^ 4 * v1) -
          4 * (ζ * u1) ^ 2 * v0 + 2 * (ζ ^ 2 * u0) * v0 =
        ζ ^ 2 * (-2 * v1 ^ 3 - 2 * u1 ^ 3 * v1 + 6 * u1 * u0 * v1 - 4 * u1 ^ 2 * v0 + 2 * u0 * v0)) ∧
      (2 * (ζ ^ 4 * v1) * v0 + 2 * (ζ * u1) ^ 2 * (ζ ^ 2 * u0) =
        ζ ^ 4 * (2 * v1 * v0 + 2 * u1 ^ 2 * u0))) := by
  constructor
  · intro R _ a x1 x2 y1 y2 v1 hy1 hy2 hv
    linear_combination -hy1 - hy2 + (y1 - y2 + v1 * (x1 - x2)) * hv
  · intro R _ ζ u1 u0 v1 v0 hζ
    have h5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hζ
    refine ⟨by ring, rfl, ?_, ?_, ?_⟩
    · calc (ζ ^ 4 * v1) ^ 2 + (ζ * u1) * ((ζ * u1) ^ 2 - ζ ^ 2 * u0)
          = ζ ^ 5 * ζ ^ 3 * v1 ^ 2 + ζ ^ 3 * (u1 * (u1 ^ 2 - u0)) := by ring
        _ = ζ ^ 3 * (v1 ^ 2 + u1 * (u1 ^ 2 - u0)) := by rw [h5]; ring
    · calc -2 * (ζ ^ 4 * v1) ^ 3 - 2 * (ζ * u1) ^ 3 * (ζ ^ 4 * v1) +
              6 * (ζ * u1) * (ζ ^ 2 * u0) * (ζ ^ 4 * v1) -
              4 * (ζ * u1) ^ 2 * v0 + 2 * (ζ ^ 2 * u0) * v0
          = (ζ ^ 5) ^ 2 * ζ ^ 2 * (-2 * v1 ^ 3) + ζ ^ 5 * ζ ^ 2 * (-2 * u1 ^ 3 * v1 + 6 * u1 * u0 * v1) +
              ζ ^ 2 * (-4 * u1 ^ 2 * v0 + 2 * u0 * v0) := by ring
        _ = ζ ^ 2 * (-2 * v1 ^ 3 - 2 * u1 ^ 3 * v1 + 6 * u1 * u0 * v1 - 4 * u1 ^ 2 * v0 + 2 * u0 * v0) := by
            rw [h5]; ring
    · calc 2 * (ζ ^ 4 * v1) * v0 + 2 * (ζ * u1) ^ 2 * (ζ ^ 2 * u0)
          = ζ ^ 4 * (2 * v1 * v0 + 2 * u1 ^ 2 * u0) := by ring

/-- Pure eigenspace decoupling of the Grant uniformizer Jacobian on `y^2 = x^5 + a`:
multiplying `d(t₁, t₂)` by the adjugate/cofactor linear forms isolates `2 * Y₁₂ * ∂₁` and `2 * Y₁₂ * ∂₂`. -/
theorem genus2_pure_eigenspace_jacobian_decoupling :
    ∀ {R : Type*} [CommRing R] (u1 u0 v1 v0 : R),
      let Y12 := v0 ^ 2 - v1 * v0 * u1 + v1 ^ 2 * u0
      2 * v0 * (-2 * v0) - 2 * v1 * (2 * (v1 * u0 - v0 * u1)) = -4 * Y12 ∧
      (v0 * (2 * v0) + v1 * (2 * (v1 * u0 - v0 * u1)) = 2 * Y12 ∧
        v0 * (2 * v1) + v1 * (-2 * v0) = 0) ∧
      ((v1 * u0 - v0 * u1) * (2 * v0) + (-v0) * (2 * (v1 * u0 - v0 * u1)) = 0 ∧
        (v1 * u0 - v0 * u1) * (2 * v1) + (-v0) * (-2 * v0) = 2 * Y12) := by
  intro R _ u1 u0 v1 v0
  dsimp
  refine ⟨by ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

private lemma fin_sum_sub_succ {R : Type*} [CommRing R] :
    ∀ (T : ℕ) (f : Fin (T + 1) → R),
      (∑ j : Fin T, (f j.succ - f j.castSucc)) = f (Fin.last T) - f 0
  | 0, f => by
    have h0 : Fin.last 0 = (0 : Fin 1) := by ext; simp
    simp [h0]
  | T + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hpt : ∀ j : Fin T,
        f j.castSucc.succ - f j.castSucc.castSucc =
          (fun i : Fin (T + 1) => f i.castSucc) j.succ -
            (fun i : Fin (T + 1) => f i.castSucc) j.castSucc := by
      intro j
      have heq : j.castSucc.succ = j.succ.castSucc := by ext; simp
      rw [heq]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), fin_sum_sub_succ T (fun i : Fin (T + 1) => f i.castSucc)]
    have hlast : ((Fin.last T).succ : Fin (T + 2)) = Fin.last (T + 1) := by ext; simp
    have hz : ((0 : Fin (T + 1)).castSucc : Fin (T + 2)) = 0 := by ext; simp
    rw [hlast, hz]
    ring

/-- Exact cleared-denominator telescoping around a closed loop of Kummer values: whenever
`K1 (last T) = K1 0` and `N (last T) = N 0`, the cleared difference sum vanishes identically
even when interior nodes cross `Θ` (`K1 h = 0`). -/
theorem genus2_cleared_chain_telescoping_vanish {R : Type*} [CommRing R]
    (T : ℕ) (K1 N : Fin (T + 1) → R)
    (hK : K1 ⟨T, by omega⟩ = K1 0) (hN : N ⟨T, by omega⟩ = N 0) :
    ∑ j : Fin T,
      (N j.succ * K1 j.castSucc - K1 j.succ * N j.castSucc) *
        ∏ h ∈ (Finset.univ.erase j.castSucc).erase j.succ, K1 h = 0 := by
  let A : Fin (T + 1) → R := fun i => N i * ∏ h ∈ Finset.univ.erase i, K1 h
  have hterm : ∀ j : Fin T,
      (N j.succ * K1 j.castSucc - K1 j.succ * N j.castSucc) *
          ∏ h ∈ (Finset.univ.erase j.castSucc).erase j.succ, K1 h =
        A j.succ - A j.castSucc := by
    intro j
    have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
    have hmem1 : j.castSucc ∈ Finset.univ.erase j.succ :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hmem2 : j.succ ∈ Finset.univ.erase j.castSucc :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have hprod1 :
        K1 j.castSucc * ∏ h ∈ (Finset.univ.erase j.castSucc).erase j.succ, K1 h =
          ∏ h ∈ Finset.univ.erase j.succ, K1 h := by
      rw [Finset.erase_right_comm]
      exact Finset.mul_prod_erase (Finset.univ.erase j.succ) K1 hmem1
    have hprod2 :
        K1 j.succ * ∏ h ∈ (Finset.univ.erase j.castSucc).erase j.succ, K1 h =
          ∏ h ∈ Finset.univ.erase j.castSucc, K1 h :=
      Finset.mul_prod_erase (Finset.univ.erase j.castSucc) K1 hmem2
    calc (N j.succ * K1 j.castSucc - K1 j.succ * N j.castSucc) *
          ∏ h ∈ (Finset.univ.erase j.castSucc).erase j.succ, K1 h
        = N j.succ * (K1 j.castSucc * ∏ h ∈ (Finset.univ.erase j.castSucc).erase j.succ, K1 h) -
            N j.castSucc * (K1 j.succ * ∏ h ∈ (Finset.univ.erase j.castSucc).erase j.succ, K1 h) := by ring
      _ = N j.succ * ∏ h ∈ Finset.univ.erase j.succ, K1 h -
            N j.castSucc * ∏ h ∈ Finset.univ.erase j.castSucc, K1 h := by rw [hprod1, hprod2]
      _ = A j.succ - A j.castSucc := rfl
  rw [Finset.sum_congr rfl (fun j _ => hterm j), fin_sum_sub_succ T A]
  have hlast : A (Fin.last T) = A 0 := by
    by_cases hT0 : T = 0
    · subst hT0
      rfl
    · have h0ne : (0 : Fin (T + 1)) ≠ Fin.last T := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_zero, Fin.val_last] at hv
        exact hT0 hv.symm
      have hmem0 : (0 : Fin (T + 1)) ∈ Finset.univ.erase (Fin.last T) :=
        Finset.mem_erase.mpr ⟨h0ne, Finset.mem_univ _⟩
      have hmemL : Fin.last T ∈ Finset.univ.erase (0 : Fin (T + 1)) :=
        Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ _⟩
      have hK' : K1 (Fin.last T) = K1 0 := hK
      have hN' : N (Fin.last T) = N 0 := hN
      have hprod_eq :
          ∏ h ∈ Finset.univ.erase (Fin.last T), K1 h =
            ∏ h ∈ Finset.univ.erase (0 : Fin (T + 1)), K1 h := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase (Fin.last T)) K1 hmem0]
        rw [← Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (T + 1))) K1 hmemL]
        rw [hK', Finset.erase_right_comm]
      simp only [A, hN', hprod_eq]
  rw [hlast, sub_self]

private lemma list_map_mul_sum {R : Type*} [CommRing R] (l : List R) (k : R) :
    (l.map (fun b => b * k)).sum = l.sum * k := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ih, add_mul]

/-- Symplectic area identity on a triangle `(p_j, q_j)` explaining why Baker's `σ`-formula
does not vanish identically on closed loops (`area = -1 ≠ 0`), paired with exact weighted
4-chain first-order tangent-jet limit factorization. -/
theorem genus2_baker_symplectic_loop_obstruction :
    (∀ {R : Type*} [CommRing R] (p0 q0 p1 q1 p2 q2 : R),
      (q1 * p0 - p1 * q0) + (q2 * p1 - p2 * q1) + (q0 * p2 - p0 * q2) =
        (p0 - p2) * (q1 - q2) - (p1 - p2) * (q0 - q2)) ∧
      ((0 - 1 : ℤ) * (0 - 1) - (1 - 0) * (0 - 1) ≠ 0) ∧
      (∀ {R : Type*} [CommRing R] (Y12 ζ : R) (c0 c1 c2 c3 : List R) (m : ℕ),
        (c0.map (fun b => 2 * Y12 * b * 1)).sum +
            (c1.map (fun b => 2 * Y12 * b * ζ ^ m)).sum +
            (c2.map (fun b => 2 * Y12 * b * ζ ^ (2 * m))).sum +
            (c3.map (fun b => 2 * Y12 * b * ζ ^ (3 * m))).sum =
          2 * Y12 * (c0.sum + c1.sum * ζ ^ m + c2.sum * ζ ^ (2 * m) + c3.sum * ζ ^ (3 * m))) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro R _ p0 q0 p1 q1 p2 q2
    ring
  · intro R _ Y12 ζ c0 c1 c2 c3 m
    have h0 : c0.map (fun b => 2 * Y12 * b * 1) = c0.map (fun b => b * (2 * Y12 * 1)) := by
      congr 1; funext b; ring
    have h1 : c1.map (fun b => 2 * Y12 * b * ζ ^ m) = c1.map (fun b => b * (2 * Y12 * ζ ^ m)) := by
      congr 1; funext b; ring
    have h2 : c2.map (fun b => 2 * Y12 * b * ζ ^ (2 * m)) =
        c2.map (fun b => b * (2 * Y12 * ζ ^ (2 * m))) := by
      congr 1; funext b; ring
    have h3 : c3.map (fun b => 2 * Y12 * b * ζ ^ (3 * m)) =
        c3.map (fun b => b * (2 * Y12 * ζ ^ (3 * m))) := by
      congr 1; funext b; ring
    rw [h0, h1, h2, h3, list_map_mul_sum, list_map_mul_sum, list_map_mul_sum, list_map_mul_sum]
    ring

end GlvNetFwht
