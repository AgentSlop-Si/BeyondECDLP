import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Track 1 (Algebraic Fusions): Eisenstein Shells, GLV Net Homogeneity, & FWHT Half-Translate Collapse

This module formalizes the exact finite-dimensional algebraic and finite-sum identities backing
the GLV × Eisenstein × FWHT fusions (`Exp1`, `Exp2`, `Exp3`):

1. **Eisenstein lattice Gram matrix, valence ratio, unit symmetry, & `3 ∣ D_w` fixed point:**
   - `eisenstein_gram_det`: `det G_Eis = 3 * B^2` for `B = A^2 + A + 1`.
   - `eisenstein_gram_inv_scaled`: exact integer matrix inverse `G * G_adj_scaled = (3 * B) • I`.
   - `valence_ratio_nine_sixteenths`: `(3 * B)^2 / (4 * B)^2 = 9 / 16`.
   - `eisenstein_unit_symmetry`: `ω`-symmetry `(v, w) ↦ (-w, v - w)` preserves `v^2 - v*w + w^2`
     and multiplies `v + A*w` by `A` modulo `B`.
   - `eisenstein_three_div_fixed_point` + `eisenstein_three_orbit_card_dvd` + `eisenstein_three_div_forces_Dw`:
     when `3 ∣ B`, `z₀ = B / 3` is fixed mod `B` under multiplication by `A`, `ω` acts fixed-point-freely
     on `z₀`-fibers forcing `3 ∣ |S|` and `3 ∣ D_w`.
2. **GLV elliptic-net quadratic exponent `D_v`, odd associate, and division-polynomial homogeneity:**
   - `D_v_eq_sum_sq_sub_cross`: quadratic identity connecting `(∑ j, (2 v_j^2 - v_j ∑ i, v_i))` and `D_v`.
   - `D_v_shift_e1`: `D_v (v + e₀) + D_v (v - e₀) = 2 * D_v v + 2`.
   - `exists_odd_eisenstein_associate`: any odd-norm `(a₁, a₂)` has an `ω`-associate `(b₁, b₂)` with both odd.
   - `divPoly_P3_glv_hom` and `divPoly_P4_glv_hom`: exact GLV scaling laws for homogenized `P₃` and `P₄`.
3. **FWHT doubling (`eq:double`) and half-translate `ρ`-collapse (Theorems A & B):**
   - `doubling_weight_factor` and `wht_xor_conv`: exact `Real.exp` and WHT XOR-convolution identities.
   - `half_translate_block_mul`: exact `2s × 2s` block matrix action of `Ftilde D`.
   - `diag_shift_eq_half_translate`: carry-bit bijection absorbing `ε` shifts into parity `α + ε`.
   - `rho_collapse_phase_identity`: exact phase collapse of `ρ`-dependence into `(-1)^(ρ · α)`.
   - `theorem_A_finite_wht_identity`: single rank-`s` WHT computing all `2^s` diagonal entries simultaneously.
-/

namespace GlvNetFwht

open scoped BigOperators Matrix

/-! ## 1. Eisenstein Lattice Gram Matrix, Valence, Unit Symmetry, and `3 ∣ B` Fixed Point -/

/-- Eisenstein shell Gram matrix `G = [[2 B^2, -B (2A + 1)], [-B (2A + 1), 2 B]]` where `B = A^2 + A + 1`. -/
def eisensteinGram (A : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let B := A ^ 2 + A + 1
  !![2 * B ^ 2, -B * (2 * A + 1); -B * (2 * A + 1), 2 * B]

/-- Scaled adjugate `G_adj / B = [[2, 2A + 1], [2A + 1, 2B]]`. -/
def eisensteinGramAdjScaled (A : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let B := A ^ 2 + A + 1
  !![2, 2 * A + 1; 2 * A + 1, 2 * B]

/-- Exact determinant of the Eisenstein shell lattice Gram matrix: `3 B^2`. -/
theorem eisenstein_gram_det (A : ℤ) :
    let B := A ^ 2 + A + 1
    (2 * B ^ 2) * (2 * B) - (-B * (2 * A + 1)) ^ 2 = 3 * B ^ 2 := by
  intro B
  dsimp [B]
  ring

/-- Exact integer `2 × 2` inverse identity `G * G_adj_scaled = (3 B) • I` (both sides). -/
theorem eisenstein_gram_inv_scaled (A : ℤ) :
    let B := A ^ 2 + A + 1
    eisensteinGram A * eisensteinGramAdjScaled A = (3 * B) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      eisensteinGramAdjScaled A * eisensteinGram A = (3 * B) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro B
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eisensteinGram, eisensteinGramAdjScaled, B, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring

/-- Exact valence ratio `(3 B)^2 / (4 B)^2 = 9 / 16` (Eisenstein vs. Gaussian). -/
theorem valence_ratio_nine_sixteenths (B : ℚ) (hB : B ≠ 0) :
    (3 * B) ^ 2 / (4 * B) ^ 2 = 9 / 16 := by
  field_simp [hB]
  ring

/-- Six-fold unit symmetry `(v, w) ↦ (-w, v - w)` preserves the Eisenstein norm and shifts
`v + A w` by multiplication by `A` modulo `B = A^2 + A + 1`. -/
theorem eisenstein_unit_symmetry (A v w : ℤ) :
    let v' := -w
    let w' := v - w
    v' ^ 2 - v' * w' + w' ^ 2 = v ^ 2 - v * w + w ^ 2 ∧
      (v' + A * w' - A * (v + A * w)) = -(A ^ 2 + A + 1) * w := by
  intro v' w'
  constructor <;> ring

/-- Congruence corollary of `eisenstein_unit_symmetry` modulo `B = A^2 + A + 1`. -/
theorem eisenstein_unit_symmetry_mod (A v w : ℤ) :
    (-w) + A * (v - w) ≡ A * (v + A * w) [ZMOD (A ^ 2 + A + 1)] := by
  rw [Int.modEq_iff_dvd]
  have hid := (eisenstein_unit_symmetry A v w).2
  refine ⟨w, ?_⟩
  linarith

/-- Multiplication by `ω` on `ℤ × ℤ` in the `(1, ω)` basis: `(v, w) ↦ (-w, v - w)`. -/
def eisOmega (p : ℤ × ℤ) : ℤ × ℤ :=
  (-p.2, p.1 - p.2)

theorem eisOmega_cube (p : ℤ × ℤ) : eisOmega (eisOmega (eisOmega p)) = p := by
  rcases p with ⟨v, w⟩
  ext <;> simp [eisOmega]
  all_goals ring

theorem eisOmega_no_fixed (p : ℤ × ℤ) (hp : p ≠ (0, 0)) : eisOmega p ≠ p := by
  rcases p with ⟨v, w⟩
  intro h
  have h1 : -w = v := congrArg Prod.fst h
  have h2 : v - w = w := congrArg Prod.snd h
  apply hp
  ext <;> omega

theorem eisOmega_sq_no_fixed (p : ℤ × ℤ) (hp : p ≠ (0, 0)) : eisOmega (eisOmega p) ≠ p := by
  intro h
  apply eisOmega_no_fixed p hp
  have h' := congrArg eisOmega h
  rw [eisOmega_cube] at h'
  exact h'.symm

private lemma eisenstein_B_pos (A : ℤ) : 0 < A ^ 2 + A + 1 := by
  nlinarith [sq_nonneg (2 * A + 1)]

private lemma eisenstein_three_dvd_sub_one {A : ℤ} (h3 : (3 : ℤ) ∣ A ^ 2 + A + 1) :
    (3 : ℤ) ∣ A - 1 := by
  have hsq : (A - 1) ^ 2 = (A ^ 2 + A + 1) - 3 * A := by ring
  have h3sq : (3 : ℤ) ∣ (A - 1) ^ 2 := by
    rw [hsq]
    exact dvd_sub h3 (dvd_mul_right 3 A)
  exact Int.Prime.dvd_pow' (by norm_num : Nat.Prime 3) h3sq

/-- When `3 ∣ B = A^2 + A + 1`, the residue `z₀ = B / 3` is nonzero, strictly below `B`, and
fixed modulo `B` under multiplication by `A`, while `eisOmega` acts fixed-point-freely on the
`z₀`-fiber and preserves both the fiber and the Eisenstein norm. -/
theorem eisenstein_three_div_fixed_point (A v w : ℤ) (h3 : (3 : ℤ) ∣ A ^ 2 + A + 1)
    (hz : (v + A * w) % (A ^ 2 + A + 1) = (A ^ 2 + A + 1) / 3) :
    let B := A ^ 2 + A + 1
    let z0 := B / 3
    let p' := eisOmega (v, w)
    A * z0 ≡ z0 [ZMOD B] ∧
      0 < z0 ∧ z0 < B ∧
      (v, w) ≠ (0, 0) ∧
      p' ≠ (v, w) ∧
      (p'.1 + A * p'.2) % B = z0 ∧
      p'.1 ^ 2 - p'.1 * p'.2 + p'.2 ^ 2 = v ^ 2 - v * w + w ^ 2 := by
  intro B z0 p'
  have hB_pos : 0 < B := eisenstein_B_pos A
  have hB_ge3 : 3 ≤ B := Int.le_of_dvd hB_pos h3
  have hz0_pos : 0 < z0 := Int.ediv_pos_of_pos_of_dvd hB_pos (by norm_num) h3
  have hz0_lt : z0 < B := by
    have h3z : 3 * z0 = B := Int.mul_ediv_cancel' h3
    omega
  have hA1 : (3 : ℤ) ∣ A - 1 := eisenstein_three_dvd_sub_one h3
  rcases hA1 with ⟨k, hk⟩
  have h3z : 3 * z0 = B := Int.mul_ediv_cancel' h3
  have hfixed : A * z0 ≡ z0 [ZMOD B] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-k, ?_⟩
    have h1 : z0 - A * z0 = -(A - 1) * z0 := by ring
    rw [h1, hk, ← h3z]
    ring
  have hvw_ne : (v, w) ≠ (0, 0) := by
    intro h0
    have hv0 : v = 0 := congrArg Prod.fst h0
    have hw0 : w = 0 := congrArg Prod.snd h0
    rw [hv0, hw0] at hz
    simp only [mul_zero, add_zero, Int.zero_emod] at hz
    omega
  have hmod_z0 : (v + A * w) ≡ z0 [ZMOD B] := by
    rw [Int.ModEq, hz, Int.emod_eq_of_lt hz0_pos.le hz0_lt]
  have hp'_mod : (p'.1 + A * p'.2) % B = z0 := by
    have hsym := eisenstein_unit_symmetry_mod A v w
    change (p'.1 + A * p'.2) ≡ A * (v + A * w) [ZMOD B] at hsym
    have hmul : A * (v + A * w) ≡ A * z0 [ZMOD B] := Int.ModEq.mul_left A hmod_z0
    have htot : (p'.1 + A * p'.2) ≡ z0 [ZMOD B] := hsym.trans (hmul.trans hfixed)
    rw [Int.ModEq, Int.emod_eq_of_lt hz0_pos.le hz0_lt] at htot
    exact htot
  refine ⟨hfixed, hz0_pos, hz0_lt, hvw_ne, eisOmega_no_fixed (v, w) hvw_ne, hp'_mod,
    (eisenstein_unit_symmetry A v w).1⟩

/-- Every finite nonzero `eisOmega`-invariant shell fiber `S ⊆ ℤ × ℤ \ {(0,0)}` has cardinality
divisible by `3`. -/
theorem eisenstein_three_orbit_card_dvd (S : Finset (ℤ × ℤ)) (h0 : (0, 0) ∉ S)
    (hclosed : ∀ p ∈ S, eisOmega p ∈ S) : 3 ∣ S.card := by
  classical
  suffices h : ∀ n : ℕ, ∀ T : Finset (ℤ × ℤ), T.card = n → (0, 0) ∉ T →
      (∀ p ∈ T, eisOmega p ∈ T) → 3 ∣ T.card from h S.card S rfl h0 hclosed
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard hT0 hTclosed
    by_cases hEmp : T = ∅
    · subst hEmp
      simp
    · obtain ⟨p, hpT⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      have hp0 : p ≠ (0, 0) := fun h => hT0 (h ▸ hpT)
      have hp1T : eisOmega p ∈ T := hTclosed p hpT
      have hp2T : eisOmega (eisOmega p) ∈ T := hTclosed _ hp1T
      have hne01 : p ≠ eisOmega p := (eisOmega_no_fixed p hp0).symm
      have hne02 : p ≠ eisOmega (eisOmega p) := (eisOmega_sq_no_fixed p hp0).symm
      have hne12 : eisOmega p ≠ eisOmega (eisOmega p) := by
        intro h
        exact (eisOmega_no_fixed (eisOmega p) (fun h1 => hT0 (h1 ▸ hp1T))) h.symm
      let orb : Finset (ℤ × ℤ) := {p, eisOmega p, eisOmega (eisOmega p)}
      have horb_sub : orb ⊆ T := by
        intro x hx
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have horb_card : orb.card = 3 := by
        dsimp [orb]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne12]
        · simp [hne01, hne02]
      let T' := T \ orb
      have hT'0 : (0, 0) ∉ T' := fun h => hT0 (Finset.mem_sdiff.mp h).1
      have hT'closed : ∀ q ∈ T', eisOmega q ∈ T' := by
        intro q hq
        rw [Finset.mem_sdiff] at hq ⊢
        refine ⟨hTclosed q hq.1, fun hmem => hq.2 ?_⟩
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        have hinj : ∀ x y : ℤ × ℤ, eisOmega x = eisOmega y → x = y := by
          intro x y hxy
          calc x = eisOmega (eisOmega (eisOmega x)) := (eisOmega_cube x).symm
            _ = eisOmega (eisOmega (eisOmega y)) := by rw [hxy]
            _ = y := eisOmega_cube y
        rcases hmem with hq0 | hq1 | hq2
        · right; right; exact hinj q (eisOmega (eisOmega p)) (by rw [hq0, eisOmega_cube])
        · left; exact hinj q p hq1
        · right; left; exact hinj q (eisOmega p) hq2
      have hcard_split : T'.card + orb.card = T.card := by
        have := Finset.card_sdiff_add_card_inter T orb
        rwa [Finset.inter_eq_right.mpr horb_sub] at this
      have hlt : T'.card < n := by omega
      have hdvd' : 3 ∣ T'.card := ih T'.card hlt T' rfl hT'0 hT'closed
      omega

/-- Any integer linear relation `∑ j, c_j * a_j(z₀) = D_w` over a `3`-divisible fiber forces
`3 ∣ D_w`. -/
theorem eisenstein_three_div_forces_Dw {m : ℕ} (c a_z0 : Fin m → ℤ) (D_w : ℤ)
    (ha : ∀ j : Fin m, (3 : ℤ) ∣ a_z0 j)
    (hsum : ∑ j : Fin m, c j * a_z0 j = D_w) : (3 : ℤ) ∣ D_w := by
  rw [← hsum]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (ha j) (c j)

/-! ## 2. Elliptic Net Quadratic Exponent `D_v`, Odd Associate, & Division Polynomials -/

/-- Quadratic homogeneity exponent `D_v = ∑ v_j^2 - ∑_{i < j} v_i v_j` on `ℤ^s`. -/
def D_v {s : ℕ} (v : Fin s → ℤ) : ℤ :=
  ∑ j : Fin s, v j ^ 2 -
    ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j), v i * v j

private lemma sum_sq_eq_diag_add_two_cross {s : ℕ} (v : Fin s → ℤ) :
    (∑ j : Fin s, v j) ^ 2 =
      ∑ j : Fin s, v j ^ 2 +
        2 * ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j), v i * v j := by
  induction s with
  | zero => simp
  | succ s ih =>
    let v' : Fin s → ℤ := fun j => v (Fin.succ j)
    have hih := ih v'
    have hsum1 : ∑ j : Fin (s + 1), v j = v 0 + ∑ j : Fin s, v' j := Fin.sum_univ_succ v
    have hsum2 : ∑ j : Fin (s + 1), v j ^ 2 = v 0 ^ 2 + ∑ j : Fin s, v' j ^ 2 :=
      Fin.sum_univ_succ (fun j => v j ^ 2)
    have hcross :
        (∑ i : Fin (s + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) => i < j), v i * v j) =
          v 0 * ∑ j : Fin s, v' j +
            ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j), v' i * v' j := by
      simp_rw [Finset.sum_filter]
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp only [lt_self_iff_false, ↓reduceIte, zero_add, Fin.succ_pos, Finset.mul_sum]
        rfl
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ]
        have hnot : ¬ (Fin.succ i < 0) := Fin.not_lt_zero _
        simp only [hnot, ↓reduceIte, zero_add, Fin.succ_lt_succ_iff]
        rfl
    rw [hsum1, hsum2, hcross]
    linear_combination hih

/-- Exact algebraic equivalence connecting the bilinear trace form and `D_v`. -/
theorem D_v_eq_sum_sq_sub_cross {s : ℕ} (v : Fin s → ℤ) :
    (∑ j : Fin s, (2 * (v j) ^ 2 - v j * ∑ i : Fin s, v i)) +
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j), v i * v j) =
      D_v v := by
  have h1 : ∑ j : Fin s, (2 * (v j) ^ 2 - v j * ∑ i : Fin s, v i) =
      2 * ∑ j : Fin s, v j ^ 2 - (∑ j : Fin s, v j) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h2 := sum_sq_eq_diag_add_two_cross v
  unfold D_v
  linarith

private lemma D_v_parallelogram {s : ℕ} (u v : Fin s → ℤ) :
    D_v (v + u) + D_v (v - u) = 2 * D_v v + 2 * D_v u := by
  unfold D_v
  simp_rw [Finset.sum_filter, Pi.add_apply, Pi.sub_apply]
  have hsq : ∑ j : Fin s, (v j + u j) ^ 2 + ∑ j : Fin s, (v j - u j) ^ 2 =
      2 * ∑ j : Fin s, v j ^ 2 + 2 * ∑ j : Fin s, u j ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcross :
      (∑ i : Fin s, ∑ j : Fin s, if i < j then (v i + u i) * (v j + u j) else 0) +
        (∑ i : Fin s, ∑ j : Fin s, if i < j then (v i - u i) * (v j - u j) else 0) =
        2 * (∑ i : Fin s, ∑ j : Fin s, if i < j then v i * v j else 0) +
          2 * (∑ i : Fin s, ∑ j : Fin s, if i < j then u i * u j else 0) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  linarith

/-- Exact shift identity `D_v (v + e₀) + D_v (v - e₀) = 2 * D_v v + 2`. -/
theorem D_v_shift_e1 {s : ℕ} (hs : 0 < s) (v : Fin s → ℤ) :
    let e0 : Fin s → ℤ := fun i => if i = ⟨0, hs⟩ then 1 else 0
    D_v (v + e0) + D_v (v - e0) = 2 * D_v v + 2 := by
  intro e0
  have he0 : D_v e0 = 1 := by
    unfold D_v
    have hdiag : ∑ j : Fin s, e0 j ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hs⟩]
      · simp [e0]
      · intro j _ hj
        simp [e0, hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hcross : ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j), e0 i * e0 j = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      dsimp [e0]
      split_ifs with hi hj0
      · exfalso
        have h0 : (⟨0, hs⟩ : Fin s) = ⟨0, hs⟩ := rfl
        rw [hi, hj0] at hij
        exact lt_irrefl _ hij
      · ring
      · ring
      · ring
    rw [hdiag, hcross, sub_zero]
  rw [D_v_parallelogram, he0]
  ring

/-- Any odd-norm Eisenstein integer `(a₁, a₂)` has a unit associate `(b₁, b₂)` in
`{(a₁, a₂), (-a₂, a₁ - a₂), (a₂ - a₁, -a₁)}` with both coordinates odd and the same norm. -/
theorem exists_odd_eisenstein_associate (a1 a2 : ℤ)
    (hodd : Odd (a1 ^ 2 - a1 * a2 + a2 ^ 2)) :
    ∃ b1 b2 : ℤ,
      ((b1 = a1 ∧ b2 = a2) ∨ (b1 = -a2 ∧ b2 = a1 - a2) ∨ (b1 = a2 - a1 ∧ b2 = -a1)) ∧
        Odd b1 ∧ Odd b2 ∧ b1 ^ 2 - b1 * b2 + b2 ^ 2 = a1 ^ 2 - a1 * a2 + a2 ^ 2 := by
  rcases Int.even_or_odd a1 with ⟨k1, hk1⟩ | ha1
  · rcases Int.even_or_odd a2 with ⟨k2, hk2⟩ | ha2
    · exfalso
      have hev : Even (a1 ^ 2 - a1 * a2 + a2 ^ 2) := by
        refine ⟨2 * k1 ^ 2 - 2 * k1 * k2 + 2 * k2 ^ 2, ?_⟩
        rw [hk1, hk2]
        ring
      exact (Int.not_odd_iff_even.mpr hev) hodd
    · refine ⟨-a2, a1 - a2, Or.inr (Or.inl ⟨rfl, rfl⟩), ha2.neg, ?_, by ring⟩
      rcases ha2 with ⟨k2, hk2⟩
      refine ⟨k1 - k2 - 1, ?_⟩
      rw [hk1, hk2]
      ring
  · rcases Int.even_or_odd a2 with ⟨k2, hk2⟩ | ha2
    · refine ⟨a2 - a1, -a1, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ha1.neg, by ring⟩
      rcases ha1 with ⟨k1, hk1⟩
      refine ⟨k2 - k1 - 1, ?_⟩
      rw [hk1, hk2]
      ring
    · exact ⟨a1, a2, Or.inl ⟨rfl, rfl⟩, ha1, ha2, rfl⟩

/-- Homogenized 3-division polynomial `P₃(X, L) = 3 X^4 + 3 b₆ X L^3` for `j = 0` CM curves
(`b₂ = b₄ = b₈ = 0`). -/
def divPoly_P3 {R : Type*} [CommRing R] (b6 X L : R) : R :=
  3 * X ^ 4 + 3 * b6 * X * L ^ 3

/-- Homogenized 4-division polynomial `P₄(X, L) = 2 X^6 + 10 b₆ X^3 L^3 - b₆^2 L^6` for `j = 0`
CM curves (`b₂ = b₄ = b₈ = 0`). -/
def divPoly_P4 {R : Type*} [CommRing R] (b6 X L : R) : R :=
  2 * X ^ 6 + 10 * b6 * X ^ 3 * L ^ 3 - b6 ^ 2 * L ^ 6

/-- Exact GLV homogeneity of `P₃`: scaling `(X, L) ↦ (ω λ X, λ L)` with `ω^3 = 1` multiplies
`P₃` by `ω λ^4`. -/
theorem divPoly_P3_glv_hom {R : Type*} [CommRing R] (b6 X L ω lam : R) (hω : ω ^ 3 = 1) :
    divPoly_P3 b6 (ω * lam * X) (lam * L) = ω * lam ^ 4 * divPoly_P3 b6 X L := by
  unfold divPoly_P3
  calc 3 * (ω * lam * X) ^ 4 + 3 * b6 * (ω * lam * X) * (lam * L) ^ 3
      = 3 * (ω ^ 3 * ω) * lam ^ 4 * X ^ 4 + 3 * b6 * ω * lam ^ 4 * X * L ^ 3 := by ring
    _ = 3 * (1 * ω) * lam ^ 4 * X ^ 4 + 3 * b6 * ω * lam ^ 4 * X * L ^ 3 := by rw [hω]
    _ = ω * lam ^ 4 * (3 * X ^ 4 + 3 * b6 * X * L ^ 3) := by ring

/-- Exact GLV homogeneity of `P₄`: scaling `(X, L) ↦ (ω λ X, λ L)` with `ω^3 = 1` multiplies
`P₄` by `λ^6`. -/
theorem divPoly_P4_glv_hom {R : Type*} [CommRing R] (b6 X L ω lam : R) (hω : ω ^ 3 = 1) :
    divPoly_P4 b6 (ω * lam * X) (lam * L) = lam ^ 6 * divPoly_P4 b6 X L := by
  unfold divPoly_P4
  calc 2 * (ω * lam * X) ^ 6 + 10 * b6 * (ω * lam * X) ^ 3 * (lam * L) ^ 3 - b6 ^ 2 * (lam * L) ^ 6
      = 2 * (ω ^ 3) ^ 2 * lam ^ 6 * X ^ 6 + 10 * b6 * (ω ^ 3) * lam ^ 6 * X ^ 3 * L ^ 3 -
          b6 ^ 2 * lam ^ 6 * L ^ 6 := by ring
    _ = 2 * 1 ^ 2 * lam ^ 6 * X ^ 6 + 10 * b6 * 1 * lam ^ 6 * X ^ 3 * L ^ 3 -
          b6 ^ 2 * lam ^ 6 * L ^ 6 := by rw [hω]
    _ = lam ^ 6 * (2 * X ^ 6 + 10 * b6 * X ^ 3 * L ^ 3 - b6 ^ 2 * L ^ 6) := by ring

/-! ## 3. FWHT Doubling (`eq:double`) and Half-Translate `ρ`-Collapse (Theorems A & B) -/

/-- Exact `Real.exp` scaling/shift factorization for `eq:double`. -/
theorem doubling_weight_factor (τ d_out d_1 d_2 μ_1 μ_2 : ℝ) :
    Real.exp (-2 * Real.pi * τ * (d_1 + d_2 - d_out)) =
      Real.exp (2 * Real.pi * τ * (d_out - μ_1 - μ_2)) *
        Real.exp (-2 * Real.pi * τ * (d_1 - μ_1)) *
        Real.exp (-2 * Real.pi * τ * (d_2 - μ_2)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Exact `eq:double` XOR-convolution factoring over `Fin r → ZMod 2`. -/
theorem doubling_eq_sum_factor {r : ℕ} (τ μ_H μ_0 : ℝ)
    (d_out d_H d_0 f_H f_0 : (Fin r → ZMod 2) → ℝ) (a : Fin r → ZMod 2) :
    ∑ b : Fin r → ZMod 2,
        Real.exp (-2 * Real.pi * τ * (d_H (a + b) + d_0 b - d_out a)) * f_H (a + b) * f_0 b =
      Real.exp (2 * Real.pi * τ * (d_out a - μ_H - μ_0)) *
        ∑ b : Fin r → ZMod 2,
          (Real.exp (-2 * Real.pi * τ * (d_H (a + b) - μ_H)) * f_H (a + b)) *
            (Real.exp (-2 * Real.pi * τ * (d_0 b - μ_0)) * f_0 b) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [doubling_weight_factor τ (d_out a) (d_H (a + b)) (d_0 b) μ_H μ_0]
  ring

/-- Natural-number inner product of binary vectors in `Fin s → ZMod 2`. -/
def dotZMod2 {s : ℕ} (x y : Fin s → ZMod 2) : ℕ :=
  ∑ i : Fin s, (x i).val * (y i).val

/-- Unnormalized Walsh–Hadamard transform on `(Fin s → ZMod 2) → ℝ`. -/
def wht {s : ℕ} (f : (Fin s → ZMod 2) → ℝ) (ξ : Fin s → ZMod 2) : ℝ :=
  ∑ x : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 x ξ) * f x

private lemma dotZMod2_cast_zmod {s : ℕ} (x y : Fin s → ZMod 2) :
    ((dotZMod2 x y : ℕ) : ZMod 2) = ∑ i : Fin s, x i * y i := by
  unfold dotZMod2
  push_cast
  simp only [ZMod.natCast_zmod_val]

private lemma neg_one_pow_mod_two (a b : ℕ) (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hmod : a % 2 = b % 2 := by
    have h1 := (ZMod.natCast_eq_natCast_iff a b 2).mp h
    simpa [Nat.ModEq] using h1
  have ha : (-1 : ℝ) ^ a = (-1 : ℝ) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    simp
  have hb : (-1 : ℝ) ^ b = (-1 : ℝ) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul]
    simp
  rw [ha, hb, hmod]

private lemma neg_one_pow_dot_add_left {s : ℕ} (x y z : Fin s → ZMod 2) :
    (-1 : ℝ) ^ (dotZMod2 (x + y) z) = (-1 : ℝ) ^ (dotZMod2 x z) * (-1 : ℝ) ^ (dotZMod2 y z) := by
  rw [← pow_add]
  apply neg_one_pow_mod_two
  push_cast
  rw [dotZMod2_cast_zmod, dotZMod2_cast_zmod, dotZMod2_cast_zmod, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma neg_one_pow_dot_add_right {s : ℕ} (x y z : Fin s → ZMod 2) :
    (-1 : ℝ) ^ (dotZMod2 x (y + z)) = (-1 : ℝ) ^ (dotZMod2 x y) * (-1 : ℝ) ^ (dotZMod2 x z) := by
  rw [← pow_add]
  apply neg_one_pow_mod_two
  push_cast
  rw [dotZMod2_cast_zmod, dotZMod2_cast_zmod, dotZMod2_cast_zmod, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma dotZMod2_comm {s : ℕ} (x y : Fin s → ZMod 2) : dotZMod2 x y = dotZMod2 y x := by
  unfold dotZMod2
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Walsh character orthogonality over `Fin s → ZMod 2`. -/
theorem wht_orthogonality {s : ℕ} (a : Fin s → ZMod 2) :
    ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) = if a = 0 then (2 : ℝ) ^ s else 0 := by
  split_ifs with ha
  · subst ha
    have h0 : ∀ ξ : Fin s → ZMod 2, dotZMod2 (0 : Fin s → ZMod 2) ξ = 0 := fun ξ => by
      simp [dotZMod2]
    simp_rw [h0, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · have hex : ∃ i0 : Fin s, a i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    rcases hex with ⟨i0, hi0⟩
    have ha1 : a i0 = 1 := by
      have hlt : (a i0).val < 2 := ZMod.val_lt (a i0)
      have hne : (a i0).val ≠ 0 := fun hv => hi0 (by
        rw [← ZMod.natCast_zmod_val (a i0), hv]; rfl)
      have hval1 : (a i0).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (a i0), hval1]
      rfl
    let e : (Fin s → ZMod 2) ≃ (Fin s → ZMod 2) := Equiv.addRight (Pi.single i0 1)
    have hdot_single : dotZMod2 a (Pi.single i0 (1 : ZMod 2)) = 1 := by
      unfold dotZMod2
      rw [Finset.sum_eq_single i0]
      · simp [ha1, ZMod.val_one]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hneg : ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) =
        - ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) := by
      calc ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ)
          = ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a (e ξ)) := by
              symm
              exact Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (-1 : ℝ) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              dsimp [e]
              rw [neg_one_pow_dot_add_right, hdot_single, pow_one]
        _ = - ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) := by
              rw [← Finset.sum_mul]
              ring
    linarith

/-- Exact WHT XOR-convolution theorem over `Fin r → ZMod 2`. -/
theorem wht_xor_conv {r : ℕ} (f g : (Fin r → ZMod 2) → ℝ) (a : Fin r → ZMod 2) :
    ∑ b : Fin r → ZMod 2, f (a + b) * g b =
      ((2 : ℝ) ^ r)⁻¹ * ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (wht f ξ * wht g ξ) := by
  have h1 : ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (wht f ξ * wht g ξ) =
      ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, f x * g b *
        ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) := by
    calc ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (wht f ξ * wht g ξ)
        = ∑ ξ : Fin r → ZMod 2, ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2,
            (f x * g b) * ((-1 : ℝ) ^ (dotZMod2 a ξ) * (-1 : ℝ) ^ (dotZMod2 x ξ) *
              (-1 : ℝ) ^ (dotZMod2 b ξ)) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            unfold wht
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
      _ = ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, ∑ ξ : Fin r → ZMod 2,
            f x * g b * (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [neg_one_pow_dot_add_left, neg_one_pow_dot_add_left]
      _ = ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, f x * g b *
            ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.mul_sum]
  rw [h1]
  have h2 : ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, f x * g b *
      ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) =
      (2 : ℝ) ^ r * ∑ b : Fin r → ZMod 2, f (a + b) * g b := by
    simp_rw [wht_orthogonality]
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
  rw [h2]
  have h2pow : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  field_simp [h2pow]

/-- Half-translate block matrix `Ftilde D = [[2I, 0], [-2 Dᵀ, I]]`. -/
def Ftilde {s : ℕ} (D : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ)) 0 ((-2 : ℝ) • Dᵀ) 1

/-- Exact `2s × 2s` block matrix action of `Ftilde D` on `[u' + α/2 ; k' + ρ/2]`. -/
theorem half_translate_block_mul {s : ℕ} (D : Matrix (Fin s) (Fin s) ℝ)
    (u' k' α ρ : Fin s → ℝ) :
    Ftilde D *ᵥ Sum.elim (u' + (1 / 2 : ℝ) • α) (k' + (1 / 2 : ℝ) • ρ) =
      Sum.elim (2 • u' + α) (k' - Dᵀ *ᵥ (2 • u' + α) + (1 / 2 : ℝ) • ρ) := by
  unfold Ftilde
  rw [Matrix.fromBlocks_mulVec]
  have hcomp_l : (Sum.elim (u' + (1 / 2 : ℝ) • α) (k' + (1 / 2 : ℝ) • ρ) ∘ Sum.inl) =
      u' + (1 / 2 : ℝ) • α := rfl
  have hcomp_r : (Sum.elim (u' + (1 / 2 : ℝ) • α) (k' + (1 / 2 : ℝ) • ρ) ∘ Sum.inr) =
      k' + (1 / 2 : ℝ) • ρ := rfl
  rw [hcomp_l, hcomp_r]
  ext x
  cases x with
  | inl i =>
    simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  | inr i =>
    have hvec : u' + (1 / 2 : ℝ) • α = (1 / 2 : ℝ) • (2 • u' + α) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, two_smul]
      ring
    simp only [Sum.elim_inr, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hvec, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma zmod2_val_add_carry (α ε : ZMod 2) :
    ((α.val : ℝ) + (ε.val : ℝ)) =
      2 * ((if α = 1 ∧ ε = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) + ((α + ε).val : ℝ) := by
  have hα : α.val < 2 := ZMod.val_lt α
  have hε : ε.val < 2 := ZMod.val_lt ε
  have hα_cases : α = 0 ∨ α = 1 := by
    have hlt : α.val = 0 ∨ α.val = 1 := by omega
    rcases hlt with h | h
    · left; rw [← ZMod.natCast_zmod_val α, h]; rfl
    · right; rw [← ZMod.natCast_zmod_val α, h]; rfl
  have hε_cases : ε = 0 ∨ ε = 1 := by
    have hlt : ε.val = 0 ∨ ε.val = 1 := by omega
    rcases hlt with h | h
    · left; rw [← ZMod.natCast_zmod_val ε, h]; rfl
    · right; rw [← ZMod.natCast_zmod_val ε, h]; rfl
  rcases hα_cases with rfl | rfl <;> rcases hε_cases with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 by decide]
  all_goals norm_num

/-- Diagonal shift equivalence for Theorem A: shifting `(u', α)` by the carry bit and `α + ε`
eliminates all `ε`-dependence from both the `x₁` and `x₂` quadratic-form arguments. -/
theorem diag_shift_eq_half_translate {s : ℕ} (D : Matrix (Fin s) (Fin s) ℝ) (a L : Fin s → ℝ)
    (u' k : Fin s → ℤ) (α ε : Fin s → ZMod 2) (ρ : Fin s → ℝ) :
    let zVec : (Fin s → ZMod 2) → (Fin s → ℝ) := fun v i => ((v i).val : ℝ)
    let carry : Fin s → ℤ := fun i => if α i = 1 ∧ ε i = 1 then 1 else 0
    (fun i => 2 * (u' i : ℝ) + zVec α i - (a i - zVec ε i)) =
        (fun i => 2 * ((u' i + carry i : ℤ) : ℝ) + zVec (α + ε) i - a i) ∧
      (fun i => (k i : ℝ) - (D *ᵥ (fun j => 2 * (u' j : ℝ) + zVec α j)) i -
          ((D *ᵥ zVec ε) i + 2 * L i) + ρ i / 2) =
        (fun i => (k i : ℝ) - (D *ᵥ (fun j => 2 * ((u' j + carry j : ℤ) : ℝ) +
          zVec (α + ε) j)) i - 2 * L i + ρ i / 2) := by
  intro zVec carry
  have hu_eq : (fun j => 2 * (u' j : ℝ) + zVec α j + zVec ε j) =
      (fun j => 2 * ((u' j + carry j : ℤ) : ℝ) + zVec (α + ε) j) := by
    ext j
    have hc := zmod2_val_add_carry (α j) (ε j)
    dsimp [zVec, carry]
    push_cast
    push_cast at hc
    linarith
  constructor
  · ext i
    have hi := congrFun hu_eq i
    dsimp [zVec, carry] at hi ⊢
    linarith
  · ext i
    have hmul : (D *ᵥ (fun j => 2 * (u' j : ℝ) + zVec α j)) i + (D *ᵥ zVec ε) i =
        (D *ᵥ (fun j => 2 * ((u' j + carry j : ℤ) : ℝ) + zVec (α + ε) j)) i := by
      rw [← Pi.add_apply (D *ᵥ _) (D *ᵥ _), ← Matrix.mulVec_add]
      congr 1
    linarith

/-- Exact `ρ`-collapse phase identity (Theorem B): when `u = 2u' + α`, `x₁ = u - a'`, and
`f = f₀ + (1/2) ρ`, the complex phase `exp(2πi (c' + f · u - b' · x₂))` collapses all
`ρ`-dependence into the pure binary sign `(-1) ^ (dotZMod2 ρ α)`. -/
theorem rho_collapse_phase_identity {s : ℕ} (c' : ℝ) (f0 a' b' x2 : Fin s → ℝ)
    (u' : Fin s → ℤ) (α ρ : Fin s → ZMod 2) :
    let zVec : (Fin s → ZMod 2) → (Fin s → ℝ) := fun v i => ((v i).val : ℝ)
    let uVec : Fin s → ℝ := fun i => 2 * (u' i : ℝ) + zVec α i
    let x1 : Fin s → ℝ := uVec - a'
    let f : Fin s → ℝ := f0 + (1 / 2 : ℝ) • zVec ρ
    (c' + f ⬝ᵥ uVec - b' ⬝ᵥ x2 =
        (c' + f0 ⬝ᵥ a') + (f0 ⬝ᵥ x1 + (-b') ⬝ᵥ x2) +
          ((∑ i : Fin s, ((ρ i).val : ℤ) * u' i : ℤ) : ℝ) +
          (1 / 2 : ℝ) * ((dotZMod2 ρ α : ℕ) : ℝ)) ∧
      Complex.exp (2 * Real.pi * Complex.I * ((c' + f ⬝ᵥ uVec - b' ⬝ᵥ x2 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((c' + f0 ⬝ᵥ a') + (f0 ⬝ᵥ x1 + (-b') ⬝ᵥ x2) : ℝ) : ℂ)) *
          (-1 : ℂ) ^ (dotZMod2 ρ α) := by
  intro zVec uVec x1 f
  have harg : c' + f ⬝ᵥ uVec - b' ⬝ᵥ x2 =
      (c' + f0 ⬝ᵥ a') + (f0 ⬝ᵥ x1 + (-b') ⬝ᵥ x2) +
        ((∑ i : Fin s, ((ρ i).val : ℤ) * u' i : ℤ) : ℝ) +
        (1 / 2 : ℝ) * ((dotZMod2 ρ α : ℕ) : ℝ) := by
    simp only [f, x1, uVec, zVec, dotZMod2, dotProduct, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
    have hsum1 : ∑ i : Fin s, (f0 i + (1 / 2 : ℝ) * (ρ i).val) * (2 * (u' i : ℝ) + (α i).val) =
        ∑ i : Fin s, f0 i * a' i + ∑ i : Fin s, f0 i * (2 * (u' i : ℝ) + (α i).val - a' i) +
          ∑ i : Fin s, ((ρ i).val : ℝ) * (u' i : ℝ) +
          (1 / 2 : ℝ) * ∑ i : Fin s, ((ρ i).val : ℝ) * (α i).val := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsum2 : ∑ i : Fin s, f0 i * (2 * (u' i : ℝ) + (α i).val - a' i) +
          ∑ i : Fin s, (-b' i) * x2 i =
        ∑ i : Fin s, (f0 i * (2 * (u' i : ℝ) + (α i).val - a' i) + (-b' i) * x2 i) := by
      rw [Finset.sum_add_distrib]
    have hsum3 : ∑ i : Fin s, (-b' i) * x2 i = - ∑ i : Fin s, b' i * x2 i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith [hsum1, hsum2, hsum3]
  refine ⟨harg, ?_⟩
  rw [harg]
  have hsplit : (2 : ℂ) * Real.pi * Complex.I *
      ((c' + f0 ⬝ᵥ a' + (f0 ⬝ᵥ x1 + (-b') ⬝ᵥ x2) +
        ((∑ i : Fin s, ((ρ i).val : ℤ) * u' i : ℤ) : ℝ) +
        (1 / 2 : ℝ) * ((dotZMod2 ρ α : ℕ) : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((c' + f0 ⬝ᵥ a') + (f0 ⬝ᵥ x1 + (-b') ⬝ᵥ x2) : ℝ) : ℂ) +
        ((∑ i : Fin s, ((ρ i).val : ℤ) * u' i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((dotZMod2 ρ α : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_add]
  have hint : Complex.exp (((∑ i : Fin s, ((ρ i).val : ℤ) * u' i : ℤ) : ℂ) *
      (2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_int_mul_two_pi_mul_I]
  have hhalf : Complex.exp (((dotZMod2 ρ α : ℕ) : ℂ) * (Real.pi * Complex.I)) =
      (-1 : ℂ) ^ (dotZMod2 ρ α) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hint, mul_one, hhalf]

/-- Theorem A finite-sum WHT identity: one outer WHT over `ρ : Fin s → ZMod 2` of the
pre-transformed table `∑ γ, (-1)^(ρ · γ) U(γ, ρ)` evaluates the shifted-parity sum
`∑ α, ∑ ρ, (-1)^(ρ · α) U(α + ε, ρ)` for all `2^s` diagonal entries `ε` simultaneously. -/
theorem theorem_A_finite_wht_identity {s : ℕ}
    (U : (Fin s → ZMod 2) → (Fin s → ZMod 2) → ℝ) (ε : Fin s → ZMod 2) :
    ∑ ρ : Fin s → ZMod 2,
        (-1 : ℝ) ^ (dotZMod2 ε ρ) *
          ∑ γ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 ρ γ) * U γ ρ =
      ∑ α : Fin s → ZMod 2, ∑ ρ : Fin s → ZMod 2,
        (-1 : ℝ) ^ (dotZMod2 ρ α) * U (α + ε) ρ := by
  calc ∑ ρ : Fin s → ZMod 2,
        (-1 : ℝ) ^ (dotZMod2 ε ρ) *
          ∑ γ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 ρ γ) * U γ ρ
      = ∑ ρ : Fin s → ZMod 2, ∑ γ : Fin s → ZMod 2,
          (-1 : ℝ) ^ (dotZMod2 ρ (γ + ε)) * U γ ρ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [dotZMod2_comm ε ρ, neg_one_pow_dot_add_right]
          ring
    _ = ∑ ρ : Fin s → ZMod 2, ∑ α : Fin s → ZMod 2,
          (-1 : ℝ) ^ (dotZMod2 ρ α) * U (α + ε) ρ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          let e : (Fin s → ZMod 2) ≃ (Fin s → ZMod 2) := Equiv.addRight ε
          symm
          refine Fintype.sum_equiv e _ _ fun α => ?_
          dsimp [e]
          have hchar : α + ε + ε = α := by
            ext i
            simp only [Pi.add_apply]
            have h2 : ε i + ε i = 0 := CharTwo.add_self_eq_zero (ε i)
            rw [add_assoc, h2, add_zero]
          rw [hchar]
    _ = ∑ α : Fin s → ZMod 2, ∑ ρ : Fin s → ZMod 2,
          (-1 : ℝ) ^ (dotZMod2 ρ α) * U (α + ε) ρ := Finset.sum_comm

end GlvNetFwht
