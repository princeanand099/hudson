/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers
import Hudson.SphereHarmonicLaplacian
import Hudson.ZeroLocusSphere
import Hudson.PiRotation

/-!
# Universal π-Rotation Orthogonality (Proposition 3.3, Section 3.3)

Proves `proposition_3_3_universal_pi_rotation_orthogonality`: for every `twoJ > 0` and every
unit vector `ψ ∈ ℋ_j`, there exists `a₀ ∈ S²` such that `⟨ψ | exp(-i π a₀ · J) | ψ⟩ = 0`.
- For half-integer spin (`twoJ` odd), `exp(-i π (-a) · J) = -exp(-i π a · J)` and the
  expectation value is purely imaginary, so IVT along a great circle yields a zero.
- For integer spin (`twoJ = 2j`, `j ≥ 1`), we construct the `2j + 1` solid harmonic
  polynomials `v_k ∈ ℂ[x, y, z]` of degree `j` satisfying `(n · J) v(n) = 0` via the
  orbital angular momentum identity `x L_x + y L_y + z L_z = 0`, apply `lemma_3_1_zero_locus_sphere`
  to `Q_ψ = ∑_k conj(ψ_k) v_k`, and combine with `lemma_3_2_equatorial_pi_rotation_average`.
-/

open scoped Matrix ComplexConjugate BigOperators
open MvPolynomial

namespace Hudson

/-! ### 1. Orbital Angular Momentum Operators on `MvPolynomial (Fin 3) ℂ` -/

noncomputable def orbLx (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  -C Complex.I * (X 1 * pderiv 2 Q - X 2 * pderiv 1 Q)

noncomputable def orbLy (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  -C Complex.I * (X 2 * pderiv 0 Q - X 0 * pderiv 2 Q)

noncomputable def orbLz (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  -C Complex.I * (X 0 * pderiv 1 Q - X 1 * pderiv 0 Q)

noncomputable def orbLp (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  orbLx Q + C Complex.I * orbLy Q

noncomputable def orbLm (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  orbLx Q - C Complex.I * orbLy Q

lemma orbDot_eq_zero (Q : MvPolynomial (Fin 3) ℂ) :
    X 0 * orbLx Q + X 1 * orbLy Q + X 2 * orbLz Q = 0 := by
  unfold orbLx orbLy orbLz; ring

lemma orbLx_add (P Q : MvPolynomial (Fin 3) ℂ) : orbLx (P + Q) = orbLx P + orbLx Q := by
  unfold orbLx; simp only [map_add]; ring

lemma orbLy_add (P Q : MvPolynomial (Fin 3) ℂ) : orbLy (P + Q) = orbLy P + orbLy Q := by
  unfold orbLy; simp only [map_add]; ring

lemma orbLz_add (P Q : MvPolynomial (Fin 3) ℂ) : orbLz (P + Q) = orbLz P + orbLz Q := by
  unfold orbLz; simp only [map_add]; ring

lemma orbLp_add (P Q : MvPolynomial (Fin 3) ℂ) : orbLp (P + Q) = orbLp P + orbLp Q := by
  unfold orbLp; rw [orbLx_add, orbLy_add]; ring

lemma orbLm_add (P Q : MvPolynomial (Fin 3) ℂ) : orbLm (P + Q) = orbLm P + orbLm Q := by
  unfold orbLm; rw [orbLx_add, orbLy_add]; ring

lemma orbLx_C_mul (c : ℂ) (Q : MvPolynomial (Fin 3) ℂ) : orbLx (C c * Q) = C c * orbLx Q := by
  unfold orbLx; simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, zero_add]; ring

lemma orbLy_C_mul (c : ℂ) (Q : MvPolynomial (Fin 3) ℂ) : orbLy (C c * Q) = C c * orbLy Q := by
  unfold orbLy; simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, zero_add]; ring

lemma orbLz_C_mul (c : ℂ) (Q : MvPolynomial (Fin 3) ℂ) : orbLz (C c * Q) = C c * orbLz Q := by
  unfold orbLz; simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, zero_add]; ring

lemma orbLp_C_mul (c : ℂ) (Q : MvPolynomial (Fin 3) ℂ) : orbLp (C c * Q) = C c * orbLp Q := by
  unfold orbLp; rw [orbLx_C_mul, orbLy_C_mul]; ring

lemma orbLm_C_mul (c : ℂ) (Q : MvPolynomial (Fin 3) ℂ) : orbLm (C c * Q) = C c * orbLm Q := by
  unfold orbLm; rw [orbLx_C_mul, orbLy_C_mul]; ring

lemma orbLp_eq (Q : MvPolynomial (Fin 3) ℂ) :
    orbLp Q = X 2 * (pderiv 0 Q + C Complex.I * pderiv 1 Q) - (X 0 + C Complex.I * X 1) * pderiv 2 Q := by
  unfold orbLp orbLx orbLy
  have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination (-(X 2 * pderiv 0 Q - X 0 * pderiv 2 Q)) * hI2

lemma orbLm_eq (Q : MvPolynomial (Fin 3) ℂ) :
    orbLm Q = -X 2 * (pderiv 0 Q - C Complex.I * pderiv 1 Q) + (X 0 - C Complex.I * X 1) * pderiv 2 Q := by
  unfold orbLm orbLx orbLy
  have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination (X 2 * pderiv 0 Q - X 0 * pderiv 2 Q) * hI2

lemma orbLz_comm_orbLm (Q : MvPolynomial (Fin 3) ℂ) :
    orbLz (orbLm Q) = orbLm (orbLz Q) - orbLm Q := by
  rw [orbLm_eq, orbLm_eq]
  unfold orbLz
  have h01 := pderiv_comm_fin3 Q 1 0
  have h02 := pderiv_comm_fin3 Q 2 0
  have h12 := pderiv_comm_fin3 Q 2 1
  have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) ^ 2 = -1 := by
    rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, h01, h02, h12]
  ring_nf; simp only [hI2]; ring

lemma orbLp_comm_orbLm (Q : MvPolynomial (Fin 3) ℂ) :
    orbLp (orbLm Q) - orbLm (orbLp Q) = C 2 * orbLz Q := by
  rw [orbLp_eq, orbLm_eq, orbLm_eq, orbLp_eq]
  unfold orbLz
  have h01 := pderiv_comm_fin3 Q 1 0
  have h02 := pderiv_comm_fin3 Q 2 0
  have h12 := pderiv_comm_fin3 Q 2 1
  have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, h01, h02, h12]
  rw [show (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 from map_ofNat C 2]
  ring

lemma mvLaplacian3_orbLm (Q : MvPolynomial (Fin 3) ℂ) (hharm : mvLaplacian3 Q = 0) :
    mvLaplacian3 (orbLm Q) = 0 := by
  have hcomm : mvLaplacian3 (orbLm Q) = orbLm (mvLaplacian3 Q) := by
    rw [orbLm_eq, orbLm_eq]
    unfold mvLaplacian3
    have h10 := pderiv_comm_fin3 Q 1 0
    have h20 := pderiv_comm_fin3 Q 2 0
    have h21 := pderiv_comm_fin3 Q 2 1
    simp only [map_add, map_sub, map_neg, map_zero, Derivation.map_one_eq_zero,
      Derivation.leibniz, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    -- Commute third-order partials to canonical order.
    have c001 : pderiv 0 (pderiv 0 (pderiv 1 Q)) = pderiv 1 (pderiv 0 (pderiv 0 Q)) := by
      rw [pderiv_comm_fin3 _ 0 1, pderiv_comm_fin3 _ 0 1]
    have c002 : pderiv 0 (pderiv 0 (pderiv 2 Q)) = pderiv 2 (pderiv 0 (pderiv 0 Q)) := by
      rw [pderiv_comm_fin3 _ 0 2, pderiv_comm_fin3 _ 0 2]
    have c110 : pderiv 1 (pderiv 1 (pderiv 0 Q)) = pderiv 0 (pderiv 1 (pderiv 1 Q)) := by
      rw [pderiv_comm_fin3 _ 1 0, pderiv_comm_fin3 _ 1 0]
    have c112 : pderiv 1 (pderiv 1 (pderiv 2 Q)) = pderiv 2 (pderiv 1 (pderiv 1 Q)) := by
      rw [pderiv_comm_fin3 _ 1 2, pderiv_comm_fin3 _ 1 2]
    have c220 : pderiv 2 (pderiv 2 (pderiv 0 Q)) = pderiv 0 (pderiv 2 (pderiv 2 Q)) := by
      rw [pderiv_comm_fin3 _ 2 0, pderiv_comm_fin3 _ 2 0]
    have c221 : pderiv 2 (pderiv 2 (pderiv 1 Q)) = pderiv 1 (pderiv 2 (pderiv 2 Q)) := by
      rw [pderiv_comm_fin3 _ 2 1, pderiv_comm_fin3 _ 2 1]
    rw [c001, c002, c110, c112, c220, c221, h20, h21]
    ring
  rw [hcomm, hharm, orbLm_eq]
  simp

lemma isHomogeneous_orbLm {j : ℕ} (hj : 1 ≤ j) {Q : MvPolynomial (Fin 3) ℂ}
    (hQ : Q.IsHomogeneous j) : (orbLm Q).IsHomogeneous j := by
  have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  have hQ' : Q.IsHomogeneous ((j - 1) + 1) := by rwa [← hj1]
  have hd0 : (pderiv 0 Q).IsHomogeneous (j - 1) := isHomogeneous_pderiv hQ' 0
  have hd1 : (pderiv 1 Q).IsHomogeneous (j - 1) := isHomogeneous_pderiv hQ' 1
  have hd2 : (pderiv 2 Q).IsHomogeneous (j - 1) := isHomogeneous_pderiv hQ' 2
  rw [orbLm_eq]
  have h1 : (pderiv 0 Q - C Complex.I * pderiv 1 Q).IsHomogeneous (j - 1) := by
    refine hd0.sub ?_
    rw [show j - 1 = 0 + (j - 1) by omega]
    exact (MvPolynomial.isHomogeneous_C _ _).mul hd1
  have h2 : (-X 2 * (pderiv 0 Q - C Complex.I * pderiv 1 Q)).IsHomogeneous j := by
    rw [show j = 1 + (j - 1) by omega]
    exact (MvPolynomial.isHomogeneous_X ℂ 2).neg.mul h1
  have h3 : ((X 0 - C Complex.I * X 1) * pderiv 2 Q).IsHomogeneous j := by
    rw [show j = 1 + (j - 1) by omega]
    have hlin : (X 0 - C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      refine (MvPolynomial.isHomogeneous_X ℂ 0).sub ?_
      rw [show (1 : ℕ) = 0 + 1 by omega]
      exact (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ 1)
    exact hlin.mul hd2
  exact h2.add h3

end Hudson

/-! ### 2. Solid Harmonic Ladder & Eigenvalue Bounds -/

namespace Hudson

lemma orbLz_linear_u : orbLz (X 0 + C Complex.I * X 1) = X 0 + C Complex.I * X 1 := by
  unfold orbLz
  simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination -X 0 * hI2

lemma orbLz_linear_v : orbLz (X 0 - C Complex.I * X 1) = -(X 0 - C Complex.I * X 1) := by
  unfold orbLz
  simp only [map_sub, Derivation.leibniz, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination X 0 * hI2

lemma orbLz_X2 : orbLz (X 2) = 0 := by
  unfold orbLz
  simp only [pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, sub_self]

lemma orbLz_mul (P Q : MvPolynomial (Fin 3) ℂ) : orbLz (P * Q) = orbLz P * Q + P * orbLz Q := by
  unfold orbLz
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

lemma orbLz_pow (P : MvPolynomial (Fin 3) ℂ) (k : ℕ) :
    orbLz (P ^ k) = C (k : ℂ) * P ^ (k - 1) * orbLz P := by
  induction k with
  | zero => unfold orbLz; simp
  | succ n ih =>
    rw [pow_succ, orbLz_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : P ^ (m + 1) = P ^ m * P := pow_succ P m
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [h1]; ring

lemma orbLp_top_pow (j : ℕ) : orbLp ((X 0 + C Complex.I * X 1) ^ j) = 0 := by
  rw [orbLp_eq]
  have hd : ∀ (i : Fin 3) (k : ℕ), pderiv i ((X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) ^ k) =
      if k = 0 then 0 else C (k : ℂ) * (X 0 + C Complex.I * X 1) ^ (k - 1) *
        pderiv i (X 0 + C Complex.I * X 1) := by
    intro i k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with hm
      · subst hm; simp
      · have h1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
        have hpow : (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) ^ (m - 1) * (X 0 + C Complex.I * X 1) =
            (X 0 + C Complex.I * X 1) ^ m := by rw [← pow_succ, h1]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
        linear_combination (C (m : ℂ) * pderiv i (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ)) * hpow
  rw [hd 0 j, hd 1 j, hd 2 j]
  split_ifs with hj
  · simp
  · simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination (X 2 * C (j : ℂ) * (X 0 + C Complex.I * X 1) ^ (j - 1)) * hI2

lemma mvLaplacian3_top_pow (j : ℕ) : mvLaplacian3 ((X 0 + C Complex.I * X 1) ^ j) = 0 := by
  have hd : ∀ (i : Fin 3) (k : ℕ), pderiv i ((X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) ^ k) =
      if k = 0 then 0 else C (k : ℂ) * (X 0 + C Complex.I * X 1) ^ (k - 1) *
        pderiv i (X 0 + C Complex.I * X 1) := by
    intro i k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with hm
      · subst hm; simp
      · have h1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
        have hpow : (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) ^ (m - 1) * (X 0 + C Complex.I * X 1) =
            (X 0 + C Complex.I * X 1) ^ m := by rw [← pow_succ, h1]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
        linear_combination (C (m : ℂ) * pderiv i (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ)) * hpow
  have hlin0 : pderiv 0 (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) = 1 := by
    simp [Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  have hlin1 : pderiv 1 (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) = C Complex.I := by
    simp [Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  have hlin2 : pderiv 2 (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) = 0 := by
    simp [Derivation.leibniz, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  unfold mvLaplacian3
  rw [hd 0 j, hd 1 j, hd 2 j, hlin0, hlin1, hlin2]
  split_ifs with hj
  · simp
  · simp only [mul_one, mul_zero, map_zero, add_zero, Derivation.leibniz, pderiv_C, smul_eq_mul,
      zero_mul, zero_add, hd 0 (j - 1), hd 1 (j - 1), hlin0, hlin1]
    split_ifs with hj1
    · simp
    · have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      linear_combination (C (j : ℂ) * C ((j - 1 : ℕ) : ℂ) * (X 0 + C Complex.I * X 1) ^ (j - 1 - 1)) * hI2

/-- No nonzero homogeneous polynomial of degree `j` can be an `orbLz`-eigenfunction with
eigenvalue `m : ℤ` satisfying `|m| > j`. -/
lemma eq_zero_of_orbLz_eigenvalue_gt {j : ℕ} {Q : MvPolynomial (Fin 3) ℂ}
    (hQ : Q.IsHomogeneous j) {m : ℤ} (hm : (j : ℤ) < |m|)
    (heig : orbLz Q = C (m : ℂ) * Q) : Q = 0 := by
  -- Use the linear automorphism `Ψ(X0, X1, X2) = (X0 + i X1, X0 - i X1, X2)` and its inverse `Φ`.
  let Ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval ![X 0 + C Complex.I * X 1, X 0 - C Complex.I * X 1, X 2]
  let Φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval ![C (1 / 2 : ℂ) * (X 0 + X 1), C (1 / (2 * Complex.I) : ℂ) * (X 0 - X 1), X 2]
  have hΨΦ_hom : Ψ.comp Φ = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro k
    fin_cases k
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, Φ, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_mul, map_add, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) * 2 = 1 := by
        rw [← map_ofNat C 2, ← map_mul]; norm_num
      linear_combination X 0 * h2
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, Φ, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_mul, map_sub, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have hc : (C (1 / (2 * Complex.I) : ℂ) : MvPolynomial (Fin 3) ℂ) * (2 * C Complex.I) = 1 := by
        rw [← map_ofNat C 2, ← map_mul, ← map_mul]
        rw [show (1 / (2 * Complex.I) : ℂ) * (2 * Complex.I) = 1 by field_simp [Complex.I_ne_zero], map_one]
      linear_combination X 1 * hc
    · simp [Ψ, Φ]
  have hΨΦ : ∀ P : MvPolynomial (Fin 3) ℂ, Ψ (Φ P) = P := fun P ↦ AlgHom.congr_fun hΨΦ_hom P
  have hΦΨ_hom : Φ.comp Ψ = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro k
    fin_cases k
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, Φ, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have hc : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C (1 / (2 * Complex.I) : ℂ) = C (1 / 2 : ℂ) := by
        rw [← map_mul]; congr 1; field_simp [Complex.I_ne_zero]
      have hc2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) + C (1 / 2 : ℂ) = 1 := by
        rw [← map_add]; norm_num
      linear_combination (X 0 - X 1) * hc + X 0 * hc2
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, Φ, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_sub, map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have hc : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C (1 / (2 * Complex.I) : ℂ) = C (1 / 2 : ℂ) := by
        rw [← map_mul]; congr 1; field_simp [Complex.I_ne_zero]
      have hc2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) + C (1 / 2 : ℂ) = 1 := by
        rw [← map_add]; norm_num
      linear_combination -(X 0 - X 1) * hc + X 1 * hc2
    · simp [Ψ, Φ]
  have hΦΨ : ∀ P : MvPolynomial (Fin 3) ℂ, Φ (Ψ P) = P := fun P ↦ AlgHom.congr_fun hΦΨ_hom P
  let R := Φ Q
  have hR_hom : R.IsHomogeneous j := by
    -- `Φ` maps homogeneous degree `j` polynomials to homogeneous degree `j` polynomials.
    dsimp [R]
    rw [Q.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    have hdeg : d 0 + d 1 + d 2 = j := by
      have h := hQ (MvPolynomial.mem_support_iff.mp hd)
      have hs : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
      omega
    rw [monomial_fin3_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    have h0 : (Φ (X 0)).IsHomogeneous 1 := by
      simp only [Φ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      rw [show (1 : ℕ) = 0 + 1 by omega]
      exact (MvPolynomial.isHomogeneous_C _ _).mul
        ((MvPolynomial.isHomogeneous_X ℂ 0).add (MvPolynomial.isHomogeneous_X ℂ 1))
    have h1 : (Φ (X 1)).IsHomogeneous 1 := by
      simp only [Φ, MvPolynomial.aeval_X, Matrix.cons_val_one]
      rw [show (1 : ℕ) = 0 + 1 by omega]
      exact (MvPolynomial.isHomogeneous_C _ _).mul
        ((MvPolynomial.isHomogeneous_X ℂ 0).sub (MvPolynomial.isHomogeneous_X ℂ 1))
    have h2 : (Φ (X 2)).IsHomogeneous 1 := by
      simp only [Φ, MvPolynomial.aeval_X, Matrix.cons_val]
      exact MvPolynomial.isHomogeneous_X ℂ 2
    rw [show j = 0 + (d 0 + (d 1 + d 2)) by omega]
    have hC : (Φ (C (Q.coeff d))).IsHomogeneous 0 := by
      simp [Φ, MvPolynomial.isHomogeneous_C]
    exact hC.mul ((by simpa using h0.pow (d 0)).mul
      ((by simpa using h1.pow (d 1)).mul (by simpa using h2.pow (d 2))))
  -- Compute `orbLz (Ψ (monomial d c)) = C ((d 0 - d 1 : ℤ) : ℂ) * Ψ (monomial d c)`.
  have horb_mon : ∀ (d : Fin 3 →₀ ℕ) (c : ℂ),
      orbLz (Ψ (MvPolynomial.monomial d c)) =
        C (((d 0 : ℤ) - (d 1 : ℤ) : ℤ) : ℂ) * Ψ (MvPolynomial.monomial d c) := by
    intro d c
    rw [monomial_fin3_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp only [Ψ, MvPolynomial.aeval_X, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [orbLz_C_mul, orbLz_mul, orbLz_mul, orbLz_pow, orbLz_pow, orbLz_pow,
      orbLz_linear_u, orbLz_linear_v, orbLz_X2, mul_zero, add_zero]
    have hu : (X 0 + C Complex.I * X 1) ^ (d 0 - 1) * (X 0 + C Complex.I * X 1) =
        if d 0 = 0 then (X 0 + C Complex.I * X 1) else (X 0 + C Complex.I * X 1) ^ d 0 := by
      split_ifs with h0
      · subst h0; simp
      · rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    have hv : (X 0 - C Complex.I * X 1) ^ (d 1 - 1) * (X 0 - C Complex.I * X 1) =
        if d 1 = 0 then (X 0 - C Complex.I * X 1) else (X 0 - C Complex.I * X 1) ^ d 1 := by
      split_ifs with h1
      · subst h1; simp
      · rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)]
    push_cast; simp only [map_sub]
    by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> simp [h0, h1] at hu hv ⊢
    · ring
    · linear_combination -(C c * C (d 1 : ℂ) * X 2 ^ d 2) * hv
    · linear_combination (C c * C (d 0 : ℂ) * X 2 ^ d 2) * hu
    · linear_combination (C c * C (d 0 : ℂ) * (X 0 - C Complex.I * X 1) ^ d 1 * X 2 ^ d 2) * hu -
        (C c * C (d 1 : ℂ) * (X 0 + C Complex.I * X 1) ^ d 0 * X 2 ^ d 2) * hv
  have hQ_eq : Q = Ψ R := (hΨΦ Q).symm
  have horb_R : orbLz Q = Ψ (∑ d ∈ R.support, MvPolynomial.monomial d
      (R.coeff d * (((d 0 : ℤ) - (d 1 : ℤ) : ℤ) : ℂ))) := by
    rw [hQ_eq, R.as_sum, map_sum, map_sum]
    have horb_sum : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 3) ℂ),
        orbLz (∑ d ∈ s, f d) = ∑ d ∈ s, orbLz (f d) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => unfold orbLz; simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, orbLz_add, ih]
    rw [horb_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [horb_mon, show MvPolynomial.monomial d (R.coeff d * (((d 0 : ℤ) - (d 1 : ℤ) : ℤ) : ℂ)) =
        C (((d 0 : ℤ) - (d 1 : ℤ) : ℤ) : ℂ) * MvPolynomial.monomial d (R.coeff d) by
      rw [C_mul_monomial, mul_comm], map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hR_eq : ∑ d ∈ R.support, MvPolynomial.monomial d
      (R.coeff d * (((d 0 : ℤ) - (d 1 : ℤ) : ℤ) : ℂ)) = C (m : ℂ) * R := by
    have h1 := congr_arg Φ (horb_R.symm.trans heig)
    rw [hΦΨ, map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq] at h1
    exact h1
  have hR0 : R = 0 := by
    ext d
    by_cases hd : d ∈ R.support
    · have hcoeff := congr_arg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff d) hR_eq
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d] at hcoeff
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_C_mul] at hcoeff
        have hne : R.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have heq_m : (((d 0 : ℤ) - (d 1 : ℤ) : ℤ) : ℂ) = (m : ℂ) :=
          mul_left_cancel₀ hne (by linear_combination hcoeff)
        have hm_int : (d 0 : ℤ) - (d 1 : ℤ) = m := by exact_mod_cast heq_m
        have hdeg : d 0 + d 1 + d 2 = j := by
          have h := hR_hom hne
          have hs : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
          omega
        have habs : |(d 0 : ℤ) - (d 1 : ℤ)| ≤ (j : ℤ) := by
          rw [abs_le]; constructor <;> omega
        omega
      · intro d' _ hd'; simp [MvPolynomial.coeff_monomial, hd']
      · intro h; exact absurd hd h
    · exact MvPolynomial.notMem_support_iff.mp hd
  rw [hQ_eq, hR0, map_zero]

end Hudson

/-! ### 3. Solid Harmonic Ladder & Proof of Proposition 3.3 -/

namespace Hudson

/-- Normalization factor `c_r = √((2j - r)(r + 1))` for the solid harmonic ladder. -/
noncomputable def solidHarmFactor (j r : ℕ) : ℝ :=
  Real.sqrt (((2 * j - r) * (r + 1) : ℕ) : ℝ)

lemma solidHarmFactor_pos {j r : ℕ} (hr : r < 2 * j) : 0 < solidHarmFactor j r := by
  unfold solidHarmFactor
  refine Real.sqrt_pos.mpr (Nat.cast_pos.mpr ?_)
  exact Nat.mul_pos (Nat.sub_pos_of_lt hr) (Nat.succ_pos r)

/-- Unnormalized-to-unit-sphere solid harmonics `solidHarm j r` (`r = 0, ..., 2j`, `m = j - r`). -/
noncomputable def solidHarm (j : ℕ) : ℕ → MvPolynomial (Fin 3) ℂ
  | 0 => (X 0 + C Complex.I * X 1) ^ j
  | r + 1 => C ((solidHarmFactor j r)⁻¹ : ℂ) * orbLm (solidHarm j r)

lemma solidHarm_hom {j : ℕ} (hj : 1 ≤ j) (r : ℕ) : (solidHarm j r).IsHomogeneous j := by
  induction r with
  | zero =>
    have hlin : (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      refine (MvPolynomial.isHomogeneous_X ℂ 0).add ?_
      rw [show (1 : ℕ) = 0 + 1 by omega]
      exact (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ 1)
    simpa [solidHarm] using hlin.pow j
  | succ k ih =>
    unfold solidHarm
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) ((solidHarmFactor j k)⁻¹ : ℂ)).mul
      (isHomogeneous_orbLm hj ih)

lemma solidHarm_harm (j r : ℕ) : mvLaplacian3 (solidHarm j r) = 0 := by
  induction r with
  | zero => exact mvLaplacian3_top_pow j
  | succ k ih =>
    unfold solidHarm
    have hC : ∀ (c : ℂ) (P : MvPolynomial (Fin 3) ℂ), mvLaplacian3 (C c * P) = C c * mvLaplacian3 P := by
      intro c P; unfold mvLaplacian3
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, zero_add]
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, zero_add]; ring
    rw [hC, mvLaplacian3_orbLm _ ih, mul_zero]

lemma solidHarm_orbLz (j r : ℕ) :
    orbLz (solidHarm j r) = C (((j : ℤ) - (r : ℤ) : ℤ) : ℂ) * solidHarm j r := by
  induction r with
  | zero =>
    unfold solidHarm
    rw [orbLz_pow, orbLz_linear_u]
    cases j with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_zero, sub_zero, Int.cast_natCast]
      rw [mul_assoc, ← pow_succ]
  | succ k ih =>
    unfold solidHarm
    rw [orbLz_C_mul, orbLz_comm_orbLm, ih, orbLm_C_mul]
    have hsub : C (((j : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) =
        C (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) - 1 := by
      push_cast; simp only [map_sub, map_add, map_one]; ring
    rw [hsub]; ring

lemma solidHarm_orbLp (j : ℕ) :
    ∀ r ≤ 2 * j,
      (r = 0 → orbLp (solidHarm j r) = 0) ∧
      (∀ k, r = k + 1 → orbLp (solidHarm j r) = C (solidHarmFactor j k : ℂ) * solidHarm j k) := by
  intro r hr
  induction r with
  | zero =>
    exact ⟨fun _ ↦ orbLp_top_pow j, fun _ h ↦ by omega⟩
  | succ k ih =>
    refine ⟨fun h ↦ by omega, fun k' hk' ↦ ?_⟩
    have hkk : k' = k := by omega
    subst k'
    unfold solidHarm
    rw [orbLp_C_mul]
    have hcomm := orbLp_comm_orbLm (solidHarm j k)
    have hLpLm : orbLp (orbLm (solidHarm j k)) = orbLm (orbLp (solidHarm j k)) + C 2 * orbLz (solidHarm j k) := by
      linear_combination hcomm
    rw [hLpLm, solidHarm_orbLz]
    have hck_pos : 0 < solidHarmFactor j k := solidHarmFactor_pos (by omega)
    have hck_sq : (solidHarmFactor j k : ℂ) ^ 2 = (((2 * j - k) * (k + 1) : ℕ) : ℂ) := by
      unfold solidHarmFactor
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg _)
    cases k with
    | zero =>
      rw [(ih (by omega)).1 rfl, orbLm_eq]
      simp only [map_zero, mul_zero, sub_zero, add_zero, zero_add, Nat.cast_zero]
      have h2j : (C ((solidHarmFactor j 0)⁻¹ : ℂ) : MvPolynomial (Fin 3) ℂ) * (C 2 * C ((j : ℤ) : ℂ)) =
          C (solidHarmFactor j 0 : ℂ) := by
        rw [← map_mul, ← map_mul]
        congr 1
        have hne : (solidHarmFactor j 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hck_pos.ne'
        have hsq : (solidHarmFactor j 0 : ℂ) ^ 2 = 2 * (j : ℂ) := by
          simpa using hck_sq
        field_simp [hne]; push_cast; linear_combination -hsq
      rw [← mul_assoc, ← mul_assoc, h2j]
    | succ m =>
      rw [(ih (by omega)).2 m rfl, orbLm_C_mul]
      have hrec : orbLm (solidHarm j m) = C (solidHarmFactor j m : ℂ) * solidHarm j (m + 1) := by
        have hcm_pos : 0 < solidHarmFactor j m := solidHarmFactor_pos (by omega)
        have hne : (solidHarmFactor j m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcm_pos.ne'
        unfold solidHarm
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
      rw [hrec]
      have hcoeff : (C ((solidHarmFactor j (m + 1))⁻¹ : ℂ) : MvPolynomial (Fin 3) ℂ) *
          (C (solidHarmFactor j m : ℂ) * C (solidHarmFactor j m : ℂ) +
            C 2 * C (((j : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ)) =
          C (solidHarmFactor j (m + 1) : ℂ) := by
        rw [← map_mul, ← map_mul, ← map_add, ← map_mul]
        congr 1
        have hne : (solidHarmFactor j (m + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hck_pos.ne'
        have hcm_sq : (solidHarmFactor j m : ℂ) ^ 2 = (((2 * j - m) * (m + 1) : ℕ) : ℂ) := by
          unfold solidHarmFactor; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg _)
        have hnat : ((2 * j - m) * (m + 1) : ℤ) + 2 * ((j : ℤ) - ((m + 1 : ℕ) : ℤ)) =
            ((2 * j - (m + 1)) * (m + 2) : ℤ) := by
          have hm1 : m + 1 ≤ 2 * j := by omega
          have hm0 : m ≤ 2 * j := by omega
          zify [hm1, hm0]; ring
        have hC_id : (solidHarmFactor j m : ℂ) * (solidHarmFactor j m : ℂ) +
            2 * (((j : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) = (solidHarmFactor j (m + 1) : ℂ) ^ 2 := by
          rw [← sq, hcm_sq, hck_sq]
          exact_mod_cast hnat
        rw [hC_id]; field_simp [hne]
      linear_combination (solidHarm j (m + 1)) * hcoeff

lemma solidHarm_orbLm_last {j : ℕ} (hj : 1 ≤ j) : orbLm (solidHarm j (2 * j)) = 0 := by
  refine eq_zero_of_orbLz_eigenvalue_gt (isHomogeneous_orbLm hj (solidHarm_hom hj (2 * j)))
    (m := -((j : ℤ) + 1)) (by rw [abs_neg, abs_of_pos (by omega)]; omega) ?_
  rw [orbLz_comm_orbLm, solidHarm_orbLz, orbLm_C_mul]
  have hcast : (C ((-((j : ℤ) + 1) : ℤ) : ℂ) : MvPolynomial (Fin 3) ℂ) =
      C (((j : ℤ) - ((2 * j : ℕ) : ℤ) : ℤ) : ℂ) - 1 := by
    push_cast; simp only [map_sub, map_add, map_neg, map_one]; ring
  rw [hcast]; ring

lemma solidHarm_ne_zero {j r : ℕ} (hr : r ≤ 2 * j) : solidHarm j r ≠ 0 := by
  induction r with
  | zero =>
    intro h0
    have hev := congr_arg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℂ)) h0
    simp [solidHarm] at hev
  | succ k ih =>
    intro h0
    have hLp := (solidHarm_orbLp j (k + 1) hr).2 k rfl
    rw [h0, orbLp_eq] at hLp
    simp only [map_zero, mul_zero, add_zero, sub_self] at hLp
    have hck_ne : (C (solidHarmFactor j k : ℂ) : MvPolynomial (Fin 3) ℂ) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (solidHarmFactor_pos (by omega)).ne')
    exact ih (by omega) ((mul_eq_zero.mp hLp.symm).resolve_left hck_ne)

lemma solidHarm_eval_pole_nonzero {j : ℕ} :
    MvPolynomial.eval (![0, 0, 1] : Fin 3 → ℂ) (solidHarm j j) ≠ 0 := by
  -- Evaluate `solidHarm j r` along `p(t) = (t, -i t, 1)`: `eval (p t) (solidHarm j r) = c_r * t^(j - r)` with `c_r ≠ 0`.
  have hpath : ∀ r ≤ j, ∃ c : ℂ, c ≠ 0 ∧ ∀ t : ℝ,
      MvPolynomial.eval (![(t : ℂ), -Complex.I * (t : ℂ), 1] : Fin 3 → ℂ) (solidHarm j r) =
        c * (t : ℂ) ^ (j - r) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨(2 : ℂ) ^ j, pow_ne_zero j (by norm_num), fun t ↦ ?_⟩
      simp only [solidHarm, Nat.sub_zero, map_pow, map_add, map_mul, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hI2 : Complex.I * (-Complex.I * (t : ℂ)) = (t : ℂ) := by
        linear_combination -(t : ℂ) * Complex.I_mul_I
      rw [hI2, ← two_mul, mul_pow]
    | succ k ih =>
      obtain ⟨c, hc_ne, hc⟩ := ih (by omega)
      have hfactor_ne : ((solidHarmFactor j k)⁻¹ : ℂ) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (solidHarmFactor_pos (by omega)).ne')
      have hjk_ne : ((j - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ⟨-((solidHarmFactor j k)⁻¹ : ℂ) * c * ((j - k : ℕ) : ℂ),
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hfactor_ne) hc_ne) hjk_ne, fun t ↦ ?_⟩
      -- Derivative of `s ↦ eval (p s) (solidHarm j k)` at `t` equals `-eval (p t) (orbLm (solidHarm j k))`.
      have hγ : ∀ i : Fin 3, HasDerivAt (fun s : ℝ ↦ (![(s : ℂ), -Complex.I * (s : ℂ), 1] : Fin 3 → ℂ) i)
          ((![1, -Complex.I, 0] : Fin 3 → ℂ) i) t := by
        intro i; fin_cases i
        · simpa using (hasDerivAt_id' t).ofReal_comp
        · simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul (-Complex.I)
        · simpa using hasDerivAt_const t (1 : ℂ)
      have hd1 := hasDerivAt_eval_mvPoly (solidHarm j k) (fun s : ℝ ↦ ![(s : ℂ), -Complex.I * (s : ℂ), 1]) _ t hγ
      have hd2 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ) ^ (j - k))
          (c * ((j - k : ℕ) : ℂ) * (t : ℂ) ^ (j - k - 1)) t := by
        have h := (((hasDerivAt_id' t).ofReal_comp).pow (j - k)).const_mul c
        convert h using 1; simp only [Complex.ofReal_one, mul_one]; ring
      have hfun_eq : (fun s : ℝ ↦ MvPolynomial.eval (![(s : ℂ), -Complex.I * (s : ℂ), 1] : Fin 3 → ℂ) (solidHarm j k)) =
          fun s : ℝ ↦ c * (s : ℂ) ^ (j - k) := funext hc
      rw [hfun_eq] at hd1
      have hdeq := hd1.unique hd2
      rw [Fin.sum_univ_three] at hdeq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
        add_zero] at hdeq
      unfold solidHarm
      rw [map_mul, eval_C, orbLm_eq]
      simp only [map_add, map_sub, map_mul, map_neg, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hvan : (t : ℂ) - Complex.I * (-Complex.I * (t : ℂ)) = 0 := by
        linear_combination (t : ℂ) * Complex.I_mul_I
      rw [hvan, zero_mul, add_zero, show j - (k + 1) = j - k - 1 by omega]
      linear_combination -((solidHarmFactor j k)⁻¹ : ℂ) * hdeq
  obtain ⟨c, hc_ne, hc⟩ := hpath j le_rfl
  have h0 := hc 0
  simp only [Complex.ofReal_zero, mul_zero, Nat.sub_self, pow_zero, mul_one] at h0
  rw [h0]; exact hc_ne

/-- Linear independence of `solidHarm j 0, ..., solidHarm j (2j)` from distinct `orbLz`-eigenvalues. -/
lemma solidHarm_linIndep (j : ℕ) (a : Fin (2 * j + 1) → ℂ)
    (hsum : ∑ r : Fin (2 * j + 1), C (a r) * solidHarm j r.val = 0) :
    ∀ r : Fin (2 * j + 1), a r = 0 := by
  classical
  have horb_sum : ∀ (t : Finset (Fin (2 * j + 1))) (f : Fin (2 * j + 1) → MvPolynomial (Fin 3) ℂ),
      orbLz (∑ r ∈ t, f r) = ∑ r ∈ t, orbLz (f r) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => unfold orbLz; simp
    | insert x t hx iht => rw [Finset.sum_insert hx, Finset.sum_insert hx, orbLz_add, iht]
  have hgen : ∀ (s : Finset (Fin (2 * j + 1))) (a : Fin (2 * j + 1) → ℂ),
      ∑ r ∈ s, C (a r) * solidHarm j r.val = 0 → ∀ r ∈ s, a r = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _ hr; exact absurd hr (Finset.notMem_empty _)
    | insert r0 s hr0_not ih =>
      intro a hs
      have hL := congr_arg orbLz hs
      rw [horb_sum] at hL
      have hL0 : orbLz (0 : MvPolynomial (Fin 3) ℂ) = 0 := by unfold orbLz; simp
      rw [hL0] at hL
      let b : Fin (2 * j + 1) → ℂ := fun r ↦ a r * (((r0.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ)
      have hcomb : ∑ r ∈ insert r0 s, C (b r) * solidHarm j r.val = 0 := by
        have h1 : ∑ r ∈ insert r0 s, orbLz (C (a r) * solidHarm j r.val) -
            C (((j : ℤ) - (r0.val : ℤ) : ℤ) : ℂ) * ∑ r ∈ insert r0 s, C (a r) * solidHarm j r.val = 0 := by
          rw [hL, hs, mul_zero, sub_self]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [orbLz_C_mul, solidHarm_orbLz]
        dsimp [b]; push_cast; simp only [map_mul, map_sub]; ring
      rw [Finset.sum_insert hr0_not] at hcomb
      have hb0 : b r0 = 0 := by simp [b]
      rw [hb0, map_zero, zero_mul, zero_add] at hcomb
      have hbs : ∀ r ∈ s, b r = 0 := ih b hcomb
      have has : ∀ r ∈ s, a r = 0 := by
        intro r hr
        have hbr := hbs r hr
        have hne_r : r ≠ r0 := fun h ↦ hr0_not (h ▸ hr)
        have hdiff_ne : (((r0.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ) ≠ 0 := by
          intro h0
          have h1 : (r0.val : ℤ) - (r.val : ℤ) = 0 := by exact_mod_cast h0
          exact hne_r (Fin.ext (by omega))
        exact (mul_eq_zero.mp hbr).resolve_right hdiff_ne
      rw [Finset.sum_insert hr0_not, Finset.sum_eq_zero (fun r hr ↦ by rw [has r hr, map_zero, zero_mul]),
        add_zero] at hs
      have ha0 : a r0 = 0 := by
        have hne_p := solidHarm_ne_zero (j := j) (r := r0.val) (by omega)
        have hC0 : (C (a r0) : MvPolynomial (Fin 3) ℂ) = 0 := (mul_eq_zero.mp hs).resolve_right hne_p
        exact MvPolynomial.C_eq_zero.mp hC0
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · exact ha0
      · exact has r hrs
  exact fun r ↦ hgen Finset.univ a hsum r (Finset.mem_univ r)


/-- Solid harmonic vector `v_k = (-1)^k * solidHarm j k` (`k = 0, ..., 2j`).
Satisfies `(a · J) v(x) = -(a · L) v(x)` for every `a, x ∈ ℝ³`, and in particular
`(n · J) v(n) = 0` for every `n ∈ S²`. -/
noncomputable def solidHarmVec (j : ℕ) (k : Fin (2 * j + 1)) : MvPolynomial (Fin 3) ℂ :=
  C ((-1 : ℂ) ^ k.val) * solidHarm j k.val

lemma solidHarmVec_spinDotJ_eq_neg_orbL {j : ℕ} (hj : 1 ≤ j) (a x : Vec3) (k : Fin (2 * j + 1)) :
    (spinDotJ (2 * j) a *ᵥ (fun l : Fin (2 * j + 1) ↦
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) (solidHarmVec j l))) k =
    -MvPolynomial.eval (fun i ↦ (x i : ℂ))
      (C (a 0 : ℂ) * orbLx (solidHarmVec j k) +
       C (a 1 : ℂ) * orbLy (solidHarmVec j k) +
       C (a 2 : ℂ) * orbLz (solidHarmVec j k)) := by
  let ev : MvPolynomial (Fin 3) ℂ →+* ℂ := MvPolynomial.eval (fun i ↦ (x i : ℂ))
  have hevC : ∀ c : ℂ, ev (C c) = c := fun c ↦ eval_C c
  have hJp : ∀ r : Fin (2 * j + 1),
      (spinJp (2 * j) *ᵥ (fun l ↦ ev (solidHarmVec j l))) r = -ev (orbLp (solidHarmVec j r)) := by
    intro r
    rw [Matrix.mulVec, dotProduct]
    by_cases hr0 : r.val = 0
    · have hlhs : ∑ l : Fin (2 * j + 1), spinJp (2 * j) r l * ev (solidHarmVec j l) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have h0 : spinJp (2 * j) r l = 0 := by simp [spinJp, hr0]
        rw [h0, zero_mul]
      rw [hlhs]
      unfold solidHarmVec
      rw [hr0, orbLp_C_mul, (solidHarm_orbLp j 0 (by omega)).1 rfl, mul_zero, map_zero, neg_zero]
    · have hr_pos : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
      let m : Fin (2 * j + 1) := ⟨r.val - 1, by omega⟩
      have hrm : r.val = m.val + 1 := by dsimp [m]; omega
      rw [Finset.sum_eq_single m]
      · have hval : spinJp (2 * j) r m = (solidHarmFactor j m.val : ℂ) := by
          simp [spinJp, solidHarmFactor, hrm]
        rw [hval]
        unfold solidHarmVec
        rw [orbLp_C_mul, (solidHarm_orbLp j r.val (by omega)).2 m.val hrm]
        simp only [map_mul, hevC]
        rw [hrm, pow_succ]
        ring
      · intro l _ hlm
        have h0 : spinJp (2 * j) r l = 0 := by
          simp only [spinJp, Matrix.of_apply, ite_eq_right_iff]
          intro hrl
          exact absurd (Fin.ext (by omega : l.val = m.val)) hlm
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ m) h
  have hJm : ∀ r : Fin (2 * j + 1),
      (spinJm (2 * j) *ᵥ (fun l ↦ ev (solidHarmVec j l))) r = -ev (orbLm (solidHarmVec j r)) := by
    intro r
    rw [Matrix.mulVec, dotProduct]
    by_cases hr2j : r.val = 2 * j
    · have hlhs : ∑ l : Fin (2 * j + 1), spinJm (2 * j) r l * ev (solidHarmVec j l) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have h0 : spinJm (2 * j) r l = 0 := by
          simp only [spinJm, Matrix.conjTranspose_apply, spinJp, Matrix.of_apply]
          have hne : ¬(l.val = r.val + 1) := by omega
          simp [hne]
        rw [h0, zero_mul]
      rw [hlhs]
      unfold solidHarmVec
      rw [hr2j, orbLm_C_mul, solidHarm_orbLm_last hj, mul_zero, map_zero, neg_zero]
    · have hr_lt : r.val < 2 * j := by omega
      let m : Fin (2 * j + 1) := ⟨r.val + 1, by omega⟩
      have hmr : m.val = r.val + 1 := rfl
      rw [Finset.sum_eq_single m]
      · have hval : spinJm (2 * j) r m = (solidHarmFactor j r.val : ℂ) := by
          simp [spinJm, Matrix.conjTranspose_apply, spinJp, solidHarmFactor, hmr]
        rw [hval]
        unfold solidHarmVec
        rw [hmr]
        have hrec : solidHarm j (r.val + 1) =
            C ((solidHarmFactor j r.val)⁻¹ : ℂ) * orbLm (solidHarm j r.val) := rfl
        rw [hrec, orbLm_C_mul]
        simp only [map_mul, hevC]
        have hcf_ne : (solidHarmFactor j r.val : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (solidHarmFactor_pos hr_lt).ne'
        rw [pow_succ]
        field_simp [hcf_ne]
        ring
      · intro l _ hlm
        have h0 : spinJm (2 * j) r l = 0 := by
          simp only [spinJm, Matrix.conjTranspose_apply, spinJp, Matrix.of_apply]
          have hne : ¬(l.val = r.val + 1) := fun h ↦ hlm (Fin.ext h)
          simp [hne]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ m) h
  have hJz : ∀ r : Fin (2 * j + 1),
      (spinJz (2 * j) *ᵥ (fun l ↦ ev (solidHarmVec j l))) r = -ev (orbLz (solidHarmVec j r)) := by
    intro r
    rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single r]
    · simp only [spinJz, Matrix.diagonal_apply_eq, spinM]
      unfold solidHarmVec
      rw [orbLz_C_mul, solidHarm_orbLz]
      simp only [map_mul, hevC]
      push_cast; ring
    · intro l _ hlr
      simp [spinJz, Matrix.diagonal_apply_ne _ (Ne.symm hlr)]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hJx : (spinJx (2 * j) *ᵥ (fun l ↦ ev (solidHarmVec j l))) k = -ev (orbLx (solidHarmVec j k)) := by
    unfold spinJx
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      hJp k, hJm k, orbLp, orbLm, map_add, map_sub, map_mul, hevC]
    ring
  have hJy : (spinJy (2 * j) *ᵥ (fun l ↦ ev (solidHarmVec j l))) k = -ev (orbLy (solidHarmVec j k)) := by
    unfold spinJy
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      hJp k, hJm k, orbLp, orbLm, map_add, map_sub, map_mul, hevC]
    ring_nf; rw [Complex.I_sq]; ring
  unfold spinDotJ
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, eval_C]
  dsimp only [ev] at hJx hJy hJz
  rw [hJx, hJy, hJz k]
  ring

lemma hasDerivAt_rodriguesVec (b : Sphere2) (v : Vec3) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ rodriguesVec b s v i) (cross3 b.1 (rodriguesVec b t v) i) t := by
  have hb : b.1 0 ^ 2 + b.1 1 ^ 2 + b.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 b.1; rw [b.2, one_pow] at this; exact this.symm
  have hd : HasDerivAt (fun s : ℝ ↦
      Real.cos s * v i + Real.sin s * cross3 b.1 v i + (1 - Real.cos s) * dot3 b.1 v * b.1 i)
      ((-Real.sin t) * v i + Real.cos t * cross3 b.1 v i + Real.sin t * dot3 b.1 v * b.1 i) t := by
    have h1 := (Real.hasDerivAt_cos t).mul_const (v i)
    have h2 := (Real.hasDerivAt_sin t).mul_const (cross3 b.1 v i)
    have h3 := (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).mul_const (dot3 b.1 v)).mul_const (b.1 i)
    convert (h1.add h2).add h3 using 1; ring
  convert hd using 1
  · funext s; simp [rodriguesVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · have hb0 : b.1 0 ^ 2 = 1 - b.1 1 ^ 2 - b.1 2 ^ 2 := by linarith
    fin_cases i <;>
    · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf
      rw [hb0]
      ring

/-- `SO(3)`-equivariance of `solidHarmVec`:
`v(rodriguesVec b θ ez) = spinRot (2j) b θ *ᵥ v(ez)`. -/
lemma solidHarmVec_rodrigues_equiv {j : ℕ} (hj : 1 ≤ j) (b : Sphere2) (θ : ℝ) :
    (fun k : Fin (2 * j + 1) ↦
      MvPolynomial.eval (fun i ↦ (rodriguesVec b θ ezS2.1 i : ℂ)) (solidHarmVec j k)) =
    spinRot (2 * j) b.1 θ *ᵥ (fun k : Fin (2 * j + 1) ↦
      MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (solidHarmVec j k)) := by
  let v : ℝ → Fin (2 * j + 1) → ℂ := fun s k ↦
    MvPolynomial.eval (fun i ↦ (rodriguesVec b s ezS2.1 i : ℂ)) (solidHarmVec j k)
  let g : ℝ → Fin (2 * j + 1) → ℂ := fun s ↦ spinRot (2 * j) b.1 (-s) *ᵥ v s
  have hg_deriv : ∀ (s : ℝ) (r : Fin (2 * j + 1)), HasDerivAt (fun t ↦ g t r) 0 s := by
    intro s r
    have hgr : (fun t ↦ g t r) = fun t ↦ ∑ c : Fin (2 * j + 1), spinRot (2 * j) b.1 (-t) r c * v t c := by
      funext t; simp [g, Matrix.mulVec, dotProduct]
    rw [hgr]
    have hterm : ∀ c : Fin (2 * j + 1),
        HasDerivAt (fun t ↦ spinRot (2 * j) b.1 (-t) r c * v t c)
          (((spinRot (2 * j) b.1 (-s) * (Complex.I • spinDotJ (2 * j) b.1)) r c) * v s c +
            spinRot (2 * j) b.1 (-s) r c *
              ((-Complex.I • (spinDotJ (2 * j) b.1 *ᵥ v s)) c)) s := by
      intro c
      have hd1 : HasDerivAt (fun t ↦ spinRot (2 * j) b.1 (-t) r c)
          ((spinRot (2 * j) b.1 (-s) * (Complex.I • spinDotJ (2 * j) b.1)) r c) s :=
        hasDerivAt_spinRot_neg_entry (2 * j) b.1 s r c
      have hd2 : HasDerivAt (fun t ↦ v t c) ((-Complex.I • (spinDotJ (2 * j) b.1 *ᵥ v s)) c) s := by
        have hγ : ∀ i : Fin 3, HasDerivAt (fun t ↦ (rodriguesVec b t ezS2.1 i : ℂ))
            ((cross3 b.1 (rodriguesVec b s ezS2.1) i : ℝ) : ℂ) s := fun i ↦
          (hasDerivAt_rodriguesVec b ezS2.1 s i).ofReal_comp
        have hv := hasDerivAt_eval_mvPoly (solidHarmVec j c)
          (fun t i ↦ (rodriguesVec b t ezS2.1 i : ℂ))
          (fun i ↦ (cross3 b.1 (rodriguesVec b s ezS2.1) i : ℂ)) s hγ
        convert hv using 1
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [solidHarmVec_spinDotJ_eq_neg_orbL hj b.1 (rodriguesVec b s ezS2.1) c]
        rw [Fin.sum_univ_three]
        simp only [orbLx, orbLy, orbLz, cross3, mkVec3, map_add, map_sub, map_mul, map_neg,
          eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      exact hd1.mul hd2
    have hsum := HasDerivAt.sum fun c _ ↦ hterm c
    convert hsum using 1
    · funext t; simp [Finset.sum_apply]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ c : Fin (2 * j + 1),
        (spinRot (2 * j) b.1 (-s) * (Complex.I • spinDotJ (2 * j) b.1)) r c * v s c =
        Complex.I * ((spinRot (2 * j) b.1 (-s) * (spinDotJ (2 * j) b.1)) *ᵥ v s) r := by
      simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    have h2 : ∑ c : Fin (2 * j + 1),
        spinRot (2 * j) b.1 (-s) r c * (-Complex.I • (spinDotJ (2 * j) b.1 *ᵥ v s)) c =
        -Complex.I * ((spinRot (2 * j) b.1 (-s) * (spinDotJ (2 * j) b.1)) *ᵥ v s) r := by
      have hassoc := congr_fun (Matrix.mulVec_mulVec (v s) (spinRot (2 * j) b.1 (-s)) (spinDotJ (2 * j) b.1)) r
      rw [← hassoc]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1, h2]; ring
  have hg_const : g θ = g 0 := by
    ext r
    exact is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s r).differentiableAt)
      (fun s ↦ (hg_deriv s r).deriv) θ 0
  have hg0 : g 0 = v 0 := by
    dsimp [g]; rw [neg_zero, spinRot_zero, Matrix.one_mulVec]
  have hv0 : v 0 = fun k ↦ MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (solidHarmVec j k) := by
    funext k; simp [v, rodriguesVec_zero]
  have hmul := congr_arg (spinRot (2 * j) b.1 θ *ᵥ ·) (hg_const.trans hg0)
  dsimp [g] at hmul
  rw [Matrix.mulVec_mulVec, ← spinRot_add, add_neg_cancel, spinRot_zero, Matrix.one_mulVec, hv0] at hmul
  exact hmul


private lemma expectVal_hermitian_eq_re' {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal A ψ = ((expectVal A ψ).re : ℂ) := by
  have hstar : star (expectVal A ψ) = expectVal A ψ := by
    unfold expectVal
    rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [star_mul', star_star]
    have hrc : star (A r c) = A c r := by
      have := congr_fun (congr_fun hA c) r
      simpa [Matrix.conjTranspose_apply] using this
    rw [hrc]; ring
  apply Complex.ext
  · simp
  · have := congr_arg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

private lemma spinRot_rodrigues_conj (twoJ : ℕ) (b : Sphere2) (θ : ℝ) (a : Vec3) (φ : ℝ) :
    spinRot twoJ (rodriguesVec b θ a) φ =
      spinRot twoJ b.1 θ * spinRot twoJ a φ * (spinRot twoJ b.1 θ)ᴴ := by
  set U := spinRot twoJ b.1 θ
  have hU_mul : U * Uᴴ = 1 := by
    rw [← spinRot_neg_eq_conjTranspose, ← spinRot_add, add_neg_cancel, spinRot_zero]
  have hU_mul' : Uᴴ * U = 1 := by
    rw [← spinRot_neg_eq_conjTranspose, ← spinRot_add, neg_add_cancel, spinRot_zero]
  let G : ℝ → SpinOp twoJ := fun t ↦
    spinRot twoJ (rodriguesVec b θ a) (-t) * U * spinRot twoJ a t * Uᴴ
  have hG_deriv : ∀ t : ℝ, ∀ r c : Fin (twoJ + 1), HasDerivAt (fun s ↦ G s r c) 0 t := by
    intro t r c
    have hfn : (fun s : ℝ ↦ G s r c) =
        fun s ↦ ∑ k : Fin (twoJ + 1), ∑ l : Fin (twoJ + 1), ∑ m : Fin (twoJ + 1),
          (spinRot twoJ (rodriguesVec b θ a) (-s) r k * U k l) * (spinRot twoJ a s l m * Uᴴ m c) := by
      funext s; dsimp [G]; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfn]
    have hs := HasDerivAt.sum (u := Finset.univ) fun k _ ↦
      HasDerivAt.sum (u := Finset.univ) fun l _ ↦
        HasDerivAt.sum (u := Finset.univ) fun m _ ↦
          ((hasDerivAt_spinRot_neg_entry twoJ (rodriguesVec b θ a) t r k).mul_const (U k l)).mul
            ((hasDerivAt_spinRot_entry twoJ a t l m).mul_const (Uᴴ m c))
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [Finset.sum_apply])).congr_deriv ?_
    have hmat : spinRot twoJ (rodriguesVec b θ a) (-t) * (Complex.I • spinDotJ twoJ (rodriguesVec b θ a)) *
        U * spinRot twoJ a t * Uᴴ +
        spinRot twoJ (rodriguesVec b θ a) (-t) * U *
        (spinRot twoJ a t * ((-Complex.I) • spinDotJ twoJ a)) * Uᴴ = 0 := by
      have hcomm : spinRot twoJ a t * ((-Complex.I) • spinDotJ twoJ a) =
          ((-Complex.I) • spinDotJ twoJ a) * spinRot twoJ a t := by
        rw [Matrix.mul_smul, Matrix.smul_mul, spinDotJ_commute_spinRot]
      rw [hcomm]
      have hconj := spinRot_conj_spinDotJ twoJ b θ a
      have hdotU : spinDotJ twoJ (rodriguesVec b θ a) * U = U * spinDotJ twoJ a := by
        calc spinDotJ twoJ (rodriguesVec b θ a) * U
            = (U * spinDotJ twoJ a * Uᴴ) * U := by rw [← hconj]
          _ = U * spinDotJ twoJ a * (Uᴴ * U) := by noncomm_ring
          _ = U * spinDotJ twoJ a := by rw [hU_mul', mul_one]
      have heq : spinRot twoJ (rodriguesVec b θ a) (-t) * spinDotJ twoJ (rodriguesVec b θ a) * U * spinRot twoJ a t * Uᴴ =
          spinRot twoJ (rodriguesVec b θ a) (-t) * U * (spinDotJ twoJ a * spinRot twoJ a t) * Uᴴ := by
        calc _ = spinRot twoJ (rodriguesVec b θ a) (-t) * (spinDotJ twoJ (rodriguesVec b θ a) * U) * spinRot twoJ a t * Uᴴ := by noncomm_ring
          _ = spinRot twoJ (rodriguesVec b θ a) (-t) * (U * spinDotJ twoJ a) * spinRot twoJ a t * Uᴴ := by rw [hdotU]
          _ = _ := by noncomm_ring
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, heq, neg_smul, add_neg_cancel]
    have hmat_rc := congr_fun (congr_fun hmat r) c
    rw [Matrix.zero_apply] at hmat_rc
    rw [← hmat_rc, Matrix.add_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext l; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ by ring
    · conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext l; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ by ring
  have hG_const : G φ = G 0 := by
    ext r c
    exact is_const_of_deriv_eq_zero (fun t ↦ (hG_deriv t r c).differentiableAt)
      (fun t ↦ (hG_deriv t r c).deriv) φ 0
  have hG0 : G 0 = 1 := by
    dsimp [G]; rw [neg_zero, spinRot_zero, spinRot_zero, one_mul, mul_one, hU_mul]
  rw [hG0] at hG_const
  calc spinRot twoJ (rodriguesVec b θ a) φ
      = spinRot twoJ (rodriguesVec b θ a) φ * 1 := (mul_one _).symm
    _ = spinRot twoJ (rodriguesVec b θ a) φ * G φ := by rw [hG_const]
    _ = (spinRot twoJ (rodriguesVec b θ a) φ * spinRot twoJ (rodriguesVec b θ a) (-φ)) *
          (U * spinRot twoJ a φ * Uᴴ) := by dsimp [G]; noncomm_ring
    _ = 1 * (U * spinRot twoJ a φ * Uᴴ) := by rw [← spinRot_add, add_neg_cancel, spinRot_zero]
    _ = U * spinRot twoJ a φ * Uᴴ := one_mul _

private lemma continuous_spinRot_entry' (twoJ : ℕ) (a : Vec3) (r c : Fin (twoJ + 1)) :
    Continuous (fun t : ℝ ↦ spinRot twoJ a t r c) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_spinRot_entry twoJ a t r c).continuousAt

/-- **Proposition 3.3 (Universal π-Rotation Orthogonality in SU(2))** (Section 3.2, Eq. 3.4):
For every `twoJ > 0` and every unit vector `ψ ∈ ℋ_j`, there exists `a₀ ∈ S²` such that
`⟨ψ | exp(-i π a₀ · J) | ψ⟩ = 0`. -/
theorem proposition_3_3_universal_pi_rotation_orthogonality
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    ∃ a0 : Sphere2, expectVal (spinPiRot twoJ a0) ψ = 0 := by
  by_cases hpar : twoJ % 2 = 1
  · -- Case 1: Half-integer spin (`twoJ` odd).
    -- `spinPiRot twoJ a` is skew-Hermitian, so `expectVal` is purely imaginary, and odd in `a`.
    have hpow_neg1 : ((-1 : ℂ) ^ twoJ) = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, twoJ = 2 * k + 1 := ⟨twoJ / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]; norm_num
    have hre0 : ∀ a : Sphere2, (expectVal (spinPiRot twoJ a) ψ).re = 0 := by
      intro a
      have hskew : (spinPiRot twoJ a)ᴴ = -spinPiRot twoJ a := by
        rw [spinPiRot_conjTranspose, hpow_neg1, neg_one_smul]
      have hstar : star (expectVal (spinPiRot twoJ a) ψ) = -expectVal (spinPiRot twoJ a) ψ := by
        unfold expectVal
        rw [star_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [star_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [star_mul', star_star]
        have hrc : star (spinPiRot twoJ a r c) = -spinPiRot twoJ a c r := by
          have := congr_fun (congr_fun hskew c) r
          simpa [Matrix.conjTranspose_apply, Matrix.neg_apply] using this
        rw [hrc]; ring
      have := congr_arg Complex.re hstar
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
      linarith
    let γ : ℝ → Sphere2 := fun t ↦ rodriguesS2 eyS2 t ezS2
    let f : ℝ → ℝ := fun t ↦ (expectVal (spinPiRot twoJ (γ t)) ψ).im
    have hγ_pi : γ Real.pi = ⟨-ezS2.1, by rw [norm_neg, ezS2.2]⟩ := by
      ext i; fin_cases i <;>
        simp [γ, rodriguesS2, rodriguesVec, cross3, dot3, eyS2, ezS2, mkVec3, Real.cos_pi, Real.sin_pi]
    have hγ_0 : γ 0 = ezS2 := by
      ext i; simp [γ, rodriguesS2, rodriguesVec_zero]
    have hneg_pi : spinPiRot twoJ (γ Real.pi) = -spinPiRot twoJ ezS2 := by
      have hdot : spinDotJ twoJ (γ Real.pi).1 = -spinDotJ twoJ ezS2.1 := by
        rw [hγ_pi]; unfold spinDotJ; simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_smul]; abel
      have h1 : spinPiRot twoJ (γ Real.pi) = spinRot twoJ ezS2.1 (-Real.pi) := by
        unfold spinPiRot spinRot
        rw [hdot]; congr 1; simp only [smul_neg, Complex.ofReal_neg, mul_neg, neg_smul]
      rw [h1, spinRot_neg_eq_conjTranspose, show spinRot twoJ ezS2.1 Real.pi = spinPiRot twoJ ezS2 from rfl,
        spinPiRot_conjTranspose, hpow_neg1, neg_one_smul]
    have hf_pi : f Real.pi = -f 0 := by
      dsimp [f]; rw [hγ_0, hneg_pi]
      unfold expectVal
      simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib, Complex.neg_im]
    have hf_cont : Continuous f := by
      have hrot_entry : ∀ r c : Fin (twoJ + 1), Continuous (fun t : ℝ ↦ spinPiRot twoJ (γ t) r c) := by
        intro r c
        have hfn : (fun t : ℝ ↦ spinPiRot twoJ (γ t) r c) =
            fun t ↦ ∑ k : Fin (twoJ + 1), ∑ l : Fin (twoJ + 1),
              (spinRot twoJ eyS2.1 t r k * spinPiRot twoJ ezS2 k l) * spinRot twoJ eyS2.1 (-t) l c := by
          funext t
          have hc : spinPiRot twoJ (γ t) =
              spinRot twoJ eyS2.1 t * spinPiRot twoJ ezS2 * spinRot twoJ eyS2.1 (-t) := by
            rw [spinRot_neg_eq_conjTranspose]; exact spinRot_rodrigues_conj twoJ eyS2 t ezS2.1 Real.pi
          rw [hc]; simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [hfn]
        refine continuous_finset_sum _ fun k _ ↦ continuous_finset_sum _ fun l _ ↦ ?_
        exact ((continuous_spinRot_entry' twoJ eyS2.1 r k).mul continuous_const).mul
          ((continuous_spinRot_entry' twoJ eyS2.1 l c).comp continuous_neg)
      have hexp_cont : Continuous (fun t : ℝ ↦ expectVal (spinPiRot twoJ (γ t)) ψ) := by
        unfold expectVal
        refine continuous_finset_sum _ fun r _ ↦ continuous_finset_sum _ fun c _ ↦ ?_
        exact (Continuous.mul continuous_const (hrot_entry r c)).mul continuous_const
      exact Complex.continuous_im.comp hexp_cont
    have h0_mem : (0 : ℝ) ∈ Set.Icc (min (f 0) (f Real.pi)) (max (f 0) (f Real.pi)) := by
      rw [hf_pi]
      rcases le_total 0 (f 0) with h | h
      · exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left h⟩
      · exact ⟨min_le_of_left_le h, le_max_of_le_right (by linarith)⟩
    have hex_t : ∃ t0 ∈ Set.Icc (0 : ℝ) Real.pi, f t0 = 0 := by
      rcases le_total (f 0) (f Real.pi) with hle | hle
      · exact intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn
          ⟨by rw [min_eq_left hle] at h0_mem; exact h0_mem.1,
           by rw [max_eq_right hle] at h0_mem; exact h0_mem.2⟩
      · exact intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn
          ⟨by rw [min_eq_right hle] at h0_mem; exact h0_mem.1,
           by rw [max_eq_left hle] at h0_mem; exact h0_mem.2⟩
    obtain ⟨t0, _, ht0⟩ := hex_t
    refine ⟨γ t0, Complex.ext (hre0 (γ t0)) ht0⟩
  · -- Case 2: Integer spin (`twoJ = 2 * j`, `j ≥ 1`).
    obtain ⟨j, rfl⟩ : ∃ j, twoJ = 2 * j := ⟨twoJ / 2, by omega⟩
    have hj : 1 ≤ j := by omega
    let Q : MvPolynomial (Fin 3) ℂ :=
      ∑ k : Fin (2 * j + 1), C (star (ψ k)) * solidHarmVec j k
    have hQ_hom : Q.IsHomogeneous j := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
      unfold solidHarmVec
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (star (ψ k))).mul
        ((MvPolynomial.isHomogeneous_C (Fin 3) ((-1 : ℂ) ^ k.val)).mul (solidHarm_hom hj k.val))
    have hQ_harm : mvLaplacian3 Q = 0 := by
      have hadd : ∀ (P1 P2 : MvPolynomial (Fin 3) ℂ),
          mvLaplacian3 (P1 + P2) = mvLaplacian3 P1 + mvLaplacian3 P2 := fun P1 P2 ↦ by
        unfold mvLaplacian3; simp only [map_add]; ring
      have hC : ∀ (c : ℂ) (P : MvPolynomial (Fin 3) ℂ),
          mvLaplacian3 (C c * P) = C c * mvLaplacian3 P := fun c P ↦ by
        unfold mvLaplacian3
        simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, zero_add]
        simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, zero_add]; ring
      have hsum : ∀ (s : Finset (Fin (2 * j + 1))) (f : Fin (2 * j + 1) → MvPolynomial (Fin 3) ℂ),
          mvLaplacian3 (∑ k ∈ s, f k) = ∑ k ∈ s, mvLaplacian3 (f k) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => unfold mvLaplacian3; simp
        | insert x t hx iht => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, iht]
      dsimp [Q]; rw [hsum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      unfold solidHarmVec; rw [hC, hC, solidHarm_harm, mul_zero, mul_zero]
    have hQ_nz : Q ≠ 0 := by
      intro hQ0
      have hsum : ∑ k : Fin (2 * j + 1), C (star (ψ k) * (-1 : ℂ) ^ k.val) * solidHarm j k.val = 0 := by
        rw [← hQ0]; dsimp [Q]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        unfold solidHarmVec; rw [map_mul, mul_assoc]
      have hall := solidHarm_linIndep j _ hsum
      have hψ0 : ψ = 0 := by
        ext k
        have hk := hall k
        have hne : (-1 : ℂ) ^ k.val ≠ 0 := pow_ne_zero _ (by norm_num)
        have hs0 : star (ψ k) = 0 := (mul_eq_zero.mp hk).resolve_right hne
        exact star_eq_zero.mp hs0
      rw [hψ0, norm_zero] at hψ; norm_num at hψ
    -- Apply `lemma_3_1_zero_locus_sphere` to obtain `n0 ∈ S²` with `eval n0 Q = 0`.
    obtain ⟨n0, hn0⟩ := lemma_3_1_zero_locus_sphere j hj Q hQ_hom hQ_harm hQ_nz
    obtain ⟨b, θ, hbθ⟩ := exists_rodrigues_ez_eq n0
    let U : SpinOp (2 * j) := spinRot (2 * j) b.1 θ
    let φ : SpinHilbert (2 * j) := WithLp.toLp 2 (fun r ↦ ∑ c, (Uᴴ) r c * ψ c)
    -- Show `φ ⟨j, _⟩ = 0` from `eval n0 Q = 0` and `solidHarmVec_rodrigues_equiv`.
    have hφj : φ ⟨j, by omega⟩ = 0 := by
      have hequiv := solidHarmVec_rodrigues_equiv hj b θ
      have hn0_eq : rodriguesVec b θ ezS2.1 = n0.1 := hbθ
      rw [hn0_eq] at hequiv
      have hinner : ∑ k : Fin (2 * j + 1), star (ψ k) *
          MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) (solidHarmVec j k) = 0 := by
        simpa [Q, map_sum, map_mul, eval_C] using hn0
      have hinner2 : ∑ k : Fin (2 * j + 1), star (φ k) *
          MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (solidHarmVec j k) = 0 := by
        rw [← hinner]
        have hstep : ∀ k : Fin (2 * j + 1),
            MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) (solidHarmVec j k) =
              ∑ l : Fin (2 * j + 1), U k l * MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (solidHarmVec j l) := by
          intro k
          have := congr_fun hequiv k
          simpa [U, Matrix.mulVec, dotProduct] using this
        simp_rw [hstep, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        dsimp [φ]
        rw [star_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.conjTranspose_apply, star_mul', star_star]
        ring
      -- Only `k = ⟨j, _⟩` is nonzero in `eval ez (solidHarmVec j k)`!
      have hpole_zero : ∀ k : Fin (2 * j + 1), k.val ≠ j →
          MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (solidHarmVec j k) = 0 := by
        intro k hkj
        have hlz := congr_arg (MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ))) (solidHarm_orbLz j k.val)
        have hlz0 : MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (orbLz (solidHarm j k.val)) = 0 := by
          unfold orbLz; simp [ezS2, mkVec3]
        rw [hlz0, map_mul, eval_C] at hlz
        have hne : (((j : ℤ) - (k.val : ℤ) : ℤ) : ℂ) ≠ 0 := by
          intro h0; have : (j : ℤ) - (k.val : ℤ) = 0 := by exact_mod_cast h0
          exact hkj (by omega)
        have hsh0 : MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (solidHarm j k.val) = 0 :=
          (mul_eq_zero.mp hlz.symm).resolve_left hne
        unfold solidHarmVec; rw [map_mul, hsh0, mul_zero]
      rw [Finset.sum_eq_single ⟨j, by omega⟩] at hinner2
      · have hpole_ne : MvPolynomial.eval (fun i ↦ (ezS2.1 i : ℂ)) (solidHarmVec j ⟨j, by omega⟩) ≠ 0 := by
          unfold solidHarmVec
          rw [map_mul, eval_C]
          refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
          have hvec : (fun i : Fin 3 ↦ (ezS2.1 i : ℂ)) = ![(0 : ℂ), 0, 1] := by
            ext i; fin_cases i <;> simp [ezS2, mkVec3]
          rw [hvec]
          exact solidHarm_eval_pole_nonzero
        exact star_eq_zero.mp ((mul_eq_zero.mp hinner2).resolve_right hpole_ne)
      · intro k _ hk
        rw [hpole_zero k (fun h ↦ hk (Fin.ext h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Apply `lemma_3_2_equatorial_pi_rotation_average` at `n0 = ezS2` with `e1 = exS2, e2 = eyS2`.
    have honb : IsRightHandedONB exS2.1 eyS2.1 ezS2.1 := by
      refine ⟨exS2.2, eyS2.2, ezS2.2, ?_, ?_, ?_, ?_⟩
      · unfold dot3 exS2 eyS2 mkVec3; norm_num
      · unfold dot3 exS2 ezS2 mkVec3; norm_num
      · unfold dot3 eyS2 ezS2 mkVec3; norm_num
      · ext i; fin_cases i <;> simp [cross3, exS2, eyS2, ezS2, mkVec3]
    let P0 : SpinOp (2 * j) := rankOneProj (dickeBasis (2 * j) ⟨j, by omega⟩)
    have hP0 : IsDickeZeroProj j ezS2 P0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext r c; simp [P0, rankOneProj, dickeBasis, Matrix.conjTranspose_apply]; by_cases hr : r = ⟨j, by omega⟩ <;> by_cases hc : c = ⟨j, by omega⟩ <;> simp [hr, hc]
      · ext r c; simp only [Matrix.mul_apply, P0, rankOneProj, dickeBasis, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨j, by omega⟩]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · unfold Matrix.trace Matrix.diag
        rw [Finset.sum_eq_single ⟨j, by omega⟩]
        · simp [P0, rankOneProj, dickeBasis]
        · intro k _ hk; simp [P0, rankOneProj, dickeBasis, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · ext r c
        have hdot_ez : spinDotJ (2 * j) ezS2.1 = spinJz (2 * j) := by
          unfold spinDotJ; simp [ezS2, mkVec3]
        rw [hdot_ez, Matrix.mul_apply, Finset.sum_eq_single ⟨j, by omega⟩]
        · by_cases hr : r = ⟨j, by omega⟩
          · subst hr; simp [spinJz, spinM, P0, rankOneProj, dickeBasis]
          · simp [spinJz, Matrix.diagonal_apply_ne _ hr]
        · intro k _ hk; simp [P0, rankOneProj, dickeBasis, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    have havg := lemma_3_2_equatorial_pi_rotation_average j hj exS2.1 eyS2.1 ezS2 honb P0 hP0
    -- Compute `∫_0^{2π} expectVal (spinRot (2*j) (cos α ex + sin α ey) π) φ dα = 0`.
    let eqAxis : ℝ → Sphere2 := fun α ↦ ⟨Real.cos α • exS2.1 + Real.sin α • eyS2.1, by
      have hsq : ‖Real.cos α • exS2.1 + Real.sin α • eyS2.1‖ ^ 2 = 1 := by
        rw [norm_sq_vec3]; simp [exS2, eyS2, mkVec3]; exact Real.cos_sq_add_sin_sq α
      nlinarith [norm_nonneg (Real.cos α • exS2.1 + Real.sin α • eyS2.1)]⟩
    let hfun : ℝ → ℝ := fun α ↦ (expectVal (spinPiRot (2 * j) (eqAxis α)) φ).re
    have hpow_pos1 : ((-1 : ℂ) ^ (2 * j)) = 1 := by rw [pow_mul]; norm_num
    have hherm : ∀ a : Sphere2, (spinPiRot (2 * j) a).IsHermitian := fun a ↦ by
      rw [Matrix.IsHermitian, spinPiRot_conjTranspose, hpow_pos1, one_smul]
    have hrot_eq_cont : ∀ r c : Fin (2 * j + 1), Continuous (fun α : ℝ ↦ spinPiRot (2 * j) (eqAxis α) r c) := by
      intro r c
      have hax : ∀ α : ℝ, (eqAxis α).1 = rodriguesVec ezS2 α exS2.1 := fun α ↦ by
        ext i; fin_cases i <;> simp [eqAxis, rodriguesVec, cross3, dot3, exS2, eyS2, ezS2, mkVec3]
      have hfn : (fun α : ℝ ↦ spinPiRot (2 * j) (eqAxis α) r c) =
          fun α ↦ ∑ k : Fin (2 * j + 1), ∑ l : Fin (2 * j + 1),
            (spinRot (2 * j) ezS2.1 α r k * spinPiRot (2 * j) exS2 k l) * spinRot (2 * j) ezS2.1 (-α) l c := by
        funext α
        have hc : spinPiRot (2 * j) (eqAxis α) =
            spinRot (2 * j) ezS2.1 α * spinPiRot (2 * j) exS2 * spinRot (2 * j) ezS2.1 (-α) := by
          unfold spinPiRot; rw [hax α, spinRot_neg_eq_conjTranspose]
          exact spinRot_rodrigues_conj (2 * j) ezS2 α exS2.1 Real.pi
        rw [hc]; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [hfn]
      refine continuous_finset_sum _ fun k _ ↦ continuous_finset_sum _ fun l _ ↦ ?_
      exact ((continuous_spinRot_entry' (2 * j) ezS2.1 r k).mul continuous_const).mul
        ((continuous_spinRot_entry' (2 * j) ezS2.1 l c).comp continuous_neg)
    have hfun_cont : Continuous hfun := by
      have hexp_cont : Continuous (fun α : ℝ ↦ expectVal (spinPiRot (2 * j) (eqAxis α)) φ) := by
        unfold expectVal
        refine continuous_finset_sum _ fun r _ ↦ continuous_finset_sum _ fun c _ ↦ ?_
        exact (Continuous.mul continuous_const (hrot_eq_cont r c)).mul continuous_const
      exact Complex.continuous_re.comp hexp_cont
    have hint_zero : ∫ α in (0 : ℝ)..(2 * Real.pi), hfun α = 0 := by
      have hintC : ∫ α in (0 : ℝ)..(2 * Real.pi), expectVal (spinPiRot (2 * j) (eqAxis α)) φ = 0 := by
        unfold expectVal
        rw [intervalIntegral.integral_finset_sum (fun r _ ↦
          (continuous_finset_sum _ fun c _ ↦
            (Continuous.mul continuous_const (hrot_eq_cont r c)).mul continuous_const).intervalIntegrable
              (μ := MeasureTheory.volume) _ _)]
        have hinner_sum : ∀ r : Fin (2 * j + 1),
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              ∑ c : Fin (2 * j + 1), star (φ r) * spinPiRot (2 * j) (eqAxis α) r c * φ c =
            ∑ c : Fin (2 * j + 1),
              star (φ r) * (∫ α in (0 : ℝ)..(2 * Real.pi), spinPiRot (2 * j) (eqAxis α) r c) * φ c := by
          intro r
          rw [intervalIntegral.integral_finset_sum (fun c _ ↦
            ((Continuous.mul continuous_const (hrot_eq_cont r c)).mul continuous_const).intervalIntegrable
              (μ := MeasureTheory.volume) _ _)]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        simp_rw [hinner_sum]
        have havg' : ∀ r c : Fin (2 * j + 1),
            ∫ α in (0 : ℝ)..(2 * Real.pi), spinPiRot (2 * j) (eqAxis α) r c =
              (2 * (Real.pi : ℂ)) * ((-1 : ℂ) ^ j * P0 r c) := by
          intro r c
          have h := havg r c
          have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          have hmul := congr_arg ((2 * (Real.pi : ℂ)) * ·) h
          dsimp [spinPiRot, eqAxis] at hmul ⊢
          rw [← mul_assoc, mul_one_div_cancel h2pi, one_mul] at hmul
          exact hmul
        simp_rw [havg']
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hr : r = ⟨j, by omega⟩
        · subst hr; simp [hφj]
        · simp [P0, rankOneProj, dickeBasis, hr]
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
        (hfun_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      simp only [Complex.ofRealCLM_apply] at hcomm
      have hre_eq : ∀ α : ℝ, (hfun α : ℂ) = expectVal (spinPiRot (2 * j) (eqAxis α)) φ := fun α ↦
        (expectVal_hermitian_eq_re' (hherm (eqAxis α)) φ).symm
      simp_rw [hre_eq] at hcomm
      rw [hintC] at hcomm
      exact Complex.ofReal_eq_zero.mp hcomm.symm
    -- A continuous real function on `[0, 2π]` with zero integral has a zero `α0 ∈ [0, 2π]`.
    have hex_zero : ∃ α0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi), hfun α0 = 0 := by
      by_contra hno
      push Not at hno
      have hsame : (∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < hfun α) ∨
          (∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), hfun α < 0) := by
        rcases lt_or_gt_of_ne (hno 0 ⟨le_rfl, by positivity⟩) with hneg | hpos
        · right; intro α hα
          by_contra hge; push Not at hge
          have h0_mem : (0 : ℝ) ∈ Set.Icc (hfun 0) (hfun α) := ⟨hneg.le, hge⟩
          obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hα.1
            (hfun_cont.continuousOn.mono (Set.Icc_subset_Icc_right hα.2)) h0_mem
          exact hno t ⟨ht.1, ht.2.trans hα.2⟩ hft
        · left; intro α hα
          by_contra hle; push Not at hle
          have h0_mem : (0 : ℝ) ∈ Set.Icc (hfun α) (hfun 0) := ⟨hle, hpos.le⟩
          obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hα.1
            (hfun_cont.continuousOn.mono (Set.Icc_subset_Icc_right hα.2)) h0_mem
          exact hno t ⟨ht.1, ht.2.trans hα.2⟩ hft
      rcases hsame with hpos | hneg
      · obtain ⟨αm, hαm_mem, hαm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
          ⟨0, le_rfl, by positivity⟩ hfun_cont.continuousOn
        have hm_pos : 0 < hfun αm := hpos αm hαm_mem
        have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := 2 * Real.pi) (hfun αm)
        rw [sub_zero, smul_eq_mul] at hconst
        have hle := intervalIntegral.integral_mono_on (by positivity)
          (continuous_const.intervalIntegrable _ _) (hfun_cont.intervalIntegrable _ _)
          fun α hα ↦ hαm hα
        rw [hconst, hint_zero] at hle
        have : 0 < 2 * Real.pi * hfun αm := by positivity
        linarith
      · obtain ⟨αM, hαM_mem, hαM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMaxOn
          ⟨0, le_rfl, by positivity⟩ hfun_cont.continuousOn
        have hM_neg : hfun αM < 0 := hneg αM hαM_mem
        have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := 2 * Real.pi) (hfun αM)
        rw [sub_zero, smul_eq_mul] at hconst
        have hle := intervalIntegral.integral_mono_on (by positivity)
          (hfun_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          fun α hα ↦ hαM hα
        rw [hconst, hint_zero] at hle
        have : 2 * Real.pi * hfun αM < 0 := mul_neg_of_pos_of_neg (by positivity) hM_neg
        linarith
    obtain ⟨α0, _, hα0⟩ := hex_zero
    -- Rotate `eqAxis α0` back by `rodriguesS2 b θ`.
    refine ⟨rodriguesS2 b θ (eqAxis α0), ?_⟩
    have hcov : spinPiRot (2 * j) (rodriguesS2 b θ (eqAxis α0)) =
        U * spinPiRot (2 * j) (eqAxis α0) * Uᴴ := by
      unfold spinPiRot U
      exact spinRot_rodrigues_conj (2 * j) b θ (eqAxis α0).1 Real.pi
    rw [hcov]
    have hstep : expectVal (U * spinPiRot (2 * j) (eqAxis α0) * Uᴴ) ψ =
        expectVal (spinPiRot (2 * j) (eqAxis α0)) φ := by
      unfold expectVal φ
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul',
        Matrix.conjTranspose_apply, star_star]
      have hlhs : ∀ r c : Fin (2 * j + 1),
          ∑ k : Fin (2 * j + 1), ∑ l : Fin (2 * j + 1),
            star (ψ r) * (U r l * spinPiRot (2 * j) (eqAxis α0) l k * star (U c k)) * ψ c =
          ∑ l : Fin (2 * j + 1), ∑ k : Fin (2 * j + 1),
            (star (ψ r) * U r l) * spinPiRot (2 * j) (eqAxis α0) l k * (star (U c k) * ψ c) := by
        intro r c; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hlhs]
      calc ∑ r, ∑ c, ∑ l, ∑ k, (star (ψ r) * U r l) * spinPiRot (2 * j) (eqAxis α0) l k * (star (U c k) * ψ c)
          = ∑ r, ∑ l, ∑ k, ∑ c, (star (ψ r) * U r l) * spinPiRot (2 * j) (eqAxis α0) l k * (star (U c k) * ψ c) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
        _ = ∑ l, ∑ k, ∑ r, ∑ c, (star (ψ r) * U r l) * spinPiRot (2 * j) (eqAxis α0) l k * (star (U c k) * ψ c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
        _ = ∑ l, ∑ k, (∑ r, star (ψ r) * U r l) * spinPiRot (2 * j) (eqAxis α0) l k *
              (∑ c, star (U c k) * ψ c) := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hstep, expectVal_hermitian_eq_re' (hherm (eqAxis α0)) φ]
    change (hfun α0 : ℂ) = 0
    rw [hα0, Complex.ofReal_zero]

end Hudson
