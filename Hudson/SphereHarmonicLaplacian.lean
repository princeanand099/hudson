/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.SphereIntegral

/-!
# Sphere Specialization of Lemma 3.1 (Draft for `Hudson/ZeroLocus.lean`)

Proves `lemma_3_1_zero_locus_sphere`: every non-zero homogeneous harmonic polynomial
`P ∈ ℂ[x, y, z]` of degree `j ≥ 1` vanishes at some point `n₀ ∈ S²`.
-/

open scoped BigOperators
open MvPolynomial

namespace Hudson

/-! ### 1. Euler's Homogeneous Function Theorem and Chain Rule on `MvPolynomial (Fin 3) ℂ` -/

lemma pderiv_X_pow_self (i : Fin 3) (k : ℕ) :
    pderiv i ((X i : MvPolynomial (Fin 3) ℂ) ^ k) =
      if k = 0 then 0 else C (k : ℂ) * (X i : MvPolynomial (Fin 3) ℂ) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one, ih]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]
      have h1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
      calc X i ^ m + X i * (C (m : ℂ) * X i ^ (m - 1))
          = C (m : ℂ) * (X i ^ (m - 1) * X i) + X i ^ m := by ring
        _ = C (m : ℂ) * X i ^ m + X i ^ m := by rw [← pow_succ, h1]
        _ = C ((m + 1 : ℕ) : ℂ) * X i ^ m := by rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

lemma pderiv_X_pow_ne {i k : Fin 3} (hik : k ≠ i) (n : ℕ) :
    pderiv i ((X k : MvPolynomial (Fin 3) ℂ) ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, pderiv_X_of_ne hik, ih, smul_zero, smul_zero, add_zero]

lemma X_mul_pderiv_X_pow_self (i : Fin 3) (k : ℕ) :
    (X i : MvPolynomial (Fin 3) ℂ) * pderiv i ((X i : MvPolynomial (Fin 3) ℂ) ^ k) =
      C (k : ℂ) * (X i : MvPolynomial (Fin 3) ℂ) ^ k := by
  rw [pderiv_X_pow_self]
  split_ifs with hk
  · subst hk; simp
  · have h1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
    calc X i * (C (k : ℂ) * X i ^ (k - 1))
        = C (k : ℂ) * (X i ^ (k - 1) * X i) := by ring
      _ = C (k : ℂ) * X i ^ k := by rw [← pow_succ, h1]

lemma monomial_fin3_eq (d : Fin 3 →₀ ℕ) (c : ℂ) :
    monomial d c = C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2)) := by
  rw [MvPolynomial.monomial_eq]
  have hprod : (∏ i ∈ d.support, (X i : MvPolynomial (Fin 3) ℂ) ^ d i) =
      ∏ i : Fin 3, (X i : MvPolynomial (Fin 3) ℂ) ^ d i := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  unfold Finsupp.prod; rw [hprod, Fin.prod_univ_three]
  ring

lemma euler_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    X 0 * pderiv 0 (monomial d c) + X 1 * pderiv 1 (monomial d c) +
        X 2 * pderiv 2 (monomial d c) =
      C ((d 0 + d 1 + d 2 : ℕ) : ℂ) * monomial d c := by
  rw [monomial_fin3_eq]
  have h0 : pderiv 0 (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) =
      C c * (pderiv 0 (X 0 ^ d 0) * (X 1 ^ d 1 * X 2 ^ d 2)) := by
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, add_zero, zero_add]
    rw [pderiv_X_pow_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_pow_ne (by decide : (2 : Fin 3) ≠ 0)]
    ring
  have h1 : pderiv 1 (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) =
      C c * (X 0 ^ d 0 * (pderiv 1 (X 1 ^ d 1) * X 2 ^ d 2)) := by
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, add_zero, zero_add]
    rw [pderiv_X_pow_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_pow_ne (by decide : (2 : Fin 3) ≠ 1)]
    ring
  have h2 : pderiv 2 (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) =
      C c * (X 0 ^ d 0 * (X 1 ^ d 1 * pderiv 2 (X 2 ^ d 2))) := by
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, add_zero, zero_add]
    rw [pderiv_X_pow_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_pow_ne (by decide : (1 : Fin 3) ≠ 2)]
    ring
  rw [h0, h1, h2]
  have hx0 : X 0 * (C c * (pderiv 0 (X 0 ^ d 0) * (X 1 ^ d 1 * X 2 ^ d 2))) =
      C (d 0 : ℂ) * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) := by
    calc X 0 * (C c * (pderiv 0 (X 0 ^ d 0) * (X 1 ^ d 1 * X 2 ^ d 2)))
        = C c * ((X 0 * pderiv 0 (X 0 ^ d 0)) * (X 1 ^ d 1 * X 2 ^ d 2)) := by ring
      _ = C c * ((C (d 0 : ℂ) * X 0 ^ d 0) * (X 1 ^ d 1 * X 2 ^ d 2)) := by
          rw [X_mul_pderiv_X_pow_self]
      _ = C (d 0 : ℂ) * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) := by ring
  have hx1 : X 1 * (C c * (X 0 ^ d 0 * (pderiv 1 (X 1 ^ d 1) * X 2 ^ d 2))) =
      C (d 1 : ℂ) * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) := by
    calc X 1 * (C c * (X 0 ^ d 0 * (pderiv 1 (X 1 ^ d 1) * X 2 ^ d 2)))
        = C c * (X 0 ^ d 0 * ((X 1 * pderiv 1 (X 1 ^ d 1)) * X 2 ^ d 2)) := by ring
      _ = C c * (X 0 ^ d 0 * ((C (d 1 : ℂ) * X 1 ^ d 1) * X 2 ^ d 2)) := by
          rw [X_mul_pderiv_X_pow_self]
      _ = C (d 1 : ℂ) * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) := by ring
  have hx2 : X 2 * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * pderiv 2 (X 2 ^ d 2)))) =
      C (d 2 : ℂ) * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) := by
    calc X 2 * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * pderiv 2 (X 2 ^ d 2))))
        = C c * (X 0 ^ d 0 * (X 1 ^ d 1 * (X 2 * pderiv 2 (X 2 ^ d 2)))) := by ring
      _ = C c * (X 0 ^ d 0 * (X 1 ^ d 1 * (C (d 2 : ℂ) * X 2 ^ d 2))) := by
          rw [X_mul_pderiv_X_pow_self]
      _ = C (d 2 : ℂ) * (C c * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) := by ring
  rw [hx0, hx1, hx2]
  push_cast
  simp only [map_add]
  ring

lemma euler_homogeneous {n : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous n) :
    X 0 * pderiv 0 P + X 1 * pderiv 1 P + X 2 * pderiv 2 P = C (n : ℂ) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [euler_monomial]
  have hdeg : d 0 + d 1 + d 2 = n := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    have hsum : d.degree = d 0 + d 1 + d 2 := by
      rw [Finsupp.degree, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_three]
    omega
  rw [hdeg]

lemma isHomogeneous_pderiv {n : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous (n + 1)) (i : Fin 3) :
    (pderiv i P).IsHomogeneous n := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hdeg : d 0 + d 1 + d 2 = n + 1 := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    have hsum : d.degree = d 0 + d 1 + d 2 := by
      rw [Finsupp.degree, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_three]
    omega
  rw [monomial_fin3_eq]
  fin_cases i
  · have h0 : pderiv 0 (C (P.coeff d) * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) =
        C (P.coeff d) * (pderiv 0 (X 0 ^ d 0) * (X 1 ^ d 1 * X 2 ^ d 2)) := by
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, add_zero, zero_add]
      rw [pderiv_X_pow_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_pow_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [h0, pderiv_X_pow_self]
    split_ifs with h
    · simp [MvPolynomial.isHomogeneous_zero]
    · have : n = (d 0 - 1) + (d 1 + d 2) := by omega
      rw [this]
      refine (MvPolynomial.isHomogeneous_C _ _).mul ?_
      rw [show (0 : ℕ) + (d 0 - 1 + (d 1 + d 2)) = (d 0 - 1) + (d 1 + d 2) by omega]
      exact ((MvPolynomial.isHomogeneous_C _ _).mul ((MvPolynomial.isHomogeneous_X ℂ 0).pow _)).mul
        (((MvPolynomial.isHomogeneous_X ℂ 1).pow _).mul ((MvPolynomial.isHomogeneous_X ℂ 2).pow _))
  · have h1 : pderiv 1 (C (P.coeff d) * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) =
        C (P.coeff d) * (X 0 ^ d 0 * (pderiv 1 (X 1 ^ d 1) * X 2 ^ d 2)) := by
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, add_zero, zero_add]
      rw [pderiv_X_pow_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_pow_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
    rw [h1, pderiv_X_pow_self]
    split_ifs with h
    · simp [MvPolynomial.isHomogeneous_zero]
    · have : n = 0 + (d 0 + ((0 + (d 1 - 1)) + d 2)) := by omega
      rw [this]
      exact (MvPolynomial.isHomogeneous_C _ _).mul
        (((MvPolynomial.isHomogeneous_X ℂ 0).pow _).mul
          (((MvPolynomial.isHomogeneous_C _ _).mul ((MvPolynomial.isHomogeneous_X ℂ 1).pow _)).mul
            ((MvPolynomial.isHomogeneous_X ℂ 2).pow _)))
  · have h2 : pderiv 2 (C (P.coeff d) * (X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2))) =
        C (P.coeff d) * (X 0 ^ d 0 * (X 1 ^ d 1 * pderiv 2 (X 2 ^ d 2))) := by
      simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, zero_mul, add_zero, zero_add]
      rw [pderiv_X_pow_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_pow_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
    rw [h2, pderiv_X_pow_self]
    split_ifs with h
    · simp [MvPolynomial.isHomogeneous_zero]
    · have : n = 0 + (d 0 + (d 1 + (0 + (d 2 - 1)))) := by omega
      rw [this]
      exact (MvPolynomial.isHomogeneous_C _ _).mul
        (((MvPolynomial.isHomogeneous_X ℂ 0).pow _).mul
          (((MvPolynomial.isHomogeneous_X ℂ 1).pow _).mul
            ((MvPolynomial.isHomogeneous_C _ _).mul ((MvPolynomial.isHomogeneous_X ℂ 2).pow _))))

lemma hasDerivAt_eval_mvPoly (Q : MvPolynomial (Fin 3) ℂ) (γ : ℝ → Fin 3 → ℂ)
    (γ' : Fin 3 → ℂ) (t : ℝ) (hγ : ∀ i : Fin 3, HasDerivAt (fun s ↦ γ s i) (γ' i) t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (γ s) Q)
      (∑ i : Fin 3, MvPolynomial.eval (γ t) (pderiv i Q) * γ' i) t := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simpa [pderiv_C] using hasDerivAt_const t a
  | add p q ihp ihq =>
    have h := ihp.add ihq
    convert h using 1
    · funext s; simp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [map_add]; ring
  | mul_X p k ihp =>
    have h := ihp.mul (hγ k)
    convert h using 1
    · funext s; simp
    · rw [Finset.sum_mul]
      have hdelta : MvPolynomial.eval (γ t) p * γ' k =
          ∑ i : Fin 3, MvPolynomial.eval (γ t) p * (if k = i then (1 : ℂ) else 0) * γ' i := by
        simp [Finset.sum_ite_eq']
      rw [hdelta, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X]
      by_cases hki : k = i
      · subst hki; simp [pderiv_X_self]; ring
      · simp [pderiv_X_of_ne hki, hki]; ring

/-! ### 2. Spherical Coordinates and Exact Spherical Laplacian Identity -/

/-- Complex coordinates of `spherePtS2 u φ` for `u ∈ [-1, 1]`, `φ ∈ ℝ`. -/
noncomputable def spherePtC (u φ : ℝ) : Fin 3 → ℂ :=
  ![((Real.sqrt (1 - u ^ 2) * Real.cos φ : ℝ) : ℂ),
    ((Real.sqrt (1 - u ^ 2) * Real.sin φ : ℝ) : ℂ),
    (u : ℂ)]

/-- Azimuthal derivative operator `L_φ Q = -y Q_x + x Q_y`. -/
noncomputable def polyLPhi (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  -X 1 * pderiv 0 Q + X 0 * pderiv 1 Q

/-- Meridional flux polynomial `M_u d Q = Q_z - d z Q` (equals `(1 - u²) ∂_u Q` on `S²`). -/
noncomputable def polyMu (d : ℕ) (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  pderiv 2 Q - C (d : ℂ) * X 2 * Q

lemma hasDerivAt_eval_spherePtC_phi (Q : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) :
    HasDerivAt (fun φ' ↦ MvPolynomial.eval (spherePtC u φ') Q)
      (MvPolynomial.eval (spherePtC u φ) (polyLPhi Q)) φ := by
  have hγ : ∀ i : Fin 3, HasDerivAt (fun φ' ↦ spherePtC u φ' i)
      ((![-(spherePtC u φ 1), spherePtC u φ 0, 0] : Fin 3 → ℂ) i) φ := by
    intro i; fin_cases i
    · have h1 := ((Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1 - u ^ 2)))
      have h2 := h1.ofReal_comp
      convert h2 using 1
      · funext φ'; simp [spherePtC]
      · simp only [spherePtC, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
    · have h1 := ((Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1 - u ^ 2)))
      have h2 := h1.ofReal_comp
      convert h2 using 1
      · funext φ'; simp [spherePtC]
      · simp only [spherePtC, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
    · simpa [spherePtC] using hasDerivAt_const φ (u : ℂ)
  have h := hasDerivAt_eval_mvPoly Q (fun φ' ↦ spherePtC u φ') _ φ hγ
  convert h using 1
  rw [Fin.sum_univ_three]
  simp only [polyLPhi, map_add, map_mul, map_neg, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma hasDerivAt_eval_spherePtC_u {d : ℕ} {Q : MvPolynomial (Fin 3) ℂ}
    (hQ : Q.IsHomogeneous d) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (spherePtC s φ) Q)
      (MvPolynomial.eval (spherePtC u φ) (polyMu d Q) / ((1 - u ^ 2 : ℝ) : ℂ)) u := by
  have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u_pos
  have hsqrt_deriv : HasDerivAt (fun s ↦ Real.sqrt (1 - s ^ 2))
      (-u / Real.sqrt (1 - u ^ 2)) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * u) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).pow 2)
      convert h using 1; ring
    have h2 := h1.sqrt h1u_pos.ne'
    convert h2 using 1; field_simp [hsqrt_pos.ne']; ring
  have hγ : ∀ i : Fin 3, HasDerivAt (fun s ↦ spherePtC s φ i)
      ((![((-u / Real.sqrt (1 - u ^ 2) * Real.cos φ : ℝ) : ℂ),
          ((-u / Real.sqrt (1 - u ^ 2) * Real.sin φ : ℝ) : ℂ), 1] : Fin 3 → ℂ) i) u := by
    intro i; fin_cases i
    · have h := (hsqrt_deriv.mul_const (Real.cos φ)).ofReal_comp
      convert h using 1 <;> [funext s; rfl]
      simp [spherePtC]
    · have h := (hsqrt_deriv.mul_const (Real.sin φ)).ofReal_comp
      convert h using 1 <;> [funext s; rfl]
      simp [spherePtC]
    · simpa [spherePtC] using (hasDerivAt_id' u).ofReal_comp
  have h := hasDerivAt_eval_mvPoly Q (fun s ↦ spherePtC s φ) _ u hγ
  convert h using 1
  rw [Fin.sum_univ_three]
  set v := spherePtC u φ
  have hv0 : v 0 = ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) * (Real.cos φ : ℂ) := by
    simp [v, spherePtC, Complex.ofReal_mul]
  have hv1 : v 1 = ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) * (Real.sin φ : ℂ) := by
    simp [v, spherePtC, Complex.ofReal_mul]
  have hv2 : v 2 = (u : ℂ) := rfl
  have heul := congr_arg (MvPolynomial.eval v) (euler_homogeneous hQ)
  simp only [map_add, map_mul, eval_X, eval_C, hv0, hv1, hv2] at heul
  simp only [polyMu, map_sub, map_mul, eval_X, eval_C, hv2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one]
  have h1u_ne : ((1 - u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1u_pos.ne'
  have hsq_ne : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hsq_sq : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt h1u_pos.le
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
  rw [← hsq_sq]
  field_simp [hsq_ne]
  have h1u_C : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (u : ℂ) ^ 2 := by
    rw [hsq_sq]; push_cast; ring
  linear_combination -(u : ℂ) * heul - MvPolynomial.eval v (pderiv 2 Q) * h1u_C

end Hudson

/-! ### 3. Spherical Laplacian Identity & Vanishing Integral for Homogeneous Harmonic Polynomials -/

namespace Hudson

lemma pderiv_comm_fin3 (P : MvPolynomial (Fin 3) ℂ) (i k : Fin 3) :
    pderiv i (pderiv k P) = pderiv k (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p m ihp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, ihp]
    by_cases hmk : m = k
    · subst hmk
      by_cases hmi : m = i
      · subst hmi; simp [pderiv_X_self, pderiv_C]
      · simp [pderiv_X_self, pderiv_X_of_ne hmi, pderiv_C, add_comm]
    · by_cases hmi : m = i
      · subst hmi; simp [pderiv_X_self, pderiv_X_of_ne hmk, pderiv_C, add_comm]
      · simp [pderiv_X_of_ne hmk, pderiv_X_of_ne hmi]

lemma eval_spherePtC_norm_sq (u φ : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    spherePtC u φ 0 ^ 2 + spherePtC u φ 1 ^ 2 + spherePtC u φ 2 ^ 2 = 1 := by
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  simp only [spherePtC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_cast
  have hsc := Real.cos_sq_add_sin_sq φ
  have hrt := Real.sq_sqrt h1u
  linear_combination (Real.sqrt (1 - u ^ 2) ^ 2) * hsc + hrt

lemma eval_polyMu_at_poles {j : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hhom : P.IsHomogeneous j) (φ : ℝ) :
    MvPolynomial.eval (spherePtC 1 φ) (polyMu j P) = 0 ∧
    MvPolynomial.eval (spherePtC (-1) φ) (polyMu j P) = 0 := by
  have heul := euler_homogeneous hhom
  constructor
  · have h1 := congr_arg (MvPolynomial.eval (spherePtC 1 φ)) heul
    simp only [map_add, map_mul, eval_X, eval_C, spherePtC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1
    simp only [polyMu, map_sub, map_mul, eval_X, eval_C, spherePtC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h0 : Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 := by norm_num
    rw [h0] at h1 ⊢
    simp only [zero_mul, Complex.ofReal_zero, Complex.ofReal_one, one_mul] at h1 ⊢
    linear_combination h1
  · have h1 := congr_arg (MvPolynomial.eval (spherePtC (-1) φ)) heul
    simp only [map_add, map_mul, eval_X, eval_C, spherePtC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1
    simp only [polyMu, map_sub, map_mul, eval_X, eval_C, spherePtC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h0 : Real.sqrt (1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
    rw [h0] at h1 ⊢
    simp only [zero_mul, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one] at h1 ⊢
    linear_combination -h1

/-- Exact spherical Laplacian identity on `(-1, 1) × ℝ`:
`∂_u (eval (M_u j P)) + (1 / (1 - u²)) * ∂_φ (eval (L_φ P)) = -j(j+1) * eval P`. -/
lemma hasDerivAt_polyMu_add_polyLPhi {j : ℕ} (hj : 1 ≤ j) {P : MvPolynomial (Fin 3) ℂ}
    (hhom : P.IsHomogeneous j) (hharm : mvLaplacian3 P = 0)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (spherePtC s φ) (polyMu j P))
      (-(((j * (j + 1) : ℕ) : ℂ) * MvPolynomial.eval (spherePtC u φ) P) -
        MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) / ((1 - u ^ 2 : ℝ) : ℂ)) u := by
  have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  have hP2_hom : (pderiv 2 P).IsHomogeneous (j - 1) := by
    rw [hj1] at hhom; exact isHomogeneous_pderiv hhom 2
  have hXP_hom : (C (j : ℂ) * X 2 * P).IsHomogeneous (j + 1) := by
    rw [show j + 1 = 0 + 1 + j by omega]
    exact ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ 2)).mul hhom
  have hd1 := hasDerivAt_eval_spherePtC_u hP2_hom hu φ
  have hd2 := hasDerivAt_eval_spherePtC_u hXP_hom hu φ
  have hsub := hd1.sub hd2
  convert hsub using 1
  · funext s; simp [polyMu]
  · have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1u_ne : ((1 - u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1u_pos.ne'
    set v := spherePtC u φ
    have hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 :=
      eval_spherePtC_norm_sq u φ ⟨hu.1.le, hu.2.le⟩
    have hv2 : v 2 = (u : ℂ) := rfl
    have heulP := congr_arg (MvPolynomial.eval v) (euler_homogeneous hhom)
    have hP0_hom : (pderiv 0 P).IsHomogeneous (j - 1) := by
      rw [hj1] at hhom; exact isHomogeneous_pderiv hhom 0
    have hP1_hom : (pderiv 1 P).IsHomogeneous (j - 1) := by
      rw [hj1] at hhom; exact isHomogeneous_pderiv hhom 1
    have heul0 := congr_arg (MvPolynomial.eval v) (euler_homogeneous hP0_hom)
    have heul1 := congr_arg (MvPolynomial.eval v) (euler_homogeneous hP1_hom)
    have heul2 := congr_arg (MvPolynomial.eval v) (euler_homogeneous hP2_hom)
    have hlap := congr_arg (MvPolynomial.eval v) hharm
    simp only [mvLaplacian3, map_add, map_zero] at hlap
    have hmuXP : pderiv 2 (C (j : ℂ) * X 2 * P) = C (j : ℂ) * P + C (j : ℂ) * X 2 * pderiv 2 P := by
      simp only [Derivation.leibniz, pderiv_C, pderiv_X_self, smul_eq_mul, zero_mul, mul_zero,
        add_zero, zero_add, mul_one]; ring
    have hL2 : polyLPhi (polyLPhi P) =
        -X 0 * pderiv 0 P - X 1 * pderiv 1 P +
        X 1 ^ 2 * pderiv 0 (pderiv 0 P) - 2 * X 0 * X 1 * pderiv 0 (pderiv 1 P) +
        X 0 ^ 2 * pderiv 1 (pderiv 1 P) := by
      unfold polyLPhi
      simp only [map_add, map_neg, Derivation.leibniz, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
        smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one,
        pderiv_comm_fin3 P 1 0]
      ring
    have h02 := congr_arg (MvPolynomial.eval v) (pderiv_comm_fin3 P 0 2)
    have h12 := congr_arg (MvPolynomial.eval v) (pderiv_comm_fin3 P 1 2)
    have h10 := congr_arg (MvPolynomial.eval v) (pderiv_comm_fin3 P 1 0)
    simp only [polyMu, hmuXP, hL2, map_add, map_sub, map_mul, map_neg, map_pow, eval_X, eval_C,
      eval_ofNat] at heulP heul0 heul1 heul2 ⊢
    rw [hv2] at hnorm heulP heul0 heul1 heul2 ⊢
    have hj_cast : ((j - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by
      rw [Nat.cast_sub hj, Nat.cast_one]
    rw [hj_cast] at heul0 heul1 heul2 ⊢
    field_simp [h1u_ne]
    push_cast
    linear_combination
      -(v 0 ^ 2 + v 1 ^ 2) * hlap
      + v 0 * heul0 + v 1 * heul1 - (u : ℂ) * heul2
      + (j : ℂ) * heulP
      + (u : ℂ) * v 0 * h02 + (u : ℂ) * v 1 * h12 - v 0 * v 1 * h10
      + MvPolynomial.eval v (pderiv 2 (pderiv 2 P)) * hnorm

end Hudson

/-! ### 4. Pole Decay Bound, Vanishing Integral, and Zero-Locus Proof on `S²` -/

namespace Hudson

lemma continuous_spherePtC : Continuous (fun p : ℝ × ℝ ↦ spherePtC p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous (fun p : ℝ × ℝ ↦ ((Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2 : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
        (Real.continuous_cos.comp continuous_snd))
  · change Continuous (fun p : ℝ × ℝ ↦ ((Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2 : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
        (Real.continuous_sin.comp continuous_snd))
  · change Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ))
    exact Complex.continuous_ofReal.comp continuous_fst

lemma continuous_eval_spherePtC (Q : MvPolynomial (Fin 3) ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ MvPolynomial.eval (spherePtC p.1 p.2) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q ihp ihq =>
    simp only [map_add]; exact ihp.add ihq
  | mul_X p k ihp =>
    simp only [map_mul, eval_X]; exact ihp.mul ((continuous_apply k).comp continuous_spherePtC)

lemma spherePtC_add_two_pi (u φ : ℝ) : spherePtC u (φ + 2 * Real.pi) = spherePtC u φ := by
  ext i; fin_cases i <;> simp [spherePtC, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma norm_eval_polyMu_le {j : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hhom : P.IsHomogeneous j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      ‖MvPolynomial.eval (spherePtC u φ) (polyMu j P)‖ ≤ C * Real.sqrt (1 - u ^ 2) := by
  classical
  set Q := polyMu j P
  let sZ := Q.support.filter (fun d ↦ d 0 = 0 ∧ d 1 = 0)
  let sXY := Q.support.filter (fun d ↦ ¬(d 0 = 0 ∧ d 1 = 0))
  let Qz : MvPolynomial (Fin 3) ℂ := ∑ d ∈ sZ, MvPolynomial.monomial d (Q.coeff d)
  let Qxy : MvPolynomial (Fin 3) ℂ := ∑ d ∈ sXY, MvPolynomial.monomial d (Q.coeff d)
  have hQ_split : Q = Qz + Qxy := by
    conv_lhs => rw [Q.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not Q.support (fun d ↦ d 0 = 0 ∧ d 1 = 0) (fun d ↦ MvPolynomial.monomial d (Q.coeff d))).symm
  let Cxy : ℝ := ∑ d ∈ sXY, ‖Q.coeff d‖
  have hCxy_nonneg : 0 ≤ Cxy := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hQxy_bound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      ‖MvPolynomial.eval (spherePtC u φ) Qxy‖ ≤ Cxy * Real.sqrt (1 - u ^ 2) := by
    intro u hu φ
    have h1u_nonneg : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1u_le1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hsqrt_le1 : Real.sqrt (1 - u ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1u_le1
        _ = 1 := Real.sqrt_one
    have h0_le : ‖spherePtC u φ 0‖ ≤ Real.sqrt (1 - u ^ 2) := by
      simp only [spherePtC, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one φ)
    have h1_le : ‖spherePtC u φ 1‖ ≤ Real.sqrt (1 - u ^ 2) := by
      simp only [spherePtC, Matrix.cons_val_one, Matrix.head_cons, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one φ)
    have h2_le : ‖spherePtC u φ 2‖ ≤ 1 := by
      simp only [spherePtC, Matrix.cons_val, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr hu
    have h0_le1 : ‖spherePtC u φ 0‖ ≤ 1 := h0_le.trans hsqrt_le1
    have h1_le1 : ‖spherePtC u φ 1‖ ≤ 1 := h1_le.trans hsqrt_le1
    have hpow_le1 : ∀ (z : ℂ) (k : ℕ), ‖z‖ ≤ 1 → ‖z‖ ^ k ≤ 1 := fun z k hz ↦
      pow_le_one₀ (norm_nonneg z) hz
    rw [map_sum]
    calc ‖∑ d ∈ sXY, MvPolynomial.eval (spherePtC u φ) (MvPolynomial.monomial d (Q.coeff d))‖
        ≤ ∑ d ∈ sXY, ‖MvPolynomial.eval (spherePtC u φ) (MvPolynomial.monomial d (Q.coeff d))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ sXY, ‖Q.coeff d‖ * Real.sqrt (1 - u ^ 2) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Finset.mem_filter] at hd
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
          have hprod : ‖spherePtC u φ 0‖ ^ d 0 * ‖spherePtC u φ 1‖ ^ d 1 * ‖spherePtC u φ 2‖ ^ d 2 ≤
              Real.sqrt (1 - u ^ 2) := by
            by_cases hd0 : d 0 = 0
            · have hd1_pos : 1 ≤ d 1 := by
                have hne := hd.2; omega
              have h1p : ‖spherePtC u φ 1‖ ^ d 1 ≤ Real.sqrt (1 - u ^ 2) := by
                have hsplit : d 1 = (d 1 - 1) + 1 := (Nat.sub_add_cancel hd1_pos).symm
                rw [hsplit, pow_succ]
                calc ‖spherePtC u φ 1‖ ^ (d 1 - 1) * ‖spherePtC u φ 1‖
                    ≤ 1 * Real.sqrt (1 - u ^ 2) :=
                      mul_le_mul (hpow_le1 _ _ h1_le1) h1_le (norm_nonneg _) zero_le_one
                  _ = Real.sqrt (1 - u ^ 2) := one_mul _
              rw [hd0, pow_zero, one_mul]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hpow_le1 _ _ h2_le) |>.trans'
                (mul_le_mul_of_nonneg_right h1p (pow_nonneg (norm_nonneg _) _))
            · have hd0_pos : 1 ≤ d 0 := Nat.pos_of_ne_zero hd0
              have h0p : ‖spherePtC u φ 0‖ ^ d 0 ≤ Real.sqrt (1 - u ^ 2) := by
                have hsplit : d 0 = (d 0 - 1) + 1 := (Nat.sub_add_cancel hd0_pos).symm
                rw [hsplit, pow_succ]
                calc ‖spherePtC u φ 0‖ ^ (d 0 - 1) * ‖spherePtC u φ 0‖
                    ≤ 1 * Real.sqrt (1 - u ^ 2) :=
                      mul_le_mul (hpow_le1 _ _ h0_le1) h0_le (norm_nonneg _) zero_le_one
                  _ = Real.sqrt (1 - u ^ 2) := one_mul _
              have h12 : ‖spherePtC u φ 1‖ ^ d 1 * ‖spherePtC u φ 2‖ ^ d 2 ≤ 1 := by
                calc ‖spherePtC u φ 1‖ ^ d 1 * ‖spherePtC u φ 2‖ ^ d 2
                    ≤ 1 * 1 := mul_le_mul (hpow_le1 _ _ h1_le1) (hpow_le1 _ _ h2_le)
                      (pow_nonneg (norm_nonneg _) _) zero_le_one
                  _ = 1 := one_mul 1
              calc ‖spherePtC u φ 0‖ ^ d 0 * ‖spherePtC u φ 1‖ ^ d 1 * ‖spherePtC u φ 2‖ ^ d 2
                  = ‖spherePtC u φ 0‖ ^ d 0 * (‖spherePtC u φ 1‖ ^ d 1 * ‖spherePtC u φ 2‖ ^ d 2) := by ring
                _ ≤ Real.sqrt (1 - u ^ 2) * 1 :=
                    mul_le_mul h0p h12 (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
                      (Real.sqrt_nonneg _)
                _ = Real.sqrt (1 - u ^ 2) := mul_one _
          have hassoc : ‖Q.coeff d‖ *
              (‖spherePtC u φ 0‖ ^ d 0 * (‖spherePtC u φ 1‖ ^ d 1 * ‖spherePtC u φ 2‖ ^ d 2)) ≤
              ‖Q.coeff d‖ * Real.sqrt (1 - u ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            linarith [hprod]
          linarith
      _ = Cxy * Real.sqrt (1 - u ^ 2) := by rw [Finset.sum_mul]
  let q : Polynomial ℂ := ∑ d ∈ sZ, Polynomial.C (Q.coeff d) * Polynomial.X ^ (d 2)
  have hQz_eq : ∀ u φ : ℝ, MvPolynomial.eval (spherePtC u φ) Qz = q.eval (u : ℂ) := by
    intro u φ
    simp only [Qz, q, map_sum, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_filter] at hd
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, hd.2.1, hd.2.2, pow_zero, pow_zero, one_mul, one_mul]
    rfl
  have hq1 : q.eval 1 = 0 := by
    have h0 := (eval_polyMu_at_poles hhom 0).1
    have hxy0 : MvPolynomial.eval (spherePtC 1 0) Qxy = 0 := by
      have hb := hQxy_bound 1 ⟨by norm_num, le_rfl⟩ 0
      simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero] at hb
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    have hsp := congr_arg (MvPolynomial.eval (spherePtC 1 0)) hQ_split
    rw [map_add, hQz_eq 1 0, hxy0, add_zero] at hsp
    simpa [Q, h0] using hsp.symm
  have hqm1 : q.eval (-1) = 0 := by
    have h0 := (eval_polyMu_at_poles hhom 0).2
    have hxy0 : MvPolynomial.eval (spherePtC (-1) 0) Qxy = 0 := by
      have hb := hQxy_bound (-1) ⟨le_rfl, by norm_num⟩ 0
      have : (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 := by norm_num
      rw [this, Real.sqrt_zero, mul_zero] at hb
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    have hsp := congr_arg (MvPolynomial.eval (spherePtC (-1) 0)) hQ_split
    rw [map_add, hQz_eq (-1) 0, hxy0, add_zero] at hsp
    simpa [Q, h0] using hsp.symm
  obtain ⟨q1, hq1_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hq1
  have hq1_m1 : q1.eval (-1) = 0 := by
    have h := congr_arg (Polynomial.eval (-1 : ℂ)) hq1_fac
    rw [hqm1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    have hne : ((-1 : ℂ) - 1) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  obtain ⟨q2, hq2_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_m1
  have hq_fac : ∀ u : ℝ, q.eval (u : ℂ) = -((1 - u ^ 2 : ℝ) : ℂ) * q2.eval (u : ℂ) := by
    intro u
    rw [hq1_fac, hq2_fac]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    push_cast; ring
  have hq2_cont : Continuous (fun u : ℝ ↦ ‖q2.eval (u : ℂ)‖) :=
    (q2.continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨uMax, _, huMax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hq2_cont.continuousOn
  let Cz : ℝ := ‖q2.eval (uMax : ℂ)‖
  refine ⟨Cxy + Cz, add_nonneg hCxy_nonneg (norm_nonneg _), fun u hu φ ↦ ?_⟩
  have h1u_nonneg : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h1u_le_sqrt : 1 - u ^ 2 ≤ Real.sqrt (1 - u ^ 2) := by
    have h1u_le1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hsq : (1 - u ^ 2) ^ 2 ≤ Real.sqrt (1 - u ^ 2) ^ 2 := by
      rw [Real.sq_sqrt h1u_nonneg]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - u ^ 2)]
  have hQz_bound : ‖MvPolynomial.eval (spherePtC u φ) Qz‖ ≤ Cz * Real.sqrt (1 - u ^ 2) := by
    rw [hQz_eq u φ, hq_fac u, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h1u_nonneg]
    have hq2_le : ‖q2.eval (u : ℂ)‖ ≤ Cz := huMax hu
    calc (1 - u ^ 2) * ‖q2.eval (u : ℂ)‖ ≤ Real.sqrt (1 - u ^ 2) * Cz :=
          mul_le_mul h1u_le_sqrt hq2_le (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Cz * Real.sqrt (1 - u ^ 2) := mul_comm _ _
  have hsp := congr_arg (MvPolynomial.eval (spherePtC u φ)) hQ_split
  rw [map_add] at hsp
  calc ‖MvPolynomial.eval (spherePtC u φ) Q‖
      = ‖MvPolynomial.eval (spherePtC u φ) Qz + MvPolynomial.eval (spherePtC u φ) Qxy‖ := by rw [hsp]
    _ ≤ ‖MvPolynomial.eval (spherePtC u φ) Qz‖ + ‖MvPolynomial.eval (spherePtC u φ) Qxy‖ :=
        norm_add_le _ _
    _ ≤ Cz * Real.sqrt (1 - u ^ 2) + Cxy * Real.sqrt (1 - u ^ 2) :=
        add_le_add hQz_bound (hQxy_bound u hu φ)
    _ = (Cxy + Cz) * Real.sqrt (1 - u ^ 2) := by ring

/-- Auxiliary pole-truncation bound for `sphere_harmonic_integral_zero`. -/
lemma sphere_harmonic_trunc_bound {j : ℕ} (hj : 1 ≤ j) {P : MvPolynomial (Fin 3) ℂ}
    (hhom : P.IsHomogeneous j) (hharm : mvLaplacian3 P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC_bound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      ‖MvPolynomial.eval (spherePtC u φ) (polyMu j P)‖ ≤ C * Real.sqrt (1 - u ^ 2))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) :
    ‖-((j * (j + 1) : ℕ) : ℂ) *
      ∫ u in (-1 + ε)..(1 - ε), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        MvPolynomial.eval (spherePtC u φ) P‖ ≤ 4 * Real.pi * C * Real.sqrt (2 * ε) := by
  set QLL : MvPolynomial (Fin 3) ℂ := polyLPhi (polyLPhi P) with hQLL_def
  set QMu : MvPolynomial (Fin 3) ℂ := polyMu j P with hQMu_def
  let g : ℝ → ℝ → ℂ := fun u φ ↦ MvPolynomial.eval (spherePtC u φ) P
  let I : ℝ → ℂ := fun u ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), g u φ
  have hg_cont : Continuous (Function.uncurry g) := continuous_eval_spherePtC P
  have hle : -1 + ε ≤ 1 - ε := by linarith
  have hphi_zero : ∀ u ∈ Set.Icc (-1 + ε) (1 - ε),
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        MvPolynomial.eval (spherePtC u φ) QLL / ((1 - u ^ 2 : ℝ) : ℂ) = 0 := by
    intro u _
    rw [intervalIntegral.integral_div]
    have h0 : ∫ φ in (0 : ℝ)..(2 * Real.pi), MvPolynomial.eval (spherePtC u φ) QLL = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun φ ↦ MvPolynomial.eval (spherePtC u φ) (polyLPhi P))
        (f' := fun φ ↦ MvPolynomial.eval (spherePtC u φ) QLL)
        (fun φ _ ↦ by
          rw [hQLL_def]; exact hasDerivAt_eval_spherePtC_phi (polyLPhi P) u φ)
        (((continuous_eval_spherePtC QLL).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable
            (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      rw [hftc, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, spherePtC_add_two_pi, sub_self]
    rw [h0, zero_div]
  let H : ℝ → ℝ → ℂ := fun u φ ↦
    -(((j * (j + 1) : ℕ) : ℂ) * g u φ) -
      MvPolynomial.eval (spherePtC u φ) QLL / ((1 - u ^ 2 : ℝ) : ℂ)
  have hH_cont : ContinuousOn (Function.uncurry H)
      (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ -(((j * (j + 1) : ℕ) : ℂ) * g p.1 p.2)) :=
      (continuous_const.mul hg_cont).neg
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
        MvPolynomial.eval (spherePtC p.1 p.2) QLL / ((1 - p.1 ^ 2 : ℝ) : ℂ))
        (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      refine (continuous_eval_spherePtC QLL).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.pow 2))).continuousOn
        fun p hp ↦ ?_
      have hu := hp.1
      have hpos : 0 < 1 - p.1 ^ 2 := by nlinarith [hu.1, hu.2, hε_pos, hε_lt]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    exact h1.continuousOn.sub h2
  have hswap : ∫ u in (-1 + ε)..(1 - ε), ∫ φ in (0 : ℝ)..(2 * Real.pi), H u φ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ u in (-1 + ε)..(1 - ε), H u φ := by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le h2pi]
    have hcomp : IsCompact (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_icc : MeasureTheory.IntegrableOn (Function.uncurry H)
        (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hH_cont.integrableOn_compact hcomp
    have hint : MeasureTheory.IntegrableOn (Function.uncurry H)
        (Set.Ioc (-1 + ε) (1 - ε) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    change ∫ x in Set.Ioc (-1 + ε) (1 - ε), ∫ y in Set.Ioc 0 (2 * Real.pi), Function.uncurry H (x, y) =
      ∫ y in Set.Ioc 0 (2 * Real.pi), ∫ x in Set.Ioc (-1 + ε) (1 - ε), Function.uncurry H (x, y)
    rw [← MeasureTheory.setIntegral_prod _ hint, ← MeasureTheory.setIntegral_prod_symm _ hint]
  have hlhs : ∫ u in (-1 + ε)..(1 - ε), ∫ φ in (0 : ℝ)..(2 * Real.pi), H u φ =
      -((j * (j + 1) : ℕ) : ℂ) * ∫ u in (-1 + ε)..(1 - ε), I u := by
    have hinner : ∀ u ∈ Set.uIcc (-1 + ε) (1 - ε),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), H u φ = -((j * (j + 1) : ℕ) : ℂ) * I u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have h1 : IntervalIntegrable (fun φ ↦ -(((j * (j + 1) : ℕ) : ℂ) * g u φ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((continuous_const.mul (hg_cont.comp (continuous_const.prodMk continuous_id))).neg).intervalIntegrable
          (μ := MeasureTheory.volume) _ _
      have h2 : IntervalIntegrable (fun φ ↦
          MvPolynomial.eval (spherePtC u φ) QLL / ((1 - u ^ 2 : ℝ) : ℂ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (((continuous_eval_spherePtC QLL).comp
          (continuous_const.prodMk continuous_id)).div_const _).intervalIntegrable
            (μ := MeasureTheory.volume) _ _
      change ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (-(((j * (j + 1) : ℕ) : ℂ) * g u φ) -
            MvPolynomial.eval (spherePtC u φ) QLL / ((1 - u ^ 2 : ℝ) : ℂ)) = _
      rw [intervalIntegral.integral_sub h1 h2, hphi_zero u hu, sub_zero,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
      dsimp only [I]
      rw [neg_mul]
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
  have hrhs : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ u in (-1 + ε)..(1 - ε), H u φ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (MvPolynomial.eval (spherePtC (1 - ε) φ) QMu -
          MvPolynomial.eval (spherePtC (-1 + ε) φ) QMu) := by
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ
    have hint_u : IntervalIntegrable (fun u ↦ H u φ) MeasureTheory.volume (-1 + ε) (1 - ε) := by
      have hc : ContinuousOn (fun u ↦ H u φ) (Set.Icc (-1 + ε) (1 - ε)) :=
        hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun u hu ↦ ⟨hu, hφ⟩)
      exact hc.intervalIntegrable_of_Icc hle
    have hderiv_u : ∀ u ∈ Set.uIcc (-1 + ε) (1 - ε),
        HasDerivAt (fun s ↦ MvPolynomial.eval (spherePtC s φ) QMu) (H u φ) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hd := hasDerivAt_polyMu_add_polyLPhi hj hhom hharm
        ⟨by linarith [hu.1], by linarith [hu.2]⟩ φ
      rw [← hQMu_def, ← hQLL_def] at hd
      exact hd
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u
  change ‖-((j * (j + 1) : ℕ) : ℂ) * ∫ u in (-1 + ε)..(1 - ε), I u‖ ≤ _
  rw [← hlhs, hswap, hrhs]
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (C := 2 * C * Real.sqrt (2 * ε))
    (f := fun φ ↦ MvPolynomial.eval (spherePtC (1 - ε) φ) QMu -
      MvPolynomial.eval (spherePtC (-1 + ε) φ) QMu)
    (fun φ _ ↦ by
      have hsq : 1 - (1 - ε) ^ 2 ≤ 2 * ε := by nlinarith [hε_pos]
      have hsq2 : 1 - (-1 + ε) ^ 2 ≤ 2 * ε := by nlinarith [hε_pos]
      have hrt1 : Real.sqrt (1 - (1 - ε) ^ 2) ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt hsq
      have hrt2 : Real.sqrt (1 - (-1 + ε) ^ 2) ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt hsq2
      have hb1 : ‖MvPolynomial.eval (spherePtC (1 - ε) φ) QMu‖ ≤ C * Real.sqrt (2 * ε) := by
        rw [hQMu_def]
        exact (hC_bound (1 - ε) ⟨by linarith, by linarith⟩ φ).trans
          (mul_le_mul_of_nonneg_left hrt1 hC_nonneg)
      have hb2 : ‖MvPolynomial.eval (spherePtC (-1 + ε) φ) QMu‖ ≤ C * Real.sqrt (2 * ε) := by
        rw [hQMu_def]
        exact (hC_bound (-1 + ε) ⟨by linarith, by linarith⟩ φ).trans
          (mul_le_mul_of_nonneg_left hrt2 hC_nonneg)
      calc ‖MvPolynomial.eval (spherePtC (1 - ε) φ) QMu -
              MvPolynomial.eval (spherePtC (-1 + ε) φ) QMu‖
          ≤ ‖MvPolynomial.eval (spherePtC (1 - ε) φ) QMu‖ +
            ‖MvPolynomial.eval (spherePtC (-1 + ε) φ) QMu‖ := norm_sub_le _ _
        _ ≤ C * Real.sqrt (2 * ε) + C * Real.sqrt (2 * ε) := add_le_add hb1 hb2
        _ = 2 * C * Real.sqrt (2 * ε) := by ring)
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hnorm_le
  linarith

/-- Every homogeneous harmonic polynomial `P` of degree `j ≥ 1` has zero integral on `S²`. -/
lemma sphere_harmonic_integral_zero {j : ℕ} (hj : 1 ≤ j) {P : MvPolynomial (Fin 3) ℂ}
    (hhom : P.IsHomogeneous j) (hharm : mvLaplacian3 P = 0) :
    ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      MvPolynomial.eval (spherePtC u φ) P = 0 := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ := norm_eval_polyMu_le hhom
  let g : ℝ → ℝ → ℂ := fun u φ ↦ MvPolynomial.eval (spherePtC u φ) P
  let I : ℝ → ℂ := fun u ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), g u φ
  have hg_cont : Continuous (Function.uncurry g) := continuous_eval_spherePtC P
  have hI_cont : Continuous I := by
    have hre : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (g u φ).re) :=
      continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (Complex.continuous_re.comp hg_cont)
    have him : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (g u φ).im) :=
      continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (Complex.continuous_im.comp hg_cont)
    have hEq : I = fun u ↦ ((∫ φ in (0 : ℝ)..(2 * Real.pi), (g u φ).re : ℝ) : ℂ) +
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), (g u φ).im : ℝ) : ℂ) * Complex.I := by
      funext u
      have hint_u : IntervalIntegrable (g u) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          (μ := MeasureTheory.volume) _ _
      have hre_eq := Complex.reCLM.intervalIntegral_comp_comm hint_u
      have him_eq := Complex.imCLM.intervalIntegral_comp_comm hint_u
      simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_eq him_eq
      apply Complex.ext <;> simp [I, hre_eq, him_eq]
    rw [hEq]
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)
  obtain ⟨uM, _, huM⟩ := isCompact_Icc.exists_isMaxOn
    (⟨(0 : ℝ), by norm_num, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    hI_cont.norm.continuousOn
  set M : ℝ := ‖I uM‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hnorm_zero : ‖-((j * (j + 1) : ℕ) : ℂ) * ∫ u in (-1 : ℝ)..1, I u‖ = 0 := by
    by_contra hne
    set δ : ℝ := ‖-((j * (j + 1) : ℕ) : ℂ) * ∫ u in (-1 : ℝ)..1, I u‖
    have hpos : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set L : ℝ := ((j * (j + 1) : ℕ) : ℝ) * (2 * M) + 4 * Real.pi * C + 1
    have hL_pos : 0 < L := by positivity
    set ε : ℝ := min (1 / 4) ((δ / (2 * L)) ^ 2 / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume)
      (hI_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) (-1 + ε))
      (hI_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 + ε) 1)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume)
      (hI_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 + ε) (1 - ε))
      (hI_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 - ε) 1)
    have htail1 : ‖∫ u in (-1 : ℝ)..(-1 + ε), I u‖ ≤ M * ε := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := I)
        (a := (-1 : ℝ)) (b := -1 + ε) (C := M)
        (fun u hu ↦ by
          rw [Set.uIoc_of_le (by linarith : (-1 : ℝ) ≤ -1 + ε)] at hu
          exact huM ⟨hu.1.le, by linarith [hu.2, hε_lt]⟩)
      rw [show (-1 + ε) - (-1) = ε by ring, abs_of_pos hε_pos] at h
      exact h
    have htail2 : ‖∫ u in (1 - ε)..(1 : ℝ), I u‖ ≤ M * ε := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := I)
        (a := (1 - ε : ℝ)) (b := 1) (C := M)
        (fun u hu ↦ by
          rw [Set.uIoc_of_le (by linarith : (1 - ε : ℝ) ≤ 1)] at hu
          exact huM ⟨by linarith [hu.1, hε_lt], hu.2⟩)
      rw [show (1 : ℝ) - (1 - ε) = ε by ring, abs_of_pos hε_pos] at h
      exact h
    have hmid := sphere_harmonic_trunc_bound hj hhom hharm hC_nonneg hC_bound hε_pos hε_lt
    have htot : δ ≤ ((j * (j + 1) : ℕ) : ℝ) * (2 * M * ε) + 4 * Real.pi * C * Real.sqrt (2 * ε) := by
      have hcomb : -((j * (j + 1) : ℕ) : ℂ) * (∫ u in (-1 : ℝ)..1, I u) =
          -((j * (j + 1) : ℕ) : ℂ) * (∫ u in (-1 + ε)..(1 - ε), I u) +
          -((j * (j + 1) : ℕ) : ℂ) * ((∫ u in (-1 : ℝ)..(-1 + ε), I u) + (∫ u in (1 - ε)..(1 : ℝ), I u)) := by
        rw [← hsplit1, ← hsplit2]; ring
      have hn1 : ‖-((j * (j + 1) : ℕ) : ℂ) *
          ((∫ u in (-1 : ℝ)..(-1 + ε), I u) + (∫ u in (1 - ε)..(1 : ℝ), I u))‖ ≤
          ((j * (j + 1) : ℕ) : ℝ) * (2 * M * ε) := by
        rw [norm_mul, norm_neg, Complex.norm_natCast]
        have htri : ‖(∫ u in (-1 : ℝ)..(-1 + ε), I u) + (∫ u in (1 - ε)..(1 : ℝ), I u)‖ ≤ 2 * M * ε := by
          calc _ ≤ ‖∫ u in (-1 : ℝ)..(-1 + ε), I u‖ + ‖∫ u in (1 - ε)..(1 : ℝ), I u‖ := norm_add_le _ _
            _ ≤ M * ε + M * ε := add_le_add htail1 htail2
            _ = 2 * M * ε := by ring
        exact mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
      calc δ = ‖-((j * (j + 1) : ℕ) : ℂ) * (∫ u in (-1 : ℝ)..1, I u)‖ := rfl
        _ ≤ ‖-((j * (j + 1) : ℕ) : ℂ) * (∫ u in (-1 + ε)..(1 - ε), I u)‖ +
            ‖-((j * (j + 1) : ℕ) : ℂ) * ((∫ u in (-1 : ℝ)..(-1 + ε), I u) + (∫ u in (1 - ε)..(1 : ℝ), I u))‖ := by
            rw [hcomb]; exact norm_add_le _ _
        _ ≤ 4 * Real.pi * C * Real.sqrt (2 * ε) + ((j * (j + 1) : ℕ) : ℝ) * (2 * M * ε) :=
            add_le_add hmid hn1
        _ = _ := by ring
    have hsqrt_le : Real.sqrt (2 * ε) ≤ δ / (2 * L) := by
      have h1 : 2 * ε ≤ (δ / (2 * L)) ^ 2 := by
        have := min_le_right (1 / 4 : ℝ) ((δ / (2 * L)) ^ 2 / 2)
        linarith
      calc Real.sqrt (2 * ε) ≤ Real.sqrt ((δ / (2 * L)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = δ / (2 * L) := Real.sqrt_sq (by positivity)
    have hε_le_sqrt : ε ≤ Real.sqrt (2 * ε) := by
      have h1 : ε ^ 2 ≤ 2 * ε := by nlinarith [hε_pos, hε_lt]
      have h2 : ε ^ 2 ≤ Real.sqrt (2 * ε) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact h1
      nlinarith [Real.sqrt_nonneg (2 * ε)]
    have hbound : ((j * (j + 1) : ℕ) : ℝ) * (2 * M * ε) + 4 * Real.pi * C * Real.sqrt (2 * ε) ≤
        L * (δ / (2 * L)) := by
      have h1 : ((j * (j + 1) : ℕ) : ℝ) * (2 * M * ε) ≤
          ((j * (j + 1) : ℕ) : ℝ) * (2 * M) * (δ / (2 * L)) := by
        have hnn : 0 ≤ ((j * (j + 1) : ℕ) : ℝ) * (2 * M) := by positivity
        nlinarith [hε_le_sqrt.trans hsqrt_le]
      have h2 : 4 * Real.pi * C * Real.sqrt (2 * ε) ≤ 4 * Real.pi * C * (δ / (2 * L)) := by
        have hnn : 0 ≤ 4 * Real.pi * C := by positivity
        exact mul_le_mul_of_nonneg_left hsqrt_le hnn
      have h3 : (0 : ℝ) ≤ 1 * (δ / (2 * L)) := by positivity
      dsimp [L]; linarith
    have hcancel : L * (δ / (2 * L)) = δ / 2 := by field_simp [hL_pos.ne']
    linarith
  have hmul0 : -((j * (j + 1) : ℕ) : ℂ) * ∫ u in (-1 : ℝ)..1, I u = 0 :=
    norm_eq_zero.mp hnorm_zero
  have hjj : -((j * (j + 1) : ℕ) : ℂ) ≠ 0 := by
    refine neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ?_)
    have : 0 < j * (j + 1) := by positivity
    omega
  exact (mul_eq_zero.mp hmul0).resolve_left hjj

end Hudson
