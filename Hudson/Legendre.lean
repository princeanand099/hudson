/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# 1D Legendre Reproducing Kernel & Nikolskii Bound (for Lemma 5.2)

Proves the 1D Legendre Nikolskii inequality: for any `q : ℂ[X]` with `q.natDegree ≤ M`,
`‖q.eval 1‖ ≤ (M + 1)² * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖)`.
-/

open scoped BigOperators Polynomial
open Polynomial

namespace Hudson

/-- Standard Legendre polynomials `P_n ∈ ℝ[X]` defined by the 3-term recurrence. -/
noncomputable def legendrePoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 =>
      Polynomial.C ((2 * (n + 1 : ℝ) + 1) / (n + 2 : ℝ)) * (X * legendrePoly (n + 1)) -
      Polynomial.C ((n + 1 : ℝ) / (n + 2 : ℝ)) * legendrePoly n

lemma legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [legendrePoly]
    | 1 => simp [legendrePoly]
    | k + 2 =>
      simp only [legendrePoly, eval_sub, eval_mul, eval_C, eval_X, one_mul,
        ih (k + 1) (by omega), ih k (by omega), mul_one]
      have hne : (k + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring

lemma legendrePoly_natDegree_and_lc (n : ℕ) :
    (legendrePoly n).natDegree = n ∧ 0 < (legendrePoly n).leadingCoeff := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [legendrePoly]
    | 1 => simp [legendrePoly]
    | k + 2 =>
      obtain ⟨hd1, hlc1⟩ := ih (k + 1) (by omega)
      obtain ⟨hd0, hlc0⟩ := ih k (by omega)
      have hc1_pos : (0 : ℝ) < (2 * (k + 1 : ℝ) + 1) / (k + 2 : ℝ) := by positivity
      have hc0_pos : (0 : ℝ) < (k + 1 : ℝ) / (k + 2 : ℝ) := by positivity
      set A : ℝ[X] := C ((2 * (k + 1 : ℝ) + 1) / (k + 2 : ℝ)) * (X * legendrePoly (k + 1))
      set B : ℝ[X] := C ((k + 1 : ℝ) / (k + 2 : ℝ)) * legendrePoly k
      have hA_deg : A.natDegree = k + 2 := by
        have hX_ne : (X : ℝ[X]) ≠ 0 := X_ne_zero
        have hP1_ne : legendrePoly (k + 1) ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hlc1; linarith
        have hXP_ne : X * legendrePoly (k + 1) ≠ 0 := mul_ne_zero hX_ne hP1_ne
        have hC_ne : C ((2 * (k + 1 : ℝ) + 1) / (k + 2 : ℝ)) ≠ 0 := C_ne_zero.mpr hc1_pos.ne'
        rw [natDegree_mul hC_ne hXP_ne, natDegree_C, zero_add, natDegree_mul hX_ne hP1_ne,
          natDegree_X, hd1]; omega
      have hB_deg : B.natDegree = k := by
        have hP0_ne : legendrePoly k ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hlc0; linarith
        have hC_ne : C ((k + 1 : ℝ) / (k + 2 : ℝ)) ≠ 0 := C_ne_zero.mpr hc0_pos.ne'
        rw [natDegree_mul hC_ne hP0_ne, natDegree_C, zero_add, hd0]
      have hlt : B.natDegree < A.natDegree := by omega
      have hA_lc : A.leadingCoeff = ((2 * (k + 1 : ℝ) + 1) / (k + 2 : ℝ)) * (legendrePoly (k + 1)).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X, one_mul]
      constructor
      · change (A - B).natDegree = k + 2
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hA_deg]
      · change 0 < (A - B).leadingCoeff
        rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), hA_lc]
        exact mul_pos hc1_pos hlc1

lemma legendrePoly_recurrence (k : ℕ) :
    C ((k + 2 : ℝ)) * legendrePoly (k + 2) =
      C (2 * (k + 1 : ℝ) + 1) * (X * legendrePoly (k + 1)) - C ((k + 1 : ℝ)) * legendrePoly k := by
  have hne : (k + 2 : ℝ) ≠ 0 := by positivity
  simp only [legendrePoly, mul_sub, ← mul_assoc, ← C_mul]
  have h1 : (k + 2 : ℝ) * ((2 * (k + 1 : ℝ) + 1) / (k + 2 : ℝ)) = 2 * (k + 1 : ℝ) + 1 := by
    field_simp [hne]
  have h2 : (k + 2 : ℝ) * ((k + 1 : ℝ) / (k + 2 : ℝ)) = (k + 1 : ℝ) := by
    field_simp [hne]
  rw [h1, h2]

/-- Laplace integral representation of Legendre polynomials for `u ∈ [-1, 1]`. -/
lemma legendrePoly_laplace (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (((legendrePoly n).eval u : ℝ) : ℂ) =
      (1 / (Real.pi : ℂ)) *
        ∫ t in (0 : ℝ)..Real.pi,
          ((u : ℂ) + Complex.I * ((Real.sqrt (1 - u ^ 2) * Real.cos t : ℝ) : ℂ)) ^ n := by
  set s : ℝ := Real.sqrt (1 - u ^ 2)
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hs2 : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
  let w : ℝ → ℂ := fun t ↦ (u : ℂ) + Complex.I * ((s * Real.cos t : ℝ) : ℂ)
  have hw_cont : Continuous w :=
    continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul Real.continuous_cos)))
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (-Complex.I * ((s * Real.sin t : ℝ) : ℂ)) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_cos t).const_mul s)
    have h2 := h1.ofReal_comp.const_mul Complex.I
    have h3 := h2.const_add (u : ℂ)
    convert h3 using 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [legendrePoly, eval_one, Complex.ofReal_one, pow_zero, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul, mul_one, one_div]
      exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).symm
    | 1 =>
      simp only [legendrePoly, eval_X, pow_one]
      have hcos0 : ∫ t in (0 : ℝ)..Real.pi, ((s * Real.cos t : ℝ) : ℂ) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ ((s * Real.sin t : ℝ) : ℂ))
          (f' := fun t : ℝ ↦ ((s * Real.cos t : ℝ) : ℂ))
          (fun t _ ↦ ((Real.hasDerivAt_sin t).const_mul s).ofReal_comp)
          ((Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi)
        rw [hftc]; simp [Real.sin_pi, Real.sin_zero]
      have hadd := intervalIntegral.integral_add
        (μ := MeasureTheory.volume)
        (f := fun _ : ℝ ↦ (u : ℂ))
        (g := fun t : ℝ ↦ Complex.I * ((s * Real.cos t : ℝ) : ℂ))
        (continuous_const.intervalIntegrable 0 Real.pi)
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul Real.continuous_cos))).intervalIntegrable 0 Real.pi)
      change (u : ℂ) = (1 / (Real.pi : ℂ)) * ∫ t in (0 : ℝ)..Real.pi, ((u : ℂ) + Complex.I * ((s * Real.cos t : ℝ) : ℂ))
      rw [hadd, intervalIntegral.integral_const_mul, hcos0, mul_zero, add_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    | k + 2 =>
      have hrec := congr_arg (fun p : ℝ[X] ↦ ((p.eval u : ℝ) : ℂ)) (legendrePoly_recurrence k)
      simp only [eval_sub, eval_mul, eval_C, eval_X, Complex.ofReal_sub, Complex.ofReal_mul] at hrec
      rw [ih (k + 1) (by omega), ih k (by omega)] at hrec
      -- IBP: `∫_0^π ((k+2) w^{k+2} - (2k+3) u w^{k+1} + (k+1) w^k) = 0`.
      have hderiv_ibp : ∀ t : ℝ,
          HasDerivAt (fun r ↦ Complex.I * (s : ℂ) * ((Real.sin r : ℂ) * w r ^ (k + 1)))
            (((k + 2 : ℝ) : ℂ) * w t ^ (k + 2) -
              ((2 * (k + 1 : ℝ) + 1 : ℝ) : ℂ) * (u : ℂ) * w t ^ (k + 1) +
              ((k + 1 : ℝ) : ℂ) * w t ^ k) t := by
        intro t
        have hd_sin : HasDerivAt (fun r : ℝ ↦ (Real.sin r : ℂ)) (Real.cos t : ℂ) t := by
          exact (Real.hasDerivAt_sin t).ofReal_comp
        have hd_wp : HasDerivAt (fun r : ℝ ↦ w r ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * w t ^ k * (-Complex.I * ((s * Real.sin t : ℝ) : ℂ))) t :=
          (hw_deriv t).pow (k + 1)
        have hd := (hd_sin.mul hd_wp).const_mul (Complex.I * (s : ℂ))
        convert hd using 1
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hsc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq t
        have hs2C : (s : ℂ) ^ 2 = 1 - (u : ℂ) ^ 2 := by exact_mod_cast hs2
        have hw_def : w t = (u : ℂ) + Complex.I * (s : ℂ) * (Real.cos t : ℂ) := by
          dsimp [w]; simp only [Complex.ofReal_mul]; ring
        have hpow1 : w t ^ (k + 1) = w t ^ k * w t := pow_succ (w t) k
        have hpow2 : w t ^ (k + 2) = w t ^ k * w t * w t := by rw [pow_succ, pow_succ]
        rw [hpow2, hpow1]
        set W : ℂ := w t ^ k
        rw [hw_def]
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]
        linear_combination
          (W * ((k : ℂ) + 1) * (s : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2)) * hI2 -
          (W * ((k : ℂ) + 1) * (s : ℂ) ^ 2) * hsc -
          (W * ((k : ℂ) + 1)) * hs2C
      have hint_ibp : IntervalIntegrable
          (fun t ↦ (((k + 2 : ℝ) : ℂ) * w t ^ (k + 2) -
            ((2 * (k + 1 : ℝ) + 1 : ℝ) : ℂ) * (u : ℂ) * w t ^ (k + 1) +
            ((k + 1 : ℝ) : ℂ) * w t ^ k)) MeasureTheory.volume 0 Real.pi :=
        (((continuous_const.mul (hw_cont.pow (k + 2))).sub
          (continuous_const.mul (hw_cont.pow (k + 1)))).add
          (continuous_const.mul (hw_cont.pow k))).intervalIntegrable 0 Real.pi
      have hibp0 : ∫ t in (0 : ℝ)..Real.pi,
          (((k + 2 : ℝ) : ℂ) * w t ^ (k + 2) -
            ((2 * (k + 1 : ℝ) + 1 : ℝ) : ℂ) * (u : ℂ) * w t ^ (k + 1) +
            ((k + 1 : ℝ) : ℂ) * w t ^ k) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_ibp t) hint_ibp]
        simp [Real.sin_pi, Real.sin_zero]
      have hi2 : IntervalIntegrable (fun t ↦ ((k + 2 : ℝ) : ℂ) * w t ^ (k + 2)) MeasureTheory.volume 0 Real.pi :=
        (continuous_const.mul (hw_cont.pow (k + 2))).intervalIntegrable 0 Real.pi
      have hi1 : IntervalIntegrable (fun t ↦ ((2 * (k + 1 : ℝ) + 1 : ℝ) : ℂ) * (u : ℂ) * w t ^ (k + 1)) MeasureTheory.volume 0 Real.pi :=
        (continuous_const.mul (hw_cont.pow (k + 1))).intervalIntegrable 0 Real.pi
      have hi0 : IntervalIntegrable (fun t ↦ ((k + 1 : ℝ) : ℂ) * w t ^ k) MeasureTheory.volume 0 Real.pi :=
        (continuous_const.mul (hw_cont.pow k)).intervalIntegrable 0 Real.pi
      rw [intervalIntegral.integral_add (hi2.sub hi1) hi0, intervalIntegral.integral_sub hi2 hi1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hibp0
      have hk2_ne : ((k + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      apply mul_left_cancel₀ hk2_ne
      rw [hrec]
      change ((2 * (k + 1 : ℝ) + 1 : ℝ) : ℂ) * ((u : ℂ) * ((1 / (Real.pi : ℂ)) * ∫ t in (0 : ℝ)..Real.pi, w t ^ (k + 1))) -
          ((k + 1 : ℝ) : ℂ) * ((1 / (Real.pi : ℂ)) * ∫ t in (0 : ℝ)..Real.pi, w t ^ k) =
        ((k + 2 : ℝ) : ℂ) * ((1 / (Real.pi : ℂ)) * ∫ t in (0 : ℝ)..Real.pi, w t ^ (k + 2))
      linear_combination -(1 / (Real.pi : ℂ)) * hibp0

lemma legendrePoly_abs_le_one (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendrePoly n).eval u| ≤ 1 := by
  have hlap := legendrePoly_laplace n hu
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hw_le : ∀ t : ℝ, ‖((u : ℂ) + Complex.I * ((Real.sqrt (1 - u ^ 2) * Real.cos t : ℝ) : ℂ)) ^ n‖ ≤ 1 := by
    intro t
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    have hsq : ‖(u : ℂ) + Complex.I * ((Real.sqrt (1 - u ^ 2) * Real.cos t : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      have hrt : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
      have hc : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
      nlinarith [sq_nonneg (Real.cos t), h1u]
    nlinarith [norm_nonneg ((u : ℂ) + Complex.I * ((Real.sqrt (1 - u ^ 2) * Real.cos t : ℝ) : ℂ))]
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
    (C := 1) (fun t _ ↦ hw_le t)
  rw [sub_zero, abs_of_pos Real.pi_pos, one_mul] at hnorm_le
  have hnorm_eq : |(legendrePoly n).eval u| = ‖(((legendrePoly n).eval u : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hlap, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, one_div]
  calc Real.pi⁻¹ * ‖∫ t in (0 : ℝ)..Real.pi, _‖ ≤ Real.pi⁻¹ * Real.pi :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr Real.pi_pos.le)
    _ = 1 := inv_mul_cancel₀ Real.pi_ne_zero

lemma legendrePoly_deriv_recurrence (n : ℕ) :
    derivative (legendrePoly (n + 1)) - X * derivative (legendrePoly n) =
      C ((n + 1 : ℝ)) * legendrePoly n ∧
    X * derivative (legendrePoly (n + 1)) - derivative (legendrePoly n) =
      C ((n + 1 : ℝ)) * legendrePoly (n + 1) := by
  induction n with
  | zero =>
    simp [legendrePoly, derivative_X, derivative_one]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hrec := legendrePoly_recurrence k
    have hd := congr_arg derivative hrec
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
      one_mul] at hd
    have h1 : C ((k + 2 : ℝ)) * (derivative (legendrePoly (k + 2)) - X * derivative (legendrePoly (k + 1))) =
        C ((k + 2 : ℝ)) * (C ((k + 2 : ℝ)) * legendrePoly (k + 1)) := by
      have hcast1 : C (2 * (k + 1 : ℝ) + 1) = C ((k + 2 : ℝ)) + C ((k + 1 : ℝ)) := by
        rw [← map_add]; congr 1; ring
      have hcast2 : C ((k + 2 : ℝ)) * C ((k + 2 : ℝ)) =
          C (2 * (k + 1 : ℝ) + 1) + C ((k + 1 : ℝ)) * C ((k + 1 : ℝ)) := by
        rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
      linear_combination hd + C ((k + 1 : ℝ)) * ih2 +
        (X * derivative (legendrePoly (k + 1))) * hcast1 - legendrePoly (k + 1) * hcast2
    have hc_ne : C ((k + 2 : ℝ)) ≠ (0 : ℝ[X]) := C_ne_zero.mpr (by positivity)
    have hstep1 : derivative (legendrePoly (k + 2)) - X * derivative (legendrePoly (k + 1)) =
        C ((k + 2 : ℝ)) * legendrePoly (k + 1) := mul_left_cancel₀ hc_ne h1
    have h1mX2 : (1 - X ^ 2) * derivative (legendrePoly (k + 1)) =
        C ((k + 1 : ℝ)) * (legendrePoly k - X * legendrePoly (k + 1)) := by
      linear_combination ih1 - X * ih2
    have h2 : C ((k + 2 : ℝ)) * (X * derivative (legendrePoly (k + 2)) - derivative (legendrePoly (k + 1))) =
        C ((k + 2 : ℝ)) * (C ((k + 2 : ℝ)) * legendrePoly (k + 2)) := by
      have hcast1 : C (2 * (k + 1 : ℝ) + 1) = C ((k + 2 : ℝ)) + C ((k + 1 : ℝ)) := by
        rw [← map_add]; congr 1; ring
      linear_combination C ((k + 2 : ℝ)) * X * hstep1 - C ((k + 2 : ℝ)) * h1mX2 -
        C ((k + 2 : ℝ)) * hrec - C ((k + 2 : ℝ)) * X * legendrePoly (k + 1) * hcast1
    have hstep2 : X * derivative (legendrePoly (k + 2)) - derivative (legendrePoly (k + 1)) =
        C ((k + 2 : ℝ)) * legendrePoly (k + 2) := mul_left_cancel₀ hc_ne h2
    have hcast : ((k + 1 + 1 : ℝ)) = (k + 2 : ℝ) := by ring
    exact ⟨by simpa [hcast] using hstep1, by simpa [hcast] using hstep2⟩

lemma legendrePoly_ode (n : ℕ) :
    derivative ((1 - X ^ 2) * derivative (legendrePoly n)) =
      -C ((n : ℝ) * ((n : ℝ) + 1)) * legendrePoly n := by
  cases n with
  | zero => simp [legendrePoly, derivative_one]
  | succ k =>
    obtain ⟨h1, h2⟩ := legendrePoly_deriv_recurrence k
    have h1mX2 : (1 - X ^ 2) * derivative (legendrePoly (k + 1)) =
        C ((k + 1 : ℝ)) * (legendrePoly k - X * legendrePoly (k + 1)) := by
      linear_combination h1 - X * h2
    rw [h1mX2]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, zero_mul, zero_add, one_mul]
    have hcast : C ((k + 1 : ℝ)) * C ((k + 1 : ℝ)) + C ((k + 1 : ℝ)) =
        C (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [← map_mul, ← map_add]; congr 1; push_cast; ring
    linear_combination -C ((k + 1 : ℝ)) * h2 - legendrePoly (k + 1) * hcast

lemma legendrePoly_orthog {m n : ℕ} (hne : m ≠ n) :
    ∫ u in (-1 : ℝ)..1, (legendrePoly m).eval u * (legendrePoly n).eval u = 0 := by
  let P := legendrePoly m
  let Q := legendrePoly n
  let F : ℝ[X] := (1 - X ^ 2) * (derivative P * Q - P * derivative Q)
  have hd : derivative F = C (((n : ℝ) * ((n : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))) * (P * Q) := by
    have hPm := legendrePoly_ode m
    have hQn := legendrePoly_ode n
    have hF1 : F = ((1 - X ^ 2) * derivative P) * Q - P * ((1 - X ^ 2) * derivative Q) := by
      dsimp [F]; ring
    rw [hF1, derivative_sub, derivative_mul (f := (1 - X ^ 2) * derivative P) (g := Q),
      derivative_mul (f := P) (g := (1 - X ^ 2) * derivative Q), hPm, hQn]
    rw [map_sub]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ F.eval u)
    (fun u _ ↦ by
      have h := F.hasDerivAt u
      rw [hd] at h
      simpa [eval_mul, eval_C] using h)
    (((C (((n : ℝ) * ((n : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))) * (P * Q)).continuous).intervalIntegrable (-1) 1)
  have hF1 : F.eval 1 = 0 := by simp [F]
  have hFm1 : F.eval (-1) = 0 := by simp [F]
  rw [hF1, hFm1, sub_self] at hftc
  simp only [eval_mul, eval_C, intervalIntegral.integral_const_mul] at hftc
  have hdiff_ne : (n : ℝ) * ((n : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) ≠ 0 := by
    intro h0
    have hfac : ((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1) = 0 := by linarith
    have hpos : (0 : ℝ) < (n : ℝ) + (m : ℝ) + 1 := by positivity
    have hnm : (n : ℝ) = (m : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
    exact hne (by exact_mod_cast hnm.symm)
  exact (mul_eq_zero.mp hftc).resolve_left hdiff_ne

lemma legendrePoly_norm_sq (n : ℕ) :
    ∫ u in (-1 : ℝ)..1, (legendrePoly n).eval u * (legendrePoly n).eval u = 2 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero =>
    simp [legendrePoly]; norm_num
  | succ k ih =>
    -- Use `X * P_k = ((k+1)/(2k+1)) P_{k+1} + (k/(2k+1)) P_{k-1}` and orthogonality.
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hstep1 : ∫ u in (-1 : ℝ)..1, u * (legendrePoly k).eval u * (legendrePoly (k + 1)).eval u =
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) *
          ∫ u in (-1 : ℝ)..1, (legendrePoly (k + 1)).eval u * (legendrePoly (k + 1)).eval u := by
      cases k with
      | zero =>
        simp only [legendrePoly, eval_one, eval_X, mul_one, Nat.cast_zero, zero_add, mul_zero, div_one, one_mul]
      | succ m =>
        have hrec := legendrePoly_recurrence m
        have hX : ∀ u : ℝ, u * (legendrePoly (m + 1)).eval u =
            ((m + 2 : ℝ) / (2 * (m + 1 : ℝ) + 1)) * (legendrePoly (m + 2)).eval u +
            ((m + 1 : ℝ) / (2 * (m + 1 : ℝ) + 1)) * (legendrePoly m).eval u := by
          intro u
          have h := congr_arg (fun p : ℝ[X] ↦ p.eval u) hrec
          simp only [eval_sub, eval_mul, eval_C, eval_X] at h
          have hne : (2 * (m + 1 : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]; linarith
        have hcongr : ∀ u : ℝ, u * (legendrePoly (m + 1)).eval u * (legendrePoly (m + 2)).eval u =
            ((m + 2 : ℝ) / (2 * (m + 1 : ℝ) + 1)) * ((legendrePoly (m + 2)).eval u * (legendrePoly (m + 2)).eval u) +
            ((m + 1 : ℝ) / (2 * (m + 1 : ℝ) + 1)) * ((legendrePoly m).eval u * (legendrePoly (m + 2)).eval u) := fun u ↦ by
          rw [hX u]; ring
        simp_rw [hcongr]
        have hi1 : IntervalIntegrable (fun u : ℝ ↦ ((m + 2 : ℝ) / (2 * (m + 1 : ℝ) + 1)) *
            ((legendrePoly (m + 2)).eval u * (legendrePoly (m + 2)).eval u)) MeasureTheory.volume (-1) 1 :=
          (continuous_const.mul ((legendrePoly (m + 2)).continuous.mul (legendrePoly (m + 2)).continuous)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun u : ℝ ↦ ((m + 1 : ℝ) / (2 * (m + 1 : ℝ) + 1)) *
            ((legendrePoly m).eval u * (legendrePoly (m + 2)).eval u)) MeasureTheory.volume (-1) 1 :=
          (continuous_const.mul ((legendrePoly m).continuous.mul (legendrePoly (m + 2)).continuous)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          legendrePoly_orthog (by omega : m ≠ m + 2), mul_zero, add_zero]
        push_cast; ring
    have hstep2 : ∫ u in (-1 : ℝ)..1, u * (legendrePoly k).eval u * (legendrePoly (k + 1)).eval u =
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 3) *
          ∫ u in (-1 : ℝ)..1, (legendrePoly k).eval u * (legendrePoly k).eval u := by
      have hrec := legendrePoly_recurrence k
      have hX : ∀ u : ℝ, u * (legendrePoly (k + 1)).eval u =
          ((k + 2 : ℝ) / (2 * (k + 1 : ℝ) + 1)) * (legendrePoly (k + 2)).eval u +
          ((k + 1 : ℝ) / (2 * (k + 1 : ℝ) + 1)) * (legendrePoly k).eval u := by
        intro u
        have h := congr_arg (fun p : ℝ[X] ↦ p.eval u) hrec
        simp only [eval_sub, eval_mul, eval_C, eval_X] at h
        have hne : (2 * (k + 1 : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]; linarith
      have hcongr : ∀ u : ℝ, u * (legendrePoly k).eval u * (legendrePoly (k + 1)).eval u =
          ((k + 2 : ℝ) / (2 * (k + 1 : ℝ) + 1)) * ((legendrePoly k).eval u * (legendrePoly (k + 2)).eval u) +
          ((k + 1 : ℝ) / (2 * (k + 1 : ℝ) + 1)) * ((legendrePoly k).eval u * (legendrePoly k).eval u) := fun u ↦ by
        have := hX u; linear_combination (legendrePoly k).eval u * this
      simp_rw [hcongr]
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ ((k + 2 : ℝ) / (2 * (k + 1 : ℝ) + 1)) *
          ((legendrePoly k).eval u * (legendrePoly (k + 2)).eval u)) MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul ((legendrePoly k).continuous.mul (legendrePoly (k + 2)).continuous)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ ((k + 1 : ℝ) / (2 * (k + 1 : ℝ) + 1)) *
          ((legendrePoly k).eval u * (legendrePoly k).eval u)) MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul ((legendrePoly k).continuous.mul (legendrePoly k).continuous)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        legendrePoly_orthog (by omega : k ≠ k + 2), mul_zero, zero_add]
      ring
    have heq := hstep1.symm.trans hstep2
    rw [ih] at heq
    have hcoeff_ne : ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ≠ 0 := div_ne_zero hk1 h2k1
    apply mul_left_cancel₀ hcoeff_ne
    rw [heq]
    push_cast
    field_simp [h2k1, h2k3]
    ring

/-- Every complex polynomial `q ∈ ℂ[X]` of degree `≤ M` expands in the Legendre basis. -/
lemma exists_legendre_expansion (M : ℕ) (q : ℂ[X]) (hq : q.natDegree ≤ M) :
    ∃ c : Fin (M + 1) → ℂ,
      q = ∑ l : Fin (M + 1), C (c l) * (legendrePoly l.val).map (algebraMap ℝ ℂ) := by
  induction M generalizing q with
  | zero =>
    have hq0 : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
    refine ⟨fun _ ↦ q.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    simpa [legendrePoly] using hq0
  | succ m ih =>
    obtain ⟨hd, hlc⟩ := legendrePoly_natDegree_and_lc (m + 1)
    let Pm1 : ℂ[X] := (legendrePoly (m + 1)).map (algebraMap ℝ ℂ)
    have hPm1_deg : Pm1.natDegree = m + 1 := by
      rw [natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hd]
    have hPm1_lc : Pm1.coeff (m + 1) = ((legendrePoly (m + 1)).leadingCoeff : ℂ) := by
      have h1 : (legendrePoly (m + 1)).coeff (m + 1) = (legendrePoly (m + 1)).leadingCoeff := by
        rw [leadingCoeff, hd]
      simp [Pm1, coeff_map, h1]
    have hlc_ne : ((legendrePoly (m + 1)).leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlc.ne'
    let a : ℂ := q.coeff (m + 1) / ((legendrePoly (m + 1)).leadingCoeff : ℂ)
    let r : ℂ[X] := q - C a * Pm1
    have hr_deg : r.natDegree ≤ m := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      have hk1 : m + 1 ≤ k := hk
      by_cases hkeq : k = m + 1
      · subst hkeq
        simp only [r, coeff_sub, coeff_C_mul, hPm1_lc, a]
        rw [div_mul_cancel₀ _ hlc_ne, sub_self]
      · have hgt : m + 1 < k := lt_of_le_of_ne hk1 (Ne.symm hkeq)
        simp only [r, coeff_sub, coeff_C_mul]
        rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt (hPm1_deg.le.trans_lt hgt), mul_zero, sub_self]
    obtain ⟨cr, hcr⟩ := ih r hr_deg
    refine ⟨Fin.snoc cr a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hcr]
    dsimp [r, Pm1]
    ring

/-- **1D Legendre Nikolskii Inequality**: for every `q ∈ ℂ[X]` of degree `≤ M`,
`‖q.eval 1‖ ≤ (M + 1)² * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖)`. -/
theorem poly_nikolskii_one (M : ℕ) (q : ℂ[X]) (hq : q.natDegree ≤ M) :
    ‖q.eval 1‖ ≤ ((M : ℝ) + 1) ^ 2 * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖) := by
  obtain ⟨c, hc⟩ := exists_legendre_expansion M q hq
  -- Extract `c l` via orthogonality: `c l = ((2l+1)/2) * ∫_{-1}^1 q(u) P_l(u) du`.
  have hc_formula : ∀ l : Fin (M + 1),
      c l = (((2 * (l.val : ℝ) + 1) / 2 : ℝ) : ℂ) *
        ∫ u in (-1 : ℝ)..1, q.eval (u : ℂ) * (((legendrePoly l.val).eval u : ℝ) : ℂ) := by
    intro l
    have heval : ∀ u : ℝ, q.eval (u : ℂ) * (((legendrePoly l.val).eval u : ℝ) : ℂ) =
        ∑ k : Fin (M + 1), c k * (((legendrePoly k.val).eval u * (legendrePoly l.val).eval u : ℝ) : ℂ) := by
      intro u
      rw [hc, eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eval_mul, eval_C, eval_map, show (u : ℂ) = (algebraMap ℝ ℂ) u by rfl,
        ← aeval_def, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
        Algebra.id.map_eq_id, Polynomial.eval₂_id]
      change c k * (((legendrePoly k.val).eval u : ℝ) : ℂ) * (((legendrePoly l.val).eval u : ℝ) : ℂ) = _
      push_cast; ring
    simp_rw [heval]
    rw [intervalIntegral.integral_finset_sum (fun k _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((legendrePoly k.val).continuous.mul (legendrePoly l.val).continuous))).intervalIntegrable (-1) 1)]
    have hterm : ∀ k : Fin (M + 1),
        ∫ u in (-1 : ℝ)..1, c k * (((legendrePoly k.val).eval u * (legendrePoly l.val).eval u : ℝ) : ℂ) =
          if k = l then c l * ((2 / (2 * (l.val : ℝ) + 1) : ℝ) : ℂ) else 0 := by
      intro k
      rw [intervalIntegral.integral_const_mul]
      have hint_kl : IntervalIntegrable (fun u : ℝ ↦ (legendrePoly k.val).eval u * (legendrePoly l.val).eval u)
          MeasureTheory.volume (-1) 1 :=
        ((legendrePoly k.val).continuous.mul (legendrePoly l.val).continuous).intervalIntegrable (-1) 1
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm hint_kl
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm]
      by_cases hkl : k = l
      · subst hkl; rw [if_pos rfl, legendrePoly_norm_sq]
      · rw [if_neg hkl, legendrePoly_orthog (Fin.val_ne_of_ne hkl), Complex.ofReal_zero, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ l)]
    have hne : (2 * (l.val : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * (l.val : ℝ) + 1) ≠ 0)
    push_cast; field_simp [hne]
  have hc_bound : ∀ l : Fin (M + 1),
      ‖c l‖ ≤ (2 * (l.val : ℝ) + 1) * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖) := by
    intro l
    rw [hc_formula l, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hmono : ‖∫ u in (-1 : ℝ)..1, q.eval (u : ℂ) * (((legendrePoly l.val).eval u : ℝ) : ℂ)‖ ≤
        ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (a := (-1 : ℝ)) (b := 1)
        (f := fun u : ℝ ↦ q.eval (u : ℂ) * (((legendrePoly l.val).eval u : ℝ) : ℂ)) (by norm_num)
      refine h1.trans (intervalIntegral.integral_mono_on (by norm_num)
        (((q.continuous.comp Complex.continuous_ofReal).mul
          (Complex.continuous_ofReal.comp (legendrePoly l.val).continuous)).norm.intervalIntegrable (-1) 1)
        ((q.continuous.comp Complex.continuous_ofReal).norm.intervalIntegrable (-1) 1)
        fun u hu ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (legendrePoly_abs_le_one l.val hu)
    have hpos : 0 ≤ (2 * (l.val : ℝ) + 1) / 2 := by positivity
    calc (2 * (l.val : ℝ) + 1) / 2 * ‖∫ u in (-1 : ℝ)..1, q.eval (u : ℂ) * (((legendrePoly l.val).eval u : ℝ) : ℂ)‖
        ≤ (2 * (l.val : ℝ) + 1) / 2 * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hmono hpos
      _ = (2 * (l.val : ℝ) + 1) * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖) := by ring
  have hq1 : q.eval 1 = ∑ l : Fin (M + 1), c l := by
    rw [hc, eval_finset_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eval_mul, eval_C, eval_map, show (1 : ℂ) = (algebraMap ℝ ℂ) 1 by simp,
      ← aeval_def, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
      Algebra.id.map_eq_id, Polynomial.eval₂_id, legendrePoly_eval_one, map_one, mul_one]
  have hsum_odd_all : ∀ N : ℕ, ∑ l : Fin (N + 1), (2 * (l.val : ℝ) + 1) = ((N : ℝ) + 1) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; push_cast; ring
  have hsum_odd := hsum_odd_all M
  rw [hq1]
  calc ‖∑ l : Fin (M + 1), c l‖
      ≤ ∑ l : Fin (M + 1), ‖c l‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin (M + 1), (2 * (l.val : ℝ) + 1) * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖) :=
        Finset.sum_le_sum fun l _ ↦ hc_bound l
    _ = (∑ l : Fin (M + 1), (2 * (l.val : ℝ) + 1)) * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖) := by
        rw [← Finset.sum_mul]
    _ = ((M : ℝ) + 1) ^ 2 * ((1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖) := by rw [hsum_odd]

end Hudson
