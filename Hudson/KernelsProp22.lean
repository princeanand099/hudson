/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Hudson.KernelsSWProof

open HudsonChallenge
open scoped BigOperators Matrix ComplexOrder

namespace Hudson

/-- Distinct sign vectors produce distinct Stratonovich–Weyl kernels. -/
theorem generalSWKernel_injective (twoJ : ℕ) : Function.Injective (generalSWKernel twoJ) := by
  intro ε1 ε2 h
  apply Subtype.ext; funext l
  have hez : generalSWKernel twoJ ε1 ezS2 = generalSWKernel twoJ ε2 ezS2 := congr_fun h ezS2
  have hdot_ez : spinDotJ twoJ ezS2.1 = spinJz twoJ := by
    unfold spinDotJ ezS2 mkVec3; simp
  have hproj : ∀ ε : SignVector twoJ,
      (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) * generalSWKernel twoJ ε ezS2).trace =
        (((ε.1 l : ℝ) * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) : ℝ) : ℂ) := by
    intro ε
    unfold generalSWKernel
    rw [hdot_ez, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single l]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, evalRealPolyOp_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      have h1 : ∑ m : Fin (twoJ + 1),
          ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l) : ℝ) : ℂ) *
          ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l) : ℝ) : ℂ) = 1 := by
        have h := discPoly_orthonormal twoJ l l
        rw [if_pos rfl] at h; unfold discIP at h; exact_mod_cast h
      rw [h1, mul_one]
    · intro l' _ hll'
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, evalRealPolyOp_diagonal,
        evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      have h0 : ∑ m : Fin (twoJ + 1),
          ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l) : ℝ) : ℂ) *
          ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l') : ℝ) : ℂ) = 0 := by
        have h := discPoly_orthonormal twoJ l l'
        rw [if_neg hll'.symm] at h; unfold discIP at h; exact_mod_cast h
      rw [h0, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have heq := congr_arg (fun M ↦ (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) * M).trace) hez
  rw [hproj ε1, hproj ε2] at heq
  have hr : ε1.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) =
      ε2.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) := Complex.ofReal_injective heq
  exact mul_right_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne' hr

/-! ### Explicit Spin-1/2 and Spin-1 Kernels & Proposition 2.2 -/

lemma spinHalfKernel_eq_generalSWKernel (s : ℝ) (hs : s = 1 ∨ s = -1) :
    spinHalfKernel s =
      generalSWKernel 1 ⟨![1, s], by simp, fun l ↦ by fin_cases l; exact Or.inl rfl; exact hs⟩ := by
  let ε : SignVector 1 := ⟨![1, s], by simp, fun l ↦ by fin_cases l; exact Or.inl rfl; exact hs⟩
  have hp0 : discPoly 1 0 = Polynomial.C (1 / Real.sqrt 2) := by
    have h := discPoly_zero_eq 1
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
    exact h
  have hp1 : discPoly 1 1 = Polynomial.C (Real.sqrt 2) * Polynomial.X := by
    set q := discPoly 1 1
    have hq_def : discPoly 1 1 = q := rfl
    have hdeg : q.natDegree = 1 := discPoly_natDegree 1 1
    have hlc : 0 < q.leadingCoeff := discPoly_leadingCoeff_pos 1 1
    have hq_form : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
      ext d; rcases d with _ | _ | d
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d + 2)]
    have horth0 := discPoly_orthonormal 1 1 0
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0), hp0, hq_def, hq_form] at horth0
    unfold discIP at horth0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      spinM, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at horth0
    have hnorm1 := discPoly_orthonormal 1 1 1
    rw [if_pos rfl, hq_def, hq_form] at hnorm1
    unfold discIP at hnorm1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      spinM, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hnorm1
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc0 : q.coeff 0 = 0 := by
      have h : q.coeff 0 * (2 * (Real.sqrt 2)⁻¹) = 0 := by
        norm_num at horth0; linarith
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
    have hc1_pos : 0 < q.coeff 1 := by rw [Polynomial.leadingCoeff, hdeg] at hlc; exact hlc
    have hc1 : q.coeff 1 = Real.sqrt 2 := by
      rw [hc0] at hnorm1; norm_num at hnorm1
      nlinarith [hrt2_sq, hrt2_pos, hc1_pos]
    rw [hq_form, hc0, hc1, map_zero, add_zero]
  funext n
  unfold spinHalfKernel generalSWKernel
  rw [Fin.sum_univ_two]
  simp only [ε, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, hp0, hp1,
    evalRealPolyOp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, smul_smul]
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : ((Real.sqrt ((2 * ((0 : ℕ) : ℝ) + 1) / ((1 : ℝ) + 1)) : ℝ) : ℂ) *
      ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt ((2 * ((0 : ℕ) : ℝ) + 1) / ((1 : ℝ) + 1)) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [show (2 * ((0 : ℕ) : ℝ) + 1) / ((1 : ℝ) + 1) = 1 / 2 by norm_num,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [hrt2_pos.ne']; linarith [hrt2_sq]
    rw [this]; push_cast; rfl
  have h2 : (((s : ℝ) * Real.sqrt ((2 * ((1 : ℕ) : ℝ) + 1) / ((1 : ℝ) + 1)) : ℝ) : ℂ) *
      ((Real.sqrt 2 : ℝ) : ℂ) = ((s * Real.sqrt 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : s * Real.sqrt ((2 * ((1 : ℕ) : ℝ) + 1) / ((1 : ℝ) + 1)) * Real.sqrt 2 = s * Real.sqrt 3 := by
      rw [show (2 * ((1 : ℕ) : ℝ) + 1) / ((1 : ℝ) + 1) = 3 / 2 by norm_num, Real.sqrt_div (by norm_num)]
      field_simp [hrt2_pos.ne']
    rw [this]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, mul_one,
    Nat.cast_one, Nat.cast_zero, one_mul]
  rw [show (Real.sqrt ((2 * (0 : ℝ) + 1) / ((1 : ℝ) + 1)) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by
        simpa using h1,
      show ((s * Real.sqrt ((2 + 1) / ((1 : ℝ) + 1)) : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) =
        ((s * Real.sqrt 3 : ℝ) : ℂ) by simpa using h2]

theorem spinHalfKernel_isSWKernel (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsSphericalSWKernel 1 (spinHalfKernel s) := by
  rw [spinHalfKernel_eq_generalSWKernel s hs]
  exact isSphericalSWKernel_general 1 _

lemma canonicalSpin1Kernel_eq_generalSWKernel :
    canonicalSpin1Kernel =
      generalSWKernel 2 ⟨![1, 1, 1], by simp, fun l ↦ by fin_cases l <;> exact Or.inl rfl⟩ := by
  let ε : SignVector 2 := ⟨![1, 1, 1], by simp, fun l ↦ by fin_cases l <;> exact Or.inl rfl⟩
  have hp0 : discPoly 2 0 = Polynomial.C (1 / Real.sqrt 3) := by
    have h := discPoly_zero_eq 2
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
    exact h
  have hp1 : discPoly 2 1 = Polynomial.C (1 / Real.sqrt 2) * Polynomial.X := by
    set q := discPoly 2 1
    have hq_def : discPoly 2 1 = q := rfl
    have hdeg : q.natDegree = 1 := discPoly_natDegree 2 1
    have hlc : 0 < q.leadingCoeff := discPoly_leadingCoeff_pos 2 1
    have hq_form : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
      ext d; rcases d with _ | _ | d
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d + 2)]
    have horth0 := discPoly_orthonormal 2 1 0
    rw [if_neg (by decide : (1 : Fin 3) ≠ 0), hp0, hq_def, hq_form] at horth0
    unfold discIP at horth0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, spinM, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at horth0
    have hnorm1 := discPoly_orthonormal 2 1 1
    rw [if_pos rfl, hq_def, hq_form] at hnorm1
    unfold discIP at hnorm1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, spinM, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hnorm1
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc0 : q.coeff 0 = 0 := by
      have h : q.coeff 0 * (3 * (Real.sqrt 3)⁻¹) = 0 := by norm_num at horth0; linarith
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
    have hc1_pos : 0 < q.coeff 1 := by rw [Polynomial.leadingCoeff, hdeg] at hlc; exact hlc
    have hc1 : q.coeff 1 = 1 / Real.sqrt 2 := by
      rw [hc0] at hnorm1; norm_num at hnorm1
      have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hrt2_sq]
      have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
      have hsq_eq : q.coeff 1 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by nlinarith [hsq, hnorm1]
      nlinarith [hsq_eq, hinv_pos, hc1_pos]
    rw [hq_form, hc0, hc1, map_zero, add_zero]
  have hp2 : discPoly 2 2 = Polynomial.C (Real.sqrt 6 / 2) * Polynomial.X ^ 2 -
      Polynomial.C (Real.sqrt 6 / 3) := by
    set q := discPoly 2 2
    have hq_def : discPoly 2 2 = q := rfl
    have hdeg : q.natDegree = 2 := discPoly_natDegree 2 2
    have hlc : 0 < q.leadingCoeff := discPoly_leadingCoeff_pos 2 2
    have hq_form : q = Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
      ext d; rcases d with _ | _ | _ | d
      · simp
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d + 3)]
    have horth0 := discPoly_orthonormal 2 2 0
    rw [if_neg (by decide : (2 : Fin 3) ≠ 0), hp0, hq_def, hq_form] at horth0
    unfold discIP at horth0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, spinM, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at horth0
    have horth1 := discPoly_orthonormal 2 2 1
    rw [if_neg (by decide : (2 : Fin 3) ≠ 1), hp1, hq_def, hq_form] at horth1
    unfold discIP at horth1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, spinM, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at horth1
    have hnorm2 := discPoly_orthonormal 2 2 2
    rw [if_pos rfl, hq_def, hq_form] at hnorm2
    unfold discIP at hnorm2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, spinM, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hnorm2
    have hc1 : q.coeff 1 = 0 := by
      have h : q.coeff 1 * (2 * (Real.sqrt 2)⁻¹) = 0 := by norm_num at horth1; linarith
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
    have hc0 : q.coeff 0 = -(2 / 3 : ℝ) * q.coeff 2 := by
      have h : (2 * q.coeff 2 + 3 * q.coeff 0) * (Real.sqrt 3)⁻¹ = 0 := by
        norm_num at horth0; linarith
      have h0 := (mul_eq_zero.mp h).resolve_right (by positivity)
      linarith
    have hc2_pos : 0 < q.coeff 2 := by rw [Polynomial.leadingCoeff, hdeg] at hlc; exact hlc
    have hrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hc2 : q.coeff 2 = Real.sqrt 6 / 2 := by
      rw [hc1, hc0] at hnorm2; norm_num at hnorm2
      nlinarith [hrt6_sq, hrt6_pos, hc2_pos]
    rw [hq_form, hc1, hc0, hc2, map_zero, zero_mul, add_zero]
    rw [show -(2 / 3 : ℝ) * (Real.sqrt 6 / 2) = -(Real.sqrt 6 / 3) by ring, map_neg, ← sub_eq_add_neg]
  funext n
  unfold canonicalSpin1Kernel generalSWKernel
  rw [Fin.sum_univ_three]
  simp only [ε, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hp0, hp1, hp2, evalRealPolyOp, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_sub, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, smul_sub, smul_smul, sq]
  have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (Real.sqrt ((2 * (0 : ℝ) + 1) / ((2 : ℝ) + 1)) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) =
      (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt ((2 * (0 : ℝ) + 1) / ((2 : ℝ) + 1)) * (1 / Real.sqrt 3) = 1 / 3 := by
      rw [show (2 * (0 : ℝ) + 1) / ((2 : ℝ) + 1) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one,
        Real.sqrt_one]
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hne]; linarith [hrt3]
    rw [this]; push_cast; rfl
  have h2 : (Real.sqrt ((2 * (1 : ℝ) + 1) / ((2 : ℝ) + 1)) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt ((2 * (1 : ℝ) + 1) / ((2 : ℝ) + 1)) * (1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by
      rw [show (2 * (1 : ℝ) + 1) / ((2 : ℝ) + 1) = 1 by norm_num, Real.sqrt_one]; ring
    rw [this]
  have h3a : (Real.sqrt ((2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1)) : ℂ) * ((Real.sqrt 6 / 2 : ℝ) : ℂ) =
      ((Real.sqrt 10 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt ((2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1)) * (Real.sqrt 6 / 2) = Real.sqrt 10 / 2 := by
      rw [show (2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1) = 5 / 3 by norm_num, Real.sqrt_div (by norm_num)]
      have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h10 : Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      rw [h6, h10]; field_simp [hne]
    rw [this]
  have h3b : (Real.sqrt ((2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1)) : ℂ) * ((Real.sqrt 6 / 3 : ℝ) : ℂ) =
      ((Real.sqrt 10 / 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt ((2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1)) * (Real.sqrt 6 / 3) = Real.sqrt 10 / 3 := by
      rw [show (2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1) = 5 / 3 by norm_num, Real.sqrt_div (by norm_num)]
      have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h10 : Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      rw [h6, h10]; field_simp [hne]
    rw [this]
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, one_mul]
  rw [show (Real.sqrt ((2 * (0 : ℝ) + 1) / (2 + 1)) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) by simpa using h1,
      show (Real.sqrt ((2 + 1) / (2 + 1)) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by simpa using h2,
      show (Real.sqrt ((2 * 2 + 1) / (2 + 1)) : ℂ) * ((Real.sqrt 6 / 2 : ℝ) : ℂ) = ((Real.sqrt 10 / 2 : ℝ) : ℂ) by simpa using h3a,
      show (Real.sqrt ((2 * 2 + 1) / (2 + 1)) : ℂ) * ((Real.sqrt 6 / 3 : ℝ) : ℂ) = ((Real.sqrt 10 / 3 : ℝ) : ℂ) by simpa using h3b]
  push_cast; ring

theorem canonicalSpin1Kernel_isSWKernel :
    IsSphericalSWKernel 2 canonicalSpin1Kernel := by
  rw [canonicalSpin1Kernel_eq_generalSWKernel]
  exact isSphericalSWKernel_general 2 _

/-- **Proposition 2.2 (Existence of `2^{2j}` Stratonovich–Weyl Kernels on `S²`)**
(Section 2.3, pp. 6–7):
1. For every `twoJ > 0`, there is an injective family `Δ : SignVector twoJ → (Sphere2 → SpinOp twoJ)`
   of `SU(2)`-covariant self-dual Stratonovich–Weyl kernels.
2. `spinHalfKernel 1` and `spinHalfKernel (-1)` are Stratonovich–Weyl kernels for `j = 1/2`.
3. `canonicalSpin1Kernel` is a Stratonovich–Weyl kernel for `j = 1`. -/
theorem proposition_2_2_sw_kernel_exists :
    (∀ (twoJ : ℕ), 0 < twoJ →
      ∃ Δ : SignVector twoJ → (Sphere2 → SpinOp twoJ),
        Function.Injective Δ ∧ ∀ ε : SignVector twoJ, IsSphericalSWKernel twoJ (Δ ε)) ∧
    IsSphericalSWKernel 1 (spinHalfKernel 1) ∧
    IsSphericalSWKernel 1 (spinHalfKernel (-1)) ∧
    IsSphericalSWKernel 2 canonicalSpin1Kernel :=
  ⟨fun twoJ _ ↦ ⟨generalSWKernel twoJ, generalSWKernel_injective twoJ, isSphericalSWKernel_general twoJ⟩,
   spinHalfKernel_isSWKernel 1 (Or.inl rfl),
   spinHalfKernel_isSWKernel (-1) (Or.inr rfl),
   canonicalSpin1Kernel_isSWKernel⟩

end Hudson
