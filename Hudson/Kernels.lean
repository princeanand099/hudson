/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.PiRotation
import Hudson.SphereIntegral

/-!
# Qubit Stratonovich–Weyl Kernel & Example 4.1

This module proves Bloch-vector identities for `spinHalfKernel (±1)` and establishes
`example_4_1_qubit_wigner_negativity` (Example 4.1). The general `2^{2j}` kernel family
and Proposition 2.2 are constructed in `KernelsPoly`, `KernelsTensors`, `KernelsSWProof`,
and `KernelsProp22`.
-/

open scoped Matrix ComplexConjugate BigOperators

namespace Hudson

/-! ### 1. Exact Qubit Wigner Negativity (Example 4.1) -/

/-- Explicit Bloch vector `r(ψ) = ⟨ψ|2J|ψ⟩ ∈ S²` for a pure qubit state `ψ ∈ ℋ_{1/2}`. -/
noncomputable def qubitBloch (ψ : SpinHilbert 1) : Vec3 :=
  mkVec3 (2 * (expectVal (spinJx 1) ψ).re)
         (2 * (expectVal (spinJy 1) ψ).re)
         (2 * (expectVal (spinJz 1) ψ).re)

lemma spinJp_one_entries :
    spinJp 1 0 0 = 0 ∧ spinJp 1 0 1 = 0 ∧ spinJp 1 1 0 = 1 ∧ spinJp 1 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [spinJp, spinM]

lemma qubitBloch_norm_sq {ψ : SpinHilbert 1} (hψ : ‖ψ‖ = 1) :
    ‖qubitBloch ψ‖ ^ 2 = 1 := by
  have hnorm : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  obtain ⟨h00, h01, h10, h11⟩ := spinJp_one_entries
  have hx : (expectVal (spinJx 1) ψ).re = (ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im := by
    unfold expectVal spinJx spinJm
    simp [Fin.sum_univ_two, Matrix.conjTranspose_apply, h00, h01, h10, h11,
      Complex.mul_re, Complex.mul_im]
    ring
  have hy : (expectVal (spinJy 1) ψ).re = (ψ 0).im * (ψ 1).re - (ψ 0).re * (ψ 1).im := by
    unfold expectVal spinJy spinJm
    simp [Fin.sum_univ_two, Matrix.conjTranspose_apply, h00, h01, h10, h11,
      Complex.mul_re, Complex.mul_im]
    ring
  have hz : (expectVal (spinJz 1) ψ).re = ((‖ψ 1‖ ^ 2 - ‖ψ 0‖ ^ 2) / 2) := by
    unfold expectVal spinJz spinM
    simp [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [norm_sq_vec3]
  change (2 * (expectVal (spinJx 1) ψ).re) ^ 2 +
    (2 * (expectVal (spinJy 1) ψ).re) ^ 2 +
    (2 * (expectVal (spinJz 1) ψ).re) ^ 2 = 1
  rw [hx, hy, hz]
  have h0 : ‖ψ 0‖ ^ 2 = (ψ 0).re ^ 2 + (ψ 0).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : ‖ψ 1‖ ^ 2 = (ψ 1).re ^ 2 + (ψ 1).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [hnorm, h0, h1]

lemma wignerPureReal_spinHalfKernel (s : ℝ) {ψ : SpinHilbert 1} (hψ : ‖ψ‖ = 1) (n : Sphere2) :
    wignerPureReal (spinHalfKernel s) ψ n = (1 + s * Real.sqrt 3 * dot3 n.1 (qubitBloch ψ)) / 2 := by
  unfold wignerPureReal spinHalfKernel spinDotJ
  rw [expectVal_add, expectVal_smul, expectVal_one_of_norm_one hψ, mul_one,
    expectVal_smul, expectVal_add, expectVal_add, expectVal_smul, expectVal_smul, expectVal_smul]
  have hx := expectVal_isReal_of_isHermitian (spinJx_isHermitian 1) ψ
  have hy := expectVal_isReal_of_isHermitian (spinJy_isHermitian 1) ψ
  have hz := expectVal_isReal_of_isHermitian (spinJz_isHermitian 1) ψ
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.one_re, zero_mul, sub_zero, hx, hy, hz]
  unfold dot3 qubitBloch mkVec3
  change (1 / 2 : ℝ) + s * Real.sqrt 3 *
      (n.1 0 * (expectVal (spinJx 1) ψ).re + n.1 1 * (expectVal (spinJy 1) ψ).re +
        n.1 2 * (expectVal (spinJz 1) ψ).re) =
    (1 + s * Real.sqrt 3 * (n.1 0 * (2 * (expectVal (spinJx 1) ψ).re) +
      n.1 1 * (2 * (expectVal (spinJy 1) ψ).re) +
      n.1 2 * (2 * (expectVal (spinJz 1) ψ).re))) / 2
  ring

/-- **Example 4.1 (Exact Qubit Wigner Negativity)** (Section 4, p. 13):
for `s ∈ {1, -1}` and every pure qubit state `ψ ∈ ℋ_{1/2}` (`‖ψ‖ = 1`),
`wignerNegativity (spinHalfKernel s) ψ = (2 - √3) / (2 √3)`. -/
theorem example_4_1_qubit_wigner_negativity
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ψ : SpinHilbert 1) (hψ : ‖ψ‖ = 1) :
    wignerNegativity (spinHalfKernel s) ψ = (2 - Real.sqrt 3) / (2 * Real.sqrt 3) := by
  let r : Sphere2 := ⟨qubitBloch ψ, by
    have hsq := qubitBloch_norm_sq hψ
    nlinarith [norm_nonneg (qubitBloch ψ)]⟩
  let r' : Sphere2 := ⟨s • r.1, by
    rw [norm_smul, Real.norm_eq_abs, r.2, mul_one]
    rcases hs with rfl | rfl <;> norm_num⟩
  obtain ⟨b, θ, hbr⟩ := exists_rodrigues_ez_eq r'
  have hF_cont : Continuous (fun n : Sphere2 ↦ max (-wignerPureReal (spinHalfKernel s) ψ n) 0) := by
    have hdot : Continuous (fun n : Sphere2 ↦ dot3 n.1 (qubitBloch ψ)) := by
      unfold dot3
      have hc : ∀ i : Fin 3, Continuous (fun n : Sphere2 ↦ n.1 i) := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
      exact (((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
        ((hc 2).mul continuous_const)
    have hw : Continuous (fun n : Sphere2 ↦ wignerPureReal (spinHalfKernel s) ψ n) := by
      simp_rw [wignerPureReal_spinHalfKernel s hψ]
      exact (continuous_const.add (continuous_const.mul hdot)).div_const 2
    exact hw.neg.max continuous_const
  unfold wignerNegativity
  rw [← sphereMuIntegral_rodriguesS2 1 b θ hF_cont]
  have hval : ∀ n : Sphere2,
      max (-wignerPureReal (spinHalfKernel s) ψ (rodriguesS2 b θ n)) 0 =
        max (-(1 + Real.sqrt 3 * n.1 2) / 2) 0 := by
    intro n
    rw [wignerPureReal_spinHalfKernel s hψ]
    have hdot : s * dot3 (rodriguesVec b θ n.1) (qubitBloch ψ) = n.1 2 := by
      have h1 : s * dot3 (rodriguesVec b θ n.1) r.1 = dot3 (rodriguesVec b θ n.1) r'.1 := by
        unfold dot3 r'; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, ← hbr, rodriguesVec_dot3]
      unfold dot3 ezS2 mkVec3; simp
    congr 1
    change -((1 + s * Real.sqrt 3 * dot3 (rodriguesVec b θ n.1) (qubitBloch ψ)) / 2) =
      -(1 + Real.sqrt 3 * n.1 2) / 2
    linear_combination -(Real.sqrt 3 / 2) * hdot
  simp_rw [hval]
  unfold sphereMuIntegral sphereNormIntegral
  have hinner : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), max (-(1 + Real.sqrt 3 * (spherePtS2 u φ).1 2) / 2) 0 =
        (2 * Real.pi) * max (-(1 + Real.sqrt 3 * u) / 2) 0 := by
    intro u hu
    have hu_clamp : max (-1 : ℝ) (min 1 u) = u := by
      rw [min_eq_right hu.2, max_eq_right hu.1]
    have hz : ∀ φ : ℝ, (spherePtS2 u φ).1 2 = u := fun φ ↦ by
      simp [spherePtS2, spherePtVec, mkVec3, hu_clamp]
    simp_rw [hz]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_congr (g := fun u ↦ (2 * Real.pi) * max (-(1 + Real.sqrt 3 * u) / 2) 0)
    (fun u hu ↦ by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hinner u hu)]
  rw [intervalIntegral.integral_const_mul]
  have hpref : (((1 : ℕ) : ℝ) + 1) * (1 / (4 * Real.pi) * (2 * Real.pi)) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  have hcomb : (((1 : ℕ) : ℝ) + 1) *
      (1 / (4 * Real.pi) * ((2 * Real.pi) *
        ∫ u in (-1 : ℝ)..1, max (-(1 + Real.sqrt 3 * u) / 2) 0)) =
      ∫ u in (-1 : ℝ)..1, max (-(1 + Real.sqrt 3 * u) / 2) 0 := by
    calc _ = (((1 : ℕ) : ℝ) + 1) * (1 / (4 * Real.pi) * (2 * Real.pi)) *
            ∫ u in (-1 : ℝ)..1, max (-(1 + Real.sqrt 3 * u) / 2) 0 := by ring
      _ = _ := by rw [hpref, one_mul]
  rw [hcomb]
  set u0 : ℝ := -1 / Real.sqrt 3
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt1 : 1 < Real.sqrt 3 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hm1_le : -1 ≤ u0 := by
    dsimp [u0]; rw [div_eq_mul_inv, neg_one_mul, neg_le_neg_iff]
    exact (inv_le_one₀ hs3_pos).mpr hs3_gt1.le
  have hu0_le1 : u0 ≤ 1 := by
    have : u0 < 0 := div_neg_of_neg_of_pos (by norm_num) hs3_pos
    linarith
  have hcont_m : Continuous (fun u : ℝ ↦ max (-(1 + Real.sqrt 3 * u) / 2) 0) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).neg).div_const 2).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_m.intervalIntegrable (-1) u0) (hcont_m.intervalIntegrable u0 1)]
  have hright0 : ∫ u in u0..1, max (-(1 + Real.sqrt 3 * u) / 2) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
    · simp
    · rw [Set.uIcc_of_le hu0_le1] at hu
      have h1 : 0 ≤ 1 + Real.sqrt 3 * u := by
        have := mul_le_mul_of_nonneg_left hu.1 hs3_pos.le
        dsimp [u0] at this
        have hmul : Real.sqrt 3 * (-1 / Real.sqrt 3) = -1 := by field_simp [hs3_pos.ne']
        linarith
      exact max_eq_right (by linarith)
  rw [hright0, add_zero]
  have hleft : ∫ u in (-1 : ℝ)..u0, max (-(1 + Real.sqrt 3 * u) / 2) 0 =
      ∫ u in (-1 : ℝ)..u0, (-(1 + Real.sqrt 3 * u) / 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hm1_le] at hu
    have h1 : 1 + Real.sqrt 3 * u ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hu.2 hs3_pos.le
      dsimp [u0] at this
      have hmul : Real.sqrt 3 * (-1 / Real.sqrt 3) = -1 := by field_simp [hs3_pos.ne']
      linarith
    exact max_eq_left (by linarith)
  rw [hleft]
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun t : ℝ ↦ -t / 2 - Real.sqrt 3 * t ^ 2 / 4) (-(1 + Real.sqrt 3 * u) / 2) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) u := by
      have h := ((hasDerivAt_id' u).neg).div_const 2; convert h using 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 * t ^ 2 / 4) (Real.sqrt 3 * u / 2) u := by
      have h := (((hasDerivAt_id' u).pow 2).const_mul (Real.sqrt 3)).div_const 4
      convert h using 1; ring
    have h := h1.sub h2
    convert h using 1; ring
  have hcont_lin : Continuous (fun u : ℝ ↦ -(1 + Real.sqrt 3 * u) / 2) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).neg).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont_lin.intervalIntegrable _ _)]
  dsimp [u0]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs3_pos.ne']
  nlinarith [hs3_sq]

end Hudson
