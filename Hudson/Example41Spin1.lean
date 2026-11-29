/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Spin1NormalForm

/-!
# Example 4.1 (Spin-1 Coherent-State Minimum, Section 4, p. 13)

This module formalizes the second half of Example 4.1 in *Hudson's Theorem on Compact Phase Spaces*:
for the spin-1 coherent state `|1, 1⟩ = dickeBasis 2 2` under the canonical Stratonovich–Weyl
kernel `canonicalSpin1Kernel`, the Wigner function is axisymmetric,
`W_{|1,1⟩}(u, φ) = 1/3 + u/√2 + (√10/12)(3u² - 1)`,
and attains its global minimum `(10 - 4√10)/30 < 0` on `S²` at `u = -1/√5`.
-/

namespace Hudson

lemma dickeBasis_two_eq_psiAlpha_zero : dickeBasis 2 2 = psiAlpha 0 := by
  ext i
  simp [psiAlpha, Real.cos_zero, Real.sin_zero]

lemma spin1A_zero_eq (u : ℝ) :
    spin1A 0 u = 1 / 3 + u / Real.sqrt 2 + (Real.sqrt 10 / 12) * (3 * u ^ 2 - 1) := by
  unfold spin1A spin1_a0 spin1_b0 spin1_c0
  norm_num
  ring

lemma spin1A_zero_complete_square (u : ℝ) :
    spin1A 0 u - (10 - 4 * Real.sqrt 10) / 30 =
      (Real.sqrt 10 / 4) * (u + 1 / Real.sqrt 5) ^ 2 := by
  rw [spin1A_zero_eq]
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h10]
  field_simp [h5_pos.ne', h2_pos.ne']
  ring_nf
  rw [h2_sq, h5_sq]
  ring

/-- **Example 4.1 (Spin-1 Coherent-State Minimum)** (Section 4, p. 13):
1. For all `u ∈ [-1, 1]` and `φ ∈ ℝ`,
   `W_{|1,1⟩}(u, φ) = 1/3 + u/√2 + (√10/12)(3u² - 1)`.
2. For all `n ∈ S²`, `W_{|1,1⟩}(n) ≥ (10 - 4√10)/30`.
3. The minimum `(10 - 4√10)/30 < 0` is attained at `spherePtS2 (-1/√5) 0`. -/
theorem example_4_1_spin1_coherent_minimum :
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) (spherePtS2 u φ) =
        1 / 3 + u / Real.sqrt 2 + (Real.sqrt 10 / 12) * (3 * u ^ 2 - 1)) ∧
    (∀ n : Sphere2,
      (10 - 4 * Real.sqrt 10) / 30 ≤ wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) n) ∧
    (wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) (spherePtS2 (-1 / Real.sqrt 5) 0) =
      (10 - 4 * Real.sqrt 10) / 30) ∧
    (10 - 4 * Real.sqrt 10) / 30 < 0 := by
  have hform : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) (spherePtS2 u φ) = spin1A 0 u := by
    intro u hu φ
    rw [dickeBasis_two_eq_psiAlpha_zero]
    have h61 := lemma_6_1_spin1_normal_form.2 0 ⟨le_rfl, by positivity⟩ u hu φ
    simp [spin1B] at h61
    exact h61
  have hu0_mem : -1 / Real.sqrt 5 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h5_ge : (1 : ℝ) ≤ Real.sqrt 5 := by
      have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [this]; exact Real.sqrt_le_sqrt (by norm_num)
    have h5_pos : (0 : ℝ) < Real.sqrt 5 := by linarith
    constructor
    · rw [le_div_iff₀ h5_pos]; linarith
    · rw [div_le_iff₀ h5_pos]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu φ
    rw [hform u hu φ, spin1A_zero_eq]
  · intro n
    have hn_sq : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 n.1; rw [n.2, one_pow] at this; exact this.symm
    have hu_mem : n.1 2 ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> nlinarith
    have h1mu : 0 ≤ 1 - n.1 2 ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
    have hex_phi : ∃ φ : ℝ, spherePtS2 (n.1 2) φ = n := by
      by_cases hr : 1 - n.1 2 ^ 2 = 0
      · refine ⟨0, ?_⟩
        have hxy : n.1 0 ^ 2 + n.1 1 ^ 2 = 0 := by linarith
        have h0 : n.1 0 = 0 := by nlinarith
        have h1 : n.1 1 = 0 := by nlinarith
        apply Subtype.ext; ext i; fin_cases i <;>
          simp [spherePtS2, spherePtVec, mkVec3, min_eq_right hu_mem.2, max_eq_right hu_mem.1,
            hr, h0, h1]
      · have hr_pos : 0 < Real.sqrt (1 - n.1 2 ^ 2) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne h1mu (Ne.symm hr))
        let z : ℂ := ⟨n.1 0 / Real.sqrt (1 - n.1 2 ^ 2), n.1 1 / Real.sqrt (1 - n.1 2 ^ 2)⟩
        have hz_norm : ‖z‖ = 1 := by
          have hsq : ‖z‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]
            have hrt : Real.sqrt (1 - n.1 2 ^ 2) ^ 2 = 1 - n.1 2 ^ 2 := Real.sq_sqrt h1mu
            field_simp [hr_pos.ne']
            nlinarith [hn_sq, hrt]
          nlinarith [norm_nonneg z]
        have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
        refine ⟨Complex.arg z, ?_⟩
        apply Subtype.ext; ext i; fin_cases i
        · simp only [spherePtS2, spherePtVec, mkVec3, min_eq_right hu_mem.2, max_eq_right hu_mem.1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          change Real.sqrt (1 - n.1 2 ^ 2) * Real.cos (Complex.arg z) = n.1 0
          have hc := Complex.cos_arg hz_ne
          rw [hz_norm, div_one] at hc
          rw [hc]; dsimp [z]; exact mul_div_cancel₀ _ hr_pos.ne'
        · simp only [spherePtS2, spherePtVec, mkVec3, min_eq_right hu_mem.2, max_eq_right hu_mem.1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          change Real.sqrt (1 - n.1 2 ^ 2) * Real.sin (Complex.arg z) = n.1 1
          have hs := Complex.sin_arg z
          rw [hz_norm, div_one] at hs
          rw [hs]; dsimp [z]; exact mul_div_cancel₀ _ hr_pos.ne'
        · simp only [spherePtS2, spherePtVec, mkVec3, min_eq_right hu_mem.2, max_eq_right hu_mem.1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rfl
    obtain ⟨φ, hφ⟩ := hex_phi
    rw [← hφ, hform (n.1 2) hu_mem φ]
    have hsq := spin1A_zero_complete_square (n.1 2)
    have hnn : 0 ≤ (Real.sqrt 10 / 4) * (n.1 2 + 1 / Real.sqrt 5) ^ 2 := by positivity
    linarith
  · rw [hform (-1 / Real.sqrt 5) hu0_mem 0]
    have hsq := spin1A_zero_complete_square (-1 / Real.sqrt 5)
    have h0 : (-1 / Real.sqrt 5 + 1 / Real.sqrt 5) = 0 := by ring
    rw [h0] at hsq
    linarith
  · have h10 : (10 : ℝ) > (5 / 2 : ℝ) ^ 2 := by norm_num
    have hrt : (5 / 2 : ℝ) < Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) h10
    linarith

end Hudson
